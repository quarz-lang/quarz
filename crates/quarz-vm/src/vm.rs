//! The QIR interpreter: activation records and the execution of
//! instructions. Compiled code (`quarz build`) shares the instruction
//! semantics through `exec_inst`.

use crate::ptr64::Ptr64;
use crate::rc::{Rc, TextSink};
use std::cell::{Cell, RefCell};

use quarz_ir::*;
use smallvec::SmallVec;

use crate::interp::{
    float_binop_into, float_operands, int_binop_into, ArgVec, EvalResult, Flow, Interp,
    SharedState, KW_SPLAT,
};
use crate::sched;

use crate::value::*;

/// The interpreter, installed by what interprets
/// (`Interp::install_interpreter`). A compiled program never installs
/// it, and so links neither it nor the functions' bodies.
pub(crate) struct Interpreter {
    /// Run a function without compiled code.
    pub run: fn(&Interp, FuncId, &Activation) -> EvalResult,
    /// The bodies an interpreter has loaded, for another thread to
    /// `import` into its state.
    pub export: fn(&Interp) -> Option<Bodies>,
    pub import: fn(&SharedState, &Bodies),
    /// All the natives (a compiled program has a table of those it uses).
    pub natives: fn() -> crate::natives::Natives,
}

pub(crate) static INTERPRETER: std::sync::OnceLock<Interpreter> = std::sync::OnceLock::new();

/// Functions' bodies on their way to another thread (what they are is
/// the interpreter's business: see `Interpreter`).
pub type Bodies = std::sync::Arc<dyn std::any::Any + Send + Sync>;

/// The bodies of a program's functions, by id (`SharedState::bodies`).
type BodyTable = RefCell<Vec<std::rc::Rc<[Block]>>>;

fn body_table(cell: &std::cell::OnceCell<std::rc::Rc<dyn std::any::Any>>) -> &BodyTable {
    let table = cell.get_or_init(|| std::rc::Rc::new(BodyTable::default()));
    debug_assert!(table.is::<BodyTable>());
    // SAFETY: only this function fills the cell, with a `BodyTable`
    // (checked without `downcast_ref`'s virtual call: this runs on every
    // interpreted call).
    unsafe { &*(std::rc::Rc::as_ptr(table) as *const BodyTable) }
}

/// Load the bodies of the functions from `base` on, past the table's end:
/// it is extend-only (`entry`), so nothing is replaced.
pub(crate) fn load_bodies(
    state: &SharedState,
    base: FuncId,
    bodies: impl IntoIterator<Item = Vec<Block>>,
) {
    let mut table = body_table(&state.bodies).borrow_mut();
    assert_eq!(table.len(), base as usize, "bodies loaded out of order");
    table.extend(bodies.into_iter().map(std::rc::Rc::from));
}

/// Entry `i` of one of the interpreter's function tables (`funcs`,
/// `pools`, the bodies), without borrowing the table: what a call runs is
/// read here, and a call may last as long as a task suspended in it, while
/// the REPL loads the next input's functions into the same tables.
///
/// The invariant that makes it sound: these tables are **extend-only**.
/// An entry is pushed and never removed, replaced or moved out
/// (`Interp::with_state` pushes, `load_bodies` skips what is there), and
/// each is an `Rc` whose allocation does not move. A pushed entry
/// reallocates the vector of `Rc` pointers, never the allocations they
/// point to, so a reference into an entry's allocation stays valid for as
/// long as the table lives, whatever is pushed meanwhile. The tables are
/// not shared across threads (`Rc`), and the code that pushes runs no
/// interpreter code while it holds the table mutably.
/// (`P` is `std::rc::Rc` or this crate's `rc::Rc`: a pointer to a heap
/// allocation of its own.)
///
/// # Safety
///
/// `table` is one of those extend-only tables (`Interp::funcs`,
/// `Interp::pools`, the bodies): its entries are never removed, replaced
/// or moved out, and no `&mut` to it is live during the call.
#[inline]
unsafe fn entry<P: std::ops::Deref>(table: &RefCell<Vec<P>>, i: usize) -> &P::Target {
    // SAFETY: as the caller promises; the reference returned points into
    // the entry's own allocation, which outlives it.
    unsafe {
        let entries: &Vec<P> = &*table.as_ptr();
        let target: *const P::Target = &*entries[i];
        &*target
    }
}

fn export_bodies(rt: &Interp) -> Option<Bodies> {
    let table = body_table(&rt.bodies).borrow();
    let list: Vec<Vec<Block>> = table.iter().map(|b| b.to_vec()).collect();
    Some(std::sync::Arc::new(list))
}

fn import_bodies(state: &SharedState, bodies: &Bodies) {
    if let Some(list) = bodies.downcast_ref::<Vec<Vec<Block>>>() {
        load_bodies(state, 0, list.iter().cloned());
    }
}

/// The context a function body runs in. `repr(C)`: compiled code builds
/// and reads it by the offsets in `layout`, the same on every target
/// (pointers in `Ptr64` slots, #1680).
#[repr(C)]
pub struct Activation {
    pub fid: FuncId,
    /// The task running it (call stacks are kept per task).
    pub task: crate::sched::TaskId,
    /// Source line of the instruction being executed (for backtraces).
    pub line: Cell<u32>,
    pub file: u32,
    /// The heap frame for captured variables (this function's own, or
    /// the one a block shares with its creator). Before `self_val`: an
    /// activation dropped in place releases it first (the callee's scope
    /// ends, then what it was given).
    pub frame: Option<Rc<Frame>>,
    pub self_val: Value,
    /// The block passed to the call (`Nil` when none).
    pub block: Value,
    /// Identifies this method activation for `return` from its blocks.
    pub method_tag: u64,
    pub closure_tag: u64,
    /// Bit `i` set: parameter `i` was given (for `HasArg`).
    pub provided: u64,
    /// The parameter view: `nargs` values at `args_ptr` (in `args`, or in
    /// a compiled caller's argument area).
    pub args_ptr: Ptr64<Cell<*const Value>>,
    pub nargs: Cell<u32>,
    /// Its place on the native stack, which orders it among the frames
    /// the native unwinder reports (see `Interp::capture_backtrace`): its
    /// own address (activations are built on the stack: a local of the
    /// interpreter, or an area of a compiled caller's frame), but for a
    /// `BlockCaller`'s, which may be in a box: an address of the frame
    /// that calls it (`BlockCaller::call_view`, #2330).
    /// (A pointer slot: compiled code stores the activation's address
    /// there, at the pointer's width.)
    pub sp: Ptr64<Cell<usize>>,
    /// The frame is also visible to the native unwinder (a typed entry
    /// that materialized its activation): backtraces take it from there.
    pub native: Cell<bool>,
    /// The call owns the values of the parameter view (a list built for
    /// it, or a compiled caller's argument area it releases after the
    /// call), so `Arg` moves a parameter out of it: the callee holds the
    /// only reference a moved argument has, and can update it in place.
    /// False when the view borrows someone else's values (a native
    /// handing a block an array's elements).
    pub args_owned: Cell<bool>,
    /// The block's caller: made on the stack for the first `yield`,
    /// built in a box on the second and reused (`YieldCache`).
    pub yield_caller: YieldCache,
}

/// A lazily built `BlockCaller` for an activation's block: null until
/// the first `yield`; `SEEN` after it, which built its caller on its own
/// stack (`qz_yield`, #1278), so that a method yielding once per call
/// pays no box; a box from the second `yield` on, reused; `GENERIC` when
/// the block needs the general path. The block of an activation never
/// changes, so a cached caller is always its block's.
#[repr(transparent)]
pub struct YieldCache(Ptr64<Cell<*mut BlockCaller>>);

impl Default for YieldCache {
    fn default() -> Self {
        YieldCache(Ptr64(Cell::new(std::ptr::null_mut())))
    }
}

// (The sentinels differ: `GENERIC` is `BlockCaller`'s alignment, more
// than 1.)
const _: () = assert!(std::mem::align_of::<BlockCaller>() > 1);

impl YieldCache {
    const GENERIC: *mut BlockCaller = std::ptr::dangling_mut::<BlockCaller>();
    /// A first `yield` happened, its caller made on the stack: the next
    /// one builds the box.
    const SEEN: *mut BlockCaller = std::ptr::without_provenance_mut(1);

    /// Whether no `yield` happened yet; marks one as happening (`SEEN`)
    /// if so. Its caller is then the yield's to make, on its stack, and
    /// never stored here.
    pub fn take_first(&self) -> bool {
        let first = self.0.get().is_null();
        if first {
            self.0.set(Self::SEEN);
        }
        first
    }

    /// The block needs the general path: no caller is made again.
    pub fn set_generic(&self) {
        self.0.set(Self::GENERIC);
    }

    /// Room for a caller in a box of its own, which `drop` frees once
    /// the caller is written there.
    pub fn place() -> *mut BlockCaller {
        Box::into_raw(Box::<BlockCaller>::new_uninit()).cast()
    }

    /// The cached caller, building it on first use: `build` makes it in
    /// the allocation `Self::place` gives, asked for only when there is
    /// one to make (`block_caller_into`), and returns it.
    pub fn get_or_init(
        &self,
        build: impl FnOnce() -> Option<*mut BlockCaller>,
    ) -> Option<&BlockCaller> {
        let p = self.0.get();
        if p.is_null() || p == Self::SEEN {
            self.0.set(build().unwrap_or(Self::GENERIC));
        }
        let p = self.0.get();
        if p == Self::GENERIC {
            None
        } else {
            // SAFETY: a non-null, non-sentinel pointer came from `Box::into_raw`
            // above and is freed only by `drop`.
            Some(unsafe { &*p })
        }
    }
}

impl Drop for YieldCache {
    fn drop(&mut self) {
        let p = self.0.get();
        if !p.is_null() && p != Self::GENERIC && p != Self::SEEN {
            // SAFETY: see `get_or_init`.
            drop(unsafe { Box::from_raw(p) });
        }
    }
}

/// A block prepared for repeated calls (natives that iterate, `yield`):
/// its activation is built once, and each call only points the
/// parameter view at the arguments. Only blocks with a compiled or QIR
/// body, positional parameters and no frame of their own qualify.
pub struct BlockCaller {
    interp: *const Interp,
    kind: CallerKind,
}

enum CallerKind {
    /// A block with a body: its activation, built once.
    Func {
        closure: Rc<Closure>,
        fid: FuncId,
        act: Activation,
        compiled: Option<crate::interp::CompiledFn>,
        nparams: usize,
        /// A block that destructures (`|k, v|`): how many parameters it
        /// pads to (`destructure_fixed`).
        destructure: Option<usize>,
    },
    /// `&:name`: the method is called on the first argument.
    Named { closure: Rc<Closure> },
}

impl Interp {
    /// A reusable caller for `proc`, or `None` when it needs the general
    /// path (`call_block`).
    pub fn block_caller(&self, proc: &Value) -> Option<BlockCaller> {
        let mut slot = std::mem::MaybeUninit::<BlockCaller>::uninit();
        let made = self.block_caller_into(proc, || slot.as_mut_ptr());
        // SAFETY: `block_caller_into` wrote the slot when it says so.
        made.map(|_| unsafe { slot.assume_init() })
    }

    /// `block_caller`, written where `place` says, and that place; `None`
    /// when the block needs the general path. `place` is asked only once
    /// the caller will be made, so that a block taking the general path
    /// costs no allocation (`YieldCache`); the caller is made where it is
    /// kept, not moved there.
    pub(crate) fn block_caller_into(
        &self,
        proc: &Value,
        place: impl FnOnce() -> *mut BlockCaller,
    ) -> Option<*mut BlockCaller> {
        let Value::Proc(closure) = proc else {
            return None;
        };
        let fid = match closure.body {
            ClosureBody::Func(fid) => fid,
            ClosureBody::MethodName(..) => {
                let p = place();
                // SAFETY: `place` gives room for a caller, written once.
                unsafe {
                    p.write(BlockCaller {
                        interp: self,
                        kind: CallerKind::Named {
                            closure: closure.clone(),
                        },
                    })
                };
                return Some(p);
            }
            _ => return None,
        };
        let (frame_size, nparams, file, fixed) = {
            let funcs = self.funcs.borrow();
            let f = &funcs[fid as usize];
            // (A keyword parameter is bound by name, or takes its
            // default: `call_block_kw`.)
            if f.frame_size > 0 || !f.positional_only {
                return None;
            }
            (
                f.frame_size,
                f.param_kinds.len(),
                closure.file,
                closure
                    .destructure
                    .map(|n| destructure_fixed(n, &f.param_kinds)),
            )
        };
        debug_assert_eq!(frame_size, 0);
        let act = Activation {
            fid,
            task: self.current_task_id.get(),
            line: Cell::new(0),
            self_val: closure.self_val.fast_clone(),
            frame: closure.frame.clone(),
            block: closure
                .method_block
                .as_ref()
                .map_or(Value::Nil, |b| b.fast_clone()),
            method_tag: if closure.is_lambda {
                closure.tag
            } else {
                closure.method_tag
            },
            closure_tag: closure.tag,
            file,
            provided: (1u64 << nparams) - 1,
            args_ptr: Ptr64(Cell::new(std::ptr::null())),
            nargs: Cell::new(0),
            yield_caller: Default::default(),
            sp: Ptr64(Cell::new(0)),
            native: Cell::new(false),
            args_owned: Cell::new(false),
        };
        let compiled = self.compiled.borrow().get(fid as usize).copied().flatten();
        let p = place();
        // SAFETY: as above.
        unsafe {
            p.write(BlockCaller {
                interp: self,
                kind: CallerKind::Func {
                    closure: closure.clone(),
                    fid,
                    act,
                    compiled,
                    nparams,
                    destructure: fixed,
                },
            })
        };
        Some(p)
    }

    /// `recv.name(*args)` for a `&:name` proc: the method found for the
    /// last (receiver class, argument count) is cached in the proc, and a
    /// by-reference native is called without an argument list.
    /// The method an `&:name` procedure calls on `recv`: with `among`
    /// (the checks of a block found different methods by the argument's
    /// type), that of the first type `recv` is, a TypeError if none
    /// (docs/05 §9); else `method`.
    pub fn among_method(
        &self,
        recv: &Value,
        name: &str,
        method: Option<MethodId>,
        among: Option<&[(RtType, MethodId)]>,
    ) -> Result<Option<MethodId>, Flow> {
        let Some(among) = among else {
            return Ok(method);
        };
        match among.iter().find(|(t, _)| self.is_a(recv, t)) {
            Some((_, m)) => Ok(Some(*m)),
            None if crate::verify::enabled() => {
                self.violated(format!(
                    "a {} given to `&:{name}`, a class no check saw",
                    self.class_name(recv)
                ));
                unreachable!()
            }
            None => Err(self.err_type(&format!(
                "cannot cast {} to a receiver `{name}` was checked for",
                self.class_name(recv)
            ))),
        }
    }

    pub fn call_named(
        &self,
        recv: &Value,
        args: &[Value],
        name: &str,
        method: Option<MethodId>,
    ) -> EvalResult {
        let argc = args.len();
        // The method the checker resolved for the block's parameter type
        // (or the table's for the argument's class), dispatched as a call
        // would be: never looked up by name (#1333). The lowering makes no
        // `&:name` without one (`emit`): one is a compiler bug.
        let Some(m) = method else {
            return Err(self.err_runtime(&format!(
                "internal error: an `&:{name}` with no method recorded was called; this is a bug in the compiler: please report it with the program"
            )));
        };
        let mid = self.resolve_dynamic(recv, m)?;
        if self.generated_any.get() {
            self.refuse_generated_over(recv, mid)?;
        }
        if argc <= 3 {
            if let Some(fast) = self.program.fast_natives[mid as usize] {
                let refs: SmallVec<&Value, 3> = args.iter().collect();
                if let Some(v) = fast(self, recv, &refs) {
                    self.check_native_result(mid, &v, recv);
                    return Ok(v);
                }
            }
        }
        self.invoke(
            mid,
            recv.clone(),
            args.iter().cloned().collect(),
            Vec::new(),
            None,
        )
    }
}

/// A block's single tuple argument spread over its parameters (a block
/// that destructures, `|k, v|` given `[k, v]`): the tuple's elements,
/// at least `fixed` of them (`destructure_fixed`: the positional
/// parameters, which the checker held to the tuple's arity; an array is
/// not spread, #1072; a `*rest` takes what is left, nothing when nothing
/// is). `None` when the call is not one array value. Fewer elements than
/// `fixed` is an internal error (the message, which the caller raises):
/// no parameter is left unbound or padded (one length compare a call).
/// The rule `call_block_kw` and `BlockCaller::call` share.
pub(crate) fn destructured(args: &[Value], fixed: usize) -> Option<Result<ArgVec, String>> {
    let [Value::Array(a)] = args else {
        return None;
    };
    if a.len() < fixed {
        return Some(Err(format!(
            "internal error: a tuple of {} spread over {fixed} parameters (#1072)",
            a.len()
        )));
    }
    Some(Ok(a.iter().collect()))
}

/// For `destructured`: how many parameters a destructuring block of `n`
/// pads to, its positional ones up to `n`.
pub(crate) fn destructure_fixed(n: usize, param_kinds: &[RtParamKind]) -> usize {
    param_kinds
        .iter()
        .filter(|k| matches!(k, RtParamKind::Positional))
        .count()
        .min(n)
}

/// A block a native calls repeatedly during one call of its own
/// (`Interp::repeated_block`): through a `BlockCaller` when the block
/// qualifies (its activation kept across the calls, #987), else through
/// `call_block`, as before.
pub enum RepeatedBlock<'a> {
    Kept(BlockCaller),
    General(&'a Value),
}

impl RepeatedBlock<'_> {
    /// Call the block with `args`.
    #[inline]
    pub fn call(&self, interp: &Interp, args: ArgVec) -> EvalResult {
        match self {
            RepeatedBlock::Kept(c) => c.call(&args),
            RepeatedBlock::General(b) => interp.call_block(b, args),
        }
    }
}

impl Interp {
    /// Whether `block` spreads a single array argument over its
    /// parameters (`|k, v|`, `Closure::destructure`): such a block given a
    /// pair's two elements as two arguments binds what it would bind given
    /// the pair (`destructured` pads to its positional parameters with nil,
    /// as binding two arguments does), so a native iterating pairs may pass
    /// them apart and make no array (#993). A block taking the pair as one
    /// value, a `&:name` block, a native block: false.
    pub fn spreads_pair(&self, block: &Value) -> bool {
        matches!(block, Value::Proc(c)
            if c.destructure.is_some() && matches!(c.body, ClosureBody::Func(_)))
    }

    /// `block`, to be called repeatedly by one native call: made once,
    /// before the native's loop (`RepeatedBlock`).
    pub fn repeated_block<'a>(&self, block: &'a Value) -> RepeatedBlock<'a> {
        match self.block_caller(block) {
            Some(c) => RepeatedBlock::Kept(c),
            None => RepeatedBlock::General(block),
        }
    }
}

/// `check_deadline` out of `BlockCaller::call`'s path: a compile-time run
/// only.
#[cold]
#[inline(never)]
fn deadline_passed(interp: &Interp) -> Result<(), Flow> {
    interp.check_deadline()
}

impl BlockCaller {
    /// Call the block with `args` (padded with nil or cut to the block's
    /// parameters).
    pub fn call(&self, args: &[Value]) -> EvalResult {
        crate::keys::check()?;
        // SAFETY: a caller never outlives the interpreter that made it.
        let interp = unsafe { &*self.interp };
        // A block a native loops over has no back edge of its own: a
        // compile-time run's time limit is checked here, as `call_block_kw`
        // does (#987).
        if interp.deadline.get().is_some() {
            deadline_passed(interp)?;
        }
        let (closure, fid, act, compiled, nparams, destructure) = match &self.kind {
            CallerKind::Func {
                closure,
                fid,
                act,
                compiled,
                nparams,
                destructure,
            } => (closure, *fid, act, *compiled, *nparams, *destructure),
            CallerKind::Named { closure } => {
                let ClosureBody::MethodName(name, method, discard, among) = &closure.body else {
                    unreachable!()
                };
                let Some((recv, rest)) = args.split_first() else {
                    return Err(interp.err_arg("block needs an argument"));
                };
                let method =
                    interp.among_method(recv, name, *method, among.as_deref().map(|v| &v[..]))?;
                let v = interp.call_named(recv, rest, name, method)?;
                return Ok(if *discard { Value::Nil } else { v });
            }
        };
        if sched::stack_exhausted() {
            return Err(interp.raise(interp.program.exc.system_stack, "stack level too deep"));
        }
        // (On wasm, the engine's stack too: `coro::Depth`.)
        #[cfg(target_family = "wasm")]
        let Some(_depth) = crate::coro::Depth::enter() else {
            return Err(interp.raise(interp.program.exc.system_stack, "stack level too deep"));
        };
        // (A destructuring block given one array: called with its elements,
        // apart, so that the common path keeps no list of its own.)
        if let Some(fixed) = destructure {
            if args.len() == 1 {
                match destructured(args, fixed) {
                    Some(Ok(items)) => return self.call_spread(&items),
                    Some(Err(why)) => {
                        return Err(interp.raise(interp.program.exc.runtime_error, &why))
                    }
                    None => {}
                }
            }
        }
        self.call_view(interp, closure, fid, act, compiled, nparams, args)
    }

    /// `call` for a destructuring block, with the array's elements.
    #[inline(never)]
    fn call_spread(&self, items: &[Value]) -> EvalResult {
        // SAFETY: as `call`.
        let interp = unsafe { &*self.interp };
        let CallerKind::Func {
            closure,
            fid,
            act,
            compiled,
            nparams,
            ..
        } = &self.kind
        else {
            unreachable!("only a block with a body destructures")
        };
        self.call_view(interp, closure, *fid, act, *compiled, *nparams, items)
    }

    /// The rest of `call`: the parameter view pointed at `args` (padded
    /// with nil or cut to the block's parameters), the body run.
    #[allow(clippy::too_many_arguments)]
    #[inline(always)]
    fn call_view(
        &self,
        interp: &Interp,
        closure: &Rc<Closure>,
        fid: FuncId,
        act: &Activation,
        compiled: Option<crate::interp::CompiledFn>,
        nparams: usize,
        args: &[Value],
    ) -> EvalResult {
        let padded: ArgVec;
        let view: &[Value] = if args.len() == nparams {
            args
        } else {
            let mut v: ArgVec = args.iter().take(nparams).map(|a| a.fast_clone()).collect();
            while v.len() < nparams {
                v.push(Value::Nil);
            }
            padded = v;
            &padded
        };
        act.args_ptr.set(view.as_ptr());
        act.nargs.set(view.len() as u32);
        // (The activation may be in a box of its own, `YieldCache`: this
        // call's place on the stack is this function's, whose callers are
        // above it and whose callees are below, #2330.)
        let here = std::mem::MaybeUninit::<u8>::uninit();
        interp.push_call_at(act, here.as_ptr() as usize);
        let r = match compiled {
            Some(f) => {
                let mut out = Value::Nil;
                // SAFETY: `f` is the compiled body of `fid` (see `run_compiled`).
                let status = unsafe { f(interp, act, &mut out) };
                if status == crate::ffi::STATUS_OK {
                    Ok(out)
                } else {
                    Err(interp.take_flow(status))
                }
            }
            None => interp.run_func_inner(fid, act),
        };
        interp.pop_call_stack(act);
        let r = match r {
            Ok(v) => Ok(v),
            Err(Flow::Next(v)) => Ok(v),
            Err(Flow::Return(v, t)) if closure.is_lambda && t == closure.tag => Ok(v),
            Err(Flow::Break(v, t)) if closure.is_lambda && t == closure.tag => Ok(v),
            Err(e) => Err(e),
        };
        // (The pass's registers are released: not through `run_func`.)
        interp.call_ended(&r);
        r
    }
}

impl Activation {
    pub fn has_arg(&self, i: u32) -> bool {
        i >= 64 || self.provided & (1u64 << i) != 0
    }

    /// Point the parameter view at `args`, which must outlive the
    /// activation.
    pub fn bind(&self, args: &[Value]) {
        self.args_ptr.set(args.as_ptr());
        self.nargs.set(args.len() as u32);
    }

    /// Point the parameter view at `args`, owned by this call: `Arg`
    /// moves its values out.
    pub fn bind_owned(&self, args: &mut [Value]) {
        self.args_ptr.set(args.as_mut_ptr());
        self.nargs.set(args.len() as u32);
        self.args_owned.set(true);
    }

    /// Parameter `i` for `Arg`: moved out of the view when the call owns
    /// it (each parameter is read once, at entry), else copied; nil when
    /// absent.
    pub fn take_arg(&self, i: u32) -> Value {
        let n = self.nargs.get();
        if i >= n {
            return Value::Nil;
        }
        if self.args_owned.get() {
            // SAFETY: an owned view (`bind_owned`, or a compiled caller's
            // area set by `qz_enter`) points at `n` live values this call
            // may take: the owner releases what is left, nil included.
            unsafe {
                std::ptr::replace(
                    (self.args_ptr.get() as *mut Value).add(i as usize),
                    Value::Nil,
                )
            }
        } else {
            self.params()[i as usize].clone()
        }
    }

    pub fn params(&self) -> &[Value] {
        let n = self.nargs.get() as usize;
        if n == 0 {
            return &[];
        }
        // SAFETY: `bind` (or `qz_enter`) pointed the view at `n` live
        // values that outlive the activation.
        unsafe { std::slice::from_raw_parts(self.args_ptr.get(), n) }
    }

    pub fn arg(&self, i: u32) -> Option<&Value> {
        self.params().get(i as usize)
    }
}

/// How one step of a block ended.
enum Step {
    /// Continue with the block.
    Jump(BlockId),
    Done(EvalResult),
}

impl Interp {
    pub fn func(&self, id: FuncId) -> Rc<FuncInfo> {
        self.funcs.borrow()[id as usize].clone()
    }

    /// Run a function to completion (its machine code when it has some).
    #[inline(always)]
    pub fn run_func(&self, fid: FuncId, act: &Activation) -> EvalResult {
        self.push_call(act);
        let r = self.run_func_inner(fid, act);
        self.pop_call_stack(act);
        // (Objects released in the call are finalized by the caller, once
        // the activation is gone too: `call_ended`.)
        r
    }

    #[inline(always)]
    fn run_func_inner(&self, fid: FuncId, act: &Activation) -> EvalResult {
        if let Some(r) = self.run_compiled(fid, act) {
            return r;
        }
        match INTERPRETER.get() {
            Some(i) => (i.run)(self, fid, act),
            None => panic!("{} is not compiled", self.func(fid).name),
        }
    }

    /// Install the interpreter, which runs the functions without compiled
    /// code. Only what interprets calls this.
    pub fn install_interpreter() {
        let _ = INTERPRETER.set(Interpreter {
            // SAFETY: the bodies table is extend-only (`entry`).
            run: |rt, fid, act| {
                rt.interpret(
                    unsafe { entry(body_table(&rt.bodies), fid as usize) },
                    fid,
                    act,
                )
            },
            export: export_bodies,
            import: import_bodies,
            natives: crate::natives::all,
        });
    }

    fn interpret(&self, blocks: &[Block], fid: FuncId, act: &Activation) -> EvalResult {
        // SAFETY: `funcs` and `pools` are extend-only (`entry`).
        let f = unsafe { entry(&*self.funcs, fid as usize) };
        let pool = unsafe { entry(&*self.pools, fid as usize) };
        let n = f.nregs as usize;
        let mut regs: SmallVec<Value, 16> = if n <= 16 {
            SmallVec::new()
        } else {
            // Exactly the size needed (growing it by doubling, the files
            // of a deep recursion come out larger and unevenly placed,
            // measurably slower).
            let mut v = self.reg_pool.borrow_mut().pop().unwrap_or_default();
            v.reserve_exact(n);
            SmallVec::from_vec(v)
        };
        // Nil in every register, without a capacity check per push.
        // SAFETY: there is room for `n` (the inline 16, or the pooled
        // vector reserved above); each is written before the length
        // covers it.
        unsafe {
            let p = regs.as_mut_ptr();
            for i in 0..n {
                p.add(i).write(Value::Nil);
            }
            regs.set_len(n);
        }
        let mut pending: Option<Flow> = None;
        let r = if self.verify {
            let heap = self.verify_heap(fid, f, blocks);
            self.run_blocks::<true>(f, &heap, blocks, pool, act, &mut regs, &mut pending)
        } else {
            self.run_blocks::<false>(f, &[], blocks, pool, act, &mut regs, &mut pending)
        };
        release_regs(&mut regs);
        if regs.spilled() {
            let v = regs.into_vec();
            let mut pool = self.reg_pool.borrow_mut();
            if pool.len() < 64 {
                pool.push(v);
            }
        }
        r
    }

    /// Remove `act` from the call stack. Tasks interleave on one stack,
    /// so the entry is usually, but not always, the last one.
    pub(crate) fn pop_call_stack(&self, act: &Activation) {
        let p = Ptr64(act as *const Activation);
        let len = self.hot.stack_len.get() as usize;
        // SAFETY: `len` entries of the buffer are initialized.
        let stack = unsafe { std::slice::from_raw_parts_mut(self.hot.stack_ptr.get(), len) };
        if stack.last() == Some(&p) {
            self.hot.stack_len.set(len as u64 - 1);
        } else if let Some(i) = stack.iter().rposition(|e| *e == p) {
            stack.copy_within(i + 1.., i);
            self.hot.stack_len.set(len as u64 - 1);
        }
    }

    /// Push an activation on the call stack (compiled code does this
    /// inline when there is room). It is on the native stack, where its
    /// own address is its place.
    #[inline]
    pub fn push_call(&self, act: &Activation) {
        self.push_call_at(act, act as *const Activation as usize);
    }

    /// Push an activation whose place among the native frames is `sp`
    /// (`Activation::sp`).
    #[inline]
    fn push_call_at(&self, act: &Activation, sp: usize) {
        act.sp.set(sp);
        let act = Ptr64(act as *const Activation);
        let len = self.hot.stack_len.get();
        if len == self.hot.stack_cap.get() {
            self.grow_call_stack();
        }
        // SAFETY: `len < cap` now.
        unsafe { *self.hot.stack_ptr.get().add(len as usize) = act };
        self.hot.stack_len.set(len + 1);
    }

    #[cold]
    fn grow_call_stack(&self) {
        let len = self.hot.stack_len.get() as usize;
        let cap = self.hot.stack_cap.get() as usize;
        let new_cap = (cap * 2).max(256);
        // (8-byte entries on every target: compiled code indexes the
        // buffer at that stride, #1680.)
        let mut buf: Vec<Ptr64<*const Activation>> = Vec::with_capacity(new_cap);
        // SAFETY: the old buffer holds `len` initialized entries.
        unsafe {
            buf.extend_from_slice(std::slice::from_raw_parts(self.hot.stack_ptr.get(), len));
            buf.set_len(0);
            if cap > 0 {
                drop(Vec::from_raw_parts(self.hot.stack_ptr.get(), 0, cap));
            }
        }
        let mut buf = std::mem::ManuallyDrop::new(buf);
        self.hot.stack_ptr.set(buf.as_mut_ptr());
        self.hot.stack_cap.set(new_cap as u64);
    }

    /// The call stack, innermost last.
    pub fn call_stack(&self) -> &[Ptr64<*const Activation>] {
        // SAFETY: `stack_len` entries of the buffer are initialized.
        unsafe {
            std::slice::from_raw_parts(self.hot.stack_ptr.get(), self.hot.stack_len.get() as usize)
        }
    }

    /// Run the function's blocks from the entry to the end of the
    /// function (blocks follow one another here rather than through the
    /// caller: a step between blocks is a jump).
    /// With `VERIFY` (`QUARZ_VERIFY`), an instruction that trusts a fact
    /// goes through `exec_inst`, between the checks of it (`verify.rs`).
    #[allow(clippy::too_many_arguments)]
    fn run_blocks<const VERIFY: bool>(
        &self,
        f: &FuncInfo,
        heap: &[bool],
        blocks: &[Block],
        pool: &RefCell<Vec<Value>>,
        act: &Activation,
        regs: &mut [Value],
        pending: &mut Option<Flow>,
    ) -> EvalResult {
        let mut block: BlockId = 0;
        let mut start = 0;
        // The moved shadow (`QUARZ_VERIFY=moves`): per register, a value
        // moved out of it or its scope ended.
        let mut shadow: Option<Vec<bool>> =
            (VERIFY && crate::verify::moves()).then(|| vec![false; regs.len()]);
        'blocks: loop {
            let b = &blocks[block as usize];
            for (i, inst) in b.insts.iter().enumerate().skip(start) {
                // The commonest instructions that cannot fail, here rather
                // than through `exec_inst` (a large frame for one store).
                // They raise nothing, so the line is not needed either,
                // but where a `deinitialize` runs, which may ask for it.
                // (Checked, those with a fact to check go to `exec_inst`;
                // with the moved shadow, all of them.)
                if !VERIFY
                    || !(shadow.is_some() || matches!(inst, Inst::Arg { .. } | Inst::BinOp { .. }))
                {
                    match inst {
                        Inst::LoadConst { dst, idx } => {
                            // SAFETY: the pool is only borrowed mutably inside
                            // `constant` (to cache a regexp), never while the
                            // block loop reads it here.
                            let consts: &Vec<Value> = unsafe { &*pool.as_ptr() };
                            let c = &consts[*idx as usize];
                            let v = match c {
                                Value::Int(i) => Value::Int(*i),
                                Value::Float(x) => Value::Float(*x),
                                Value::Bool(b) => Value::Bool(*b),
                                Value::Nil => Value::Nil,
                                other => other.clone(),
                            };
                            if !v.is_nil()
                                || !matches!(f.consts[*idx as usize], Constant::Regexp { .. })
                            {
                                put(&mut regs[*dst as usize], v);
                                continue;
                            }
                        }
                        Inst::Move { dst, src } => {
                            let v = regs[*src as usize].clone();
                            put(&mut regs[*dst as usize], v);
                            continue;
                        }
                        Inst::Take { dst, src } => {
                            let v = std::mem::replace(&mut regs[*src as usize], Value::Nil);
                            put(&mut regs[*dst as usize], v);
                            continue;
                        }
                        Inst::Arg { dst, index } => {
                            put(&mut regs[*dst as usize], act.take_arg(*index));
                            continue;
                        }
                        Inst::SelfRef { dst } => {
                            put(&mut regs[*dst as usize], act.self_val.clone());
                            continue;
                        }
                        Inst::ClearRegs { from, to } => {
                            for r in &mut regs[*from as usize..*to as usize] {
                                put(r, Value::Nil);
                            }
                            // The end of a statement or of a pass.
                            if crate::deinit::pending(|| self.finalizing_task()) {
                                act.line.set(b.lines[i]);
                                self.run_deinitializers();
                            }
                            continue;
                        }
                        Inst::Release { src } => {
                            put(&mut regs[*src as usize], Value::Nil);
                            if crate::deinit::pending(|| self.finalizing_task()) {
                                act.line.set(b.lines[i]);
                                self.run_deinitializers();
                            }
                            continue;
                        }
                        Inst::IsNil { dst, src } => {
                            let v = Value::Bool(regs[*src as usize].is_nil());
                            put(&mut regs[*dst as usize], v);
                            continue;
                        }
                        Inst::BinOp {
                            dst, op, lhs, rhs, ..
                        } => {
                            // Two Ints, the commonest case, computed here and
                            // written straight into the register: a value built
                            // aside and copied in is read back before its stores
                            // are done, which costs more than the arithmetic.
                            if let (Value::Int(x), Value::Int(y)) =
                                (&regs[*lhs as usize], &regs[*rhs as usize])
                            {
                                let (x, y) = (*x, *y);
                                if int_binop_into(*op, x, y, &mut regs[*dst as usize]) {
                                    continue;
                                }
                            } else if let Some((x, y)) =
                                float_operands(&regs[*lhs as usize], &regs[*rhs as usize])
                            {
                                if float_binop_into(*op, x, y, &mut regs[*dst as usize]) {
                                    continue;
                                }
                            }
                        }
                        _ => {}
                    }
                }
                act.line.set(b.lines[i]);
                if VERIFY {
                    self.verify_before(regs, inst);
                    if let Some(sh) = &shadow {
                        self.shadow_reads(sh, inst);
                        self.shadow_frame(act, inst);
                    }
                }
                match self.exec_inst(f, pool, act, regs, pending, inst) {
                    Ok(()) => {
                        if VERIFY {
                            self.verify_after(f, regs, inst);
                            self.verify_heap_after(f, heap, regs, inst);
                            if let Some(sh) = &mut shadow {
                                Interp::shadow_after(sh, inst, true);
                            }
                        }
                    }
                    Err(flow) => {
                        if let (true, Some(sh)) = (VERIFY, &mut shadow) {
                            Interp::shadow_after(sh, inst, false);
                        }
                        match self.unwind(blocks, b, flow, pending) {
                            Step::Jump(h) => {
                                block = h;
                                start = 0;
                                continue 'blocks;
                            }
                            Step::Done(r) => return r,
                        }
                    }
                }
            }
            start = 0;
            if let (true, Some(sh)) = (VERIFY, &shadow) {
                self.shadow_term(sh, &b.term);
            }
            let step = match &b.term {
                Term::Jump(t) => {
                    // A loop's back edge: where a compile-time run past its
                    // time limit stops (docs/14 §5).
                    if self.deadline.get().is_some() {
                        self.check_deadline()?;
                    }
                    block = *t;
                    continue 'blocks;
                }
                Term::Branch { cond, then, els } => {
                    block = if regs[*cond as usize].is_truthy() {
                        *then
                    } else {
                        *els
                    };
                    continue 'blocks;
                }
                // The function ends here: its result is moved out.
                Term::Return(r) => {
                    return Ok(std::mem::replace(&mut regs[*r as usize], Value::Nil));
                }
                _ => {
                    act.line.set(b.term_line);
                    match &b.term {
                        Term::Raise(r) => {
                            self.unwind(blocks, b, Flow::Raise(regs[*r as usize].clone()), pending)
                        }
                        Term::BreakOut(r) => self.unwind(
                            blocks,
                            b,
                            Flow::Break(regs[*r as usize].clone(), act.closure_tag),
                            pending,
                        ),
                        Term::ReturnOut(r) => self.unwind(
                            blocks,
                            b,
                            Flow::Return(regs[*r as usize].clone(), act.method_tag),
                            pending,
                        ),
                        Term::Resume(r) => match &regs[*r as usize] {
                            Value::Flow(fb) => match fb.borrow_mut().take() {
                                Some(flow) => self.unwind(blocks, b, flow, pending),
                                None => Step::Done(Ok(Value::Nil)),
                            },
                            _ => Step::Done(Ok(Value::Nil)),
                        },
                        _ => Step::Done(Err(self.raise(
                            self.program.exc.runtime_error,
                            "internal error: unreachable code executed (in a compiled program, \
                             possibly a function the build dropped as unreachable: \
                             QUARZ_NO_SHAKE=1 at build time keeps them)",
                        ))),
                    }
                }
            };
            match step {
                Step::Jump(h) => block = h,
                Step::Done(r) => return r,
            }
        }
    }

    /// Route a flow leaving `b` to its handler, or out of the function.
    fn unwind(
        &self,
        blocks: &[Block],
        b: &quarz_ir::Block,
        flow: Flow,
        pending: &mut Option<Flow>,
    ) -> Step {
        let to = match (b.handler, &flow) {
            (Some(h), Flow::Raise(_)) => Some(h.block),
            // Past the rescues to the ensure that covers them.
            _ => quarz_ir::flow_handler(blocks, b),
        };
        match to {
            Some(h) => {
                *pending = Some(flow);
                Step::Jump(h)
            }
            None => Step::Done(Err(flow)),
        }
    }

    pub(crate) fn frame<'a>(&self, act: &'a Activation) -> &'a Rc<Frame> {
        act.frame
            .as_ref()
            .expect("function without a frame uses one")
    }

    /// Materialize constant `idx` of the function (regexps are compiled on
    /// first use, since they may be invalid).
    pub(crate) fn constant(
        &self,
        f: &FuncInfo,
        pool: &RefCell<Vec<Value>>,
        idx: u32,
    ) -> EvalResult {
        let v = pool.borrow()[idx as usize].clone();
        if !v.is_nil() {
            return Ok(v);
        }
        if let Constant::Regexp { source, flags } = &f.consts[idx as usize] {
            let v = self.make_regexp(source, flags)?;
            pool.borrow_mut()[idx as usize] = v.clone();
            return Ok(v);
        }
        Ok(v)
    }

    pub(crate) fn symbol_const(
        &self,
        f: &FuncInfo,
        pool: &RefCell<Vec<Value>>,
        idx: u32,
    ) -> Symbol {
        match &pool.borrow()[idx as usize] {
            Value::Symbol(s) => *s,
            _ => match &f.consts[idx as usize] {
                Constant::Symbol(name) | Constant::Str(name) => self.intern(name),
                _ => self.intern(""),
            },
        }
    }

    /// The string of an `Interpolate`: every piece is written into one
    /// reused buffer (a number is formatted there, not through a
    /// temporary string).
    /// `Inst::Interpolate`: a new string, or (`into`) the text appended
    /// to a `String::Builder`, which is the result. The text is built in
    /// a reused buffer first (a `to_s` may run user code, even code
    /// that appends to the same builder), then copied in.
    pub fn interpolate_inst(
        &self,
        f: &FuncInfo,
        regs: &[Value],
        parts: impl Iterator<Item = StrPiece> + Clone,
        into: Option<Reg>,
    ) -> EvalResult {
        let Some(b) = into else {
            return self.interpolate(f, regs, parts);
        };
        // (Only a call the checker resolved to `String::Builder`'s `<<`
        // for a receiver of that one type has a target,
        // `Lowerer::builder_append`: a builder, whose class has no
        // subclass, #1333.)
        assert!(
            matches!(regs[b as usize], Value::StringBuilder(_)),
            "internal error: an interpolation appended into what is not a `String::Builder`"
        );
        self.append_interpolation(f, regs, parts, b)?;
        Ok(regs[b as usize].clone())
    }

    /// Append the interpolation to the `String::Builder` in `regs[b]`.
    pub fn append_interpolation(
        &self,
        f: &FuncInfo,
        regs: &[Value],
        parts: impl Iterator<Item = StrPiece> + Clone,
        b: Reg,
    ) -> Result<(), Flow> {
        let Value::StringBuilder(sb) = &regs[b as usize] else {
            unreachable!("append_interpolation on a non-builder")
        };
        // Strings, integers, nil and booleans are written straight into
        // the builder (their text runs no user code).
        let plain = parts.clone().all(|p| match p {
            StrPiece::Lit(_) => true,
            StrPiece::Val(r) => matches!(
                regs[r as usize],
                Value::Str(_) | Value::Short(_) | Value::Int(_) | Value::Nil | Value::Bool(_)
            ),
        });
        if plain {
            let mut buf = sb.borrow_mut();
            for p in parts {
                match p {
                    StrPiece::Lit(idx) => buf.push_str(self.str_const(f, idx)),
                    StrPiece::Val(r) => self.append_to_s(&mut *buf, &regs[r as usize])?,
                }
            }
            return Ok(());
        }
        let mut failed = None;
        Value::with_scratch(|s| {
            for p in parts {
                match p {
                    StrPiece::Lit(idx) => s.push_str(self.str_const(f, idx)),
                    StrPiece::Val(r) => {
                        if let Err(e) = self.append_to_s(s, &regs[r as usize]) {
                            failed = Some(e);
                            return;
                        }
                    }
                }
            }
            sb.borrow_mut().push_str(s);
        });
        match failed {
            Some(e) => Err(e),
            None => Ok(()),
        }
    }

    pub fn interpolate(
        &self,
        f: &FuncInfo,
        regs: &[Value],
        parts: impl Iterator<Item = StrPiece>,
    ) -> EvalResult {
        let mut failed = None;
        let v = Value::build_string(|s| {
            for p in parts {
                match p {
                    StrPiece::Lit(idx) => s.push_str(self.str_const(f, idx)),
                    StrPiece::Val(r) => {
                        if let Err(e) = self.append_to_s(s, &regs[r as usize]) {
                            failed = Some(e);
                            return;
                        }
                    }
                }
            }
        });
        match failed {
            Some(e) => Err(e),
            None => Ok(v),
        }
    }

    pub(crate) fn str_const<'f>(&self, f: &'f FuncInfo, idx: u32) -> &'f str {
        match &f.consts[idx as usize] {
            Constant::Str(s) | Constant::Symbol(s) => s,
            _ => "",
        }
    }

    /// Positional arguments of a call (expanding a splat array).
    pub(crate) fn call_args(&self, regs: &[Value], args: &[Reg], splat: bool) -> ArgVec {
        if splat {
            return match &regs[args[0] as usize] {
                Value::Array(a) => a.iter().collect(),
                other => SmallVec::from([other.clone()]),
            };
        }
        args.iter().map(|r| regs[*r as usize].clone()).collect()
    }

    pub(crate) fn call_kwargs(
        &self,
        f: &FuncInfo,
        pool: &RefCell<Vec<Value>>,
        regs: &mut [Value],
        kw: &[(u32, Reg)],
        kw_splat: Option<Reg>,
        kw_moved: u64,
    ) -> Vec<(Symbol, Value)> {
        if kw.is_empty() && kw_splat.is_none() {
            return Vec::new();
        }
        // A keyword argument the call reads for the last time moves into
        // it (`Inst::Call::kw_moved`, #1180), as a positional one does:
        // the callee's parameter holds the only reference.
        let mut out: Vec<(Symbol, Value)> = if kw_moved == 0 {
            kw.iter()
                .map(|(k, r)| (self.symbol_const(f, pool, *k), regs[*r as usize].clone()))
                .collect()
        } else {
            kw.iter()
                .enumerate()
                .map(|(i, (k, r))| {
                    let slot = &mut regs[*r as usize];
                    let v = if i < quarz_ir::MOVED_KWARGS && kw_moved & (1 << i) != 0 {
                        std::mem::replace(slot, Value::Nil)
                    } else {
                        slot.clone()
                    };
                    (self.symbol_const(f, pool, *k), v)
                })
                .collect()
        };
        // A `**hash` supplies only the callee's `**kw` (docs/01 §9): passed
        // whole, under a name no parameter has, for `bind_params`.
        if let Some(h) = kw_splat {
            if let Value::Hash(_) = &regs[h as usize] {
                out.push((self.intern(KW_SPLAT), regs[h as usize].clone()));
            }
        }
        out
    }

    #[allow(clippy::too_many_arguments)]
    pub fn exec_inst(
        &self,
        f: &FuncInfo,
        pool: &RefCell<Vec<Value>>,
        act: &Activation,
        regs: &mut [Value],
        pending: &mut Option<Flow>,
        inst: &Inst,
    ) -> Result<(), Flow> {
        match inst {
            Inst::LoadConst { dst, idx } => self.op_load_const(f, pool, regs, *dst, *idx)?,
            Inst::Move { dst, src } => {
                let v = regs[*src as usize].clone();
                regs[*dst as usize] = v;
            }
            Inst::Take { dst, src } => {
                let v = std::mem::replace(&mut regs[*src as usize], Value::Nil);
                regs[*dst as usize] = v;
            }
            Inst::SelfRef { dst } => regs[*dst as usize] = act.self_val.clone(),
            Inst::Arg { dst, index } => {
                regs[*dst as usize] = act.take_arg(*index);
            }
            Inst::HasArg { dst, index } => self.op_has_arg(act, regs, *dst, *index),
            Inst::BlockParam { dst } => {
                regs[*dst as usize] = act.block.clone();
            }
            Inst::FrameGet {
                dst, depth, slot, ..
            } => {
                regs[*dst as usize] = self.frame(act).get(*depth, *slot);
            }
            Inst::FrameSet { depth, slot, src } => {
                let v = regs[*src as usize].clone();
                self.frame(act).set(*depth, *slot, v);
            }
            Inst::FieldTake {
                dst, obj, index, ..
            } => self.op_field_take(regs, *dst, *obj, *index)?,
            Inst::FieldGet {
                dst, obj, index, ..
            } => {
                if let (Value::Object(o), true) = (&regs[*obj as usize], obj != dst) {
                    let o: *const Object = &**o;
                    let slot: *mut Value = &mut regs[*dst as usize];
                    // SAFETY: the register holding the object is another
                    // one, which keeps it alive while `slot` is written.
                    if unsafe { (*o).field_into(*index as usize, slot) } {
                        return Ok(());
                    }
                }
                let v = match &regs[*obj as usize] {
                    Value::Object(o) => o.field(*index as usize).unwrap_or(Value::Nil),
                    _ => {
                        return Err(self.raise(
                            self.program.exc.runtime_error,
                            "instance variable access outside of an object",
                        ))
                    }
                };
                regs[*dst as usize] = v;
            }
            Inst::FieldSet {
                obj, index, src, ..
            } => {
                let v = regs[*src as usize].clone();
                match &regs[*obj as usize] {
                    Value::Object(o) => o.set_field(*index as usize, v),
                    _ => {
                        return Err(self.raise(
                            self.program.exc.runtime_error,
                            "instance variable access outside of an object",
                        ))
                    }
                }
            }
            Inst::FieldGetByName {
                dst,
                found,
                obj,
                name,
            } => self.op_field_get_by_name(f, regs, *dst, *found, *obj, *name),
            Inst::ConstGet { dst, id } => self.op_const_get(regs, *dst, *id)?,
            Inst::ClassRef { dst, class } => regs[*dst as usize] = Value::Class(*class),
            Inst::VariantSingleton { dst, class } => self.op_variant_singleton(regs, *dst, *class),
            Inst::Call {
                dst,
                kind,
                recv,
                args,
                splat,
                kw,
                kw_splat,
                block,
                own_block,
                moved,
                kw_moved,
                recv_classes: _,
                recv_class_objects: _,
                on_self: _,
            } => self.op_call(
                f,
                pool,
                act,
                regs,
                crate::ops::CallOps {
                    dst: *dst,
                    kind: crate::ops::CallOp::of(kind),
                    recv: *recv,
                    args,
                    splat: *splat,
                    kw,
                    kw_splat: *kw_splat,
                    block: *block,
                    own_block: *own_block,
                    moved: *moved,
                    kw_moved: *kw_moved,
                },
            )?,
            Inst::OwnedCall {
                dst,
                method,
                recv,
                args,
                kw,
                unused,
                moved,
                kw_moved,
            } => self.op_owned_call(
                f,
                pool,
                act,
                regs,
                crate::ops::OwnedOps {
                    dst: *dst,
                    method: *method,
                    recv: *recv,
                    args,
                    kw,
                    unused: *unused,
                    moved: *moved,
                    kw_moved: *kw_moved,
                },
            )?,
            Inst::IsNil { dst, src } => {
                regs[*dst as usize] = Value::Bool(regs[*src as usize].is_nil());
            }
            Inst::BinOp {
                dst,
                op,
                lhs,
                rhs,
                method,
            } => self.op_binop(regs, *dst, *op, *lhs, *rhs, *method)?,
            Inst::Not { dst, src } => {
                regs[*dst as usize] = Value::Bool(!regs[*src as usize].is_truthy());
            }
            Inst::CaseEq {
                dst,
                pattern,
                value,
            } => self.op_case_eq(regs, *dst, *pattern, *value)?,
            Inst::Equal { dst, a, b } => self.op_equal(regs, *dst, *a, *b)?,
            Inst::ClassIs { dst, src, class } => {
                let r = matches!(&regs[*src as usize], Value::Object(o) if o.class == *class);
                regs[*dst as usize] = Value::Bool(r);
            }
            Inst::ClassIsA { dst, src, class } => self.op_class_is_a(regs, *dst, *src, *class),
            Inst::IsA { dst, src, ty } => self.op_is_a(regs, *dst, *src, ty),
            Inst::As {
                dst,
                src,
                ty,
                optional,
                name,
            } => self.op_as(regs, *dst, *src, ty, *optional, name)?,
            Inst::MakeBlock {
                dst,
                func,
                destructure,
                is_lambda,
            } => self.op_make_block(act, regs, *dst, *func, *destructure, *is_lambda),
            Inst::MethodRef {
                dst,
                recv,
                name,
                method,
                function,
            } => self.op_method_ref(f, act, regs, *dst, *recv, *name, *method, *function),
            Inst::SymbolProc {
                dst,
                name,
                method,
                discard,
                among,
            } => self.op_symbol_proc(
                f,
                act,
                regs,
                *dst,
                *name,
                *method,
                *discard,
                (!among.is_empty()).then(|| Rc::new(among.clone())),
            ),
            Inst::MakeArray { dst, items } => {
                self.op_make_array(regs, *dst, items.iter().map(|i| (i.reg, i.splat)))
            }
            Inst::MakeHash { dst, items } => {
                self.op_make_hash(regs, *dst, items.iter().copied())?
            }
            Inst::MakeRange {
                dst,
                lo,
                hi,
                exclusive,
            } => self.op_make_range(regs, *dst, *lo, *hi, *exclusive)?,
            Inst::MakeRegexp { dst, source, flags } => {
                self.op_make_regexp(regs, *dst, *source, flags)?
            }
            Inst::Interpolate { dst, parts, into } => {
                regs[*dst as usize] =
                    self.interpolate_inst(f, regs, parts.iter().copied(), *into)?;
            }
            Inst::ToSym { dst, src } => self.op_to_sym(regs, *dst, *src)?,
            Inst::IsArray { dst, src } => self.op_is_array(regs, *dst, *src),
            Inst::IsHash { dst, src } => self.op_is_hash(regs, *dst, *src),
            Inst::IsObject { dst, src } => self.op_is_object(regs, *dst, *src),
            Inst::ToArray { dst, src } => self.op_to_array(regs, *dst, *src),
            Inst::Len { dst, src } => self.op_len(regs, *dst, *src),
            Inst::ArrayGet { dst, arr, index } => self.op_array_get(regs, *dst, *arr, *index),
            Inst::ArrayGetReg {
                dst, arr, index, ..
            } => self.op_array_get_reg(regs, *dst, *arr, *index),
            Inst::ArrayWords { dst, arr, float } => {
                self.op_array_words(regs, *dst, *arr, *float)?
            }
            Inst::ArrayIndex {
                dst, arr, index, ..
            } => self.op_array_index(regs, *dst, *arr, *index)?,
            Inst::BytesIndex {
                dst,
                bytes,
                index,
                method,
            } => self.op_bytes_index(regs, *dst, *bytes, *index, *method)?,
            Inst::ArrayGetWord {
                dst, arr, index, ..
            } => self.op_array_get_reg(regs, *dst, *arr, *index),
            Inst::ArraySlice {
                dst,
                arr,
                from,
                drop_last,
            } => self.op_array_slice(regs, *dst, *arr, *from, *drop_last),
            Inst::ArraySliceReg { dst, arr, from, to } => {
                self.op_array_slice_reg(regs, *dst, *arr, *from, *to)
            }
            Inst::ObjectFields { dst, src } => self.op_object_fields(regs, *dst, *src),
            Inst::HashGetSym {
                dst,
                found,
                hash,
                key,
            } => self.op_hash_get_sym(f, pool, regs, *dst, *found, *hash, *key),
            Inst::ArrayPush { arr, src } | Inst::ArrayPushWord { arr, src, .. } => {
                self.op_array_push(regs, *arr, *src)?
            }
            Inst::ArrayNewWords {
                dst,
                capacity,
                float,
            } => self.op_array_new_words(regs, *dst, *capacity, *float),
            Inst::HashRest { dst, hash, keys } => {
                self.op_hash_rest(f, pool, regs, *dst, *hash, keys.iter().copied())
            }
            Inst::CatchException { dst } => self.op_catch_exception(regs, pending, *dst)?,
            Inst::CatchAny { dst } => self.op_catch_any(regs, pending, *dst),
            Inst::ClearRegs { from, to } => {
                for r in &mut regs[*from as usize..*to as usize] {
                    *r = Value::Nil;
                }
                if crate::deinit::pending(|| self.finalizing_task()) {
                    self.run_deinitializers();
                }
            }
            Inst::Release { src } => {
                regs[*src as usize] = Value::Nil;
                if crate::deinit::enabled() {
                    self.finalize_pending();
                }
            }
            Inst::Rescuing { src, enter } => self.op_rescuing(regs, *src, *enter),
            Inst::MarkUsable { obj } => self.op_mark_usable(regs, *obj),
            Inst::NoMatch { src, is_assert } => {
                return Err(self.op_no_match(regs, *src, *is_assert))
            }
        }
        Ok(())
    }

    // ----- calling functions ---------------------------------------------------------------

    /// Call a block/procedure value with arguments. `next` yields the
    /// block's value; `break` propagates to the call that received it.
    pub fn call_block(&self, proc: &Value, args: ArgVec) -> EvalResult {
        self.call_block_with(proc, None, args, None)
    }

    /// Call a block, with `self` replaced by `recv` when given (a block
    /// with a receiver, run by `instance_exec`).
    pub fn call_block_on(&self, proc: &Value, recv: Option<Value>, args: ArgVec) -> EvalResult {
        self.call_block_with(proc, recv, args, None)
    }

    /// Call a block with keyword arguments too (`p.call(1, k: 2)`, `yield
    /// 1, k: 2`), bound to its keyword-only parameters by name (docs/02
    /// §9); the checker saw that it takes each.
    pub fn call_block_kw(
        &self,
        proc: &Value,
        recv: Option<Value>,
        args: ArgVec,
        kw: Vec<(Symbol, Value)>,
    ) -> EvalResult {
        self.call_block_with(proc, recv, args, Some(kw))
    }

    /// `call_block_kw`, with no keyword list at all for the calls that
    /// pass none (`call_block`, `call_block_on`): nothing to build or drop.
    fn call_block_with(
        &self,
        proc: &Value,
        recv: Option<Value>,
        mut args: ArgVec,
        kw: Option<Vec<(Symbol, Value)>>,
    ) -> EvalResult {
        // What a key's own `==` or `hash` raised is raised before any more
        // Quarz code runs (`crate::keys`).
        crate::keys::check()?;
        // A block a native loops over (`loop { }`) has no back edge of its
        // own: a compile-time run's time limit is checked here.
        if self.deadline.get().is_some() {
            self.check_deadline()?;
        }
        let Value::Proc(closure) = proc else {
            return Err(self.err_type("not a procedure"));
        };
        match &closure.body {
            ClosureBody::MethodName(name, method, discard, among) => {
                if args.is_empty() {
                    return Err(self.err_arg("block needs an argument"));
                }
                let recv = args.remove(0);
                let method =
                    self.among_method(&recv, name, *method, among.as_deref().map(|v| &v[..]))?;
                let v = self.call_named(&recv, &args, name, method)?;
                Ok(if *discard { Value::Nil } else { v })
            }
            ClosureBody::BoundMethod {
                recv,
                method: Some(m),
                function,
                ..
            } => self.invoke(
                // (A function: itself, as `CallKind::Function`.)
                match function {
                    true => *m,
                    false => self.resolve_dynamic(recv, *m)?,
                },
                recv.clone(),
                args,
                kw.unwrap_or_default(),
                None,
            ),
            // (A `.:name` with no method is never made, #1333: the
            // lowering makes it a call with none, `emit`.)
            ClosureBody::BoundMethod { name, .. } => Err(self.err_runtime(&format!(
                "internal error: a `.:{name}` with no method recorded was called; this is a bug in the compiler: please report it with the program"
            ))),
            ClosureBody::Native(f) => f(self, args),
            ClosureBody::Func(fid) => {
                if sched::stack_exhausted() {
                    return Err(self.raise(self.program.exc.system_stack, "stack level too deep"));
                }
                // (On wasm, the engine's stack too: `coro::Depth`.)
                #[cfg(target_family = "wasm")]
                let Some(_depth) = crate::coro::Depth::enter() else {
                    return Err(self.raise(self.program.exc.system_stack, "stack level too deep"));
                };
                // SAFETY: `funcs` is extend-only (`entry`).
                let f = unsafe { entry(&*self.funcs, *fid as usize) };
                let frame = if f.frame_size > 0 {
                    Some(Frame::new(f.frame_size as usize, closure.frame.clone()))
                } else {
                    closure.frame.clone()
                };
                // Destructure a single array argument over several parameters.
                if let Some(n) = closure.destructure {
                    match destructured(&args, destructure_fixed(n, &f.param_kinds)) {
                        Some(Ok(items)) => args = items,
                        Some(Err(why)) => {
                            return Err(self.raise(self.program.exc.runtime_error, &why))
                        }
                        None => {}
                    }
                }
                let file = closure.file;
                let nparams = f.param_kinds.len();
                // The common shape: positional parameters, one argument
                // each. The arguments are the bound list as they are.
                let simple = f.positional_only && args.len() == nparams;
                let (mut bound, provided) = if simple {
                    (args, (1u64 << nparams) - 1)
                } else {
                    let mut bound: ArgVec = ArgVec::with_capacity(nparams);
                    let mut provided = 0u64;
                    let mut it = args.into_iter();
                    let mut kw = kw.unwrap_or_default();
                    let mut kw_index = 0;
                    for (i, kind) in f.param_kinds.iter().enumerate() {
                        match kind {
                            RtParamKind::Rest => {
                                let rest: Vec<Value> = it.by_ref().collect();
                                bound.push(Value::array(rest));
                                provided |= 1 << i.min(63);
                            }
                            RtParamKind::Block => bound.push(Value::Nil),
                            // By name; one not given takes its default.
                            RtParamKind::KeywordOnly => {
                                let name = f.kw_names.get(kw_index).map(String::as_str);
                                kw_index += 1;
                                let found = kw
                                    .iter()
                                    .position(|(k, _)| Some(&*self.symbol_name(*k)) == name);
                                match found {
                                    Some(j) => {
                                        bound.push(kw.swap_remove(j).1);
                                        provided |= 1 << i.min(63);
                                    }
                                    None => bound.push(Value::Nil),
                                }
                            }
                            _ => match it.next() {
                                Some(v) => {
                                    bound.push(v);
                                    provided |= 1 << i.min(63);
                                }
                                None => bound.push(Value::Nil),
                            },
                        }
                    }
                    (bound, provided)
                };
                let act = Activation {
                    fid: *fid,
                    task: self.current_task_id.get(),
                    line: Cell::new(0),
                    self_val: match recv {
                        Some(v) => v,
                        None => closure.self_val.fast_clone(),
                    },
                    frame,
                    block: closure
                        .method_block
                        .as_ref()
                        .map_or(Value::Nil, |b| b.fast_clone()),
                    method_tag: if closure.is_lambda {
                        closure.tag
                    } else {
                        closure.method_tag
                    },
                    closure_tag: closure.tag,
                    file,
                    provided,
                    args_ptr: Ptr64(Cell::new(std::ptr::null())),
                    nargs: Cell::new(0),
                    yield_caller: Default::default(),
                    sp: Ptr64(Cell::new(0)),
                    native: Cell::new(false),
                    args_owned: Cell::new(false),
                };
                act.bind_owned(&mut bound);
                let r = match self.run_func(*fid, &act) {
                    Ok(v) => Ok(v),
                    Err(Flow::Next(v)) => Ok(v),
                    Err(Flow::Return(v, t)) if closure.is_lambda && t == closure.tag => Ok(v),
                    Err(Flow::Break(v, t)) if closure.is_lambda && t == closure.tag => Ok(v),
                    Err(e) => Err(e),
                };
                // Take the activation apart without destructors for the
                // values that need none.
                let Activation {
                    self_val,
                    frame,
                    block,
                    ..
                } = act;
                // The callee's frame first (its scope ends), then what
                // the call was given, as in compiled code.
                drop(frame);
                self_val.fast_drop();
                block.fast_drop();
                drop(bound);
                self.call_ended(&r);
                r
            }
        }
    }

    /// Run a constant initializer or field default with the given `self`.
    pub fn run_init(&self, fid: FuncId, self_val: Value, file: u32) -> EvalResult {
        let f = self.func(fid);
        let frame = if f.frame_size > 0 {
            Some(Frame::new(f.frame_size as usize, None))
        } else {
            None
        };
        let act = Activation {
            fid,
            task: self.current_task_id.get(),
            line: Cell::new(0),
            self_val,
            frame,
            block: Value::Nil,
            method_tag: self.new_tag(),
            closure_tag: 0,
            file,
            provided: 0,
            args_ptr: Ptr64(Cell::new(std::ptr::null())),
            nargs: Cell::new(0),
            yield_caller: Default::default(),
            sp: Ptr64(Cell::new(0)),
            native: Cell::new(false),
            args_owned: Cell::new(false),
        };
        let r = self.run_func(fid, &act);
        drop(act);
        self.call_ended(&r);
        r
    }

    /// Run a method body (parameters already bound).
    pub fn run_method(
        &self,
        mid: MethodId,
        fid: FuncId,
        recv: Value,
        args: ArgVec,
        provided: u64,
        block: Option<Value>,
    ) -> EvalResult {
        let r = self.run_method_inner(mid, fid, recv, args, provided, block);
        self.call_ended(&r);
        r
    }

    /// `run_method` up to the check after its activation is gone.
    #[inline(always)]
    fn run_method_inner(
        &self,
        _mid: MethodId,
        fid: FuncId,
        recv: Value,
        mut args: ArgVec,
        provided: u64,
        block: Option<Value>,
    ) -> EvalResult {
        if sched::stack_exhausted() {
            return Err(self.raise(self.program.exc.system_stack, "stack level too deep"));
        }
        // (On wasm, the engine's stack too: `coro::Depth`.)
        #[cfg(target_family = "wasm")]
        let Some(_depth) = crate::coro::Depth::enter() else {
            return Err(self.raise(self.program.exc.system_stack, "stack level too deep"));
        };
        let (frame_size, file) = {
            let funcs = self.funcs.borrow();
            let f = &funcs[fid as usize];
            (f.frame_size, f.file)
        };
        let frame = if frame_size > 0 {
            Some(Frame::new(frame_size as usize, None))
        } else {
            None
        };
        let tag = self.new_tag();
        let act = Activation {
            fid,
            task: self.current_task_id.get(),
            line: Cell::new(0),
            self_val: recv,
            frame,
            block: block.unwrap_or(Value::Nil),
            method_tag: tag,
            closure_tag: 0,
            file,
            provided,
            args_ptr: Ptr64(Cell::new(std::ptr::null())),
            nargs: Cell::new(0),
            yield_caller: Default::default(),
            sp: Ptr64(Cell::new(0)),
            native: Cell::new(false),
            args_owned: Cell::new(false),
        };
        act.bind_owned(&mut args);
        // (`act` is dropped in place after this, `frame` first.)
        match self.run_func(fid, &act) {
            Err(Flow::Return(v, t)) if t == tag => Ok(v),
            r => r,
        }
    }

    /// Run what waits for its `deinitialize` (in a program with one).
    #[cold]
    #[inline(never)]
    pub(crate) fn finalize_pending(&self) {
        if crate::deinit::pending(|| self.finalizing_task()) {
            self.run_deinitializers();
        }
    }

    /// After a call ended and its activation was taken apart: its
    /// receiver, arguments and frame (what blocks captured) are released
    /// only now, past `run_func`'s check, so their `deinitialize`s run
    /// here. On a flow's way out too (an exception, `break`, `return`):
    /// the method's scope has ended, so its releases run before whatever
    /// catches the flow (docs/03 §4, #1232), but for a stack exhaustion
    /// (`defers_finalize`).
    #[inline(always)]
    pub(crate) fn call_ended(&self, r: &EvalResult) {
        if crate::deinit::enabled() && !matches!(r, Err(flow) if self.defers_finalize(flow)) {
            self.finalize_pending();
        }
    }

    /// Whether the `deinitialize`s waiting must wait longer while `flow`
    /// goes out: a stack exhaustion's (`SystemStackError`), where they
    /// would run at the depth the stack ran out at and might overflow it
    /// again. They run at the next point past it, as every release did
    /// before #1232.
    pub(crate) fn defers_finalize(&self, flow: &Flow) -> bool {
        matches!(flow, Flow::Raise(e) if self.class_of(e) == self.program.exc.system_stack)
    }

    /// Run a unit's top level (or a REPL input in the persistent frame).
    pub(crate) fn run_top_level(&self, fid: FuncId, file: u32, self_val: Value) -> EvalResult {
        let f = self.func(fid);
        let frame = match f.kind {
            FuncKind::Repl => Some(
                self.repl_frame
                    .clone()
                    .unwrap_or_else(|| Frame::new(16, None)),
            ),
            _ if f.frame_size > 0 => Some(Frame::new(f.frame_size as usize, None)),
            _ => None,
        };
        let act = Activation {
            fid,
            task: self.current_task_id.get(),
            line: Cell::new(0),
            self_val,
            frame,
            block: Value::Nil,
            method_tag: 0,
            closure_tag: 0,
            file,
            provided: 0,
            args_ptr: Ptr64(Cell::new(std::ptr::null())),
            nargs: Cell::new(0),
            yield_caller: Default::default(),
            sp: Ptr64(Cell::new(0)),
            native: Cell::new(false),
            args_owned: Cell::new(false),
        };
        let r = self.run_func(fid, &act);
        // The frame holds what blocks captured: released only now, past
        // the last call boundary, so their `deinitialize`s run here. When
        // an exception leaves the top level too: its scope has ended, so
        // what it held is finalized before the exception is reported
        // (docs/03 §4, #2028), as `call_ended` does for a method. An
        // `exit` is such an exception (`SystemExit`): what the top level
        // held is finalized before the `at_exit` blocks run, as in
        // compiled code (#2062).
        drop(act);
        let ended = match &r {
            Ok(_) => true,
            Err(flow @ Flow::Raise(_)) => !self.defers_finalize(flow),
            Err(_) => false,
        };
        if ended && crate::deinit::pending(|| self.finalizing_task()) {
            self.run_deinitializers();
        }
        r
    }
}

/// Positional arguments stored inline (re-exported for natives).
pub type Args4 = SmallVec<Value, 4>;

/// Empty a register file: only the values holding a reference are
/// released one by one (most registers hold nil or a number).
fn release_regs(regs: &mut SmallVec<Value, 16>) {
    for r in regs.iter_mut() {
        if !matches!(
            r,
            Value::Nil
                | Value::Bool(_)
                | Value::Int(_)
                | Value::Float(_)
                | Value::Symbol(_)
                | Value::Class(_)
                | Value::Duration(_)
                | Value::Short(_)
        ) {
            *r = Value::Nil;
        }
    }
    // SAFETY: every element is now a variant without drop glue, so
    // forgetting them leaks nothing.
    unsafe { regs.set_len(0) };
}

/// `*slot = v`, without calling into the drop glue when the old value
/// holds no reference (a register usually holds nil or a number).
#[inline(always)]
pub(crate) fn put(slot: &mut Value, v: Value) {
    if matches!(
        slot,
        Value::Nil
            | Value::Bool(_)
            | Value::Int(_)
            | Value::Float(_)
            | Value::Symbol(_)
            | Value::Class(_)
            | Value::Duration(_)
            | Value::Short(_)
    ) {
        // SAFETY: the old value has no drop glue, so overwriting it
        // without dropping leaks nothing.
        unsafe { std::ptr::write(slot, v) }
    } else {
        *slot = v;
    }
}
