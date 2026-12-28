//! The C ABI used by compiled programs. A function compiled by
//! `quarz build` keeps its registers in its own stack frame and calls back
//! here for everything but moves, immediates, branches and integer
//! arithmetic; `qz_main` is the entry point of a compiled executable.
//!
//! Non-local flow crosses the boundary as a status code with the flow
//! itself parked in `Interp::pending_flow`.

use crate::rc::Rc;
use std::ffi::{c_char, CStr};

use quarz_ir::FuncId;

use crate::interp::{CompiledFn, Flow, Interp, SharedState};
use crate::value::{HashData, Value};
use crate::vm::Activation;

pub use crate::layout::{
    STATUS_BREAK, STATUS_DONE, STATUS_EXIT, STATUS_NEXT, STATUS_OK, STATUS_RAISE, STATUS_RETRY,
    STATUS_RETURN,
};

pub fn flow_status(flow: &Flow) -> u32 {
    match flow {
        Flow::Raise(_) => STATUS_RAISE,
        Flow::Break(_, _) => STATUS_BREAK,
        Flow::Next(_) => STATUS_NEXT,
        Flow::Return(_, _) => STATUS_RETURN,
        Flow::Retry => STATUS_RETRY,
        Flow::Exit(_) => STATUS_EXIT,
    }
}

impl Interp {
    /// Park a flow for compiled code and return its status.
    pub fn park_flow(&self, flow: Flow) -> u32 {
        let status = flow_status(&flow);
        *self.pending_flow.borrow_mut() = Some(flow);
        status
    }

    /// The flow parked by compiled code that returned `status`.
    pub fn take_flow(&self, status: u32) -> Flow {
        match self.pending_flow.borrow_mut().take() {
            Some(flow) => flow,
            None => Flow::Raise(self.make_exception(
                self.program.exc.runtime_error,
                &format!("internal error: lost flow (status {status})"),
            )),
        }
    }

    /// Run a function's machine code, if it has any.
    #[inline(always)]
    pub fn run_compiled(&self, fid: FuncId, act: &Activation) -> Option<Result<Value, Flow>> {
        let f = (*self.compiled.borrow().get(fid as usize)?)?;
        let mut out = Value::Nil;
        // SAFETY: `f` was produced by quarz-aot for this function and
        // follows the ABI described above.
        let status = unsafe { f(self, act, &mut out) };
        Some(if status == STATUS_OK {
            Ok(out)
        } else {
            Err(self.take_flow(status))
        })
    }
}

pub use crate::layout::ACT_BUF_SIZE;

/// `regs[dst] = *src` for a reference-counted value (the inline path
/// copies the others).
///
/// # Safety
/// `src` must point to a live value.
#[no_mangle]
pub unsafe extern "C" fn qz_clone_to(regs: *mut Value, dst: u32, src: *const Value) {
    *regs.add(dst as usize) = (*src).clone();
}

/// `*dst = *src` where `dst` holds no value yet (the inline path copies
/// values without reference counts itself).
///
/// # Safety
/// `src` must point to a live value, `dst` to writable space.
#[no_mangle]
pub unsafe extern "C" fn qz_clone_ptr(dst: *mut Value, src: *const Value) {
    std::ptr::write(dst, (*src).clone());
}

/// Release the value at `p` and leave nil there.
///
/// # Safety
/// `p` must point to a live value.
#[no_mangle]
pub unsafe extern "C" fn qz_drop_value(p: *mut Value) {
    *p = Value::Nil;
}

/// Count a reference for the borrowed value at `p` (see `ArrayGetReg`'s
/// `borrow`), which the interpreter is about to own.
///
/// # Safety
/// `p` points to a live value kept alive by what it was borrowed from.
#[no_mangle]
pub unsafe extern "C" fn qz_own(p: *mut Value) {
    std::mem::forget((*p).clone());
}

/// Give up the reference the runtime counted for the value at `p`, which
/// stays there borrowed (what it came from keeps it alive).
///
/// # Safety
/// `p` points to a live value that something else also refers to.
#[no_mangle]
pub unsafe extern "C" fn qz_disown(p: *mut Value) {
    drop(std::ptr::read(p));
}

/// After a `Release`: run the `deinitialize` of what was released.
///
/// # Safety
/// `rt` must be the running interpreter.
#[no_mangle]
pub unsafe extern "C" fn qz_finalize(rt: *const Interp) {
    if crate::deinit::pending((*rt).current_task_id.get()) {
        let rt = &*rt;
        // A flow on its way out of a function (#1232) is parked: set
        // aside while the deinitializers run (a raising one parks and
        // takes its own), then put back; a stack exhaustion's defers them
        // (`Interp::defers_finalize`).
        let parked = rt.pending_flow.borrow_mut().take();
        if let Some(flow) = &parked {
            if rt.defers_finalize(flow) {
                *rt.pending_flow.borrow_mut() = parked;
                return;
            }
        }
        rt.run_deinitializers();
        let mut slot = rt.pending_flow.borrow_mut();
        debug_assert!(slot.is_none(), "a deinitializer left a flow parked");
        *slot = parked;
    }
}

/// Build the activation of a direct call to the compiled body of method
/// `mid` (function `fid`) in `buf`, binding the receiver (`regs[recv]`, or
/// the caller's `self` when `recv` is `u32::MAX`) and the block, and push
/// it on the call stack. The parameters (`nargs` values, nil-padded and
/// with the block last when the method takes one) stay in the caller's
/// argument area `args`, which the activation refers to. The caller then
/// calls the body and finishes with `qz_leave`. Returns a status
/// (non-zero: the stack is exhausted and nothing was built).
///
/// # Safety
/// As for `qz_raise`; `buf` must have `ACT_BUF_SIZE` bytes of
/// 16-byte aligned space, and `args` must stay untouched, until
/// `qz_leave`.
#[no_mangle]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn qz_enter(
    rt: *const Interp,
    act: *const Activation,
    buf: *mut Activation,
    mid: u32,
    fid: u32,
    regs: *mut Value,
    recv: u32,
    args: *const Value,
    nargs: u32,
    block: u32,
    frame_size: u32,
    file: u32,
    provided: u64,
) -> u32 {
    // (The block is stored only: `qz_leave` catches a `break` out of it.)
    let (block, _) = split_block(block);
    let rt = &*rt;
    let caller = &*act;
    if crate::sched::stack_exhausted() {
        return rt.park_flow(rt.raise(rt.program.exc.system_stack, "stack level too deep"));
    }
    // (A dying receiver moves in, `L::RECV_TAKE`: its register is left
    // nil, as the interpreter's call leaves it. Only now that the call
    // goes ahead: on a refusal above the caller still holds it.)
    let take = recv != u32::MAX && recv & crate::layout::RECV_TAKE != 0;
    let recv = if take {
        recv & !crate::layout::RECV_TAKE
    } else {
        recv
    };
    let recv_src: &Value = if recv == u32::MAX {
        &caller.self_val
    } else {
        &*regs.add(recv as usize)
    };
    let block = if block == u32::MAX {
        Value::Nil
    } else {
        (*regs.add(block as usize)).fast_clone()
    };
    let frame = if frame_size > 0 {
        Some(crate::value::Frame::new(frame_size as usize, None))
    } else {
        None
    };
    // Field by field, so that no whole-struct temporary is copied.
    use std::ptr::{addr_of_mut, write};
    write(addr_of_mut!((*buf).fid), fid);
    write(addr_of_mut!((*buf).task), rt.current_task_id.get());
    write(addr_of_mut!((*buf).line), std::cell::Cell::new(0));
    if take {
        write(
            addr_of_mut!((*buf).self_val),
            std::mem::replace(&mut *regs.add(recv as usize), Value::Nil),
        );
    } else {
        Value::clone_into(addr_of_mut!((*buf).self_val), recv_src);
    }
    write(addr_of_mut!((*buf).frame), frame);
    write(addr_of_mut!((*buf).block), block);
    write(addr_of_mut!((*buf).method_tag), rt.new_tag());
    write(addr_of_mut!((*buf).closure_tag), 0);
    write(addr_of_mut!((*buf).file), file);
    write(addr_of_mut!((*buf).provided), provided);
    write(
        addr_of_mut!((*buf).args_ptr),
        crate::ptr64::Ptr64(std::cell::Cell::new(args)),
    );
    write(addr_of_mut!((*buf).nargs), std::cell::Cell::new(nargs));
    write(addr_of_mut!((*buf).yield_caller), Default::default());
    write(
        addr_of_mut!((*buf).sp),
        crate::ptr64::Ptr64(std::cell::Cell::new(0)),
    );
    write(addr_of_mut!((*buf).native), std::cell::Cell::new(false));
    // The compiled caller's argument area, released by it after the call.
    write(addr_of_mut!((*buf).args_owned), std::cell::Cell::new(true));
    rt.push_call(&*buf);
    let _ = mid;
    STATUS_OK
}

/// Enter a call to `mid` resolved on the receiver's class: when the
/// method the class runs has a compiled body taking the parameters the
/// caller laid out (`nparams` positional ones, then the block when the
/// declared method takes one), its activation is built in `buf` as by
/// `qz_enter` and the body's address is written to `body`, for the
/// caller to call and then `qz_leave`; otherwise the runtime runs the
/// call (moving the arguments out of the area) and returns
/// `STATUS_DONE`.
///
/// # Safety
/// As for `qz_enter`; `body` points at a writable word.
#[no_mangle]
pub unsafe extern "C" fn qz_enter_virtual(
    rt: *const Interp,
    act: *const Activation,
    buf: *mut Activation,
    mid: u32,
    regs: *mut Value,
    recv: u32,
    args: *mut Value,
    nparams: u32,
    block: u32,
    provided: u64,
    body: *mut usize,
    dst: u32,
) -> u32 {
    let (block, own) = split_block(block);
    let rt = &*rt;
    let caller = &*act;
    let recv_ref: &Value = if recv == u32::MAX {
        &caller.self_val
    } else {
        &*regs.add(recv as usize)
    };
    let declared = &rt.program.method(mid);
    let target = match rt.resolve_dynamic(recv_ref, mid) {
        Ok(target) => target,
        Err(flow) => return rt.park_flow(flow),
    };
    let m = &rt.program.method(target);
    let total = nparams + u32::from(declared.has_block);
    let same_shape = m.native_key.is_none()
        && m.params.len() == declared.params.len()
        && m.has_block == declared.has_block
        && m.params
            .iter()
            .all(|p| p.kind == quarz_ir::RtParamKind::Positional);
    if same_shape {
        if let Some(fid) = m.func {
            if let Some(ptr) = rt.compiled.borrow().get(fid as usize).copied().flatten() {
                let (frame_size, file) = {
                    let funcs = rt.funcs.borrow();
                    let f = &funcs[fid as usize];
                    (f.frame_size, f.file)
                };
                let status = qz_enter(
                    rt, act, buf, target, fid, regs, recv, args, total, block, frame_size, file,
                    provided,
                );
                if status == STATUS_OK {
                    *body = ptr as usize;
                }
                return status;
            }
        }
    }
    // The general path: the arguments the caller laid out, taken out of
    // the area.
    let mut argv: crate::interp::ArgVec = crate::interp::ArgVec::new();
    for k in 0..nparams as usize {
        let v = std::mem::replace(&mut *args.add(k), Value::Nil);
        if k >= 64 || provided & (1u64 << k) != 0 {
            argv.push(v);
        }
    }
    if declared.has_block {
        *args.add(nparams as usize) = Value::Nil;
    }
    let blk = if block == u32::MAX {
        None
    } else {
        Some((*regs.add(block as usize)).clone())
    };
    let recv_val = recv_ref.clone();
    let tag = if own { Interp::break_tag(&blk) } else { None };
    let r = rt.invoke(target, recv_val, argv, Vec::new(), blk);
    match Interp::catch_break_tag(tag, r) {
        Ok(v) => {
            *regs.add(dst as usize) = v;
            STATUS_DONE
        }
        Err(flow) => rt.park_flow(flow),
    }
}

/// Push `act` on the call stack when the compiled code found it full.
///
/// # Safety
/// `rt` is the interpreter running the caller.
#[no_mangle]
pub unsafe extern "C" fn qz_push_call(rt: *const Interp, act: *const Activation) {
    (*rt).push_call(&*act);
}

/// Remove `act` from the call stack when it is not the top entry
/// (tasks interleaved).
///
/// # Safety
/// `rt` is the interpreter running the caller.
#[no_mangle]
pub unsafe extern "C" fn qz_pop_call(rt: *const Interp, act: *const Activation) {
    (*rt).pop_call_stack(&*act);
}

/// The native stack is nearly exhausted: park a `SystemStackError`.
///
/// # Safety
/// `rt` is the interpreter running the caller.
#[no_mangle]
pub unsafe extern "C" fn qz_stack_overflow(rt: *const Interp) -> u32 {
    let rt = &*rt;
    rt.park_flow(rt.raise(rt.program.exc.system_stack, "stack level too deep"))
}

/// Finish a direct call begun with `qz_enter`: pop the call stack,
/// turn a `return` from the body or a `break` from its block into the
/// result, store it in `regs[dst]`, drop the activation and return the
/// status.
///
/// # Safety
/// As for `qz_enter`; `status` is what the body returned and `out` the
/// value it produced when the status is OK.
#[no_mangle]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn qz_leave(
    rt: *const Interp,
    buf: *mut Activation,
    status: u32,
    out: *mut Value,
    regs: *mut Value,
    dst: u32,
    block: u32,
) -> u32 {
    let (block, own) = split_block(block);
    let rt = &*rt;
    rt.pop_call_stack(&*buf);
    let r = if status == STATUS_OK {
        Ok(std::mem::replace(&mut *out, Value::Nil))
    } else {
        match rt.take_flow(status) {
            Flow::Return(v, t) if t == (*buf).method_tag => Ok(v),
            flow => Err(flow),
        }
    };
    // (Only the call's own block's `break` ends it, #1237.)
    // (`own` only with a register, `split_block`; the tag read in place,
    // with nothing to count.)
    let r = match own.then(|| &*regs.add(block as usize)) {
        Some(Value::Proc(c)) => Interp::catch_break_tag(Some(c.tag), r),
        _ => r,
    };
    // Take the activation apart in place, skipping destructors values do
    // not need.
    {
        use std::ptr::{addr_of_mut, drop_in_place, read};
        drop_in_place(addr_of_mut!((*buf).frame));
        read(addr_of_mut!((*buf).self_val)).fast_drop();
        read(addr_of_mut!((*buf).block)).fast_drop();
        drop_in_place(addr_of_mut!((*buf).yield_caller));
    }
    rt.call_ended(&r);
    match r {
        // (`u32::MAX`: a result nobody reads, an inline construction's
        // `initialize`, #939: released.)
        Ok(v) if dst == u32::MAX => {
            drop(v);
            STATUS_OK
        }
        // (A field default's value, left for `qz_ivar_set`, #1000.)
        Ok(v) if dst == crate::layout::LEAVE_TO_OUT => {
            *out = v;
            STATUS_OK
        }
        Ok(v) => {
            *regs.add(dst as usize) = v;
            STATUS_OK
        }
        Err(flow) => rt.park_flow(flow),
    }
}

/// Raise an error compiled code detects itself: `RAISE_OVERFLOW` (an
/// `Int` result out of range), `RAISE_ZERO_DIVISION`, or
/// `RAISE_UNSOUND` (a value not of its static type, which the checker
/// should have made impossible: a compiler bug, reported as one).
/// Returns the status the compiled code leaves with.
///
/// # Safety
/// `rt` and `act` must be live; a `regs` passed must point to the
/// function's `nregs` initialized values (as for every entry below).
#[no_mangle]
pub unsafe extern "C" fn qz_raise(
    rt: *const Interp,
    act: *const Activation,
    kind: u32,
    fid: u32,
    line: u32,
) -> u32 {
    let rt = &*rt;
    // Where it is raised, as `qz_op_*` record it (the backtrace finds
    // the inlined callees from it).
    (*act).line.set(line);
    let flow = match kind {
        crate::layout::RAISE_OVERFLOW => rt.err_overflow(),
        crate::layout::RAISE_ZERO_DIVISION => {
            rt.raise(rt.program.exc.zero_division, "divided by 0")
        }
        _ => {
            let name = rt.funcs.borrow()[fid as usize].name.clone();
            rt.err_type(&format!(
                "internal error: a value not of its static type in {name}"
            ))
        }
    };
    rt.park_flow(flow)
}

/// `regs[dst] = self`.
///
/// # Safety
/// As for `qz_raise`.
#[no_mangle]
pub unsafe extern "C" fn qz_self(act: *const Activation, regs: *mut Value, dst: u32) {
    let act = &*act;
    *regs.add(dst as usize) = act.self_val.clone();
}

/// `regs[dst] = args[index]` (nil when absent).
///
/// # Safety
/// As for `qz_raise`.
#[no_mangle]
pub unsafe extern "C" fn qz_arg(act: *const Activation, index: u32, regs: *mut Value, dst: u32) {
    let act = &*act;
    let v = act.take_arg(index);
    *regs.add(dst as usize) = v;
}

/// `regs[dst] = the enclosing method's block` (nil when none).
///
/// # Safety
/// As for `qz_raise`.
#[no_mangle]
pub unsafe extern "C" fn qz_block_param(act: *const Activation, regs: *mut Value, dst: u32) {
    let act = &*act;
    *regs.add(dst as usize) = act.block.clone();
}

/// `regs[dst] = frame[depth][slot]`.
///
/// # Safety
/// As for `qz_raise`; the function must have a frame.
#[no_mangle]
pub unsafe extern "C" fn qz_frame_get(
    act: *const Activation,
    depth: u32,
    slot: u32,
    regs: *mut Value,
    dst: u32,
) {
    let act = &*act;
    let frame = act
        .frame
        .as_ref()
        .expect("function without a frame uses one");
    *regs.add(dst as usize) = frame.get(depth, slot);
}

/// `frame[depth][slot] = regs[src]`.
///
/// # Safety
/// As for `qz_frame_get`.
#[no_mangle]
pub unsafe extern "C" fn qz_frame_set(
    act: *const Activation,
    depth: u32,
    slot: u32,
    regs: *mut Value,
    src: u32,
) {
    let act = &*act;
    let frame = act
        .frame
        .as_ref()
        .expect("function without a frame uses one");
    frame.set(depth, slot, (*regs.add(src as usize)).clone());
}

/// `regs[dst] = regs[obj].fields[index]`.
///
/// # Safety
/// As for `qz_raise`.
#[no_mangle]
pub unsafe extern "C" fn qz_field_get(
    rt: *const Interp,
    regs: *mut Value,
    obj: u32,
    index: u32,
    dst: u32,
) -> u32 {
    let rt = &*rt;
    let v = match &*regs.add(obj as usize) {
        Value::Object(o) => o.field(index as usize).unwrap_or(Value::Nil),
        _ => {
            return rt.park_flow(rt.raise(
                rt.program.exc.runtime_error,
                "instance variable access outside of an object",
            ))
        }
    };
    *regs.add(dst as usize) = v;
    STATUS_OK
}

/// A `FieldGet` (or, `set` not 0, `FieldSet`) fast path's fact, in a
/// program compiled with the checks (#536 step 10b, #842, `gen.rs`):
/// `regs[obj]` is an object of `class` or below. Checked when the program
/// runs with them (`QUARZ_VERIFY`, as the interpreter does); a violation
/// stops it. `cell` is the site's (`Builder::data_cell`), where the first
/// class accepted there is kept (#841).
///
/// # Safety
/// As for `qz_raise`.
#[no_mangle]
pub unsafe extern "C" fn qz_verify_field_class(
    rt: *const Interp,
    regs: *mut Value,
    obj: u32,
    class: u32,
    set: u32,
    cell: *const std::sync::atomic::AtomicUsize,
) {
    let rt = &*rt;
    let v = &*regs.add(obj as usize);
    if rt.verify {
        let name = if set == 0 { "FieldGet" } else { "FieldSet" };
        if let Some(what) = rt.field_class_violation(name, v, class) {
            rt.violated(what);
        }
    }
    // The site's cell keeps the first class, plus one, that passed (#841):
    // the compiled code goes on without a call for it from then on. Only a
    // class `field_class_violation` accepted (an object of `class` or
    // below) is stored, or any object when nothing is checked; a store
    // racing with another thread's leaves one such class, as either would.
    // (Kept, not replaced: a site that meets several subclasses in turn
    // would otherwise miss every time.)
    use std::sync::atomic::Ordering::Relaxed;
    if let Value::Object(o) = v {
        if (*cell).load(Relaxed) == 0 {
            (*cell).store(o.class as usize + 1, Relaxed);
        }
    }
}

/// `regs[obj].fields[index] = regs[src]`.
///
/// # Safety
/// As for `qz_raise`.
#[no_mangle]
pub unsafe extern "C" fn qz_field_set(
    rt: *const Interp,
    regs: *mut Value,
    obj: u32,
    index: u32,
    src: u32,
) -> u32 {
    let rt = &*rt;
    let v = (*regs.add(src as usize)).clone();
    match &*regs.add(obj as usize) {
        Value::Object(o) => {
            o.set_field(index as usize, v);
            STATUS_OK
        }
        _ => rt.park_flow(rt.raise(
            rt.program.exc.runtime_error,
            "instance variable access outside of an object",
        )),
    }
}

/// The bit of `qz_call_static`'s method id that makes the call a
/// function's (`CallKind::Function`).
pub const STATIC_FUNCTION: u32 = 1 << 31;

/// The bit of a compiled call's block operand (`qz_enter`,
/// `qz_enter_virtual`, `qz_leave`, `qz_call_static`, `qz_op_call`'s
/// descriptor; `gen::block_word` sets it) that marks the call's own block
/// (`Inst::Call::own_block`): only such a call ends with a `break` out of
/// its block (#1237). It is set on a register only, never on `u32::MAX`
/// (no block).
pub const OWN_BLOCK: u32 = 1 << 31;

/// A block operand apart (`OWN_BLOCK`): the register, `u32::MAX` for no
/// block, and whether it is the call's own block.
pub fn split_block(word: u32) -> (u32, bool) {
    if word == u32::MAX {
        (word, false)
    } else {
        (word & !OWN_BLOCK, word & OWN_BLOCK != 0)
    }
}

/// Whether `found`, the method a call of `declared` dispatched to, runs
/// the call as laid out for `declared`: the same shape
/// (`RtMethod::same_shape`, computed once by the lowering). Otherwise it
/// binds the arguments by its own signature through `Interp::invoke`,
/// the binder `qz_enter_virtual` uses for a target of another shape
/// (#561). Debug builds check the shapes against the full comparison.
fn same_shape(m: &quarz_ir::RtMethod, d: &quarz_ir::RtMethod) -> bool {
    let same = m.same_shape(d);
    #[cfg(debug_assertions)]
    {
        let positional = |x: &quarz_ir::RtMethod| {
            x.params
                .iter()
                .all(|p| p.kind == quarz_ir::RtParamKind::Positional)
        };
        let full = m.params.len() == d.params.len()
            && m.has_block == d.has_block
            && positional(m)
            && positional(d);
        assert_eq!(same, full, "the shapes of {} and {}", m.name, d.name);
    }
    same
}

/// `qz_call_static`'s call of `found`, a method of another shape than the
/// one the call was laid out for: the arguments bound by its own
/// signature (`Interp::invoke`, as `qz_enter_virtual`'s general path).
///
/// # Safety
/// As `qz_call_static`.
#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
unsafe fn call_by_signature(
    rt: &Interp,
    act: &Activation,
    found: quarz_ir::MethodId,
    regs: *mut Value,
    recv: u32,
    arg_regs: *const u32,
    nargs: u32,
    block: u32,
    own: bool,
    dst: u32,
) -> u32 {
    let recv = if recv == u32::MAX {
        act.self_val.clone()
    } else {
        (*regs.add(recv as usize)).clone()
    };
    let block = if block == u32::MAX {
        None
    } else {
        Some((*regs.add(block as usize)).clone())
    };
    let mut args = crate::interp::ArgVec::with_capacity(nargs as usize);
    for i in 0..nargs as usize {
        args.push((*regs.add(*arg_regs.add(i) as usize)).clone());
    }
    let tag = if own { Interp::break_tag(&block) } else { None };
    let r = rt.invoke(found, recv, args, Vec::new(), block);
    match Interp::catch_break_tag(tag, r) {
        Ok(v) => {
            *regs.add(dst as usize) = v;
            STATUS_OK
        }
        Err(flow) => rt.park_flow(flow),
    }
}

/// A statically resolved call of a method that nothing overrides, with
/// positional arguments only (and possibly a block): natives are called
/// directly, bodies get their parameters bound without the generic path
/// (`nil` for missing defaults, which the body evaluates).
///
/// # Safety
/// As for `qz_raise`; `arg_regs` must point to `nargs` register indices;
/// `recv` and `block` are register indices or `u32::MAX` for `self` /
/// no block. `mid` with `STATIC_FUNCTION` set is a function's: called as
/// is, not looked up on the receiver.
#[no_mangle]
pub unsafe extern "C" fn qz_call_static(
    rt: *const Interp,
    act: *const Activation,
    mid: u32,
    regs: *mut Value,
    recv: u32,
    arg_regs: *const u32,
    nargs: u32,
    block: u32,
    dst: u32,
) -> u32 {
    let (block, own) = split_block(block);
    let rt = &*rt;
    let act = &*act;
    // A method some class overrides: the receiver's class decides, but
    // for a function (`CallKind::Function`, the top bit of `mid`).
    let function = mid & STATIC_FUNCTION != 0;
    let mid = mid & !STATIC_FUNCTION;
    let declared = rt.program.method(mid);
    // (`m`: the method the call runs, looked up once.)
    let (mid, m) = if !function && declared.dispatch() != quarz_ir::Dispatch::Static {
        let recv_ref: &Value = if recv == u32::MAX {
            &act.self_val
        } else {
            &*regs.add(recv as usize)
        };
        match rt.resolve_dynamic(recv_ref, mid) {
            // (A class method of another shape than the declared one
            // binds the arguments by its own signature, #561.)
            Ok(found) if found == mid => (mid, declared),
            Ok(found) => {
                let m = rt.program.method(found);
                if !same_shape(m, declared) {
                    return call_by_signature(
                        rt, act, found, regs, recv, arg_regs, nargs, block, own, dst,
                    );
                }
                (found, m)
            }
            Err(flow) => return rt.park_flow(flow),
        }
    } else {
        (mid, declared)
    };
    // A native with a by-reference version: no copies, no argument list.
    if block == u32::MAX && nargs <= 3 {
        if let Some(fast) = rt.program.fast_natives[mid as usize] {
            let recv_ref: &Value = if recv == u32::MAX {
                &act.self_val
            } else {
                &*regs.add(recv as usize)
            };
            let mut refs: [&Value; 3] = [&Value::Nil; 3];
            for (i, slot) in refs.iter_mut().enumerate().take(nargs as usize) {
                *slot = &*regs.add(*arg_regs.add(i) as usize);
            }
            if let Some(v) = fast(rt, recv_ref, &refs[..nargs as usize]) {
                rt.check_native_result(mid, &v, recv_ref);
                *regs.add(dst as usize) = v;
                return STATUS_OK;
            }
        }
    }
    // A native: its receiver and arguments borrowed, a view of bitwise
    // copies of their homes (#988). The homes are this frame's, flushed
    // before the call and not written during it; compiled code clones
    // the arguments it passes, so nothing is moved in to release.
    if block == u32::MAX && nargs <= 3 {
        if let Some(native) = rt.program.natives[mid as usize] {
            let recv_ref: *const Value = if recv == u32::MAX {
                &act.self_val
            } else {
                regs.add(recv as usize)
            };
            let mut view = [const { std::mem::MaybeUninit::<Value>::uninit() }; 4];
            view[0].write(std::ptr::read(recv_ref));
            for (k, slot) in view.iter_mut().enumerate().skip(1).take(nargs as usize) {
                slot.write(std::ptr::read(regs.add(*arg_regs.add(k - 1) as usize)));
            }
            let n = nargs as usize + 1;
            // SAFETY: the first `n` are written; the copies are never
            // dropped (the homes keep the values).
            let view: &[Value] = std::slice::from_raw_parts(view.as_ptr().cast::<Value>(), n);
            let r = rt.invoke_native_borrowed(mid, native, &view[0], &view[1..]);
            #[cfg(debug_assertions)]
            for k in 0..nargs as usize {
                debug_assert!(
                    view[k + 1].identical(&*regs.add(*arg_regs.add(k) as usize)),
                    "a home a native borrowed changed during the call"
                );
            }
            return match r {
                Ok(v) => {
                    *regs.add(dst as usize) = v;
                    STATUS_OK
                }
                Err(flow) => rt.park_flow(flow),
            };
        }
    }
    let recv = if recv == u32::MAX {
        act.self_val.clone()
    } else {
        (*regs.add(recv as usize)).clone()
    };
    let block = if block == u32::MAX {
        None
    } else {
        Some((*regs.add(block as usize)).clone())
    };
    let nparams = m.params.len();
    let mut args: crate::interp::ArgVec =
        crate::interp::ArgVec::with_capacity(nparams.max(nargs as usize) + 1);
    for i in 0..nargs as usize {
        let r = *arg_regs.add(i);
        args.push((*regs.add(r as usize)).clone());
    }
    // (The block goes into the call; a `break` out of it is caught by its
    // tag, taken now, when it is the call's own block, #1237.)
    let tag = if own { Interp::break_tag(&block) } else { None };
    let r = if let Some(native) = rt.program.natives[mid as usize] {
        native(
            rt,
            &recv,
            crate::interp::Args {
                pos: args.into(),
                kw: Vec::new(),
                block,
            },
        )
    } else if let Some(fid) = m.func {
        let bit = |i: usize| if i < 64 { 1u64 << i } else { 0 };
        let mut provided = 0u64;
        for i in 0..(nargs as usize).min(nparams) {
            provided |= bit(i);
        }
        while args.len() < nparams {
            args.push(Value::Nil);
        }
        if m.has_block {
            match &block {
                Some(b) => {
                    args.push(b.clone());
                    provided |= bit(nparams);
                }
                None => args.push(Value::Nil),
            }
        }
        rt.run_method(mid, fid, recv, args, provided, block)
    } else {
        rt.invoke(mid, recv, args, Vec::new(), block)
    };
    match Interp::catch_break_tag(tag, r) {
        Ok(v) => {
            *regs.add(dst as usize) = v;
            STATUS_OK
        }
        Err(flow) => rt.park_flow(flow),
    }
}

/// An `Int` and a `Float` compared exactly (#888,
/// `value::cmp_int_float`), for a typed comparison in compiled code
/// whose integer does not convert to a float exactly: -1, 0 or 1 for the
/// order of the left operand against the right, 2 when the float is NaN.
/// `swapped` (not 0): the float is the left operand.
#[no_mangle]
pub extern "C" fn qz_cmp_int_float(i: i64, f: f64, swapped: u32) -> i32 {
    match crate::value::cmp_int_float(i, f) {
        None => 2,
        Some(o) => {
            let o = if swapped != 0 { o.reverse() } else { o };
            o as i32
        }
    }
}

/// `h = h.put(k, v)` with `Int` key and value, when the hash in `slot`
/// is uniquely referenced and holds only `Int`s (or nothing): inserted
/// in place, 1. Anything else is left to `qz_owned_call` (0).
///
/// # Safety
/// `slot` points at a live value.
#[no_mangle]
pub unsafe extern "C" fn qz_hash_put_int(slot: *mut Value, k: i64, v: i64) -> u32 {
    let Value::Hash(h) = &mut *slot else {
        return 0;
    };
    let Some(data) = Rc::get_mut(h) else {
        return 0;
    };
    match data {
        HashData::Ints(m) => {
            m.insert(k, v);
        }
        HashData::Values(m) if m.is_empty() => data.insert(Value::Int(k), Value::Int(v)),
        HashData::Values(_) => return 0,
    }
    1
}

/// `x = x.meth(args)`: move the receiver out of its variable (a register
/// when `loc_kind` is 0, else frame slot `b` at depth `a`), call the
/// method with the sole reference, and store the result back.
///
/// # Safety
/// As for `qz_raise`.
#[no_mangle]
pub unsafe extern "C" fn qz_owned_call(
    rt: *const Interp,
    act: *const Activation,
    mid: u32,
    regs: *mut Value,
    loc_kind: u32,
    a: u32,
    b: u32,
    arg_regs: *const u32,
    nargs: u32,
    dst: u32,
) -> u32 {
    let rt = &*rt;
    let act = &*act;
    // The common collection updates, in place, with the arguments by
    // reference (the receiver register is never an argument).
    if nargs <= 2 {
        let mut refs: [&Value; 2] = [&Value::Nil, &Value::Nil];
        for (i, slot) in refs.iter_mut().enumerate().take(nargs as usize) {
            *slot = &*regs.add(*arg_regs.add(i) as usize);
        }
        let refs = &refs[..nargs as usize];
        match loc_kind {
            0 => {
                let recv = regs.add(a as usize);
                if refs.iter().all(|v| !std::ptr::eq(*v, recv))
                    && rt.owned_fast(mid, &mut *recv, refs)
                {
                    if dst != u32::MAX {
                        *regs.add(dst as usize) = (*recv).clone();
                    }
                    return STATUS_OK;
                }
            }
            2 => {
                if let Value::Object(o) = &*regs.add(a as usize) {
                    // SAFETY: `owned_fast` runs no Quarz code, and the
                    // field of `@x = @x.meth` belongs to a mutable object,
                    // which only its own task touches.
                    if let Some(slot) = o.field_value_mut(b as usize) {
                        if rt.owned_fast(mid, slot, refs) {
                            let v = slot.clone();
                            if dst != u32::MAX {
                                *regs.add(dst as usize) = v;
                            }
                            return STATUS_OK;
                        }
                    }
                }
            }
            _ => {}
        }
    }
    let mut args: crate::interp::ArgVec = crate::interp::ArgVec::with_capacity(nargs as usize);
    for i in 0..nargs as usize {
        let r = *arg_regs.add(i);
        args.push((*regs.add(r as usize)).clone());
    }
    let frame = || {
        act.frame
            .as_ref()
            .expect("function without a frame uses one")
    };
    let take_field = |obj: u32, index: u32| -> Value {
        match &*regs.add(obj as usize) {
            Value::Object(o) => o.take_field(index as usize),
            _ => Value::Nil,
        }
    };
    let put_field = |obj: u32, index: u32, v: Value| {
        if let Value::Object(o) = &*regs.add(obj as usize) {
            if index < o.field_count() as u32 {
                o.set_field(index as usize, v);
            }
        }
    };
    let old = match loc_kind {
        0 => std::mem::replace(&mut *regs.add(a as usize), Value::Nil),
        1 => {
            let old = frame().get(a, b);
            frame().set(a, b, Value::Nil);
            old
        }
        _ => take_field(a, b),
    };
    match rt.invoke_owned(mid, old, args, Vec::new()) {
        Ok(v) => {
            match loc_kind {
                0 => *regs.add(a as usize) = v.clone(),
                1 => frame().set(a, b, v.clone()),
                _ => put_field(a, b, v.clone()),
            }
            if dst != u32::MAX {
                *regs.add(dst as usize) = v;
            }
            STATUS_OK
        }
        Err((flow, old)) => {
            match loc_kind {
                0 => *regs.add(a as usize) = old,
                1 => frame().set(a, b, old),
                _ => put_field(a, b, old),
            }
            rt.park_flow(flow)
        }
    }
}

/// `yield(args)`: call the enclosing method's block.
///
/// # Safety
/// As for `qz_raise`.
#[no_mangle]
pub unsafe extern "C" fn qz_yield(
    rt: *const Interp,
    act: *const Activation,
    regs: *mut Value,
    arg_regs: *const u32,
    nargs: u32,
    dst: u32,
) -> u32 {
    let rt = &*rt;
    let act = &*act;
    if act.block.is_nil() {
        return rt.park_flow(rt.raise(rt.program.exc.runtime_error, "no block given (yield)"));
    }
    let block = &act.block;
    let mut args: crate::interp::ArgVec = crate::interp::ArgVec::with_capacity(nargs as usize);
    for i in 0..nargs as usize {
        let r = *arg_regs.add(i);
        args.push((*regs.add(r as usize)).fast_clone());
    }
    // The first yield's caller is made on this stack and dropped after
    // the call (#1278): a method yielding once per call pays no box. From
    // the second on, it is built in a box and reused (`None` when the
    // block needs the general path).
    let r = if act.yield_caller.take_first() {
        // (Its owner drops it however this frame is left: returned from,
        // or unwound with a task dropped while suspended in the block.)
        let mut caller = StackCaller::new();
        let place = caller.slot.as_mut_ptr();
        match rt.block_caller_into(block, || place) {
            Some(c) => {
                caller.written = true;
                // SAFETY: `block_caller_into` wrote the caller at `place`,
                // which `caller` owns; nothing keeps its address past this
                // call.
                (*c).call(&args)
            }
            None => {
                act.yield_caller.set_generic();
                rt.call_block(block, args)
            }
        }
    } else {
        match act
            .yield_caller
            .get_or_init(|| rt.block_caller_into(block, crate::vm::YieldCache::place))
        {
            Some(c) => c.call(&args),
            None => rt.call_block(block, args),
        }
    };
    match r {
        Ok(v) => {
            *regs.add(dst as usize) = v;
            STATUS_OK
        }
        Err(flow) => rt.park_flow(flow),
    }
}

/// The caller of an activation's first `yield`, made in `qz_yield`'s own
/// frame (#1278): dropped when the frame is left, returned from or
/// unwound, once `written` says `block_caller_into` made it there.
struct StackCaller {
    slot: std::mem::MaybeUninit<crate::vm::BlockCaller>,
    written: bool,
}

impl StackCaller {
    fn new() -> StackCaller {
        StackCaller {
            slot: std::mem::MaybeUninit::uninit(),
            written: false,
        }
    }
}

impl Drop for StackCaller {
    fn drop(&mut self) {
        if self.written {
            // SAFETY: written by `block_caller_into`, dropped once here.
            unsafe { self.slot.assume_init_drop() }
        }
    }
}

/// `regs[dst]` = constant `idx` of function `fid` (a string or symbol,
/// kept in the function's pool).
///
/// # Safety
/// As for `qz_raise`.
#[no_mangle]
pub unsafe extern "C" fn qz_load_const(
    rt: *const Interp,
    fid: u32,
    idx: u32,
    regs: *mut Value,
    dst: u32,
) {
    let rt = &*rt;
    let v = rt.pools.borrow()[fid as usize].borrow()[idx as usize].clone();
    *regs.add(dst as usize) = v;
}

/// Allocate a data object of `class` whose `nfields` fields are moved in
/// from `src` (the compiled caller's argument area, which it wrote and
/// gives up), into register `dst`.
///
/// # Safety
/// `regs` is the register file; `src` points at `nfields` initialized
/// values the caller will not touch again.
#[no_mangle]
pub unsafe extern "C" fn qz_alloc_data(
    regs: *mut Value,
    class: u32,
    src: *const Value,
    nfields: u32,
    dst: u32,
) {
    *regs.add(dst as usize) = Value::Object(crate::value::Object::with_fields_from(
        class,
        src,
        nfields as usize,
    ));
}

/// The object of a construction compiled code makes inline (#939): what
/// `Interp::construct` allocates, every field nil (laid out by
/// `quarz_ir::field_slots`, the runtime writing the word fields' marks),
/// into `dst`. A key's pending `==`/`hash` error is raised first, as
/// `invoke` does before `initialize`.
///
/// # Safety
/// As for `qz_raise`; `regs` is the register file.
#[no_mangle]
pub unsafe extern "C" fn qz_alloc_object(
    rt: *const Interp,
    regs: *mut Value,
    class: u32,
    dst: u32,
) -> u32 {
    let rt = &*rt;
    if let Err(flow) = crate::keys::check() {
        return rt.park_flow(flow);
    }
    let info = rt.program.world.class(class);
    debug_assert!(
        !info.built_by_runtime,
        "inline `new` of a class the runtime builds"
    );
    // `dst` is the construction's own result register, which no handler
    // reads (the QIR verifier's `construct_results`): what it held is
    // dropped here, and after a raise (or a `break` or `return` through
    // a block) before `initialize` returned the
    // compiled construction releases the half-built object itself, before
    // it unwinds (#2029: the exit's mask does not know this register).
    *regs.add(dst as usize) = Value::Object(crate::value::Object::with_nil_fields(
        class,
        info.fields.len(),
    ));
    STATUS_OK
}

/// Store the value in `src` (a call's result buffer, which is left nil)
/// into declared field `ivar` of the object in `regs[obj]`, through
/// `Interp::logical_set`: an inline construction's field default (#1000),
/// whose layout facts (a word field's mark, what goes aside, a data
/// value held in place) are the runtime's.
///
/// # Safety
/// As for `qz_raise`; `src` points at a live value; `regs[obj]` holds an
/// object of a class with that field.
#[no_mangle]
pub unsafe extern "C" fn qz_ivar_set(
    rt: *const Interp,
    regs: *mut Value,
    obj: u32,
    ivar: u32,
    src: *mut Value,
) -> u32 {
    let rt = &*rt;
    let v = std::mem::replace(&mut *src, Value::Nil);
    match &*regs.add(obj as usize) {
        Value::Object(o) => {
            rt.logical_set(o, ivar as usize, v);
            STATUS_OK
        }
        _ => rt.park_flow(rt.err_type("a field default of a non-object")),
    }
}

/// `Class.new(args)` with positional arguments only.
///
/// # Safety
/// As for `qz_raise`; `init` is a method id or `u32::MAX`.
#[no_mangle]
pub unsafe extern "C" fn qz_construct(
    rt: *const Interp,
    regs: *mut Value,
    class: u32,
    init: u32,
    arg_regs: *const u32,
    nargs: u32,
    dst: u32,
) -> u32 {
    let rt = &*rt;
    let init = if init == u32::MAX { None } else { Some(init) };
    // A data type given all its fields: no initializer to run, and the
    // fields are copied straight from the registers.
    if let Some(i) = init {
        let info = &rt.program.world.classes[class as usize];
        if rt.program.method(i).synth == quarz_ir::RtSynth::DataInit
            && nargs as usize == info.fields.len()
            && matches!(
                info.kind,
                quarz_ir::RtClassKind::Data | quarz_ir::RtClassKind::Variant
            )
        {
            let mut fields = crate::value::Fields::new();
            if nargs > 4 {
                fields.reserve(nargs as usize);
            }
            for k in 0..nargs as usize {
                let r = *arg_regs.add(k);
                fields.push((*regs.add(r as usize)).clone());
            }
            let obj = Value::Object(crate::value::Object::new(class, fields));
            *regs.add(dst as usize) = obj;
            return STATUS_OK;
        }
    }
    let mut args: crate::interp::ArgVec = crate::interp::ArgVec::with_capacity(nargs as usize);
    for i in 0..nargs as usize {
        let r = *arg_regs.add(i);
        args.push((*regs.add(r as usize)).clone());
    }
    match rt.construct(class, init, args, Vec::new(), None) {
        Ok(v) => {
            *regs.add(dst as usize) = v;
            STATUS_OK
        }
        Err(flow) => rt.park_flow(flow),
    }
}

/// Initialize `n` registers to nil.
///
/// # Safety
/// `regs` must point to room for `n` values.
#[no_mangle]
pub unsafe extern "C" fn qz_init_regs(regs: *mut Value, n: u32) {
    for i in 0..n as usize {
        std::ptr::write(regs.add(i), Value::Nil);
    }
}

/// Drop `n` initialized registers.
///
/// # Safety
/// `regs` must point to `n` initialized values that are not used again.
#[no_mangle]
pub unsafe extern "C" fn qz_drop_regs(regs: *mut Value, n: u32) {
    for i in 0..n as usize {
        std::ptr::drop_in_place(regs.add(i));
    }
}

/// `regs[dst] = regs[src].clone()`.
///
/// # Safety
/// Both indices must be in range of initialized registers.
#[no_mangle]
pub unsafe extern "C" fn qz_move(regs: *mut Value, dst: u32, src: u32) {
    let v = (*regs.add(src as usize)).clone();
    *regs.add(dst as usize) = v;
}

/// `regs[r] = nil` (dropping the old value).
///
/// # Safety
/// `r` must be in range of initialized registers.
#[no_mangle]
pub unsafe extern "C" fn qz_drop_reg(regs: *mut Value, r: u32) {
    *regs.add(r as usize) = Value::Nil;
}

/// Move `regs[r]` into `*out`.
///
/// # Safety
/// `out` must point to an initialized value; `r` must be in range.
#[no_mangle]
pub unsafe extern "C" fn qz_take_reg(regs: *mut Value, r: u32, out: *mut Value) {
    let v = std::mem::replace(&mut *regs.add(r as usize), Value::Nil);
    *out = v;
}

/// A cog's native code linked into a program: its name and its init
/// (`qz_cog_init_<cog>`), as `@qz_cogs` lists them (#677). The length is
/// a 64-bit word on every target, as the generator emits it (#1680).
#[repr(C)]
pub struct CogInit {
    name: *const u8,
    len: u64,
    init: quarz_ext::sys::QzInit,
}

/// Run a compiled program: `blob` is the serialized module (but its
/// methods), `methods` its methods (see `crate::methods`), `table` the
/// machine-code bodies by function id, `cogs` the inits of the cogs'
/// native code it was linked with. Returns the exit code.
///
/// The lengths and counts are 64-bit on every target, as the generator
/// declares them (`QZ_MAIN_PARAMS`); the tables of pointers are the
/// target's pointers (#1680).
///
/// # Safety
/// The pointers must describe valid data produced by `quarz build`,
/// which lives as long as the process (`methods` is decoded lazily).
#[no_mangle]
pub unsafe extern "C" fn qz_main(
    blob: *const u8,
    len: u64,
    methods: *const u8,
    methods_len: u64,
    table: *const Option<CompiledFn>,
    n: u64,
    natives: *const usize,
    natives_len: *const u64,
    cogs: *const CogInit,
    n_cogs: u64,
    argc: i32,
    argv: *const *const c_char,
    layout_sig: u64,
    vec_layout: u64,
    flags: u64,
) -> i32 {
    let interp = match setup(
        blob,
        len,
        methods,
        methods_len,
        table,
        n,
        natives,
        natives_len,
        cogs,
        n_cogs,
        argc,
        argv,
        layout_sig,
        vec_layout,
        flags,
    ) {
        Ok(i) => i,
        Err(code) => return code,
    };
    let code = interp.run();
    // The process is about to exit: freeing the program's tables (hash
    // maps of every class and method) would only cost time.
    std::mem::forget(interp);
    code
}

/// `qz_main`'s start-up: the interpreter over the program, or the exit
/// code it failed with (reported). With a null `argv`, the program's
/// arguments are the process's (`qz_start`).
///
/// # Safety
/// As for `qz_main`.
#[allow(clippy::too_many_arguments)]
unsafe fn setup(
    blob: *const u8,
    len: u64,
    methods: *const u8,
    methods_len: u64,
    table: *const Option<CompiledFn>,
    n: u64,
    natives: *const usize,
    natives_len: *const u64,
    cogs: *const CogInit,
    n_cogs: u64,
    argc: i32,
    argv: *const *const c_char,
    layout_sig: u64,
    vec_layout: u64,
    flags: u64,
) -> Result<std::rc::Rc<Interp>, i32> {
    crate::natives::signal::ignore_sigpipe();
    // Bit 1: built at -O1 or above, whose frames fit a smaller Asyncify
    // buffer (wasm; before the first task is made).
    #[cfg(target_family = "wasm")]
    crate::coro::set_compact_frames(flags & 2 != 0);
    let bytes = std::slice::from_raw_parts(blob, len as usize);
    // What start-up builds lives as long as the program (see `alloc`).
    #[cfg(feature = "mimalloc")]
    crate::alloc::startup_begin();
    let image = match quarz_ir::decode_image(bytes) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("quarz: corrupt program: {e}");
            return Err(70);
        }
    };
    let table = std::slice::from_raw_parts(table, n as usize);
    let mut args: Vec<String> = Vec::new();
    if argv.is_null() {
        args.extend(std::env::args().skip(1));
    }
    for i in 1..argc.max(0) as usize {
        let p = *argv.add(i);
        if !p.is_null() {
            args.push(CStr::from_ptr(p).to_string_lossy().into_owned());
        }
    }
    let state = SharedState::with_threads(
        crate::interp::program_stdout(),
        crate::sched::Workers::count_from_env(),
    );
    state.register_output();
    let quarz_ir::Image {
        world,
        functions,
        units,
    } = image;
    crate::value::check_rc_layout();
    crate::layout::check(layout_sig, vec_layout);
    // The cogs' native code: each module registered from its init, then
    // checked against the program's declarations (`RtWorld::native_cogs`),
    // as the interpreter does after loading the libraries.
    let cogs = if n_cogs == 0 {
        &[][..]
    } else {
        std::slice::from_raw_parts(cogs, n_cogs as usize)
    };
    for c in cogs {
        let name = String::from_utf8_lossy(std::slice::from_raw_parts(c.name, c.len as usize));
        let where_ = format!("the native code of cog `{name}`");
        if let Err(e) = crate::native_ext::register(&name, c.init, &where_) {
            eprintln!("quarz: {e}");
            return Err(1);
        }
    }
    if let Err(e) = crate::native_ext::check(&world) {
        eprintln!("quarz: {e}");
        return Err(1);
    }
    // The program's methods, decoded when first needed.
    // The program's tables of natives, one after another (their lengths
    // at `natives_len`).
    let lens: Vec<usize> = std::slice::from_raw_parts(natives_len, 3)
        .iter()
        .map(|&l| l as usize)
        .collect();
    let plain = std::slice::from_raw_parts(natives, lens[0]);
    let fast = std::slice::from_raw_parts(natives.add(lens[0]), lens[1]);
    let owned = std::slice::from_raw_parts(natives.add(lens[0] + lens[1]), lens[2]);
    let lazy = match crate::methods::Lazy::new(
        std::slice::from_raw_parts(methods, methods_len as usize),
        [plain, fast, owned],
    ) {
        Ok(l) => std::sync::Arc::new(l),
        Err(e) => {
            eprintln!("quarz: corrupt program: {e}");
            return Err(70);
        }
    };
    let interp: std::rc::Rc<Interp> = Interp::with_state_lazy(
        std::sync::Arc::new(world),
        0,
        functions,
        units,
        args,
        state,
        Some(lazy),
    );
    // Bit 0: compiled frames are found by the native unwinder (the
    // typed entries push no activation).
    interp.native_bt.set(flags & 1 != 0);
    {
        let mut compiled = interp.compiled.borrow_mut();
        for (i, f) in table.iter().enumerate() {
            if i < compiled.len() {
                compiled[i] = *f;
            }
        }
    }
    #[cfg(feature = "mimalloc")]
    crate::alloc::startup_end();
    Ok(interp)
}

#[cfg(target_family = "wasm")]
thread_local! {
    /// The program a host drives (wasm targets, #1680): its interpreter,
    /// from `qz_start` on (`quarz_complete` reaches it while it runs).
    static DRIVEN_INTERP: std::cell::RefCell<Option<std::rc::Rc<Interp>>> =
        const { std::cell::RefCell::new(None) };
    /// Where it is, taken while `quarz_run` runs it (and left so by a
    /// trap): none then.
    static DRIVEN: std::cell::RefCell<Option<crate::interp::Driven>> =
        const { std::cell::RefCell::new(None) };
}

/// Start a compiled program for a host that drives it (wasm targets,
/// #1680: the module the JS glue runs), with `qz_main`'s parameters but
/// `argc` and `argv` (the arguments are WASI's), and run it until it
/// ends or waits: `quarz_run`'s result.
///
/// # Safety
/// As for `qz_main`.
#[cfg(target_family = "wasm")]
#[no_mangle]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn qz_start(
    blob: *const u8,
    len: u64,
    methods: *const u8,
    methods_len: u64,
    table: *const Option<CompiledFn>,
    n: u64,
    natives: *const usize,
    natives_len: *const u64,
    cogs: *const CogInit,
    n_cogs: u64,
    layout_sig: u64,
    vec_layout: u64,
    flags: u64,
) -> i64 {
    if DRIVEN_INTERP.with(|d| d.borrow().is_some()) {
        eprintln!("quarz: the program was started already");
        return 70;
    }
    let interp = match setup(
        blob,
        len,
        methods,
        methods_len,
        table,
        n,
        natives,
        natives_len,
        cogs,
        n_cogs,
        0,
        std::ptr::null(),
        layout_sig,
        vec_layout,
        flags,
    ) {
        Ok(i) => i,
        Err(code) => return i64::from(code & 0xff),
    };
    let driven = interp.start_driven();
    DRIVEN.with(|d| *d.borrow_mut() = Some(driven));
    DRIVEN_INTERP.with(|d| *d.borrow_mut() = Some(interp));
    quarz_run()
}

/// `quarz_run`'s results for a program that serves (`JS.serve`, #1681),
/// beside the exit code and the waits. The glue names the same values
/// (`glue.mjs`). (A deadlock in an event ends the program, with its exit
/// code, as at the top level.)
///
/// Serving, no task left: the instance may be given another event.
pub const QUARZ_READY: i64 = i64::MIN;
/// Serving, the top level or an event ended with tasks left: after the
/// top level, the instance takes one event (the host gives it no other);
/// after an event, none.
pub const QUARZ_EVENT_DONE: i64 = i64::MIN + 1;

/// Run the program `qz_start` started until it ends or waits again
/// (wasm targets, #1680): the exit code (0 to 255) when it ended, `-1`
/// when it waits for a host operation (`quarz_complete`), or
/// `-2 - n` when it waits for a timer, due in `n` microseconds. Once it
/// ended, the exit code again. A program that serves (`JS.serve`) does
/// not end when its top level or an event does: `QUARZ_READY` or
/// `QUARZ_EVENT_DONE` then.
#[cfg(target_family = "wasm")]
#[no_mangle]
pub extern "C" fn quarz_run() -> i64 {
    let Some(interp) = DRIVEN_INTERP.with(|d| d.borrow().clone()) else {
        eprintln!("quarz: quarz_run before qz_start");
        return 70;
    };
    let Some(mut driven) = DRIVEN.with(|d| d.borrow_mut().take()) else {
        eprintln!("quarz: quarz_run while the program runs, or after it trapped");
        return 70;
    };
    let step = interp.drive(&mut driven);
    DRIVEN.with(|d| *d.borrow_mut() = Some(driven));
    match step {
        crate::interp::Step::Done(code) => i64::from(code & 0xff),
        crate::interp::Step::Wait(None) => -1,
        crate::interp::Step::Wait(Some(after)) => {
            -2 - i64::try_from(after.as_micros())
                .unwrap_or(i64::MAX - 4)
                .min(i64::MAX - 4)
        }
        crate::interp::Step::Served { tasks_left: false } => QUARZ_READY,
        crate::interp::Step::Served { tasks_left: true } => QUARZ_EVENT_DONE,
    }
}

/// Cancel the event running (wasm targets, `JS.serve`, #1681): its
/// task and the tasks of its `JS.wait_until` (a request aborted, or
/// timed out), which see `Task::Cancelled` at their next wait, in the
/// next run. 1 when an event was running, 0 otherwise. The glue calls it
/// only between two runs, as `quarz_complete`.
#[cfg(target_family = "wasm")]
#[no_mangle]
pub extern "C" fn quarz_cancel_event() -> i32 {
    let Some(interp) = DRIVEN_INTERP.with(|d| d.borrow().clone()) else {
        return 0;
    };
    DRIVEN.with(|d| match d.borrow().as_ref() {
        Some(driven) => i32::from(interp.cancel_event(driven)),
        None => 0,
    })
}

/// Whether the program's top level ended with an exception nothing
/// rescued (wasm targets, #1681): 1 then, 0 for an end by `exit`, a
/// deadlock or the top level's last line. A host that serves retries the
/// first on a new instance, and keeps the others' exit code.
#[cfg(target_family = "wasm")]
#[no_mangle]
pub extern "C" fn quarz_top_level_failed() -> i32 {
    DRIVEN_INTERP.with(|d| {
        d.borrow()
            .as_ref()
            .map_or(0, |i| i32::from(i.top_level_failed()))
    })
}

/// Start an event (wasm targets, `JS.serve`, #1681): a task running the
/// handler with the JS value at handle (`index`, `generation`), which
/// the interpreter now owns, then run as `quarz_run` does. `70` when the
/// program is not between events, or an event left tasks
/// (`QUARZ_EVENT_DONE` after an event; the handle is released). After a
/// top level that left tasks it starts one: the host gives that instance
/// no other.
#[cfg(target_family = "wasm")]
#[no_mangle]
pub extern "C" fn quarz_event(index: u32, generation: u32) -> i64 {
    let Some(interp) = DRIVEN_INTERP.with(|d| d.borrow().clone()) else {
        eprintln!("quarz: quarz_event before qz_start");
        return 70;
    };
    let event = crate::natives::js::event_value(&interp, index, generation);
    let started = DRIVEN.with(|d| match d.borrow_mut().as_mut() {
        Some(driven) => interp.start_event(driven, event),
        None => false,
    });
    if !started {
        eprintln!("quarz: quarz_event while the program is not between events, or after an event left tasks");
        return 70;
    }
    quarz_run()
}

/// Write out what the program printed, after a call into the module
/// trapped (wasm targets, #1722): the glue calls this when `qz_start` or
/// `quarz_run` threw, before it reports the trap. It takes only
/// `try_lock`s (the trap may have left a lock held) and runs no program
/// code, on the shadow stack the trap left. (The glue's modules switch
/// tasks with JSPI, #1682, so no Asyncify unwinding can be in progress
/// here: it calls this as a plain export.)
#[cfg(target_family = "wasm")]
#[no_mangle]
pub extern "C" fn quarz_flush_output() {
    crate::interp::flush_registered_output();
}

/// The host completed its operation `op` with `status` and the `len`
/// bytes at `data` (wasm targets): kept for the task waiting on it, which
/// runs at the next `quarz_run`. False (0) for an operation not in
/// progress: completed already, or given up by its task (the host then
/// lets go of what it delivered). The glue calls it only between two
/// runs, never while one is in progress (`JS::Value#await`, #1681).
///
/// # Safety
/// `data` points to `len` readable bytes (or `len` is 0).
#[cfg(target_family = "wasm")]
#[no_mangle]
pub unsafe extern "C" fn quarz_complete(op: u32, status: i32, data: *const u8, len: u32) -> i32 {
    let data = if len == 0 {
        Vec::new()
    } else {
        std::slice::from_raw_parts(data, len as usize).to_vec()
    };
    let interp = DRIVEN_INTERP.with(|d| d.borrow().clone());
    match interp {
        Some(interp) => i32::from(
            interp
                .sched
                .borrow_mut()
                .complete_host_op(op, crate::sched::HostResult { status, data }),
        ),
        None => 0,
    }
}
