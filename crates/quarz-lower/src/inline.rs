//! Inlining of small methods into their callers, on the QIR.
//!
//! A call bound statically to a small, simple method (no frame, no
//! handlers, no blocks) is replaced by a copy of the method's body: its
//! registers are renumbered after the caller's, `Arg` reads become moves
//! from the argument registers, `self` becomes the receiver register,
//! and `return` becomes a jump to the rest of the caller. Every function
//! is expanded from the functions as they were before the pass, so the
//! code grows by one level only (a recursive method gets one level of
//! itself). The lines of the copied instructions point at the function's
//! `inlined` table, so backtraces still show the callee's frame.
//!
//! **A method that yields, with the literal block it is given (#1223).**
//! A call passing a literal block (`MakeBlock`, its register read by the
//! call alone) to a method that yields is inlined with the block: each
//! `yield` becomes a copy of the block's body, and the `MakeBlock` goes.
//! Neither a closure nor a block call is left. It is done only when:
//! - the callee is bound statically (`Dispatch::Static`: no dynamic
//!   dispatch, no module-typed receiver), as for any inlined call;
//! - the callee uses its block only by `yield` (`yield_callee`: its
//!   `BlockParam` read by nothing but the `Release` that ends its scope,
//!   so its block is neither passed on nor stored nor tested), has no
//!   frame, at most `MAX_YIELDS` yields, each with plain positional
//!   arguments; it may have handlers (`rescue`, `ensure`, `else`,
//!   `retry`), but a callee whose `yield` an `ensure` covers
//!   (`yield_under_ensure`, by `flow_handler`) is inlined only with a
//!   block that neither breaks nor returns from its method: nothing in
//!   the caller's code can run a callee's `ensure` on a jump out (a
//!   `break` or `return` copied into the caller is a jump), so such a
//!   call stays a call;
//! - the block (`block_inlinable`) is no lambda and does not destructure,
//!   takes exactly as many positional parameters as each `yield` gives
//!   (so binding them is a move each: arity adaptation, destructuring,
//!   defaults and splats stay a block call, `BlockCaller`), has no frame
//!   of its own, no handler, no `MakeBlock`, `BlockParam`, `yield` or
//!   `super` of its own, and does not call the callee again (a callee
//!   recursive through its block makes a block itself, refused above; a
//!   nested use, `w.with { w.with { 1 } }`, is inlined level by level,
//!   the passes of `inline_calls` bounding the depth);
//! - the callee's size plus the block's once per `yield` is at most
//!   `MAX_WITH_BLOCKS`, the block alone at most `MAX_BLOCK_INSTS`.
//!
//! The block's body runs in the caller's context, as its closure would
//! have: its `self` and method block are the caller's (`SelfRef`,
//! implicit-self calls kept as they are), and its `FrameGet`/`FrameSet`
//! read the caller's frame at the same depth. A block's depth 0 is the
//! frame its closure holds (`Closure::frame`, `act.frame` where the
//! `MakeBlock` ran), which is the depth 0 of the code around the
//! `MakeBlock`, the caller's. Its `return v` (`Term::Return`, `next v`
//! included) is the `yield`'s value; its `break v` (`BreakOut`) ends
//! the call with `v`. Its `return` from its own method (`ReturnOut`) is
//! the caller's `Return` when the caller is that method and the call is
//! in no handler's block, and stays a `ReturnOut` in a caller that is a
//! block itself (the block's closure carries the same method's tag, and
//! a block's `ReturnOut` unwinds through its handlers as any). The block's
//! registers and then the callee's are cleared before either, as for
//! `break v` (#1944).
//!
//! Both rewrites cut the callee's body after its `yield` off the path
//! taken, and with it the `Release`s the lowering put at the callee's
//! exits. They must restore what the rest of the lowering relies on
//! (stated in `regshare`'s module doc): every variable whose release is
//! observed has a `Release` or another read on every path from its
//! write to an exit of its function, and a `ClearRegs` is not a read.
//! So a `break v` and a `return v` release the registers the callee
//! releases (`jump_releases`, #2102, #2117): a parameter is the callee's
//! variable, which copy propagation keeps in the caller's argument
//! register, outside both ranges, and a variable inside them that
//! nothing reads again would share its register with the block's, whose
//! first clear would release it before the block's body. A `return`
//! also releases the caller's variables as the caller's other exits do
//! (`return_releases`, #2114): where it becomes a method's `Return`,
//! they would go with the activation while the method is called, but
//! copied in a later pass it ends by a jump, with its parameters in its
//! own caller's registers; where it stays a `ReturnOut` (the caller is
//! a block) the block's own exits are skipped in the same way (#2117),
//! but for a call under a handler of that block, whose `ensure` runs on
//! the way out and may read them: there the handler's own paths reach
//! the `Release`s of the variables the lowering made, so they are live
//! through its region (`scope::held` guards that), and the handlers
//! clear what the code they cover left (`handler_clear`). Those paths
//! have no `Release` of a variable a copy brought into the block, so a
//! call there stays a call where a watched register is held
//! (`held_at_returns`). A `return` that
//! leaves through the call a callee forwards its block to (#1278) is the
//! forwarded closure's, not this rewrite's: it unwinds through the copy,
//! whose registers the exit then releases with the caller's (once the
//! forwarded callee is copied too, in a later pass, the `return` is
//! this rewrite's, and the copy's variables are among `returns`). A block
//! with a `return`
//! is not inlined anywhere else:
//! - under a handler (`rescue`, `ensure`) in the method: the lowering
//!   runs an `ensure` on a plain `return` by copying its code before the
//!   `Return`, never through the handler, so a `Return` there would skip
//!   it; and a `ReturnOut` is no method's own terminator (compiled code's
//!   direct call of a method does not catch a return aimed at it);
//! - in a file's top level or an initializer.
//!
//! What the rewrite of a copied `return` releases is not all the
//! caller can hold at the jump that the exits rule
//! (`verify::released_at_exits`) asks a `Release` for: a temporary with
//! a `Release` of its own (the array of a loop lowered in place that
//! the call is in, released after the loop), and, in a block under a
//! handler of its own, the block's variables and those of the callees
//! copied into it. Where the rule's flow finds such a register held at
//! the call (`held_at_returns`, #2142, #2156) the call stays a call;
//! #2144 is to release it instead.
//!
//! **Handlers (#1223 S1b).** The callee's blocks keep their own
//! handlers, renumbered with them (`base_blk + h`); a callee block with
//! none takes the call site's. The block's body, copied at a `yield`,
//! takes the handler of the callee block that `yield` is in. So an
//! exception raised in the block goes to the callee's `rescue` around
//! the `yield`, then, past it (its `Resume`, copied as it is), to the
//! call site's handler or out of the caller, as it did through the two
//! activations. In the table of `fixtures/inline_yield_handlers.qz`:
//! `re` (`begin; yield; rescue ArgumentError; log "rescued"; -1;
//! ensure; log "ensure"; end`) given `{ raise ArgumentError, "a" }`
//! copies the block into the callee's protected block, whose handler is
//! the copied `rescue`, which logs "rescued", gives -1 and runs the
//! copied `ensure` code: -1 with [rescued, ensure], as the calls give.
//!
//! Its lines chain
//! through the `yield`'s, so a backtrace shows the block, the callee and
//! the caller, as the calls did.

use rustc_hash::FxHashMap as HashMap;

use quarz_ir::*;

use crate::observable::Observable;
use crate::scope;

/// The largest body (in instructions) worth inlining.
const MAX_INSTS: usize = 40;
/// The largest block inlined at a `yield`, the most `yield`s of a callee
/// inlined with its block, and the largest callee and block together
/// (the block counted once per `yield`).
const MAX_BLOCK_INSTS: usize = 40;
const MAX_YIELDS: usize = 3;
const MAX_WITH_BLOCKS: usize = 100;

/// Inline the eligible calls of every function in `functions` (indexed
/// by `FuncId`), `passes` levels deep.
pub fn inline_calls(
    functions: &mut [Function],
    methods: &[RtMethod],
    classes: &[RtClass],
    observable: &Observable,
    passes: usize,
) {
    // In a program with a base class of `observable` (a `deinitialize`,
    // or a cog's `native class`, whose objects' data the cog's code
    // drops, docs/15), what an inlined callee's registers hold is
    // released at its end, as its activation would be: where the copy
    // may hold an observable value of its own or is given one
    // (`holds_own`, `given_observable`, #2068).
    // In a program without such a class that clear would only bring a
    // std handle's release forward to where the call's would be (the gap
    // left, #1940), and would keep `sroa` from replacing the callee's
    // objects. Everything else here is every program's (#2128): which
    // callees stay calls goes by the table (`out_of_order`), and a
    // copied block's `return` or `break` releases and clears what it
    // leaves whatever the table says.
    let ends = observable.any_base;
    let tables = Tables {
        methods,
        classes,
        observable: &observable.classes,
    };
    for _ in 0..passes {
        inline_pass(functions, &tables, ends);
    }
}

/// What `observable_regs` reads: the program's methods and classes, and
/// the observable classes (`crate::observable`).
pub(crate) struct Tables<'a> {
    pub(crate) methods: &'a [RtMethod],
    pub(crate) classes: &'a [RtClass],
    pub(crate) observable: &'a [bool],
}

fn inline_pass(functions: &mut [Function], tables: &Tables, ends: bool) {
    let orig: Vec<Function> = functions.to_vec();
    // (Whether a copy keeps the order of releases is asked at each call
    // site, `out_of_order`.)
    let eligible: Vec<bool> = orig.iter().map(eligible_callee).collect();
    let yields: Vec<bool> = orig.iter().map(yield_callee).collect();
    let own: Vec<bool> = (orig.iter())
        .map(|f| ends && holds_own(f, tables))
        .collect();
    for g in functions.iter_mut() {
        inline_into(g, &orig, &eligible, &yields, &own, tables, ends);
    }
}

/// Whether a function's body can be copied into a caller.
fn eligible_callee(f: &Function) -> bool {
    if !matches!(f.kind, FuncKind::Method(_)) || f.frame_size != 0 {
        return false;
    }
    let size: usize = f.blocks.iter().map(|b| b.insts.len()).sum();
    if size > MAX_INSTS {
        return false;
    }
    f.blocks.iter().all(|b| {
        b.handler.is_none()
            && !matches!(
                b.term,
                Term::BreakOut(_) | Term::ReturnOut(_) | Term::Resume(_)
            )
            && b.insts.iter().all(|i| {
                !matches!(
                    i,
                    Inst::MakeBlock { .. }
                        | Inst::BlockParam { .. }
                        | Inst::FrameGet { .. }
                        | Inst::FrameSet { .. }
                        | Inst::CatchException { .. }
                        | Inst::CatchAny { .. }
                        | Inst::FieldGetByName { .. }
                        | Inst::HashGetSym { .. }
                        | Inst::HashRest { .. }
                        | Inst::Call {
                            kind: CallKind::Yield | CallKind::Super(_),
                            ..
                        }
                )
            })
    })
}

fn size(f: &Function) -> usize {
    f.blocks.iter().map(|b| b.insts.len()).sum()
}

/// The `yield`s of `f`.
fn yield_calls(f: &Function) -> impl Iterator<Item = &Inst> {
    f.blocks.iter().flat_map(|b| b.insts.iter()).filter(|i| {
        matches!(
            i,
            Inst::Call {
                kind: CallKind::Yield,
                ..
            }
        )
    })
}

/// Whether a method that yields can be copied into a caller with the
/// literal block it is given (the module's doc): `eligible_callee`'s
/// rules, a `yield` allowed, with plain positional arguments.
fn yield_callee(f: &Function) -> bool {
    if !matches!(f.kind, FuncKind::Method(_)) || f.frame_size != 0 || size(f) > MAX_INSTS {
        return false;
    }
    let n = yield_calls(f).count();
    if n == 0 || n > MAX_YIELDS {
        return false;
    }
    // Its block parameter, and the registers it is copied into (the
    // `&blk` variable), are read by these copies and their scope's
    // `Release` only, but for one call it may forward it to (`forward_of`,
    // #1278): the block is otherwise used by `yield` alone.
    let params = block_param_regs(f);
    let forward = forward_of(f, &params);
    let only_released = f.blocks.iter().enumerate().all(|(bi, b)| {
        b.insts.iter().enumerate().all(|(ii, i)| match i {
            Inst::Release { .. } => true,
            Inst::Move { dst, src } | Inst::Take { dst, src } if params.contains(src) => {
                params.contains(dst)
            }
            _ if forward == Some((bi, ii)) => true,
            _ => i.uses().iter().all(|r| !params.contains(r)),
        }) && b.term.uses().is_none_or(|r| !params.contains(&r))
    });
    if !only_released {
        return false;
    }
    f.blocks.iter().all(|b| {
        !matches!(b.term, Term::BreakOut(_) | Term::ReturnOut(_))
            && b.insts.iter().all(|i| match i {
                Inst::Call {
                    kind: CallKind::Yield,
                    splat,
                    kw,
                    kw_splat,
                    block,
                    ..
                } => !splat && kw.is_empty() && kw_splat.is_none() && block.is_none(),
                _ => !matches!(
                    i,
                    Inst::MakeBlock { .. }
                        | Inst::FrameGet { .. }
                        | Inst::FrameSet { .. }
                        | Inst::FieldGetByName { .. }
                        | Inst::HashGetSym { .. }
                        | Inst::HashRest { .. }
                        | Inst::Call {
                            kind: CallKind::Super(_),
                            ..
                        }
                ),
            })
    })
}

/// The registers holding callee `f`'s block: its `BlockParam`'s and those
/// it is copied into (the `&blk` variable).
fn block_param_regs(f: &Function) -> Vec<Reg> {
    let mut params: Vec<Reg> = f
        .blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter_map(|i| match i {
            Inst::BlockParam { dst } => Some(*dst),
            _ => None,
        })
        .collect();
    loop {
        let before = params.len();
        for i in f.blocks.iter().flat_map(|b| b.insts.iter()) {
            if let Inst::Move { dst, src } | Inst::Take { dst, src } = i {
                if params.contains(src) && !params.contains(dst) {
                    params.push(*dst);
                }
            }
        }
        if params.len() == before {
            break;
        }
    }
    params
}

/// The call (its block and index in `f`) that forwards callee `f`'s block
/// on (`&`, #1278), when there is exactly one, reading the block as its
/// block alone (no argument, receiver or keyword of it), and not in a
/// loop (no path from its block back to it): so a run of the inlined copy
/// makes the literal block's closure at most once, as the call did
/// (`inline_into`). `None` otherwise, and the callee then forwards
/// nothing it may be inlined with.
fn forward_of(f: &Function, params: &[Reg]) -> Option<(usize, usize)> {
    let mut found = None;
    for (bi, b) in f.blocks.iter().enumerate() {
        for (ii, i) in b.insts.iter().enumerate() {
            let Inst::Call {
                kind,
                block: Some(br),
                recv,
                args,
                kw,
                kw_splat,
                ..
            } = i
            else {
                continue;
            };
            if matches!(kind, CallKind::Yield) || !params.contains(br) {
                continue;
            }
            let other = recv.is_some_and(|r| params.contains(&r))
                || args.iter().any(|r| params.contains(r))
                || kw.iter().any(|(_, r)| params.contains(r))
                || kw_splat.is_some_and(|r| params.contains(&r));
            if other || found.is_some() {
                return None;
            }
            found = Some((bi, ii));
        }
    }
    let (fb, _) = found?;
    // (Not in a loop: `fb` reaches no block that reaches it back.)
    let mut seen = vec![false; f.blocks.len()];
    let succ = |b: &Block| -> Vec<usize> {
        quarz_ir::live::successors(b)
            .into_iter()
            .map(|t| t as usize)
            .collect()
    };
    let mut work: Vec<usize> = succ(&f.blocks[fb]);
    while let Some(b) = work.pop() {
        if b == fb {
            return None;
        }
        if !std::mem::replace(&mut seen[b], true) {
            work.extend(succ(&f.blocks[b]));
        }
    }
    found
}

/// The registers a jump out of a copy of `f` from one of its `yield`s
/// releases (#2102): every register `f` has a `Release` of (read from the
/// function itself: a parameter is among them when the normal path
/// releases it), but for one that may already be released where some
/// `yield` of `f` runs (a statement's unused value, the array of a loop
/// lowered in place, released and not written since): the verifier reads
/// a second `Release` as a use after the first (C9).
///
/// The flow is C9's before the moves are marked: a `Release` sets, a
/// write clears, joined by "on some path"; a handler sees the state
/// before each instruction of the blocks it covers that may raise
/// (`verify::may_raise`: a `Release` is none, so the releases before a
/// `Return` under a `rescue` do not reach the handler) and at a
/// terminator that leaves with a flow. An approximation that leaves out
/// more than needed (one list for every `yield` of `f`; a `break` or
/// `return` out counted for any handler): never a second release, and a
/// register left out is cleared with the callee's range. That is enough
/// only while no parameter is left out, whose value copy propagation
/// keeps in the caller's register: the lowering releases a parameter at
/// a reassignment, where a write follows at once, and at an exit
/// (`releasing_exits`: a `Return`, a `Resume` no handler covers), from
/// which nothing reaches a `yield`. (A register left out that holds a
/// value on another path to the `yield` would have no read on the
/// jump's path: a clear is none, `regshare`'s module doc. None is known
/// among the callees copied today: a variable of the callee is released
/// at a reassignment, where a write follows at once, at its pass's end
/// or a jump out of the pass, where a clear follows and the pass starts
/// with one, and at an exit. A temporary with a `Release` of its own (a
/// statement's unused value; the array of a loop lowered in place,
/// released after the loop) can be left out while it holds a value at
/// an earlier `yield`: a callee with a `yield` in such a loop and one
/// after it was not copied in the shapes tried for #2117; #2121. The
/// loop's element, released at each pass's end, is another such
/// temporary. A copy that left such an array held where its release is
/// observed is what `verify::released_at_exits` reports; an element the
/// rewrite's clear covers it accepts.)
fn jump_releases(f: &Function) -> Vec<Reg> {
    let mut at_yield = vec![false; f.nregs as usize];
    released_before(f, |_, _, inst, state| {
        if let Inst::Call {
            kind: CallKind::Yield,
            ..
        } = inst
        {
            for (y, s) in at_yield.iter_mut().zip(state) {
                *y |= *s;
            }
        }
    });
    let mut out: Vec<Reg> = (f.blocks.iter())
        .flat_map(|b| &b.insts)
        .filter_map(|i| match i {
            Inst::Release { src } if !at_yield[*src as usize] => Some(*src),
            _ => None,
        })
        .collect();
    out.sort_unstable();
    out.dedup();
    out
}

/// The flow `jump_releases` and `return_releases` ask: before each
/// instruction of `f` (its block, its index), the registers that may be
/// released and not written since. `at` is called each time a block is
/// gone through, with a state that only grows: a caller joins what it is
/// given.
fn released_before(f: &Function, mut at: impl FnMut(usize, usize, &Inst, &[bool])) {
    let n = f.nregs as usize;
    let mut entry: Vec<Option<Vec<bool>>> = vec![None; f.blocks.len()];
    entry[0] = Some(vec![false; n]);
    let mut todo = vec![0usize];
    let join = |to: &mut Option<Vec<bool>>, from: &[bool]| match to {
        None => {
            *to = Some(from.to_vec());
            true
        }
        Some(to) => {
            let mut changed = false;
            for (t, v) in to.iter_mut().zip(from) {
                changed |= *v && !*t;
                *t |= *v;
            }
            changed
        }
    };
    while let Some(b) = todo.pop() {
        let blk = &f.blocks[b];
        let mut state = entry[b].clone().expect("a block reached");
        let handler = blk.handler.map(|h| h.block as usize);
        // What the block's handler may see: the state where something
        // raises, as C9 takes it.
        let mut to_handler = vec![false; n];
        for (i, inst) in blk.insts.iter().enumerate() {
            if crate::verify::may_raise(f, inst) {
                for (t, s) in to_handler.iter_mut().zip(&state) {
                    *t |= *s;
                }
            }
            at(b, i, inst, &state);
            for r in inst.defs() {
                state[r as usize] = false;
            }
            match inst {
                Inst::Release { src } => state[*src as usize] = true,
                Inst::ClearRegs { from, to } => {
                    state[*from as usize..*to as usize].fill(false);
                }
                _ => {}
            }
        }
        if matches!(
            blk.term,
            Term::Raise(_) | Term::Resume(_) | Term::BreakOut(_) | Term::ReturnOut(_)
        ) {
            for (t, s) in to_handler.iter_mut().zip(&state) {
                *t |= *s;
            }
        }
        let mut next: Vec<(usize, &[bool])> = match &blk.term {
            Term::Jump(t) => vec![(*t as usize, &state[..])],
            Term::Branch { then, els, .. } => {
                vec![(*then as usize, &state[..]), (*els as usize, &state[..])]
            }
            _ => Vec::new(),
        };
        if let Some(h) = handler {
            next.push((h, &to_handler[..]));
        }
        for (t, s) in next {
            if join(&mut entry[t], s) {
                todo.push(t);
            }
        }
    }
}

/// For each call of `g` given a literal block (by the call's block and
/// index), the variables of `g` a `return` out of that block releases
/// when the block is copied and its `return` becomes `g`'s own `Return`
/// (#2114): what the lowering releases at `g`'s other exits, read from
/// the scopes it recorded (`Function::scopes`: the function's own, whose
/// variables `FnBuilder::finish` releases before every `Return`, and
/// those of the passes of blocks lowered in place the call is in, the
/// innermost first), but for a register that may already be released
/// there (`released_before`, as `jump_releases`: never a second release).
/// The same for a `g` that is a block, whose `return` stays a
/// `ReturnOut`: its own exits are skipped as a method's are (#2117).
///
/// The exit the rewrite makes released none of them: they went with the
/// activation, which is right while `g` is called. Copied in a later
/// pass, `g`'s `Return` is a jump, with a clear of its range where the
/// inliner clears a copy at its end (`inline_calls`), and a parameter is
/// outside that range (copy propagation keeps it in the outer caller's
/// argument register), so only `g`'s own `Release`
/// releases it where `g` ends. As for `jump_releases`, that rests on no
/// parameter being left out: the lowering releases one at a reassignment,
/// where a write follows at once, and at an exit.
///
/// A pass's scope is found by the block's register, made where the call
/// is lowered: inside the range of each pass the call is in. The
/// function's own is taken whatever that register is (a `MakeBlock` the
/// inliner made for a callee that forwards its block has it in the
/// copy's range).
fn return_releases(g: &Function, orig: &[Function]) -> HashMap<(usize, usize), Vec<Reg>> {
    let returning: Vec<Reg> = (g.blocks.iter())
        .flat_map(|b| &b.insts)
        .filter_map(|i| match i {
            Inst::MakeBlock { dst, func, .. } if returns_out(&orig[*func as usize]) => Some(*dst),
            _ => None,
        })
        .collect();
    let mut out: HashMap<(usize, usize), Vec<Reg>> = HashMap::default();
    if returning.is_empty() {
        return out;
    }
    // (Every site, one the flow does not reach too: the rewrite asks for
    // each, and a missing entry is a bug, not "nothing to release".)
    let mut seen: HashMap<(usize, usize), (Reg, Vec<bool>)> = HashMap::default();
    for (b, blk) in g.blocks.iter().enumerate() {
        for (i, inst) in blk.insts.iter().enumerate() {
            if let Inst::Call {
                block: Some(br), ..
            } = inst
            {
                if returning.contains(br) {
                    seen.insert((b, i), (*br, vec![false; g.nregs as usize]));
                }
            }
        }
    }
    released_before(g, |b, i, _, state| {
        if let Some((_, at)) = seen.get_mut(&(b, i)) {
            for (t, s) in at.iter_mut().zip(state) {
                *t |= *s;
            }
        }
    });
    // The function's own scope, whatever the block's register is: the
    // one `FnBuilder::finish` records, from register 0 over all the
    // function had as lowered.
    let own = (g.scopes.iter())
        .filter(|s| s.from == 0)
        .max_by_key(|s| s.to)
        .expect("a function has the scope its lowering recorded");
    for (site, (br, released)) in seen {
        let mut around: Vec<&quarz_ir::Scope> = (g.scopes.iter())
            .filter(|s| (s.from..s.to).contains(&br) && *s != own)
            .collect();
        around.sort_by_key(|s| s.to - s.from);
        around.push(own);
        let mut vars: Vec<Reg> = Vec::new();
        for v in around.iter().flat_map(|s| &s.vars) {
            if !released[*v as usize] && !vars.contains(v) {
                vars.push(*v);
            }
        }
        out.insert(site, vars);
    }
    out
}

/// For each call of `g` given a literal block that returns out (the
/// sites of `returns`, `return_releases`), whether a copy of the callee
/// there would leave, at the block's copied `return`, a register of `g`
/// that the exits rule watches (`verify::watched`, as `g` is now)
/// holding a value the rewrite gives no `Release` for: the call stays a
/// call then (#2142, decided 2026-12-26: asked of what the rule watches
/// now, held at the copied jump, not released by the rewrite).
///
/// The rewrite releases `g`'s variables (`returns`), read from the
/// scopes. It does not release a temporary with a `Release` of its own
/// that holds a value there (the array of a loop lowered in place that
/// the call is in, released after the loop). And it releases nothing of
/// `g` where `g` is a block and the call is under a handler of it (the
/// module doc), and nothing counts as released there (#2060, decided
/// 2026-12-26): under `rescue` clauses alone the jump leaves `g` at
/// once (`quarz_ir::flow_handler` finds no handler for it) and the rule
/// asks at this exit; under an `ensure` the jump goes on in the
/// handler, whose paths release the variables the lowering made, but
/// not those of a callee copied into `g` by an earlier pass (a callee
/// that holds a variable and forwards its block: its scope is spliced
/// into `g`'s, and no path of the handler has its `Release`, #2156).
/// The scopes do not say which are a copy's, so every watched register
/// held there keeps the call.
///
/// The question is the rule's own, asked before the copy is made: its
/// flow (`verify::Unreleased`) at the call. An approximation that keeps
/// more calls than the exact rule would (the flow is joined by "on some
/// path"): it costs inlining, never a release. #2144 makes it exact, by
/// releasing at the jump what is held there.
pub(crate) fn held_at_returns(
    g: &Function,
    returns: &HashMap<(usize, usize), Vec<Reg>>,
    t: &Tables,
) -> HashMap<(usize, usize), bool> {
    if returns.is_empty() {
        return HashMap::default();
    }
    let watched = crate::verify::watched(g, t);
    let flow = crate::verify::Unreleased::new(g, &watched);
    let is_block = g.kind == FuncKind::Block;
    (returns.iter())
        .map(|(&(b, i), released)| {
            let blk = &g.blocks[b];
            let none = is_block && blk.handler.is_some();
            let at = flow.before(b, i);
            let held = (0..at.len())
                .any(|r| at[r] && watched[r] && (none || !released.contains(&(r as Reg))));
            ((b, i), held)
        })
        .collect()
}

/// Whether a copy of `f` (with the literal block `b` it is given, copied
/// at its `yield`s) at a call site would release a value out of the
/// order the call has (docs/03 §4): the copy
/// stays a call then (#1247, #1942; narrowed to the site in #1946, step
/// 4). It could raise while holding an observable value
/// (`needs_handler`), and one of:
/// - the site is under a handler of the caller (`under_handler`: its
///   block has one). The handler runs before the caller's registers are
///   released, the copy's among them, where the call released the
///   callee's before the handler ran. With no handler of the caller
///   around the site the exception leaves the caller, whose registers,
///   the copy's among them, all go before whatever catches it goes on.
/// - the block leaves by `break` or by a `return` from its method. The
///   rewrite of that jump releases the callee's registers before the
///   block's (#2025 orders it), where the block's activation ended
///   first.
///
/// A handler of the callee itself around its `yield` is not asked about:
/// a block copied there, holding an earlier copy that may raise, is under
/// that handler with no handler of the caller at the site. The copy's
/// registers are then cleared at the handler's entry
/// (`handler_clear::clear_at_handlers`), before the handler's code runs.
///
/// A copy's receiver and arguments are not looked at: they stay in the
/// caller's registers ((α), `observable_regs`).
///
/// An approximation that keeps more calls than the exact rule
/// (`needs_handler` is one, and a handler that catches nothing the copy
/// raises counts): it costs inlining, never the order of releases.
fn out_of_order(f: &Function, b: Option<&Function>, under_handler: bool, t: &Tables) -> bool {
    (under_handler || b.is_some_and(|b| breaks_out(b) || returns_out(b))) && needs_handler(f, b, t)
}

/// Whether a copy of `f` could raise while one of its registers holds an
/// observable value (`observable_regs`), so that a release of it by the
/// caller could come later than the call's. An approximation
/// that says so of more copies than needed (the raise may come before any
/// such register is written, and `observable_regs` is one), which costs
/// inlining, never the order of releases (#1247).
///
/// A callee that yields is copied with the literal block it is given
/// (`b`), whose registers become the copy's too: then the question is
/// asked of the two together, per call site. A `yield`'s result is
/// observable exactly when a register the block returns may be (its
/// `Return`s: its value and `next v`; `break v` and a raise reach no
/// `yield`), and the block's parameters exactly when an argument of a
/// `yield` of `f` may be: `{ |x| x }` hands back a second reference to
/// what `f` yielded. The two are taken to their fixpoint, a `yield`'s
/// argument being possibly an earlier `yield`'s result.
fn needs_handler(f: &Function, b: Option<&Function>, t: &Tables) -> bool {
    let Some(b) = b else {
        return observable_regs(f, t, false, true).iter().any(|o| *o) && may_raise_any(f);
    };
    let mut yielded = false;
    let (of, ob) = loop {
        let of = observable_regs(f, t, false, yielded);
        let args = yield_calls(f).any(|y| match y {
            Inst::Call { args, .. } => args.iter().any(|r| of[*r as usize]),
            _ => false,
        });
        let ob = observable_regs(b, t, args, true);
        let returned = b.blocks.iter().any(|blk| match blk.term {
            Term::Return(r) => ob[r as usize],
            _ => false,
        });
        if returned == yielded {
            break (of, ob);
        }
        yielded = true;
    };
    (of.iter().any(|o| *o) || ob.iter().any(|o| *o)) && (may_raise_any(f) || may_raise_any(b))
}

/// Whether an instruction or terminator of `f` may raise
/// (`verify::may_raise`).
fn may_raise_any(f: &Function) -> bool {
    f.blocks.iter().any(|b| {
        matches!(b.term, Term::Raise(_)) || b.insts.iter().any(|i| crate::verify::may_raise(f, i))
    })
}

/// Whether a copy of `f` may hold, in a register of its own, a value whose
/// release the program sees (`observable_regs`, a `yield`'s result
/// counted): its registers are cleared at its return then, so that a
/// variable of the callee goes at the callee's end (docs/03 §4). A copy
/// that holds none, and is given none (`given_observable`), is not
/// cleared: the clear would release nothing a program can see, and it
/// keeps `sroa` from replacing the callee's objects (#2068).
///
/// An approximation that clears more copies than needed, as
/// `observable_regs` is one: it costs `sroa`, never a release.
fn holds_own(f: &Function, t: &Tables) -> bool {
    observable_regs(f, t, false, true).iter().any(|o| *o)
}

/// Whether the call gives the callee (its receiver, an argument, its
/// block) a value whose release the program may see: `held` is the
/// caller's `observable_regs`, its own parameters counted, and a
/// register it does not know (one an earlier copy added) counts. A
/// copy's parameters are registers of its own that hold a second
/// reference to what the caller gave, and one that several writers
/// define (`c ? a : b`) is not forwarded away: left uncleared it would
/// keep the value past the caller's release of its variable (docs/03 §4;
/// the first review of #2068).
fn given_observable(s: &Site, held: &[bool]) -> bool {
    (s.recv.iter())
        .chain(s.args.iter().flatten())
        .chain(s.block.iter())
        .any(|r| held.get(*r as usize).copied().unwrap_or(true))
}

/// Whether parameter `index` of `f` is a method's, declared of exactly
/// `Int`, `Float`, `Bool` or `Nil` (`RtParam::ty`, `rtworld::rt_kind`):
/// no value of those classes has a release a program sees. A block's
/// parameter has no entry and is not one, nor is any parameter of a
/// method generated with `keywords:` (`RtMethod::keyword_hash`), whose
/// one argument is the hash of the keywords given while its `params`
/// list the keywords. A `*rest` and a `**rest` are declared an `Array`
/// and a `Hash` and so are not either. The other parameters of a method
/// with a rest are what they are declared, positional before it and
/// keyword-only after it: a splat argument gives the rest only (#2071),
/// and a keyword binds by name.
fn scalar_param(f: &Function, t: &Tables, index: u32) -> bool {
    let FuncKind::Method(mid) = f.kind else {
        return false;
    };
    (t.methods.get(mid as usize))
        .filter(|m| !m.keyword_hash)
        .and_then(|m| m.params.get(index as usize))
        .is_some_and(|p| p.ty.is_some())
}

/// The registers of a copy of `f` that may hold a value whose release
/// the program sees, the copy's to release: one of an observable class
/// (`crate::observable`), or one nothing here types. An approximation in
/// that direction (#1247): an unknown counts as observable, and a
/// register is marked for every value it may ever hold. A register
/// defined by
/// - a construction, a call bound to a method (its declared result,
///   erased: `Object`, a type parameter's, is observable whenever any
///   class is), or a field read of a known class (the field's classes,
///   observable when unknown) takes that class's entry;
/// - a parameter or `self`, which in a copy are the caller's registers'
///   values, released by the caller (decided on #1247, (α); a
///   temporary moved in is #1943's exception), a constant (never a
///   value's last reference), a class object (the same), arithmetic
///   (`BinOp`: Int/Float only), comparisons, type tests, lengths,
///   interpolation and symbols (scalars) is not;
/// - the block parameter (`BlockParam`), the caller's block, released by
///   the caller as (α) has it for `self` and the arguments, is not;
/// - a read the checker typed so that releasing its value cannot be
///   observed (`plain` on an `ArrayIndex`, an `ArrayGetReg`, a `FrameGet` or a
///   `FieldGet`:
///   `Output::plain_reads`, `World::release_observable`) is not, whoever
///   holds its last reference and whoever writes the slot or field
///   later: no release of such a value runs code. The flag describes the
///   value the instruction reads, so it keeps its meaning in a copy (the
///   same read, registers renumbered) and in `demote`'s depth shift (the
///   same variable one frame nearer); a `FrameGet` demoted to a move, a
///   field read `cha` or `lift` makes, an `ArrayGet`, carry none;
/// - `ClearRegs` and `Release` write nil, and a `raise` never returns
///   (nothing is written to its `dst`): they add nothing to what the
///   register's other writers mark;
/// - `Move`/`Take` takes its source's (to a fixpoint);
/// - anything else is.
///
/// But for a copied block's parameters, which are `args` (the block's
/// `Arg`s: what the callee yields, `needs_handler`), and a `yield`'s
/// result, which is `yields`. With `args`, a method's parameter declared
/// of a scalar class is still not (`scalar_param`, #2070).
pub(crate) fn observable_regs(f: &Function, t: &Tables, args: bool, yields: bool) -> Vec<bool> {
    let obs = |c: ClassId| t.observable.get(c as usize).copied().unwrap_or(true);
    let method = |m: MethodId| t.methods.get(m as usize);
    let result = |m: MethodId| method(m).is_none_or(|m| obs(m.result));
    let mut out = vec![false; f.nregs as usize];
    let mut moves: Vec<(Reg, Reg)> = Vec::new();
    for blk in &f.blocks {
        for inst in &blk.insts {
            let (dst, o) = match inst {
                Inst::Move { dst, src } | Inst::Take { dst, src } => {
                    moves.push((*dst, *src));
                    continue;
                }
                Inst::Arg { dst, index } => (*dst, args && !scalar_param(f, t, *index)),
                Inst::Call {
                    dst,
                    kind: CallKind::Yield,
                    ..
                } => (*dst, yields),
                // (Never returns: nothing is written to its `dst`.)
                Inst::Call {
                    dst,
                    kind: CallKind::Raise,
                    ..
                } => (*dst, false),
                // (An element the checker types as released unobservably,
                // `Output::plain_reads`, #1247 (A).)
                Inst::ArrayIndex {
                    dst, plain: true, ..
                }
                | Inst::ArrayGetReg {
                    dst, plain: true, ..
                }
                | Inst::FrameGet {
                    dst, plain: true, ..
                }
                | Inst::FieldGet {
                    dst, plain: true, ..
                } => (*dst, false),
                Inst::SelfRef { dst }
                | Inst::BlockParam { dst }
                | Inst::LoadConst { dst, .. }
                | Inst::ClassRef { dst, .. }
                | Inst::BinOp { dst, .. }
                | Inst::HasArg { dst, .. }
                | Inst::Not { dst, .. }
                | Inst::IsNil { dst, .. }
                | Inst::IsArray { dst, .. }
                | Inst::IsHash { dst, .. }
                | Inst::IsObject { dst, .. }
                | Inst::Len { dst, .. }
                | Inst::ClassIsA { dst, .. }
                | Inst::ClassIs { dst, .. }
                | Inst::IsA { dst, .. }
                | Inst::Equal { dst, .. }
                | Inst::CaseEq { dst, .. }
                | Inst::Interpolate { dst, .. }
                | Inst::ToSym { dst, .. }
                | Inst::ArrayGetWord { dst, .. }
                | Inst::BytesIndex { dst, .. } => (*dst, false),
                Inst::Call { dst, kind, .. } => (
                    *dst,
                    match kind {
                        CallKind::Construct { class, .. } => obs(*class),
                        CallKind::Method(m) | CallKind::Function(m) | CallKind::Super(m) => {
                            result(*m)
                        }
                        _ => true,
                    },
                ),
                Inst::OwnedCall { dst, method: m, .. } => (*dst, result(*m)),
                Inst::FieldGet {
                    dst, index, class, ..
                }
                | Inst::FieldTake {
                    dst, index, class, ..
                } => (
                    *dst,
                    t.classes
                        .get(*class as usize)
                        .and_then(|c| c.fields.get(*index as usize))
                        .is_none_or(|fd| {
                            fd.classes.is_empty() || fd.classes.iter().any(|c| obs(*c))
                        }),
                ),
                // They write nil, which adds no value to what the
                // register's other writers mark (#1247).
                Inst::ClearRegs { .. } | Inst::Release { .. } => continue,
                other => {
                    for d in other.defs() {
                        out[d as usize] = true;
                    }
                    continue;
                }
            };
            if o {
                out[dst as usize] = true;
            }
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for (dst, src) in &moves {
            if out[*src as usize] && !out[*dst as usize] {
                out[*dst as usize] = true;
                changed = true;
            }
        }
    }
    out
}

/// Whether block `b` can be copied at each `yield` of callee `f`
/// (method `callee`): the module's doc.
fn block_inlinable(b: &Function, f: &Function, callee: MethodId) -> bool {
    let nparams = b.param_kinds.len();
    b.kind == FuncKind::Block
        && b.frame_size == 0
        && size(b) <= MAX_BLOCK_INSTS
        && size(f) + yield_calls(f).count() * size(b) <= MAX_WITH_BLOCKS
        && b.param_kinds.iter().all(|k| *k == RtParamKind::Positional)
        && yield_calls(f).all(|y| matches!(y, Inst::Call { args, .. } if args.len() == nparams))
        && b.blocks.iter().all(|blk| {
            blk.handler.is_none()
                && !matches!(blk.term, Term::Resume(_))
                && blk.insts.iter().all(|i| {
                    !matches!(
                        i,
                        Inst::MakeBlock { .. }
                            | Inst::BlockParam { .. }
                            | Inst::HasArg { .. }
                            | Inst::CatchException { .. }
                            | Inst::CatchAny { .. }
                            | Inst::FieldGetByName { .. }
                            | Inst::HashGetSym { .. }
                            | Inst::HashRest { .. }
                            | Inst::Call {
                                kind: CallKind::Yield | CallKind::Super(_),
                                ..
                            }
                    ) && !matches!(i, Inst::Call { kind: CallKind::Method(m), .. } if *m == callee)
                })
        })
}

/// The callee of a call that can be inlined: its function, receiver
/// register (`None` = the caller's `self`), argument registers and
/// destination.
struct Site {
    fid: FuncId,
    mid: MethodId,
    recv: Option<Reg>,
    /// The register each parameter is bound to, by its index (`Arg`'s),
    /// `None` for one the call leaves out: positional arguments first,
    /// then the keywords where `quarz_ir::keyword_slots` binds them, as
    /// the call's binding does (#1287).
    args: Vec<Option<Reg>>,
    dst: Reg,
    /// The block the call gives, for a callee that yields.
    block: Option<Reg>,
}

fn site(
    inst: &Inst,
    consts: &[Constant],
    eligible: &[bool],
    yields: &[bool],
    methods: &[RtMethod],
) -> Option<Site> {
    let Inst::Call {
        dst,
        kind: CallKind::Method(mid),
        recv,
        args,
        splat: false,
        kw,
        kw_splat: None,
        block,
        ..
    } = inst
    else {
        return None;
    };
    let m = methods.get(*mid as usize)?;
    let fid = m.func?;
    // (The block parameter, `&blk`, is none of the others: it comes after
    // them.)
    let n = m
        .params
        .iter()
        .take_while(|p| p.kind != RtParamKind::Block)
        .count();
    if m.params[n..].iter().any(|p| p.kind != RtParamKind::Block) {
        return None;
    }
    let bound = m.synth == RtSynth::None
        && !m.is_abstract
        && !m.keyword_hash
        && m.has_block == block.is_some()
        && m.native_key.is_none()
        && m.dispatch() == Dispatch::Static;
    let callee_ok = if block.is_some() { yields } else { eligible };
    if !bound || !callee_ok.get(fid as usize).copied().unwrap_or(false) {
        return None;
    }
    // The parameters the arguments bind, as the call binds them
    // (`keyword_slots`, `Interp::bind_params`'s rule): positional ones,
    // then keyword-only ones, each left out with a default (which the
    // body runs where `HasArg` says it was not given, #938), else `None`.
    let names: Vec<&str> = kw
        .iter()
        .map(|(sym, _)| match consts.get(*sym as usize) {
            Some(Constant::Symbol(name)) => Some(name.as_str()),
            _ => None,
        })
        .collect::<Option<_>>()?;
    let slots = quarz_ir::keyword_slots(&m.params[..n], args.len(), &names)?;
    let mut bound_to: Vec<Option<Reg>> = vec![None; n];
    for (i, r) in args.iter().enumerate() {
        bound_to[i] = Some(*r);
    }
    for (slot, (_, r)) in slots.iter().zip(kw) {
        bound_to[*slot] = Some(*r);
    }
    Some(Site {
        fid,
        mid: *mid,
        recv: *recv,
        args: bound_to,
        dst: *dst,
        block: *block,
    })
}

fn inline_into(
    g: &mut Function,
    orig: &[Function],
    eligible: &[bool],
    yields: &[bool],
    own: &[bool],
    tables: &Tables,
    ends: bool,
) {
    // What the caller's registers may hold, for `given_observable`.
    let held = observable_regs(g, tables, true, true);
    let methods = tables.methods;
    // What a copied block's `return` releases of the caller (#2114).
    // (A method's or a block's: a returning block is copied into no
    // other kind, the `literal` condition below.)
    let returns = if matches!(g.kind, FuncKind::Method(_) | FuncKind::Block) {
        return_releases(g, orig)
    } else {
        HashMap::default()
    };
    // Where that would still leave a value held with no `Release`
    // (#2142).
    let held_at_return = held_at_returns(g, &returns, tables);
    let blocks = std::mem::take(&mut g.blocks);
    // The blocks reading each register: a literal block's register read
    // after its call must be written first in the call's block, or be
    // read nowhere else (`dead_after`).
    let mut read_in: HashMap<Reg, Vec<usize>> = HashMap::default();
    for (bi, b) in blocks.iter().enumerate() {
        let mut regs: Vec<Reg> = b.insts.iter().flat_map(|i| i.uses()).collect();
        regs.extend(b.term.uses());
        for r in regs {
            let at = read_in.entry(r).or_default();
            if at.last() != Some(&bi) {
                at.push(bi);
            }
        }
    }
    let caller_is_method = matches!(g.kind, FuncKind::Method(_));
    let caller_is_block = g.kind == FuncKind::Block;
    let n = blocks.len();
    let mut out: Vec<Block> = vec![Block::default(); n];
    let mut extra: Vec<Option<Block>> = Vec::new();
    let mut origins: HashMap<(FuncId, u32, u32), u32> = HashMap::default();
    for (bi, blk) in blocks.into_iter().enumerate() {
        let handler = blk.handler;
        let mut cur = Block {
            handler,
            ..Default::default()
        };
        let mut cur_id = bi;
        // The literal blocks made in `cur` so far, by register: the
        // `MakeBlock`'s index in `cur.insts`, the block's function, and its
        // index in the original block.
        let mut made: HashMap<Reg, (usize, FuncId, usize)> = HashMap::default();
        let lines = blk.lines;
        let insts = blk.insts;
        for (i, inst) in insts.iter().cloned().enumerate() {
            let line = lines[i];
            let keep =
                |cur: &mut Block, made: &mut HashMap<Reg, (usize, FuncId, usize)>, inst: Inst| {
                    // (Read or written again: no longer this call's alone.)
                    for r in inst.uses().into_iter().chain(inst.defs()) {
                        made.remove(&r);
                    }
                    if let Inst::MakeBlock {
                        dst,
                        func,
                        destructure: None,
                        is_lambda: false,
                    } = &inst
                    {
                        made.insert(*dst, (cur.insts.len(), *func, i));
                    }
                    cur.insts.push(inst);
                    cur.lines.push(line);
                };
            let Some(s) = site(&inst, &g.consts, eligible, yields, methods) else {
                keep(&mut cur, &mut made, inst);
                continue;
            };
            let f = &orig[s.fid as usize];
            let clear_copy = own[s.fid as usize] || (ends && given_observable(&s, &held));
            // A literal block, made here and read by this call alone, which
            // can be copied at the callee's `yield`s (the module's doc).
            let literal = match s.block {
                None => None,
                Some(br) => match made.get(&br).copied() {
                    Some((at, bf, made_at))
                        if read_only_by(
                            br,
                            &insts[..made_at],
                            &insts[i + 1..],
                            &blk.term,
                            &read_in,
                            bi,
                        ) && block_inlinable(&orig[bf as usize], f, s.mid)
                            && (!returns_out(&orig[bf as usize])
                                || caller_is_block
                                || (caller_is_method && handler.is_none()))
                            // (A callee's `ensure` runs on no jump out.)
                            && !(yield_under_ensure(f)
                                && (breaks_out(&orig[bf as usize])
                                    || returns_out(&orig[bf as usize])))
                            // (A callee that forwards it makes its closure
                            // on that path, #1278: a `break` out of it would
                            // come back through the forwarded call, where
                            // nothing of the inlined copy catches it.)
                            && !(forward_of(f, &block_param_regs(f)).is_some()
                                && breaks_out(&orig[bf as usize]))
                            && !out_of_order(
                                f,
                                Some(&orig[bf as usize]),
                                handler.is_some(),
                                tables,
                            )
                            // (A value the rewrite of the jump would
                            // leave held with no `Release`, #2142.)
                            && !(returns_out(&orig[bf as usize]) && held_at_return[&(bi, i)]) =>
                    {
                        Some((br, at, bf))
                    }
                    _ => {
                        keep(&mut cur, &mut made, inst);
                        continue;
                    }
                },
            };
            if literal.is_none() && out_of_order(f, None, handler.is_some(), tables) {
                keep(&mut cur, &mut made, inst);
                continue;
            }
            // (A call leaving parameters out is inlined only when the
            // callee binds them as the lowering does, `defaults_shape`.)
            let given: Vec<bool> = s.args.iter().map(Option::is_some).collect();
            if !defaults_shape(f, &given) {
                debug_assert!(
                    false,
                    "`{}` binds a defaulted parameter in another shape than the lowering's: the inliner's mapping of `HasArg` would not hold (#938)",
                    f.name
                );
                keep(&mut cur, &mut made, inst);
                continue;
            }
            // The block is copied at the `yield`s: its closure is not made.
            if let Some((br, at, _)) = literal {
                let nil = const_index(g, &Constant::Nil);
                cur.insts[at] = Inst::LoadConst { dst: br, idx: nil };
            }
            let base_reg = g.nregs;
            g.nregs += f.nregs;
            // (The copy's scopes end before the caller's around it.)
            g.scopes.splice(0..0, scope::of_copy(f, base_reg));
            let cont_id = n + extra.len();
            extra.push(None);
            let base_blk = n + extra.len();
            // A `yield`'s block copy and the rest of its callee block go
            // after the callee's blocks (`later`), which keep their places.
            let later_base = base_blk + f.blocks.len();
            let mut later: Vec<Option<Block>> = Vec::new();
            let const_map: Vec<u32> = f.consts.iter().map(|c| const_index(g, c)).collect();
            // (`HasArg`'s answers here, below.)
            let has = [
                const_index(g, &Constant::Bool(false)),
                const_index(g, &Constant::Bool(true)),
            ];
            // The callee's registers start as nil, as in a fresh
            // activation (and a previous pass through this code leaves
            // nothing behind).
            cur.insts.push(Inst::ClearRegs {
                from: base_reg,
                to: base_reg + f.nregs,
            });
            cur.lines.push(line);
            // The callee's forward of its block (#1278): with a literal
            // block, that block's closure is made there, right before the
            // forwarded call, in the caller's context as the call site's
            // `MakeBlock` would have made it (its frame, `self` and method
            // block are the caller's), and only on that path: at most once
            // per run, `forward_of` being in no loop.
            let fwd = literal.and(forward_of(f, &block_param_regs(f)));
            for (cbi, cb) in f.blocks.iter().enumerate() {
                // A line of the callee becomes an origin entry here; a line
                // the callee itself inlined (flagged) becomes a chain of them.
                let term_line = map_line(g, &mut origins, f, s.fid, cb.term_line, line);
                // Its own handler, renumbered, else the call site's.
                let ch = cb
                    .handler
                    .map(|h| Handler {
                        block: base_blk as BlockId + h.block,
                        kind: h.kind,
                    })
                    .or(handler);
                let mut nb = Block {
                    handler: ch,
                    term_line,
                    ..Default::default()
                };
                // A block reading a parameter the call leaves out is the
                // one a `HasArg` of it guards, which is false here (below):
                // it never runs, and is `Unreachable` (an internal error
                // if it ever did, rather than a nil read as the argument).
                if cb
                    .insts
                    .iter()
                    .any(|ci| matches!(ci, Inst::Arg { index, .. } if !given[*index as usize]))
                {
                    nb.term = Term::Unreachable;
                    extra.push(Some(nb));
                    continue;
                }
                // Where `nb` goes: the callee block's own place (`None`),
                // or a continuation after a `yield` (`later[k]`).
                let mut slot: Option<usize> = None;
                for (k, ci) in cb.insts.iter().enumerate() {
                    let l = map_line(g, &mut origins, f, s.fid, cb.lines[k], line);
                    if let (
                        Some((_, _, bf)),
                        Inst::Call {
                            kind: CallKind::Yield,
                            dst: ydst,
                            args: yargs,
                            ..
                        },
                    ) = (literal, ci)
                    {
                        let b = &orig[bf as usize];
                        let bb = g.nregs;
                        g.nregs += b.nregs;
                        // (And the block's before the callee's.)
                        g.scopes.splice(0..0, scope::of_copy(b, bb));
                        let bconsts: Vec<u32> =
                            b.consts.iter().map(|c| const_index(g, c)).collect();
                        // The `yield`'s continuation, then the block's body.
                        let ycont = later.len();
                        later.push(None);
                        let ycont_id = (later_base + ycont) as BlockId;
                        let bentry = (later_base + later.len()) as BlockId;
                        // The block's registers start as nil, as in its
                        // own activation.
                        nb.insts.push(Inst::ClearRegs {
                            from: bb,
                            to: bb + b.nregs,
                        });
                        nb.lines.push(l);
                        nb.term = Term::Jump(bentry);
                        nb.term_line = l;
                        place(&mut extra, &mut later, slot, nb);
                        for bblk in &b.blocks {
                            let bterm_line = map_line(g, &mut origins, b, bf, bblk.term_line, l);
                            // The handler of the callee block the `yield`
                            // is in.
                            let mut nb2 = Block {
                                handler: ch,
                                term_line: bterm_line,
                                ..Default::default()
                            };
                            for (q, bi) in bblk.insts.iter().enumerate() {
                                let copied = match bi {
                                    // (One parameter per argument:
                                    // `block_inlinable`.)
                                    Inst::Arg { dst, index } => Inst::Move {
                                        dst: bb + dst,
                                        src: base_reg + yargs[*index as usize],
                                    },
                                    // The caller's `self`, method block and
                                    // frame are the block's (the module's
                                    // doc): kept as they are.
                                    other => {
                                        rewrite_with(other, &|x| bb + x, &|c| bconsts[c as usize])
                                    }
                                };
                                nb2.insts.push(copied);
                                let bl = map_line(g, &mut origins, b, bf, bblk.lines[q], l);
                                nb2.lines.push(bl);
                            }
                            nb2.term = match &bblk.term {
                                // The block's value (`next v` too): the
                                // `yield`'s.
                                Term::Return(r) => {
                                    nb2.insts.push(Inst::Move {
                                        dst: base_reg + ydst,
                                        src: bb + r,
                                    });
                                    nb2.lines.push(bterm_line);
                                    nb2.insts.push(Inst::ClearRegs {
                                        from: bb,
                                        to: bb + b.nregs,
                                    });
                                    nb2.lines.push(bterm_line);

                                    Term::Jump(ycont_id)
                                }
                                // `break v`: the call's value.
                                Term::BreakOut(r) => {
                                    nb2.insts.push(Inst::Move {
                                        dst: s.dst,
                                        src: bb + r,
                                    });
                                    nb2.lines.push(bterm_line);
                                    nb2.insts.push(Inst::ClearRegs {
                                        from: bb,
                                        to: bb + b.nregs,
                                    });
                                    nb2.lines.push(bterm_line);
                                    // (Before the clear of the callee's
                                    // range, for copy propagation to
                                    // move each to the caller's
                                    // register with the parameter, as
                                    // it does the callee's own, #2102.)
                                    for v in jump_releases(f) {
                                        nb2.insts.push(Inst::Release { src: base_reg + v });
                                        nb2.lines.push(bterm_line);
                                    }
                                    nb2.insts.push(Inst::ClearRegs {
                                        from: base_reg,
                                        to: base_reg + f.nregs,
                                    });
                                    nb2.lines.push(bterm_line);

                                    Term::Jump(cont_id as BlockId)
                                }
                                // `return v` from the block's own method:
                                // the caller's, when the caller is it.
                                // (A method caller here has no handler at
                                // the call: the condition above.) The
                                // block's activation ends first, then the
                                // callee's, as `break v`'s do, before the
                                // caller's own registers go at its exit
                                // (#1944): the value waits in the call's
                                // register, outside both ranges.
                                // (The caller's variables are released
                                // before the three: the order among
                                // what one flow releases is not
                                // specified, #2060.)
                                Term::ReturnOut(r) => {
                                    // The caller's variables, as its
                                    // other exits release them (#2114;
                                    // a block's too, whose own exits the
                                    // `return` out skips as a method's
                                    // are, #2117): before the move, as
                                    // the call's register may be one of
                                    // them. Not under a handler of a
                                    // block caller: an `ensure` runs on
                                    // the way out and may read them (a
                                    // `rescue` alone is passed):
                                    // there the handler's own paths
                                    // reach the `Release`s of what
                                    // the lowering made, and
                                    // `held_at_returns` kept the call
                                    // where anything watched is held
                                    // (the module doc).
                                    if caller_is_method || (caller_is_block && handler.is_none()) {
                                        for &src in &returns[&(bi, i)] {
                                            nb2.insts.push(Inst::Release { src });
                                            nb2.lines.push(bterm_line);
                                        }
                                    }
                                    nb2.insts.push(Inst::Move {
                                        dst: s.dst,
                                        src: bb + r,
                                    });
                                    nb2.lines.push(bterm_line);
                                    nb2.insts.push(Inst::ClearRegs {
                                        from: bb,
                                        to: bb + b.nregs,
                                    });
                                    nb2.lines.push(bterm_line);
                                    // What the callee releases, as
                                    // at a `break` (#2102): its own
                                    // `Release`s are after the
                                    // `yield`, which this exit never
                                    // reaches, and a clear is no read
                                    // (the invariant in `regshare`'s
                                    // module doc, #2117).
                                    for v in jump_releases(f) {
                                        nb2.insts.push(Inst::Release { src: base_reg + v });
                                        nb2.lines.push(bterm_line);
                                    }
                                    nb2.insts.push(Inst::ClearRegs {
                                        from: base_reg,
                                        to: base_reg + f.nregs,
                                    });
                                    nb2.lines.push(bterm_line);
                                    let v = s.dst;
                                    if caller_is_method {
                                        Term::Return(v)
                                    } else {
                                        Term::ReturnOut(v)
                                    }
                                }
                                Term::Jump(t) => Term::Jump(bentry + t),
                                Term::Branch { cond, then, els } => Term::Branch {
                                    cond: bb + cond,
                                    then: bentry + then,
                                    els: bentry + els,
                                },
                                Term::Raise(r) => Term::Raise(bb + r),
                                Term::Unreachable => Term::Unreachable,
                                Term::Resume(_) => unreachable!("refused by `block_inlinable`"),
                            };
                            later.push(Some(nb2));
                        }
                        nb = Block {
                            handler: ch,
                            term_line,
                            ..Default::default()
                        };
                        slot = Some(ycont);
                        continue;
                    }
                    if let (
                        Some((cfb, cfi)),
                        Some((_, _, bf)),
                        Inst::Call {
                            block: Some(fr), ..
                        },
                    ) = (fwd, literal, ci)
                    {
                        if (cfb, cfi) == (cbi, k) {
                            // (The call site's own `MakeBlock` had these
                            // fields: a literal block is one `made`
                            // records, `destructure: None` and
                            // `is_lambda: false` alone; a block that
                            // destructures, `{ |a, b| … }` given one
                            // tuple, keeps its call.)
                            nb.insts.push(Inst::MakeBlock {
                                dst: base_reg + fr,
                                func: bf,
                                destructure: None,
                                is_lambda: false,
                            });
                            nb.lines.push(l);
                        }
                    }
                    let mut copied = match ci {
                        // (A block reading one not given is `Unreachable`,
                        // above.)
                        Inst::Arg { dst, index } => Inst::Move {
                            dst: base_reg + dst,
                            src: s.args[*index as usize].expect("a parameter the call gives"),
                        },
                        // Whether the call gave parameter `index`, as the
                        // binding records it (`Activation::has_arg` on its
                        // mask, #938): by position or by keyword. No
                        // `HasArg` is left in the copy, which would read
                        // the caller's mask.
                        Inst::HasArg { dst, index } => Inst::LoadConst {
                            dst: base_reg + dst,
                            idx: has
                                [usize::from(given.get(*index as usize).copied().unwrap_or(false))],
                        },
                        // The callee's block, which is not made: its
                        // parameter (read by its `Release` alone) is nil.
                        Inst::BlockParam { dst } if literal.is_some() => Inst::LoadConst {
                            dst: base_reg + dst,
                            idx: const_index(g, &Constant::Nil),
                        },
                        Inst::SelfRef { dst } => match s.recv {
                            Some(r) => Inst::Move {
                                dst: base_reg + dst,
                                src: r,
                            },
                            None => Inst::SelfRef {
                                dst: base_reg + dst,
                            },
                        },
                        other => {
                            let mut copied = rewrite(other, base_reg, &const_map);
                            // An implicit-self call in the callee is a
                            // call on the receiver here (a function's too:
                            // it ignores it, but holds it to the call's end,
                            // as the callee's activation would).
                            if let (
                                Some(r),
                                Inst::Call {
                                    kind:
                                        CallKind::Method(_)
                                        | CallKind::Missing(_)
                                        | CallKind::Refused(_)
                                        | CallKind::Dead(_)
                                        | CallKind::Function(_),
                                    recv: recv @ None,
                                    ..
                                },
                            ) = (s.recv, &mut copied)
                            {
                                *recv = Some(r);
                            }
                            copied
                        }
                    };
                    // The forward, given the closure just made, is the call
                    // the caller would have written with the literal block
                    // (`body(&)` inlined is `body { … }` at the call site):
                    // its own block (`own_block`, #1237). That equivalence
                    // has one premise, that the block has no `break`, the
                    // one construct whose meaning depends on the call it is
                    // written at (a non-local `return` and `next` mean the
                    // same in both programs). It is decided here, by
                    // `breaks_out` on the block's own blocks, which is
                    // complete: the block makes no block of its own
                    // (`block_inlinable`), so every `break` aimed at its call
                    // is one of its own terminators. The call site refused a
                    // block that breaks (above). What the equivalent program
                    // allows downstream follows: a later pass may inline the
                    // forwarded callee with this block, and compiled code may
                    // make it on the stack for a native that keeps none
                    // (#1275), both as for a call written so.
                    if let (Some((cfb, cfi)), Some((_, _, bf)), Inst::Call { own_block, .. }) =
                        (fwd, literal, &mut copied)
                    {
                        if (cfb, cfi) == (cbi, k) {
                            assert!(
                                !breaks_out(&orig[bf as usize]),
                                "a forwarded literal block that breaks (#1278)"
                            );
                            *own_block = true;
                        }
                    }
                    // (The copy reads no activation's argument mask.)
                    assert!(
                        !matches!(copied, Inst::HasArg { .. }),
                        "a `HasArg` left in an inlined copy of `{}`",
                        f.name
                    );
                    nb.insts.push(copied);
                    nb.lines.push(l);
                }
                nb.term = match &cb.term {
                    Term::Return(r) => {
                        nb.insts.push(Inst::Move {
                            dst: s.dst,
                            src: base_reg + r,
                        });
                        nb.lines.push(term_line);
                        // What the callee's registers hold goes at its
                        // return (a variable of its own, a temporary,
                        // finalized there), where they may hold a value
                        // of its own whose release is observed, or a
                        // second reference to one the caller gave.
                        if clear_copy {
                            nb.insts.push(Inst::ClearRegs {
                                from: base_reg,
                                to: base_reg + f.nregs,
                            });
                            nb.lines.push(term_line);
                        }
                        Term::Jump(cont_id as BlockId)
                    }
                    Term::Jump(t) => Term::Jump(base_blk as BlockId + t),
                    Term::Branch { cond, then, els } => Term::Branch {
                        cond: base_reg + cond,
                        then: base_blk as BlockId + then,
                        els: base_blk as BlockId + els,
                    },
                    Term::Raise(r) => Term::Raise(base_reg + r),
                    // A handler's end, going on to the next handler: the
                    // renumbered ones, then the call site's.
                    Term::Resume(r) => Term::Resume(base_reg + r),
                    Term::Unreachable => Term::Unreachable,
                    Term::BreakOut(_) | Term::ReturnOut(_) => unreachable!(),
                };
                place(&mut extra, &mut later, slot, nb);
            }
            extra.extend(
                later
                    .into_iter()
                    .map(|b| Some(b.expect("continuation filled"))),
            );
            cur.term = Term::Jump(base_blk as BlockId);
            cur.term_line = line;
            store(&mut out, &mut extra, cur_id, cur);
            cur = Block {
                handler,
                ..Default::default()
            };
            cur_id = cont_id;
            made.clear();
        }
        cur.term = blk.term;
        cur.term_line = blk.term_line;
        store(&mut out, &mut extra, cur_id, cur);
    }
    out.extend(extra.into_iter().map(|b| b.expect("block filled")));
    g.blocks = out;
}

/// Whether a literal block's register `r`, written by the `MakeBlock`
/// that `before` (the block's instructions before it) leads up to, is
/// read by its call alone: by nothing between the two (`made` drops it
/// at any read), and by nothing after the call (`after`, then the
/// block's terminator): the block's next mention of `r` writes it
/// without reading it, or nothing in the block reads it (before the
/// `MakeBlock` either, where a loop's back edge would bring the previous
/// pass's closure) and no other block does.
fn read_only_by(
    r: Reg,
    before: &[Inst],
    after: &[Inst],
    term: &Term,
    read_in: &HashMap<Reg, Vec<usize>>,
    bi: usize,
) -> bool {
    for inst in after {
        if inst.uses().contains(&r) {
            return false;
        }
        if inst.defs().contains(&r) {
            return true;
        }
    }
    term.uses() != Some(r)
        && before.iter().all(|inst| !inst.uses().contains(&r))
        && read_in.get(&r).is_none_or(|at| at.iter().all(|b| *b == bi))
}

/// Whether a flow leaving one of callee `f`'s `yield`s (a `break` or
/// `return` out of the block) would run an `Ensure` of the callee on its
/// way: `flow_handler`, the rule the runtime's unwinding follows. (A
/// `rescue` alone is no such handler: the lowering's own `Ensure`s sit
/// around a `rescue`'s clause, not around its body.)
fn yield_under_ensure(f: &Function) -> bool {
    f.blocks.iter().any(|b| {
        b.insts.iter().any(|i| {
            matches!(
                i,
                Inst::Call {
                    kind: CallKind::Yield,
                    ..
                }
            )
        }) && flow_handler(&f.blocks, b).is_some()
    })
}

/// Whether block `b` breaks out of its call (`break` in it).
fn breaks_out(b: &Function) -> bool {
    b.blocks
        .iter()
        .any(|blk| matches!(blk.term, Term::BreakOut(_)))
}

/// Whether block `b` returns from its method (`return` in it).
fn returns_out(b: &Function) -> bool {
    b.blocks
        .iter()
        .any(|blk| matches!(blk.term, Term::ReturnOut(_)))
}

/// A copied callee block `b` in its place: the callee block's own
/// (`slot` `None`, next in `extra`), or a continuation after a `yield`
/// (`later[k]`).
fn place(
    extra: &mut Vec<Option<Block>>,
    later: &mut [Option<Block>],
    slot: Option<usize>,
    b: Block,
) {
    match slot {
        None => extra.push(Some(b)),
        Some(k) => later[k] = Some(b),
    }
}

fn map_line(
    g: &mut Function,
    origins: &mut HashMap<(FuncId, u32, u32), u32>,
    f: &Function,
    fid: FuncId,
    l: u32,
    call_line: u32,
) -> u32 {
    let (callee, line, call_line) = if l & INLINE_LINE_FLAG != 0 {
        let o = f.inlined[(l & !INLINE_LINE_FLAG) as usize];
        let outer = map_line(g, origins, f, fid, o.call_line, call_line);
        (o.callee, o.line, outer)
    } else {
        (fid, l, call_line)
    };
    let key = (callee, line, call_line);
    if let Some(idx) = origins.get(&key) {
        return INLINE_LINE_FLAG | idx;
    }
    let idx = g.inlined.len() as u32;
    g.inlined.push(InlineOrigin {
        callee,
        line,
        call_line,
    });
    origins.insert(key, idx);
    INLINE_LINE_FLAG | idx
}

fn store(out: &mut [Block], extra: &mut [Option<Block>], id: usize, b: Block) {
    if id < out.len() {
        out[id] = b;
    } else {
        extra[id - out.len()] = Some(b);
    }
}

/// Whether `f`, called with the parameters `given` marks (by position
/// or by keyword, #1287), binds the ones the call leaves out as the
/// lowering does (`FnBuilder`'s parameter binding: `HasArg` → `Branch` →
/// the given block reading the `Arg` and storing it, the missing block
/// running the default): every block that reads the `Arg` of one not
/// given holds only that
/// binding (the `Arg`, the moves and the release of storing it, then a
/// `Jump`) and is entered only by the `then` edge of a `Branch` on the
/// `HasArg` of the same index in its one predecessor. Then a constant
/// `HasArg` (false) makes that block dead, and `inline_into` may leave it
/// `Unreachable`. The mapping's own precondition, checked where the site
/// is chosen, not a rule of the language (#938).
fn defaults_shape(f: &Function, given: &[bool]) -> bool {
    for (b, blk) in f.blocks.iter().enumerate() {
        let Some(index) = blk.insts.iter().find_map(|i| match i {
            Inst::Arg { index, .. } if !given.get(*index as usize).copied().unwrap_or(false) => {
                Some(*index)
            }
            _ => None,
        }) else {
            continue;
        };
        let only_binding = blk.insts.iter().all(|i| match i {
            Inst::Arg { index: k, .. } => *k == index,
            Inst::Move { .. } | Inst::Release { .. } => true,
            _ => false,
        }) && matches!(blk.term, Term::Jump(_));
        if !only_binding {
            return false;
        }
        let preds: Vec<&Block> = f
            .blocks
            .iter()
            // (The IR's own edges, a handler's included: `live::successors`.)
            .filter(|p| quarz_ir::live::successors(p).contains(&(b as BlockId)))
            .collect();
        let [p] = preds.as_slice() else {
            return false;
        };
        let Term::Branch { cond, then, els } = &p.term else {
            return false;
        };
        if *then != b as BlockId || *els == b as BlockId {
            return false;
        }
        // The last definition of the condition in the predecessor.
        let def = p.insts.iter().rev().find(|i| i.defs().contains(cond));
        if !matches!(def, Some(Inst::HasArg { index: k, .. }) if *k == index) {
            return false;
        }
    }
    true
}

fn const_index(g: &mut Function, c: &Constant) -> u32 {
    if let Some(i) = g.consts.iter().position(|x| x == c) {
        return i as u32;
    }
    g.consts.push(c.clone());
    (g.consts.len() - 1) as u32
}

/// `inst` with its registers moved up by `base` and its constant indices
/// mapped through `consts`.
fn rewrite(inst: &Inst, base: Reg, consts: &[u32]) -> Inst {
    let mut inst = rewrite_with(inst, &|x| base + x, &|c| consts[c as usize]);
    // (The callee's `self` is not the caller's.)
    if let Inst::Call { on_self, .. } = &mut inst {
        *on_self = false;
    }
    inst
}

/// `inst` with its registers mapped through `reg` and its constant
/// indices through `cst` (`ClearRegs` maps its bounds, so `reg` must
/// keep ranges: an offset does).
pub(crate) fn rewrite_with(
    inst: &Inst,
    reg: &dyn Fn(Reg) -> Reg,
    cst: &dyn Fn(u32) -> u32,
) -> Inst {
    let r = |x: &Reg| reg(*x);
    let rs = |xs: &[Reg]| xs.iter().map(|x| reg(*x)).collect::<Vec<_>>();
    let kw = |xs: &[(u32, Reg)]| {
        xs.iter()
            .map(|(k, v)| (cst(*k), reg(*v)))
            .collect::<Vec<_>>()
    };
    match inst {
        Inst::LoadConst { dst, idx } => Inst::LoadConst {
            dst: r(dst),
            idx: cst(*idx),
        },
        Inst::Move { dst, src } => Inst::Move {
            dst: r(dst),
            src: r(src),
        },
        Inst::Take { dst, src } => Inst::Take {
            dst: r(dst),
            src: r(src),
        },
        Inst::Release { src } => Inst::Release { src: r(src) },
        Inst::SelfRef { dst } => Inst::SelfRef { dst: r(dst) },
        Inst::Arg { dst, index } => Inst::Arg {
            dst: r(dst),
            index: *index,
        },
        Inst::HasArg { dst, index } => Inst::HasArg {
            dst: r(dst),
            index: *index,
        },
        Inst::BlockParam { dst } => Inst::BlockParam { dst: r(dst) },
        Inst::FrameGet {
            dst,
            depth,
            slot,
            plain,
        } => Inst::FrameGet {
            dst: r(dst),
            depth: *depth,
            slot: *slot,
            plain: *plain,
        },
        Inst::FrameSet { depth, slot, src } => Inst::FrameSet {
            depth: *depth,
            slot: *slot,
            src: r(src),
        },
        Inst::FieldGet {
            dst,
            obj,
            index,
            class,
            plain,
        } => Inst::FieldGet {
            dst: r(dst),
            obj: r(obj),
            index: *index,
            class: *class,
            plain: *plain,
        },
        // (Made after inlining, `live::take_dying_fields`: a callee
        // inlined never holds one.)
        Inst::FieldTake { .. } => unreachable!("a FieldTake before inlining"),
        Inst::FieldSet {
            obj,
            index,
            src,
            class,
        } => Inst::FieldSet {
            obj: r(obj),
            index: *index,
            src: r(src),
            class: *class,
        },
        Inst::FieldGetByName {
            dst,
            found,
            obj,
            name,
        } => Inst::FieldGetByName {
            dst: r(dst),
            found: r(found),
            obj: r(obj),
            name: cst(*name),
        },
        Inst::ConstGet { dst, id } => Inst::ConstGet {
            dst: r(dst),
            id: *id,
        },
        Inst::ClassRef { dst, class } => Inst::ClassRef {
            dst: r(dst),
            class: *class,
        },
        Inst::VariantSingleton { dst, class } => Inst::VariantSingleton {
            dst: r(dst),
            class: *class,
        },
        Inst::Call {
            dst,
            kind,
            recv,
            args,
            splat,
            kw: kws,
            kw_splat,
            block,
            own_block,
            moved,
            kw_moved,
            recv_classes,
            recv_class_objects,
            on_self,
        } => Inst::Call {
            dst: r(dst),
            kind: kind.clone(),
            recv: recv.as_ref().map(r),
            args: rs(args),
            splat: *splat,
            kw: kw(kws),
            kw_splat: kw_splat.as_ref().map(r),
            block: block.as_ref().map(r),
            // (The callee's own block is copied with it.)
            own_block: *own_block,
            moved: *moved,
            kw_moved: *kw_moved,
            recv_classes: recv_classes.clone(),
            recv_class_objects: recv_class_objects.clone(),
            on_self: *on_self,
        },
        Inst::OwnedCall {
            dst,
            method,
            recv,
            args,
            kw: kws,
            unused,
            moved,
            kw_moved,
        } => Inst::OwnedCall {
            unused: *unused,
            moved: *moved,
            kw_moved: *kw_moved,
            dst: r(dst),
            method: *method,
            recv: match recv {
                VarLoc::Reg(x) => VarLoc::Reg(r(x)),
                VarLoc::Frame { depth, slot } => VarLoc::Frame {
                    depth: *depth,
                    slot: *slot,
                },
                VarLoc::Field { obj, index } => VarLoc::Field {
                    obj: r(obj),
                    index: *index,
                },
            },
            args: rs(args),
            kw: kw(kws),
        },
        Inst::IsNil { dst, src } => Inst::IsNil {
            dst: r(dst),
            src: r(src),
        },
        Inst::BinOp {
            dst,
            op,
            lhs,
            rhs,
            method,
        } => Inst::BinOp {
            dst: r(dst),
            op: *op,
            lhs: r(lhs),
            rhs: r(rhs),
            method: *method,
        },
        Inst::Not { dst, src } => Inst::Not {
            dst: r(dst),
            src: r(src),
        },
        Inst::CaseEq {
            dst,
            pattern,
            value,
        } => Inst::CaseEq {
            dst: r(dst),
            pattern: r(pattern),
            value: r(value),
        },
        Inst::Equal { dst, a, b } => Inst::Equal {
            dst: r(dst),
            a: r(a),
            b: r(b),
        },
        Inst::ClassIs { dst, src, class } => Inst::ClassIs {
            dst: r(dst),
            src: r(src),
            class: *class,
        },
        Inst::ClassIsA { dst, src, class } => Inst::ClassIsA {
            dst: r(dst),
            src: r(src),
            class: *class,
        },
        Inst::IsA { dst, src, ty } => Inst::IsA {
            dst: r(dst),
            src: r(src),
            ty: ty.clone(),
        },
        Inst::As {
            dst,
            src,
            ty,
            optional,
            name,
        } => Inst::As {
            dst: r(dst),
            src: r(src),
            ty: ty.clone(),
            optional: *optional,
            name: name.clone(),
        },
        Inst::MakeBlock {
            dst,
            func,
            destructure,
            is_lambda,
        } => Inst::MakeBlock {
            dst: r(dst),
            func: *func,
            destructure: *destructure,
            is_lambda: *is_lambda,
        },
        Inst::MethodRef {
            dst,
            recv,
            name,
            method,
        } => Inst::MethodRef {
            dst: r(dst),
            recv: r(recv),
            name: cst(*name),
            method: *method,
        },
        Inst::SymbolProc {
            dst,
            name,
            method,
            discard,
            among,
        } => Inst::SymbolProc {
            dst: r(dst),
            name: cst(*name),
            method: *method,
            discard: *discard,
            among: among.clone(),
        },
        Inst::MakeArray { dst, items } => Inst::MakeArray {
            dst: r(dst),
            items: items
                .iter()
                .map(|i| ArrayItem {
                    reg: r(&i.reg),
                    splat: i.splat,
                })
                .collect(),
        },
        Inst::MakeHash { dst, items } => Inst::MakeHash {
            dst: r(dst),
            items: items
                .iter()
                .map(|i| match i {
                    HashItem::Pair(k, v) => HashItem::Pair(r(k), r(v)),
                    HashItem::Splat(x) => HashItem::Splat(r(x)),
                })
                .collect(),
        },
        Inst::MakeRange {
            dst,
            lo,
            hi,
            exclusive,
        } => Inst::MakeRange {
            dst: r(dst),
            lo: lo.as_ref().map(r),
            hi: hi.as_ref().map(r),
            exclusive: *exclusive,
        },
        Inst::MakeRegexp { dst, source, flags } => Inst::MakeRegexp {
            dst: r(dst),
            source: r(source),
            flags: flags.clone(),
        },
        Inst::Interpolate { dst, parts, into } => Inst::Interpolate {
            dst: r(dst),
            into: into.map(|b| r(&b)),
            parts: parts
                .iter()
                .map(|p| match p {
                    StrPiece::Lit(i) => StrPiece::Lit(cst(*i)),
                    StrPiece::Val(x) => StrPiece::Val(r(x)),
                })
                .collect(),
        },
        Inst::ToSym { dst, src } => Inst::ToSym {
            dst: r(dst),
            src: r(src),
        },
        Inst::IsArray { dst, src } => Inst::IsArray {
            dst: r(dst),
            src: r(src),
        },
        Inst::IsHash { dst, src } => Inst::IsHash {
            dst: r(dst),
            src: r(src),
        },
        Inst::IsObject { dst, src } => Inst::IsObject {
            dst: r(dst),
            src: r(src),
        },
        Inst::ToArray { dst, src } => Inst::ToArray {
            dst: r(dst),
            src: r(src),
        },
        Inst::Len { dst, src } => Inst::Len {
            dst: r(dst),
            src: r(src),
        },
        Inst::ArrayGet { dst, arr, index } => Inst::ArrayGet {
            dst: r(dst),
            arr: r(arr),
            index: *index,
        },
        Inst::ArraySlice {
            dst,
            arr,
            from,
            drop_last,
        } => Inst::ArraySlice {
            dst: r(dst),
            arr: r(arr),
            from: *from,
            drop_last: *drop_last,
        },
        Inst::ArrayGetReg {
            dst,
            arr,
            index,
            borrow,
            objects,
            plain,
        } => Inst::ArrayGetReg {
            dst: r(dst),
            arr: r(arr),
            index: r(index),
            borrow: *borrow,
            objects: *objects,
            plain: *plain,
        },
        Inst::ArrayIndex {
            dst,
            arr,
            index,
            word,
            plain,
        } => Inst::ArrayIndex {
            dst: r(dst),
            arr: r(arr),
            index: r(index),
            word: *word,
            plain: *plain,
        },
        Inst::BytesIndex {
            dst,
            bytes,
            index,
            method,
        } => Inst::BytesIndex {
            dst: r(dst),
            bytes: r(bytes),
            index: r(index),
            method: *method,
        },
        Inst::ArrayNewWords {
            dst,
            capacity,
            float,
        } => Inst::ArrayNewWords {
            dst: r(dst),
            capacity: r(capacity),
            float: *float,
        },
        Inst::ArrayPushWord { arr, src, float } => Inst::ArrayPushWord {
            arr: r(arr),
            src: r(src),
            float: *float,
        },
        Inst::ArrayWords { dst, arr, float } => Inst::ArrayWords {
            dst: r(dst),
            arr: r(arr),
            float: *float,
        },
        Inst::ArrayGetWord {
            dst,
            arr,
            index,
            float,
        } => Inst::ArrayGetWord {
            dst: r(dst),
            arr: r(arr),
            index: r(index),
            float: *float,
        },
        Inst::ArraySliceReg { dst, arr, from, to } => Inst::ArraySliceReg {
            dst: r(dst),
            arr: r(arr),
            from: r(from),
            to: r(to),
        },
        Inst::ClearRegs { from, to } => Inst::ClearRegs {
            from: r(from),
            to: r(to),
        },
        Inst::ArrayPush { arr, src } => Inst::ArrayPush {
            arr: r(arr),
            src: r(src),
        },
        Inst::ObjectFields { dst, src } => Inst::ObjectFields {
            dst: r(dst),
            src: r(src),
        },
        Inst::HashGetSym {
            dst,
            found,
            hash,
            key,
        } => Inst::HashGetSym {
            dst: r(dst),
            found: r(found),
            hash: r(hash),
            key: cst(*key),
        },
        Inst::HashRest { dst, hash, keys } => Inst::HashRest {
            dst: r(dst),
            hash: r(hash),
            keys: keys.iter().map(|k| cst(*k)).collect(),
        },
        Inst::CatchException { dst } => Inst::CatchException { dst: r(dst) },
        Inst::CatchAny { dst } => Inst::CatchAny { dst: r(dst) },
        Inst::Rescuing { src, enter } => Inst::Rescuing {
            src: r(src),
            enter: *enter,
        },
        Inst::NoMatch { src, is_assert } => Inst::NoMatch {
            src: r(src),
            is_assert: *is_assert,
        },
        Inst::MarkUsable { obj } => Inst::MarkUsable { obj: r(obj) },
    }
}
