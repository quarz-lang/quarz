//! Frames no block needs any more (#1285). The lowering gives a variable
//! a block captures a slot in its function's frame (`capture`), which the
//! function makes on each entry. Once every block reading it is inlined
//! (`inline`), whose copies read the slots in the caller's own code, a
//! function that makes no block keeps its frame for nothing: here its
//! slots become registers and it makes none.
//!
//! **Which functions.** A method or a block (not a file's top level, a
//! REPL input or an initializer, whose frames outlive the function: the
//! REPL's next input, a `static` run) with a frame, whose body makes no
//! block (`Function::frame_facts`: no `MakeBlock`, so nothing captures
//! the frame) and touches frames only by the forms rewritten below,
//! which are all `frame_facts` reads: `FrameGet`, `FrameSet` and an
//! `OwnedCall` whose receiver is `VarLoc::Frame`. A method's accesses are
//! all to its own frame (depth 0); a block's may be to the frames around
//! it (depth 1 and up).
//!
//! **The rewrite**, all or nothing per function: slot `s` gets register
//! `r_s`, above the function's (in slot order),
//! - set to nil on entry (after its leading `Arg`s), as the frame's
//!   slots are made: so every
//!   `Release` of it reads a defined value on every path (a function
//!   whose entry block is reached again, by a jump or a handler, keeps
//!   its frame);
//! - `FrameGet { 0, s }` → `Move` from `r_s`;
//! - `FrameSet { 0, s, src }` → `Release { r_s }` then `Move` into it:
//!   the old value ends where the frame's overwrite ended it, as a
//!   register variable's assignment does (`FuncLowerer::store_var`);
//! - an `OwnedCall` on `Frame { 0, s }` → on `Reg(r_s)`;
//! - and before each way out that releases the variables living to the
//!   function's end (`func::releasing_exits`), a `Release` of each `r_s`,
//!   after the lexical variables' (in slot order): where the frame, held
//!   to the end, was dropped after them. It is also each register's last
//!   read, so `live::mark_moves` moves none into a call earlier than the
//!   frame would have held it. A way out that inlining made (a `return`
//!   in an inlined block, a callee's `ensure` continuing a flow out:
//!   its terminator's line is an inlined one) releases no lexical
//!   variable before it, which go with the activation: the frame's
//!   registers could not be released after them there, so a function
//!   with one keeps its frame.
//!
//! A block's accesses past its own frame (`depth >= 1`) go one down:
//! without a frame of its own a block runs in its closure's
//! (`Closure::frame`) as its depth 0. A raise leaving the function drops
//! its registers with the activation, as it dropped the frame.
//!
//! `static` runs and their lifting (`lift`, `Lowerer::handle_uses`) read
//! the functions as lowered (`Lowerer::done`), before any pass: none of
//! this reaches them. `QUARZ_NO_DEMOTE=1` turns the pass off.
//!
//! **A method that makes blocks (#1296)** keeps its frame only where its
//! captured variables can change once a closure exists, or where a run
//! may make more than one closure (a second `MakeBlock`, or the same one
//! in a loop, reachable from one: each would copy, costing more than the
//! one frame made on entry), or where every run makes one (no way from
//! its entry out of it avoids a `MakeBlock`: the copy would only add to
//! what the frame cost). Otherwise its
//! slots are registers as above, and each `MakeBlock` makes the closure a
//! frame of its own from them (`MakeBlock::frame`, cloned, never moved:
//! the method keeps its registers to their `Release`s at its exits, as
//! it kept the frame). Two closures with a copy each read the same values
//! for ever, so a frame's identity is not observable. "Change" is any
//! `Inst::frame_access` write: the method's own, reachable from a
//! `MakeBlock`, and any by a block it makes (and theirs) to its frame
//! (`lift::captured`'s depth arithmetic, on the functions after inlining,
//! where an inlined block's writes are already the method's own). A
//! block function keeps its frame (one made at its `MakeBlock` would
//! have to take its closure's as parent), and so does a method giving a
//! block to `Task.blocking` (`live::blocking_takes` moves out of it). `QUARZ_NO_FRAME_COPY=1` turns
//! this part off.

use quarz_ir::*;

use crate::func::releasing_exits;

/// Demote the frames of `functions` that no block needs (the module's
/// doc).
pub fn demote_frames(functions: &mut [Function], blocking: &[bool]) {
    if std::env::var_os("QUARZ_NO_DEMOTE").is_some_and(|v| v == "1") {
        return;
    }
    // (Decided over the functions as they are, then done.
    // `QUARZ_NO_FRAME_COPY=1` turns off #1296's part alone.)
    let copy = !std::env::var_os("QUARZ_NO_FRAME_COPY").is_some_and(|v| v == "1");
    let copied: Vec<bool> = functions
        .iter()
        .map(|f| copy && !demotable(f) && copied_in(f, functions, blocking))
        .collect();
    for (f, copied) in functions.iter_mut().zip(copied) {
        if demotable(f) {
            demote(f);
        } else if copied {
            let regs = demote(f);
            // Each closure takes a frame made where it is made, from the
            // registers (`MakeBlock::frame`): one per `MakeBlock`, as
            // nothing writes them once a closure exists.
            for blk in &mut f.blocks {
                for inst in &mut blk.insts {
                    if let Inst::MakeBlock { frame, .. } = inst {
                        debug_assert!(frame.is_empty());
                        *frame = regs.clone();
                    }
                }
            }
        }
    }
}

/// Whether method `f`, whose frame `demotable` keeps because it makes
/// blocks, can keep its captured variables in registers and copy them
/// into a frame at each `MakeBlock` (#1296): nothing writes a slot once
/// a closure may exist. A write is any `frame_facts` write: `f`'s own,
/// reachable from a `MakeBlock` (in the same block after it, or in any
/// block reachable from it, a handler's and a loop's way back included),
/// and any made by a block it makes (or one those make, and so on) to
/// `f`'s frame, by `lift::captured`'s depth arithmetic. Methods only: a
/// block without a frame of its own runs in its closure's, which a frame
/// made at its `MakeBlock` would have to take as its parent.
fn copied_in(f: &Function, functions: &[Function], blocking: &[bool]) -> bool {
    if f.frame_size == 0 || !matches!(f.kind, FuncKind::Method(_)) {
        return false;
    }
    let facts = f.frame_facts();
    if facts.blocks.is_empty() || !kept_exits(f) {
        return false;
    }
    // (A block given to `Task.blocking` takes what its caller reads no
    // more out of the caller's frame, #478: a frame of its own copied
    // from registers the caller still holds could take nothing.)
    if !live::blocking_calls(f, blocking).is_empty() {
        return false;
    }
    if facts.uses.iter().any(|&(d, s)| d != 0 || s >= f.frame_size) {
        return false;
    }
    // The blocks it makes, and theirs: no write to `f`'s frame.
    let mut work: Vec<(FuncId, u32)> = facts.blocks.iter().map(|b| (*b, 0)).collect();
    let mut seen: Vec<FuncId> = Vec::new();
    while let Some((fid, skip)) = work.pop() {
        if seen.contains(&fid) {
            continue;
        }
        seen.push(fid);
        let Some(b) = functions.get(fid as usize) else {
            return false;
        };
        let own = u32::from(b.frame_size > 0);
        let bf = b.frame_facts();
        if bf
            .writes
            .iter()
            .any(|&(d, _)| crate::lift::captured(d, own, skip) == Some(0))
        {
            return false;
        }
        work.extend(bf.blocks.iter().map(|c| (*c, skip + own)));
    }
    // A way through it that makes no closure: else every run makes one,
    // and a copy at the `MakeBlock` costs what the frame made on entry
    // did, plus the copying.
    let makes = |b: &Block| {
        b.insts
            .iter()
            .any(|i| matches!(i.frame_access(), FrameAccess::Closure(_)))
    };
    let mut seen = vec![false; f.blocks.len()];
    let mut work: Vec<BlockId> = vec![0];
    let mut free_way = false;
    while let Some(b) = work.pop() {
        if std::mem::replace(&mut seen[b as usize], true) || makes(&f.blocks[b as usize]) {
            continue;
        }
        let succ = live::successors(&f.blocks[b as usize]);
        if !matches!(
            f.blocks[b as usize].term,
            Term::Jump(_) | Term::Branch { .. }
        ) {
            free_way = true;
            break;
        }
        work.extend(succ);
    }
    if !free_way {
        return false;
    }
    // Its own writes: none reachable from a `MakeBlock`; nor another
    // `MakeBlock`, or the same one again (a loop): a run makes one copy at
    // most, never more than the one frame it made on entry.
    let writes = |blk: &Block, from: usize| {
        blk.insts[from..].iter().any(|i| {
            matches!(
                i.frame_access(),
                FrameAccess::Write(..) | FrameAccess::Closure(_)
            )
        })
    };
    for blk in &f.blocks {
        let Some(at) = blk
            .insts
            .iter()
            .position(|i| matches!(i, Inst::MakeBlock { .. }))
        else {
            continue;
        };
        if writes(blk, at + 1) {
            return false;
        }
        let mut seen = vec![false; f.blocks.len()];
        let mut work: Vec<BlockId> = live::successors(blk);
        while let Some(b) = work.pop() {
            if std::mem::replace(&mut seen[b as usize], true) {
                continue;
            }
            if writes(&f.blocks[b as usize], 0) {
                return false;
            }
            work.extend(live::successors(&f.blocks[b as usize]));
        }
    }
    true
}

/// Whether `f`'s frame can go (the module's doc).
fn demotable(f: &Function) -> bool {
    if f.frame_size == 0 || !matches!(f.kind, FuncKind::Method(_) | FuncKind::Block) {
        return false;
    }
    let facts = f.frame_facts();
    if !facts.blocks.is_empty() || !kept_exits(f) {
        return false;
    }
    // (A method has no frame around it.)
    let method = matches!(f.kind, FuncKind::Method(_));
    facts.uses.iter().all(|&(depth, slot)| {
        if depth == 0 {
            slot < f.frame_size
        } else {
            !method
        }
    })
}

/// What `demote` needs of `f`'s entry and exits, whether or not it makes
/// blocks.
fn kept_exits(f: &Function) -> bool {
    // (Its registers are set to nil at the entry block's start, which
    // nothing may reach again.)
    let reenters = f.blocks.iter().any(|b| live::successors(b).contains(&0));
    // (A way out inlining made, `return` in an inlined block or a
    // callee's `ensure` continuing a flow out, releases none of the
    // lexical variables before it: they go with the activation, and the
    // frame went after them, which its registers' `Release`s there could
    // not keep.)
    let inlined_exit = releasing_exits(f)
        .iter()
        .any(|&(bi, _)| f.blocks[bi].term_line & INLINE_LINE_FLAG != 0);
    !reenters && !inlined_exit
}

/// Demote `f`'s frame (the module's doc): the registers its slots now
/// are, in slot order.
fn demote(f: &mut Function) -> Vec<Reg> {
    // What the rewrite must leave: the accesses past the function's own
    // frame, one depth down, and no other (`frame_facts` lists every
    // instruction, so a form this pass does not know shows here).
    let mut expected: Vec<(u32, u32)> = f
        .frame_facts()
        .uses
        .into_iter()
        .filter(|&(d, _)| d > 0)
        .map(|(d, s)| (d - 1, s))
        .collect();
    expected.sort_unstable();
    expected.dedup();
    let base = f.nregs;
    let n = f.frame_size;
    f.nregs += n;
    f.frame_size = 0;
    let reg = |slot: u32| base + slot;
    for blk in &mut f.blocks {
        let mut insts = Vec::with_capacity(blk.insts.len());
        let mut lines = Vec::with_capacity(blk.lines.len());
        for (inst, line) in std::mem::take(&mut blk.insts)
            .into_iter()
            .zip(std::mem::take(&mut blk.lines))
        {
            match inst {
                Inst::FrameGet {
                    dst,
                    depth: 0,
                    slot,
                } => {
                    insts.push(Inst::Move {
                        dst,
                        src: reg(slot),
                    });
                    lines.push(line);
                }
                Inst::FrameSet {
                    depth: 0,
                    slot,
                    src,
                } => {
                    insts.push(Inst::Release { src: reg(slot) });
                    lines.push(line);
                    insts.push(Inst::Move {
                        dst: reg(slot),
                        src,
                    });
                    lines.push(line);
                }
                Inst::FrameGet { dst, depth, slot } => {
                    insts.push(Inst::FrameGet {
                        dst,
                        depth: depth - 1,
                        slot,
                    });
                    lines.push(line);
                }
                Inst::FrameSet { depth, slot, src } => {
                    insts.push(Inst::FrameSet {
                        depth: depth - 1,
                        slot,
                        src,
                    });
                    lines.push(line);
                }
                mut other => {
                    if let Inst::OwnedCall { recv, .. } = &mut other {
                        if let VarLoc::Frame { depth, slot } = *recv {
                            *recv = if depth == 0 {
                                VarLoc::Reg(reg(slot))
                            } else {
                                VarLoc::Frame {
                                    depth: depth - 1,
                                    slot,
                                }
                            };
                        }
                    }
                    insts.push(other);
                    lines.push(line);
                }
            }
        }
        blk.insts = insts;
        blk.lines = lines;
    }
    // Each way out releases them, after the lexical variables.
    for (bi, v) in releasing_exits(f) {
        let blk = &mut f.blocks[bi];
        for slot in 0..n {
            if reg(slot) != v {
                blk.insts.push(Inst::Release { src: reg(slot) });
                blk.lines.push(blk.term_line);
            }
        }
    }
    // Nil on entry, as a new frame's slots.
    let nil = match f.consts.iter().position(|c| *c == Constant::Nil) {
        Some(i) => i as u32,
        None => {
            f.consts.push(Constant::Nil);
            (f.consts.len() - 1) as u32
        }
    };
    // (After the entry's leading argument reads, which the lowering puts
    // first: no reader of the prologue then sees anything new before
    // them, and each register is still set before any instruction that
    // could read it, a frame slot being written only after its
    // parameter's `Arg`.)
    let entry = &mut f.blocks[0];
    let at = entry
        .insts
        .iter()
        .take_while(|i| {
            matches!(
                i,
                Inst::Arg { .. } | Inst::HasArg { .. } | Inst::BlockParam { .. }
            )
        })
        .count();
    let line = entry.lines.get(at).copied().unwrap_or(entry.term_line);
    for slot in (0..n).rev() {
        entry.insts.insert(
            at,
            Inst::LoadConst {
                dst: reg(slot),
                idx: nil,
            },
        );
        entry.lines.insert(at, line);
    }
    assert_eq!(
        f.frame_facts().uses,
        expected,
        "`{}`: a frame access `demote` does not rewrite (#1285)",
        f.name
    );
    (base..base + n).collect()
}
