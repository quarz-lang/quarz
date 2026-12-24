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
//!   its terminator's line is an inlined one) keeps the function its
//!   frame: a callee's `ensure` continuing a flow out releases no
//!   lexical variable before it, which go with the activation, so the
//!   frame's registers could not be released after them there. (A
//!   method's `return` in an inlined block releases them since #2114,
//!   from the scopes as they were before this pass: a slot demoted here
//!   would have no release on that exit, so it is refused with the
//!   other.)
//!
//! A block's accesses past its own frame (`depth >= 1`) go one down:
//! without a frame of its own a block runs in its closure's
//! (`Closure::frame`) as its depth 0. A raise leaving the function drops
//! its registers with the activation, as it dropped the frame.
//!
//! `static` runs and their lifting (`lift`, `Lowerer::handle_uses`) read
//! the functions as lowered (`Lowerer::done`), before any pass: none of
//! this reaches them. `QUARZ_NO_DEMOTE=1` turns the pass off.

use quarz_ir::*;

use crate::func::releasing_exits;

/// Demote the frames of `functions` that no block needs (the module's
/// doc).
pub fn demote_frames(functions: &mut [Function]) {
    if std::env::var_os("QUARZ_NO_DEMOTE").is_some_and(|v| v == "1") {
        return;
    }
    for f in functions.iter_mut() {
        if demotable(f) {
            demote(f);
        }
    }
}

/// Whether `f`'s frame can go (the module's doc).
fn demotable(f: &Function) -> bool {
    if f.frame_size == 0 || !matches!(f.kind, FuncKind::Method(_) | FuncKind::Block) {
        return false;
    }
    let facts = f.frame_facts();
    if !facts.blocks.is_empty() {
        return false;
    }
    // (Its registers are set to nil at the entry block's start, which
    // nothing may reach again.)
    let reenters = f.blocks.iter().any(|b| live::successors(b).contains(&0));
    if reenters {
        return false;
    }
    // (A way out inlining made, `return` in an inlined block or a
    // callee's `ensure` continuing a flow out: the second releases none
    // of the lexical variables before it, which go with the activation,
    // and the frame went after them, which its registers' `Release`s
    // there could not keep. The first is refused with it; a method's
    // releases them since #2114.)
    if releasing_exits(f)
        .iter()
        .any(|&(bi, _)| f.blocks[bi].term_line & INLINE_LINE_FLAG != 0)
    {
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

fn demote(f: &mut Function) {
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
    // (The function's own scope: released after its other variables,
    // below.)
    if let Some(own) = f.scopes.last_mut() {
        own.vars.extend((0..n).map(reg));
    }
    for blk in &mut f.blocks {
        let mut insts = Vec::with_capacity(blk.insts.len());
        let mut lines = Vec::with_capacity(blk.lines.len());
        for (inst, line) in std::mem::take(&mut blk.insts)
            .into_iter()
            .zip(std::mem::take(&mut blk.lines))
        {
            match inst {
                // (A move from the slot's register: what its writers
                // mark, the flag left behind.)
                Inst::FrameGet {
                    dst,
                    depth: 0,
                    slot,
                    ..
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
                // (The same variable one frame nearer: the same read.)
                Inst::FrameGet {
                    dst,
                    depth,
                    slot,
                    plain,
                } => {
                    insts.push(Inst::FrameGet {
                        dst,
                        depth: depth - 1,
                        slot,
                        plain,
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
}
