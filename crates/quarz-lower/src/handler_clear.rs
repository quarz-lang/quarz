//! What a handler finds of the code it covers (#1971, docs/03 §4). An
//! exception leaves the registers of a handler's region as they were: a
//! temporary of the statement that raised, or what an inlined callee
//! held, would be released after the handler's code, or when its number
//! is used again, where the call it stands for releases it before. Here
//! a handler clears, at its entry, the registers its region uses that may
//! hold a value whose release is observed (`scope::releasable`) and that
//! nothing reads from there on. Code that does not raise is as it was.
//!
//! A handler's region is every block it covers, through the handlers among
//! them (`scope::covered_by`, #2098): a flow that is not an exception (a
//! block's `return` coming back from a call) goes past a `rescue` clause
//! in between, whose clears it does not run. Code under an inner handler
//! that ended normally leaves its registers to what follows too: no
//! program is known that shows an observed value held that way (the
//! lowering releases one where its statement ends), and the clear does
//! not rely on it. The QIR verifier checks the result against where values may
//! be held (`verify::handler_entries`).
//!
//! **Not a variable that lives on in the handler** (`scope::open_in`: of
//! the scope the handler is in, or one around it), nor a register of a
//! scope around the handler's: a statement there is still being evaluated.
//!
//! Runs before `regshare`, while the scopes stand. A program with no
//! observable class (`observable`) is left as it is.

use rustc_hash::FxHashSet as HashSet;

use quarz_ir::live::RegLive;
use quarz_ir::*;

use crate::inline::Tables;
use crate::scope::{catch_of, covered_by, open_in, releasable, scope_of};

pub(crate) fn clear_at_handlers(functions: &mut [Function], t: &Tables) {
    if !t.observable.iter().any(|o| *o) {
        return;
    }
    for f in functions.iter_mut() {
        clear_in(f, t);
    }
}

fn clear_in(f: &mut Function, t: &Tables) {
    let mut handlers: Vec<usize> = (f.blocks.iter())
        .filter_map(|b| b.handler.map(|h| h.block as usize))
        .collect();
    handlers.sort_unstable();
    handlers.dedup();
    if handlers.is_empty() {
        return;
    }
    let releasable = releasable(f, t);
    let scope_of = |r: Reg| scope_of(f, r).map_or(0, |i| i + 1);
    let mut live = RegLive::new(f);
    let mut clears: Vec<(usize, usize, Vec<Reg>)> = Vec::new();
    for h in handlers {
        // (One without a catch would be left as it is.)
        let Some((at, caught)) = catch_of(f, h as BlockId) else {
            continue;
        };
        let scope = scope_of(caught);
        let open: HashSet<Reg> = open_in(f, h as BlockId).into_iter().collect();
        let mut seen: HashSet<Reg> = HashSet::default();
        let mut regs: Vec<Reg> = Vec::new();
        let covered = covered_by(f, h as BlockId);
        for (b, _) in f.blocks.iter().zip(&covered).filter(|(_, c)| **c) {
            for r in b
                .insts
                .iter()
                .flat_map(|i| i.uses().into_iter().chain(i.defs()))
            {
                if releasable[r as usize]
                    && seen.insert(r)
                    && r != caught
                    && !open.contains(&r)
                    && scope_of(r) <= scope
                    && !live.live_before(h, 0, r)
                {
                    regs.push(r);
                }
            }
        }
        if !regs.is_empty() {
            regs.sort_unstable();
            clears.push((h, at + 1, regs));
        }
    }
    for (h, at, regs) in clears {
        let blk = &mut f.blocks[h];
        let line = blk.lines[at - 1];
        let runs: Vec<Inst> = (regs.chunk_by(|a, b| a + 1 == *b))
            .map(|run| Inst::ClearRegs {
                from: run[0],
                to: run[run.len() - 1] + 1,
            })
            .collect();
        blk.lines.splice(at..at, runs.iter().map(|_| line));
        blk.insts.splice(at..at, runs);
    }
}
