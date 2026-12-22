//! What a handler finds of the code it covers (#1971, docs/03 §4). An
//! exception leaves the registers of a handler's region as they were: a
//! temporary of the statement that raised, or what an inlined callee
//! held, would be released after the handler's code, or when its number
//! is used again, where the call it stands for releases it before. Here
//! a handler clears, at its entry, the registers its region uses that may
//! hold a value whose release is observed (`scope::releasable`) and that
//! nothing reads from there on. Code that does not raise is as it was.
//!
//! **Not a variable whose scope the handler is in.** It lives to the end
//! of that scope, though nothing reads it any more: no path from an
//! `ensure` that raises has a `Release` of it. The handler's scope is the
//! one its catch register belongs to: the lowering takes that register
//! while the scope is open. The variables of that scope and of those
//! that end after it are left alone, and so are the registers of the
//! latter: a statement around the scope is still being evaluated.
//!
//! Runs before `regshare`, while the scopes stand. A program with no
//! observable class (`observable`) is left as it is.

use rustc_hash::FxHashSet as HashSet;

use quarz_ir::live::RegLive;
use quarz_ir::*;

use crate::inline::Tables;
use crate::scope::releasable;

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
    let scope_of = |r: Reg| {
        (f.scopes.iter())
            .position(|s| (s.from..s.to).contains(&r))
            .map_or(0, |i| i + 1)
    };
    let mut live = RegLive::new(f);
    let mut clears: Vec<(usize, usize, Vec<Reg>)> = Vec::new();
    for h in handlers {
        let caught = f.blocks[h].insts.iter().enumerate().find_map(|(i, inst)| {
            matches!(inst, Inst::CatchException { .. } | Inst::CatchAny { .. })
                .then(|| (i, inst.defs()[0]))
        });
        // (The lowering starts every handler with its catch. One without
        // would be left as it is.)
        let Some((at, caught)) = caught else { continue };
        let scope = scope_of(caught);
        let open: HashSet<Reg> = (f.scopes.iter().skip(scope.saturating_sub(1)))
            .flat_map(|s| s.vars.iter().copied())
            .collect();
        let mut seen: HashSet<Reg> = HashSet::default();
        let mut regs: Vec<Reg> = Vec::new();
        for b in &f.blocks {
            if b.handler.is_none_or(|x| x.block as usize != h) {
                continue;
            }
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
