//! The order a function's registers are released in (#1971). Where an
//! exception leaves a function, both back ends release its registers in
//! the order of their numbers, so docs/03 §4's order ("a scope's values
//! before those of the scope around it") is one of numbers: here is which
//! registers may hold a value whose release is observed (`releasable`),
//! and the order their values must go in (`release_order`), which
//! `regshare` numbers them by, `handler_clear` reads, and the verifier
//! checks.
//!
//! The lowering records a function's scopes (`Function::scopes`) in the
//! order they end; the inliner puts a copy's before its caller's, copy
//! propagation names the register a variable's value stays in, `demote`
//! adds the slots it makes registers. `regshare` ends them: it renumbers
//! the registers they name, and leaves none.

use quarz_ir::*;

use crate::inline::{observable_regs, Tables};

/// Whether each register of `f` may hold a value of its own whose release
/// is observed: what the inliner asks (`observable_regs`), with
/// - a parameter's as its variable's: the checker types the others as
///   released unobservably (`Output::lexical_slots`, in the scopes), and
///   any register the lowering releases (a statement's value);
/// - none for the caller's block, an array's view as words (the array's
///   own register holds it), and a flow a cleanup only passes on.
///
/// The same approximation as `observable_regs`: more registers than the
/// exact rule, which costs numbers and clears, never an order.
pub(crate) fn releasable(f: &Function, t: &Tables) -> Vec<bool> {
    let mut out = observable_regs(f, t, false, true);
    for &r in f.scopes.iter().flat_map(|s| &s.vars) {
        out[r as usize] = true;
    }
    let insts = || f.blocks.iter().flat_map(|b| &b.insts);
    for i in insts() {
        if let Inst::Release { src } = i {
            out[*src as usize] = true;
        }
    }
    let mut caught: Vec<Reg> = Vec::new();
    for i in insts() {
        match i {
            Inst::BlockParam { dst } | Inst::ArrayWords { dst, .. } => out[*dst as usize] = false,
            Inst::CatchAny { dst } => caught.push(*dst),
            _ => {}
        }
    }
    if !caught.is_empty() {
        for i in insts() {
            for r in i.uses() {
                caught.retain(|c| *c != r);
            }
        }
        for r in caught {
            out[r as usize] = false;
        }
    }
    // (No counted value, nothing to release.)
    let heap = quarz_ir::live::heap_possible(f, t.methods);
    for (o, heap) in out.iter_mut().zip(heap) {
        *o &= heap;
    }
    out
}

/// For each register of `f`, its place in the order the registers' values
/// go in: by the scope it belongs to, in the order they end; in one, the
/// temporaries by number and then the variables as they are released. A
/// register of no scope is a temporary a pass added, of the statement it
/// is in: first.
pub(crate) fn release_order(f: &Function) -> Vec<u32> {
    let n = f.nregs as usize;
    let mut key: Vec<(usize, usize, Reg)> = (0..f.nregs).map(|r| (0, 0, r)).collect();
    // (A scope's range holds those of the scopes inside it, which end
    // before it: the first range is the register's own.)
    for (si, s) in f.scopes.iter().enumerate().rev() {
        for r in s.from..s.to {
            key[r as usize] = (si + 1, 0, r);
        }
    }
    // (A register holding the variables of two scopes, a caller's given
    // to a copy: the one that ends last.)
    for (si, s) in f.scopes.iter().enumerate() {
        for (vi, &r) in s.vars.iter().enumerate() {
            key[r as usize] = (si + 1, vi + 1, r);
        }
    }
    let mut by: Vec<Reg> = (0..f.nregs).collect();
    by.sort_unstable_by_key(|&r| key[r as usize]);
    let mut rank = vec![0; n];
    for (i, r) in by.into_iter().enumerate() {
        rank[r as usize] = i as u32;
    }
    rank
}

/// The scopes of a function once the copies `moves` (`dst`, `src`) are
/// gone: a variable's value stays in the register it was copied from.
pub(crate) fn after_copies(scopes: &[Scope], moves: &[(Reg, Reg)]) -> Vec<Scope> {
    let mut out = scopes.to_vec();
    for s in &mut out {
        for &(dst, src) in moves {
            if let Some(at) = s.vars.iter().position(|v| *v == dst) {
                if !s.vars.contains(&src) {
                    s.vars.insert(at + 1, src);
                }
            }
        }
    }
    out
}

/// The scopes of a copy of `f` whose registers start at `base`.
pub(crate) fn of_copy(f: &Function, base: Reg) -> impl Iterator<Item = Scope> + '_ {
    f.scopes.iter().map(move |s| Scope {
        from: base + s.from,
        to: base + s.to,
        vars: s.vars.iter().map(|v| base + v).collect(),
    })
}
