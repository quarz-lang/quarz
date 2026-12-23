//! The order a function's registers are released in (#1971). Where an
//! exception leaves a function, both back ends release its registers in
//! the order of their numbers, so docs/03 §4's order ("a scope's values
//! before those of the scope around it") is one of numbers. §4 leaves the
//! order inside one scope open, but for its being one however the scope
//! ends: it is the temporaries, the variables as they were made, the
//! parameters. (A variable a block captures goes where its slot does: after
//! the parameters in a function's own scope, before them in a pass's.)
//! Here is which
//! registers may hold a value whose release is observed (`releasable`),
//! and the order their values must go in (`release_order`), which
//! `regshare` numbers them by and `handler_clear` reads (the verifier
//! no longer checks the numbers: the order is not specified, #2060).
//!
//! The lowering records a function's scopes (`Function::scopes`) in the
//! order they end; the inliner puts a copy's before its caller's, copy
//! propagation names the register a variable's value stays in, `demote`
//! adds the slots it makes registers. `regshare` ends them: it renumbers
//! the registers they name, and leaves none.

use quarz_ir::live::successors;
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

/// The register the handler starting at block `h` catches its flow in, and
/// where (the lowering starts every handler with its catch).
pub(crate) fn catch_of(f: &Function, h: BlockId) -> Option<(usize, Reg)> {
    (f.blocks[h as usize].insts.iter().enumerate()).find_map(|(i, inst)| {
        matches!(inst, Inst::CatchException { .. } | Inst::CatchAny { .. })
            .then(|| (i, inst.defs()[0]))
    })
}

/// The scope a register belongs to, by its place in `Function::scopes`: the
/// first whose range holds it.
pub(crate) fn scope_of(f: &Function, r: Reg) -> Option<usize> {
    f.scopes.iter().position(|s| (s.from..s.to).contains(&r))
}

/// The variables that live on in the handler starting at block `h`: those
/// of the scope the handler is in, the one its catch register belongs to
/// (the lowering takes that register while the scope is open), and of the
/// scopes that end after it. They live to the end of their scope, though
/// nothing reads them any more: no path from an `ensure` that raises has
/// a `Release` of them. (Of the later scopes some have not begun: their
/// variables hold nothing there.) None in a handler with no catch.
pub(crate) fn open_in(f: &Function, h: BlockId) -> Vec<Reg> {
    let Some((_, caught)) = catch_of(f, h) else {
        return Vec::new();
    };
    let from = scope_of(f, caught).unwrap_or(0);
    let mut vars: Vec<Reg> = (f.scopes.iter().skip(from))
        .flat_map(|s| s.vars.iter().copied())
        .collect();
    vars.sort_unstable();
    vars.dedup();
    vars
}

/// Where registers hold a value nothing may read any more (`held`): for
/// each block, the registers holding one at its start, each with the
/// instruction that ends it there (the block's length: none does).
pub(crate) type Held = Vec<Vec<(Reg, usize)>>;

/// Whether `inst` ends what `r` holds: it releases, clears, takes or
/// writes it.
fn ends(inst: &Inst, r: Reg) -> bool {
    match inst {
        Inst::Release { src } | Inst::Take { src, .. } if *src == r => true,
        _ => inst.defs().contains(&r),
    }
}

/// Where the variables that live on in a handler (`open_in`) do so: from
/// the handler's start, wherever control goes, until something ends them
/// (`ends`), if one may hold a value where the handler is entered. No
/// other value may take their register there, though a reader need not
/// follow: that would release them before their scope ends. Of the
/// registers `wanted`. `regshare` keeps to it, and the verifier checks
/// that it did.
///
/// A guard: in the shapes known, a `Release` that some path out of the
/// handler reaches (`FnBuilder::finish`'s, a pass's end) keeps the variable
/// live already, where the handler always raises too, and the numbers are
/// the same without this. The verifier's check needs it to say where
/// nothing may be written over the variable.
pub(crate) fn held(f: &Function, wanted: &dyn Fn(Reg) -> bool) -> Held {
    let n = f.blocks.len();
    let mut out: Held = vec![Vec::new(); n];
    let mut handlers: Vec<BlockId> = (f.blocks.iter())
        .filter_map(|b| b.handler.map(|h| h.block))
        .collect();
    handlers.sort_unstable();
    handlers.dedup();
    let mut open: Vec<(Reg, BlockId)> = handlers
        .into_iter()
        .flat_map(|h| open_in(f, h).into_iter().map(move |r| (r, h)))
        .filter(|(r, _)| wanted(*r))
        .collect();
    if open.is_empty() {
        return out;
    }
    open.sort_unstable();
    let succ: Vec<Vec<BlockId>> = f.blocks.iter().map(successors).collect();
    let end = |b: usize, r: Reg| {
        let insts = &f.blocks[b].insts;
        insts.iter().position(|i| ends(i, r)).unwrap_or(insts.len())
    };
    // The blocks `r` holds a value at the start of, from those in `work`.
    let reach = |r: Reg, mut work: Vec<BlockId>| {
        let mut at = vec![false; n];
        while let Some(b) = work.pop() {
            let b = b as usize;
            if std::mem::replace(&mut at[b], true) {
                continue;
            }
            let blk = &f.blocks[b];
            if let (Some(h), false) = (blk.handler, blk.insts.is_empty()) {
                work.push(h.block);
            }
            if end(b, r) == blk.insts.len() {
                work.extend(&succ[b]);
            }
        }
        at
    };
    for of_one in open.chunk_by(|a, b| a.0 == b.0) {
        let r = of_one[0].0;
        // From where it is written (a parameter: from the start).
        let mut from: Vec<BlockId> = vec![0];
        for (b, blk) in f.blocks.iter().enumerate() {
            let writes = |i: &Inst| !matches!(i, Inst::ClearRegs { .. }) && i.defs().contains(&r);
            if let Some(last) = blk.insts.iter().rposition(writes) {
                from.extend(blk.handler.map(|h| h.block));
                if !blk.insts[last + 1..].iter().any(|i| ends(i, r)) {
                    from.extend(&succ[b]);
                }
            }
        }
        let may = reach(r, from);
        let entered: Vec<BlockId> = (of_one.iter().map(|(_, h)| *h))
            .filter(|h| may[*h as usize])
            .collect();
        for (b, held) in reach(r, entered).into_iter().enumerate() {
            if held {
                out[b].push((r, end(b, r)));
            }
        }
    }
    out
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
