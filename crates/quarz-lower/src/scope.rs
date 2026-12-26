//! A function's scopes and what lives on in its handlers. The order a
//! function's registers are released in is not specified (#2060): what is
//! kept is that a variable whose release is observed lives to the end of
//! its scope, in a handler of that scope too (`held`), and that what a
//! flow releases is gone before its handler goes on (`handler_clear`).
//! Here is which registers may hold a value whose release is observed
//! (`releasable`) and which variables live on in a handler (`open_in`).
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

/// The blocks the handler starting at `h` covers: those that name it,
/// and those under a handler among them. What such a block leaves in a
/// register can reach `h` as it is: a flow that is not an exception goes
/// past a `rescue` clause without entering it
/// (`quarz_ir::flow_handler`), and code that ended normally leaves its
/// registers to what follows. An `ensure` in between catches every flow
/// and passes it on after its own clears, which leave what that handler
/// may find (its variables that live on, registers of a scope around its
/// own, what is read from there on): the outer handler answers for those
/// too. Read by
/// `handler_clear` (what a handler clears) and by the verifier's check of
/// it (`verify::handler_entries`).
pub(crate) fn covered_by(f: &Function, h: BlockId) -> Vec<bool> {
    let mut covered = vec![false; f.blocks.len()];
    loop {
        let mut grew = false;
        for (bi, b) in f.blocks.iter().enumerate() {
            let under = |g: Handler| g.block == h || covered[g.block as usize];
            if !covered[bi] && b.handler.is_some_and(under) {
                covered[bi] = true;
                grew = true;
            }
        }
        if !grew {
            break;
        }
    }
    covered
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

/// What `after_copies` records `Scope::renamed` from: each move's site in
/// the round's input (as `moves`), the sites the round deletes, sorted,
/// and the registers a `Release` names in the round's input
/// (`released_in`).
#[derive(Clone, Copy)]
pub(crate) struct Places<'a> {
    pub sites: &'a [(usize, usize)],
    pub deleted: &'a [(usize, usize)],
    pub released: &'a [Reg],
}

/// The scopes of a function once the copies `moves` (`dst`, `src`) are
/// gone: a variable's value stays in the register it was copied from.
/// That register is `Scope::lent` there where the copy is one of `gone`
/// (`released_with_copy`) or was itself lent: the scope's claim on it
/// ended at releases the source outlived. A register the scope already
/// had, or gets from a copy that is neither, is the scope's own.
///
/// With `places` (where the verifier runs), the scope
/// also says which registers are its variables through removed copies
/// alone, and where those copies stood (`Scope::renamed`, #2140): a
/// register the scope gets from a copy that is not lent is `renamed` at
/// the copy's place in the round's result (`copyprop::site_in_result`);
/// one it gets from a copy of a register that is itself `renamed` keeps
/// that register's places (a chain: the value is the variable's from
/// the place its last copy stood, not from an earlier link's); another
/// removed copy of a `renamed` register into a variable adds its place,
/// and so does the copy that ends a register's being lent (whatever the
/// order of the two copies in the round). A source that is not
/// `renamed` yet and has a `Release` in the round's input gets no
/// place: that `Release` is its own, and it is the scope's own from
/// then on, asked about on every road. (Once `renamed`, a `Release`
/// that names it may be an earlier copy's, which
/// `copyprop::releases_only_src` lets release the source instead.)
/// The places recorded by earlier rounds move with what the round
/// deletes.
pub(crate) fn after_copies(
    scopes: &[Scope],
    moves: &[(Reg, Reg)],
    gone: &[Reg],
    places: Option<Places>,
) -> Vec<Scope> {
    let place = |deleted: &[(usize, usize)], at: (usize, usize)| {
        let (b, i) = crate::copyprop::site_in_result(deleted, at);
        (b as BlockId, i as u32)
    };
    let mut out = scopes.to_vec();
    for s in &mut out {
        if let Some(Places { deleted, .. }) = places {
            for (_, b, i) in &mut s.renamed {
                (*b, *i) = place(deleted, (*b as usize, *i as usize));
            }
        }
        for (k, &(dst, src)) in moves.iter().enumerate() {
            if let Some(at) = s.vars.iter().position(|v| *v == dst) {
                let lent = gone.contains(&dst) || s.lent.contains(&dst);
                let was_var = s.vars.contains(&src);
                let renamed = s.renamed.iter().any(|(r, ..)| *r == src);
                // (The scope's through copies alone so far: `renamed`,
                // or lent, which only a copy makes a register.)
                let by_copies = !was_var || renamed || s.lent.contains(&src);
                if !was_var {
                    s.vars.insert(at + 1, src);
                    if lent {
                        s.lent.push(src);
                    }
                } else if !lent {
                    s.lent.retain(|r| *r != src);
                }
                // (A `Release` of its own: asked of a source that has no
                // place yet. One that has may be named by the `Release`
                // of an earlier copy, `copyprop::releases_only_src`.)
                let places = places.filter(|p| renamed || !p.released.contains(&src));
                if let (Some(Places { sites, deleted, .. }), false, true) =
                    (places, lent, by_copies)
                {
                    let mut stood: Vec<(BlockId, u32)> = (s.renamed.iter())
                        .filter(|(r, ..)| *r == dst)
                        .map(|&(_, b, i)| (b, i))
                        .collect();
                    if stood.is_empty() {
                        stood.push(place(deleted, sites[k]));
                    }
                    s.renamed
                        .extend(stood.into_iter().map(|(b, i)| (src, b, i)));
                }
            }
        }
        s.lent.sort_unstable();
        s.renamed.sort_unstable();
        s.renamed.dedup();
    }
    out
}

/// The registers a `Release` names in `f`, sorted.
pub(crate) fn released_in(f: &Function) -> Vec<Reg> {
    let mut out: Vec<Reg> = (f.blocks.iter().flat_map(|b| &b.insts))
        .filter_map(|i| match i {
            Inst::Release { src } => Some(*src),
            _ => None,
        })
        .collect();
    out.sort_unstable();
    out.dedup();
    out
}

/// Of the copies a round of copy propagation deletes from `f` (the
/// `Move`s among the sites `deleted`), the destinations whose `Release`s
/// all went with the copy: at least one is deleted, and none stays (one
/// that stays releases the source instead, `copyprop::releases_only_src`).
/// A copy with no `Release` at all is not one: nothing showed that its
/// source outlives it.
pub(crate) fn released_with_copy(f: &Function, deleted: &[(usize, usize)]) -> Vec<Reg> {
    let at = |&(bi, ii): &(usize, usize)| f.blocks.get(bi).and_then(|b| b.insts.get(ii));
    let dropped: Vec<Reg> = (deleted.iter())
        .filter_map(|d| match at(d)? {
            Inst::Release { src } => Some(*src),
            _ => None,
        })
        .collect();
    let mut kept = vec![0usize; f.nregs as usize];
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        if let Inst::Release { src } = i {
            kept[*src as usize] += 1;
        }
    }
    for r in &dropped {
        kept[*r as usize] -= 1;
    }
    let mut out: Vec<Reg> = (deleted.iter())
        .filter_map(|d| match at(d)? {
            Inst::Move { dst, .. } if dropped.contains(dst) && kept[*dst as usize] == 0 => {
                Some(*dst)
            }
            _ => None,
        })
        .collect();
    out.sort_unstable();
    out.dedup();
    out
}

/// The scopes of a copy of `f` whose registers start at `base`.
pub(crate) fn of_copy(f: &Function, base: Reg) -> impl Iterator<Item = Scope> + '_ {
    f.scopes.iter().map(move |s| Scope {
        from: base + s.from,
        to: base + s.to,
        vars: s.vars.iter().map(|v| base + v).collect(),
        lent: s.lent.iter().map(|v| base + v).collect(),
        // (Copy propagation runs after the inliner: none yet.)
        renamed: Vec::new(),
    })
}
