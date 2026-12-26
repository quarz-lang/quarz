//! Copy propagation: a `Move { dst, src }` whose destination is only
//! ever read while both registers still hold what the move copied is
//! removed, the reads going to the source instead. Every copy of a heap
//! value costs a reference-count increment and, later, a decrement with
//! their tag tests; inlining and parameter binding produce many such
//! copies (`Move 37 <- 20; FieldGet 38 = 37.@pos`).
//!
//! Registers are mutable, so the pass works on reaching definitions
//! (shared with the scalar replacement): a read of `dst` is redirected
//! only when the move is the one definition reaching it and `src` has
//! the same definitions there as at the move. A read that updates the
//! register in place (`xs = xs.push(v)`, an `ArrayPush` or
//! `ArrayPushWord`: `sroa::changed_in_place`) keeps its copy: the source
//! must not see the change. A `Release` of the copy
//! (the end of an inlined `self`'s scope, say) goes with it when the
//! source still holds the value after it, so that no deinitializer can
//! run there; else the copy stays. A read in a handler, or after one,
//! keeps the copy, but for a `Release` that `handler_release_goes`
//! allows (#1946).

use rustc_hash::FxHashSet as HashSet;

use quarz_ir::*;

use crate::sroa::{defs_at, reaching, Holds, Reaching, Site};

/// With the QIR verifier on (`verify::enabled`), each round is checked
/// against the function it was given (`verify::check_copyprop_round`).
pub fn propagate_copies(functions: &mut [Function]) {
    let verify = crate::verify::enabled();
    for (id, f) in functions.iter_mut().enumerate() {
        let mut check = |s: Shown| crate::verify::check_copyprop_round(id as u32, s);
        rounds_in(f, verify.then_some(&mut check as &mut Seen));
    }
}

/// The rounds `propagate_copies` makes of `f`, for tests: each round's
/// input and the sites of it the round deleted, and the function after
/// the last.
pub fn copyprop_rounds(f: &Function) -> (Vec<(Function, Vec<Site>)>, Function) {
    let mut f = f.clone();
    let mut out = Vec::new();
    rounds_in(
        &mut f,
        Some(&mut |s: Shown| out.push((s.old.clone(), s.deleted.to_vec()))),
    );
    (out, f)
}

/// A round that deleted something, as its checker sees it: its input
/// (a copy), the function after it, the sites it deleted (in order), its
/// number, and what the round found on its input (its reaching
/// definitions and liveness), handed over for this round only.
pub(crate) struct Shown<'a> {
    pub old: &'a Function,
    pub new: &'a Function,
    pub deleted: &'a [Site],
    pub round: usize,
    pub reach: &'a Reaching,
    pub live: quarz_ir::live::RegLive<'a>,
}

/// What is shown each round (`Shown`).
type Seen<'s> = dyn FnMut(Shown<'_>) + 's;

/// The rounds over `f`. With `seen`, each round that deletes something
/// is shown to it; without it, no function is copied.
fn rounds_in(f: &mut Function, mut seen: Option<&mut Seen>) {
    // Moves chain (`Move 45 <- 41; Move 46 <- 45`); each round
    // shortens the chains by one. A later round looks only at the
    // copies of registers the previous one changed: for the others,
    // the writes and reads it judges by are as they were.
    let mut changed = None;
    for round in 0..6 {
        match propagate_in(f, changed.as_ref(), seen.as_deref_mut(), round) {
            Some(regs) => changed = Some(regs),
            None => break,
        }
    }
}

/// Whether reading register `r` in `inst` consumes or changes it.
pub(crate) fn consumes(inst: &Inst, r: Reg) -> bool {
    match inst {
        Inst::OwnedCall {
            recv: VarLoc::Reg(q),
            ..
        } => *q == r,
        // It changes `r` in place (an `ArrayPush`'s or `ArrayPushWord`'s
        // array, #1824): the source must not see the change.
        _ if crate::sroa::changed_in_place(inst) == Some(r) => true,
        // It releases what it reads: redirected, it releases the copy's
        // source (see `propagate_in`).
        Inst::Release { src } => *src == r,
        _ => false,
    }
}

/// Whether a `Release` of a copy of `src` at `at` may release `src`
/// instead: the copy is all that reads `src` (the variable a loop
/// element goes into, say), and nothing reads `src` after it (in a loop
/// around both, the copy is made again from it). Asked by the pass and
/// by the verifier (`verify::copyprop_round`).
pub(crate) fn releases_only_src(
    reach: &Reaching,
    live: &mut quarz_ir::live::RegLive,
    src: Reg,
    at: Site,
) -> bool {
    reach.uses[src as usize].len() == 1
        && reach.term_uses[src as usize].is_empty()
        && !live.live_before(at.0, at.1 + 1, src)
}

/// A copy a round removes (`Move dst <- src` at `site`): the releases of
/// `dst` deleted with it (`drops`), and the reads of `dst` it redirects to
/// `src`, by instructions and by terminators (their blocks).
struct Decided {
    site: Site,
    dst: Reg,
    src: Reg,
    drops: Vec<Site>,
    reads: Vec<Site>,
    term_reads: Vec<usize>,
}

/// The sites the copies `decided` delete: each copy and its releases.
fn deleted_sites(decided: &[Decided]) -> HashSet<Site> {
    decided
        .iter()
        .flat_map(|c| std::iter::once(c.site).chain(c.drops.iter().copied()))
        .collect()
}

/// `f` as the copies `decided` leave it: their reads redirected, the sites
/// `delete` (`deleted_sites`) removed.
fn rewrite(f: &mut Function, decided: &[Decided], delete: &HashSet<Site>) {
    let moves: Vec<(Reg, Reg)> = decided.iter().map(|c| (c.dst, c.src)).collect();
    // (For the verifier alone, `Scope::lent`: nothing where it is off.)
    // (And `Scope::renamed`, the places the copies stood.)
    f.scopes = if crate::verify::enabled() {
        let mut sorted: Vec<Site> = delete.iter().copied().collect();
        sorted.sort_unstable();
        let at: Vec<Site> = decided.iter().map(|c| c.site).collect();
        let released = crate::scope::released_in(f);
        let places = crate::scope::Places {
            sites: &at,
            deleted: &sorted,
            released: &released,
        };
        let gone = crate::scope::released_with_copy(f, &sorted);
        crate::scope::after_copies(&f.scopes, &moves, &gone, Some(places))
    } else {
        crate::scope::after_copies(&f.scopes, &moves, &[], None)
    };
    for c in decided {
        let (dst, src) = (c.dst, c.src);
        for &(bi, ii) in &c.reads {
            f.blocks[bi].insts[ii].map_uses(&mut |r| if r == dst { src } else { r });
        }
        for &bi in &c.term_reads {
            f.blocks[bi]
                .term
                .map_uses(&mut |r| if r == dst { src } else { r });
        }
    }
    for (bi, blk) in f.blocks.iter_mut().enumerate() {
        let insts = std::mem::take(&mut blk.insts);
        let lines = std::mem::take(&mut blk.lines);
        for (ii, (inst, line)) in insts.into_iter().zip(lines).enumerate() {
            if delete.contains(&(bi, ii)) {
                continue;
            }
            blk.insts.push(inst);
            blk.lines.push(line);
        }
    }
}

/// Where the round's result has what came right after site `at` of its
/// input: the same block, at the number of instructions before `at` that
/// the round keeps (`deleted`, sorted, being the sites it deletes).
pub(crate) fn site_in_result(deleted: &[Site], at: Site) -> Site {
    let gone = deleted.partition_point(|&d| d < at) - deleted.partition_point(|&d| d < (at.0, 0));
    (at.0, at.1 - gone)
}

/// Whether `s` is read after a deleted `Release` of its copy by an
/// instruction the round keeps (#1976): live at `at`, the release's place
/// in the round's result (`site_in_result`), as `live`, the liveness of
/// `without_dead_moves` of the result, says. The result lacks every copy
/// and `Release` the round deletes and keeps every other read, a
/// redirected one included, so a copy cannot be justified by itself in a
/// later pass of a loop, nor by another copy of `s` the round deletes.
/// A move whose destination nothing reads does not count either: a later
/// round deletes it without redirecting anything to `s`. Asked by the
/// pass (`keep_justified`) and by the verifier (`verify::copyprop_round`).
pub(crate) fn kept_read_after(live: &mut quarz_ir::live::RegLive, at: Site, s: Reg) -> bool {
    live.live_before(at.0, at.1, s)
}

/// `f` with every move whose destination nothing reads after it (in a
/// later round, copy propagation deletes it and redirects nothing) made a
/// `ClearRegs` of its destination, until none is left: a move read only
/// by such a move goes too. Each instruction keeps its place, so a site
/// of `f` is one here. Only liveness is asked of it (`kept_read_after`).
pub(crate) fn without_dead_moves(f: &Function) -> Function {
    let mut g = f.clone();
    loop {
        let mut live = quarz_ir::live::RegLive::new(&g);
        let dead: Vec<(Site, Reg)> = g
            .blocks
            .iter()
            .enumerate()
            .flat_map(|(bi, blk)| {
                blk.insts
                    .iter()
                    .enumerate()
                    .filter_map(move |(ii, inst)| match inst {
                        Inst::Move { dst, src } if dst != src => Some(((bi, ii), *dst)),
                        _ => None,
                    })
            })
            .filter(|&((bi, ii), d)| !live.live_before(bi, ii + 1, d))
            .collect();
        if dead.is_empty() {
            return g;
        }
        for ((bi, ii), d) in dead {
            g.blocks[bi].insts[ii] = Inst::ClearRegs { from: d, to: d + 1 };
        }
    }
}

/// Keep the copies of `decided` whose deleted releases no kept
/// instruction justifies (`kept_read_after`, asked of `f` as the
/// remaining copies would leave it), until every release left is
/// justified. Keeping a copy does not only add reads: the reads it would
/// have redirected go back to its own register, so another copy of the
/// same source justified by one of them may fail next. Each pass
/// therefore asks of every copy left, and either keeps at least one
/// more or stops: there are at most as many passes as copies, and when
/// it stops, every release it leaves deleted is justified in the result
/// the round makes.
fn keep_justified(f: &Function, decided: &mut Vec<Decided>) {
    let bound = decided.len();
    let mut passes = 0;
    while decided.iter().any(|c| !c.drops.is_empty()) {
        let delete = deleted_sites(decided);
        let mut sorted: Vec<Site> = delete.iter().copied().collect();
        sorted.sort_unstable();
        let mut result = f.clone();
        rewrite(&mut result, decided, &delete);
        let kept = without_dead_moves(&result);
        let mut live = quarz_ir::live::RegLive::new(&kept);
        let before = decided.len();
        decided.retain(|c| {
            c.drops.iter().all(|&u| {
                kept_read_after(&mut live, site_in_result(&sorted, (u.0, u.1 + 1)), c.src)
            })
        });
        if decided.len() == before {
            break;
        }
        passes += 1;
        assert!(
            passes <= bound,
            "copyprop: more passes keeping copies ({passes}) than copies ({bound})"
        );
    }
}

/// Whether the `Release` at `at`, a read of `d` that may see anything
/// (in a handler, or after one: `Reaching::unknown_reads`), goes with
/// the copy `site` (`Move d <- s`): on every path into it, exception
/// edges included, the copy still holds or `d` is nil
/// (`Holds::or_nil_through_handlers`), and `s` is read after it, so
/// that releasing the copy there only lowers a count. Asked by the pass
/// and by the verifier (`verify::copyprop_round`).
///
/// An approximation that only keeps more copies (#1975 makes it exact):
/// a source read by nothing but the copy is taken as dead after `at`
/// without asking the liveness, whose answer is a solve of its own per
/// register; it is wrong only where a loop runs the copy again after
/// `at` with `s` unwritten. The walk's raise sites are another
/// (`Holds::or_nil_through_handlers`).
pub(crate) fn handler_release_goes(
    f: &Function,
    reach: &Reaching,
    live: &mut quarz_ir::live::RegLive,
    site: Site,
    d: Reg,
    s: Reg,
    at: Site,
) -> bool {
    // (Cheapest first: the source's other reads, a temporary having
    // none; the liveness; the walk last.)
    matches!(f.blocks[at.0].insts[at.1], Inst::Release { src } if src == d)
        && (reach.uses[s as usize].iter().any(|&u| u != site)
            || !reach.term_uses[s as usize].is_empty())
        && live.live_before(at.0, at.1 + 1, s)
        && Holds::new(reach, site, &[d, s]).or_nil_through_handlers(f, at)
}

/// One round, over the copies of registers in `only` (all at first),
/// shown to `seen` when it deleted something. The registers whose writes
/// or reads it changed (the copies removed and their sources), or `None`
/// when it changed nothing.
fn propagate_in(
    f: &mut Function,
    only: Option<&HashSet<Reg>>,
    seen: Option<&mut Seen>,
    round: usize,
) -> Option<HashSet<Reg>> {
    let moves: Vec<(Site, Reg, Reg)> = f
        .blocks
        .iter()
        .enumerate()
        .flat_map(|(bi, blk)| {
            blk.insts
                .iter()
                .enumerate()
                .filter_map(move |(ii, inst)| match inst {
                    Inst::Move { dst, src } if dst != src => Some(((bi, ii), *dst, *src)),
                    _ => None,
                })
        })
        .filter(|(_, dst, src)| only.is_none_or(|o| o.contains(dst) || o.contains(src)))
        .collect();
    if moves.is_empty() {
        return None;
    }
    let reach = reaching(f);
    // The copies the round removes, each with what goes with it.
    let mut decided: Vec<Decided> = Vec::new();
    // The copies removed this round and their sources: a chain's later
    // links wait for the next round, so the reaching definitions stay
    // valid (removing a copy changes its destination's definitions, which
    // a copy from it relied on). Copies of one source go together: the
    // reads redirected to it leave its definitions as they were.
    let mut removed: HashSet<Reg> = HashSet::default();
    let mut sources: HashSet<Reg> = HashSet::default();
    // Liveness of the registers a `Release` asks about, solved per
    // register (#463: a whole function's took most of a long function's
    // lowering).
    let mut live = quarz_ir::live::RegLive::new(f);
    for (site, dst, src) in moves {
        if removed.contains(&dst) || sources.contains(&dst) || removed.contains(&src) {
            continue;
        }
        let src_defs = defs_at(&reach, site.0, site.1, src);
        let mut holds = Holds::new(&reach, site, &[dst, src]);
        let mut ok = true;
        let mut reads: Vec<Site> = Vec::new();
        let mut term_reads: Vec<usize> = Vec::new();
        let mut drops: Vec<Site> = Vec::new();
        // A read in a handler (entered from anywhere in its region) may
        // see the copy: it stays, unless it is a `Release` that goes with
        // the copy (`handler_release_goes`; then, as every deleted release,
        // `keep_justified` asks `kept_read_after` of it on the result).
        let (unknown, unknown_terms) = reach.unknown_reads(f, dst);
        let unknown: HashSet<Site> = unknown.into_iter().collect();
        if !unknown_terms.is_empty()
            || !unknown
                .iter()
                .all(|&u| handler_release_goes(f, &reach, &mut live, site, dst, src, u))
        {
            continue;
        }
        drops.extend(unknown.iter().copied());
        let (dst_reads, dst_terms) = reach.reads_of(f, site, dst);
        for (ubi, uii) in dst_reads {
            // (Judged above.)
            if unknown.contains(&(ubi, uii)) {
                continue;
            }
            let here = defs_at(&reach, ubi, uii, dst);
            let inst = &f.blocks[ubi].insts[uii];
            // A `Release` of the copy may release the source instead
            // (`releases_only_src`).
            let is_release = matches!(inst, Inst::Release { .. });
            let releases_only_src =
                is_release && releases_only_src(&reach, &mut live, src, (ubi, uii));
            if here.len() != 1
                || (consumes(inst, dst) && !is_release)
                || defs_at(&reach, ubi, uii, src) != src_defs
            {
                ok = false;
                break;
            }
            if !holds.at(ubi, uii) {
                ok = false;
                break;
            }
            if is_release && !releases_only_src {
                // Otherwise, when the source still holds the value after
                // it, releasing the copy only lowers its count, which
                // nothing can tell: it goes with the copy. When the source
                // does not (a temporary that a later write overwrites,
                // its last read moving it on), the value would be released
                // there, before the copy's scope ends (a `deinitialize`
                // runs early): the copy stays.
                let src_live_after = live.live_before(ubi, uii + 1, src);
                if !src_live_after {
                    ok = false;
                    break;
                }
                drops.push((ubi, uii));
            } else {
                reads.push((ubi, uii));
            }
        }
        if ok {
            for bi in dst_terms {
                let n = f.blocks[bi].insts.len();
                let here = defs_at(&reach, bi, n, dst);
                if here.len() != 1 || defs_at(&reach, bi, n, src) != src_defs {
                    ok = false;
                    break;
                }
                if !holds.at(bi, n) {
                    ok = false;
                    break;
                }
                term_reads.push(bi);
            }
        }
        if !ok {
            continue;
        }
        removed.insert(dst);
        sources.insert(src);
        decided.push(Decided {
            site,
            dst,
            src,
            drops,
            reads,
            term_reads,
        });
    }
    keep_justified(f, &mut decided);
    if decided.is_empty() {
        return None;
    }
    let delete = deleted_sites(&decided);
    // (The input, unchanged so far, and what was found on it, for the
    // checker.)
    let before = seen.is_some().then(|| f.clone());
    let live = before.as_ref().map(|b| live.on(b));
    rewrite(f, &decided, &delete);
    removed.extend(sources);
    if let (Some(seen), Some(old), Some(live)) = (seen, &before, live) {
        let mut deleted: Vec<Site> = delete.into_iter().collect();
        deleted.sort_unstable();
        seen(Shown {
            old,
            new: f,
            deleted: &deleted,
            round,
            reach: &reach,
            live,
        });
    }
    Some(removed)
}
