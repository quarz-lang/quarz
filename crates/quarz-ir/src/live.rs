//! Register liveness over QIR, and the reads that are a register's
//! last: where its value can be moved out instead of copied (no count
//! increment now, no release later), so that a collection passed on
//! stays uniquely referenced and is updated in place. Lowering writes
//! the moves into the code (`mark_moves`: `Take`, `Call::moved`) for
//! the interpreter, which cannot afford a lookup per instruction; the
//! compiled backends also use `last_reads` directly. A call's callee
//! takes the parameters out of an argument list the call owns (see
//! `Activation::args_owned` in the VM).

use crate::{
    Block, BlockId, Constant, FastOp, FuncKind, Function, Inst, Reg, Regs, RtMethod, RtParamKind,
    Term,
};

/// The blocks control can go to from `b` (its handler included: it can
/// be entered from any of its instructions).
pub fn successors(b: &Block) -> Vec<BlockId> {
    let mut v = match &b.term {
        Term::Jump(t) => vec![*t],
        Term::Branch { then, els, .. } => vec![*then, *els],
        _ => vec![],
    };
    if let Some(h) = b.handler {
        v.push(h.block);
    }
    v
}

/// One of `liveness`'s sets: the registers that may be read before being
/// written from one point on.
#[derive(Clone, Copy)]
pub struct LiveSet<'a>(&'a [u64]);

impl LiveSet<'_> {
    /// Whether `r` is in the set. (A register the function does not have
    /// is in none: `liveness` panics on a function that names one.)
    pub fn has(self, r: Reg) -> bool {
        (self.0.get(r as usize / 64)).is_some_and(|w| w >> (r % 64) & 1 == 1)
    }
}

/// `liveness`'s result: a set for each point of each block, as bit sets
/// (one word for 64 registers).
pub struct Liveness {
    /// Words in a set.
    words: usize,
    /// Per block, where its first set starts in `bits`, and one more
    /// entry for the end.
    starts: Vec<usize>,
    bits: Vec<u64>,
}

impl Liveness {
    /// The points of block `b`: its instructions and its terminator.
    pub fn points(&self, b: usize) -> usize {
        (self.starts[b + 1] - self.starts[b]) / self.words.max(1)
    }

    /// The set at point `i` of block `b`, if the block has that point.
    pub fn try_at(&self, b: usize, i: usize) -> Option<LiveSet<'_>> {
        if b + 1 >= self.starts.len() || i >= self.points(b) {
            return None;
        }
        let from = self.starts[b] + i * self.words;
        Some(LiveSet(&self.bits[from..from + self.words]))
    }

    /// The set at point `i` of block `b`.
    pub fn at(&self, b: usize, i: usize) -> LiveSet<'_> {
        self.try_at(b, i).expect("a point of the block")
    }

    /// Whether `r` may be read before being written from point `i` of
    /// block `b` on.
    pub fn get(&self, b: usize, i: usize, r: Reg) -> bool {
        self.at(b, i).has(r)
    }

    /// Every set as a list of `nregs` answers, `result[b][i][r]`: for the
    /// compiled back end, which copies a point's set and reads it by
    /// index.
    pub fn to_lists(&self, nregs: usize) -> Vec<Vec<Vec<bool>>> {
        (0..self.starts.len() - 1)
            .map(|b| {
                (0..self.points(b))
                    .map(|i| {
                        let at = self.at(b, i);
                        (0..nregs).map(|r| at.has(r as Reg)).collect()
                    })
                    .collect()
            })
            .collect()
    }
}

/// Liveness: `result.get(b, i, r)` says whether register `r` may be read
/// before being written from instruction `i` of block `b` on (index
/// `insts.len()` stands for the terminator). A block's handler can be
/// entered from any of its instructions, so what the handler reads is
/// live throughout the block.
///
/// The sets at each block's entry are the least solution of what the
/// walk of a block computes from the sets of the blocks after it. A
/// block's walk, taken as a whole, is `(out - written) | read | handler`:
/// `out` the union over its successors (its handler among them),
/// `written` the registers its instructions write, `read` those an
/// instruction or the terminator reads with no write before in the
/// block, and `handler` the handler's own set, which every instruction
/// adds again (so a block with a handler and no instruction adds it only
/// as part of `out`).
pub fn liveness(f: &Function) -> Liveness {
    let nblocks = f.blocks.len();
    // (At least one word, so that a block's points can be counted from
    // its sets' length in a function without registers.)
    let words = (f.nregs as usize).div_ceil(64).max(1);
    let set = |bits: &mut [u64], r: Reg| bits[r as usize / 64] |= 1 << (r % 64);
    let clear = |bits: &mut [u64], r: Reg| bits[r as usize / 64] &= !(1 << (r % 64));
    let uses_defs: Vec<Vec<(Regs, Regs)>> = f
        .blocks
        .iter()
        .map(|blk| blk.insts.iter().map(|i| (i.uses(), i.defs())).collect())
        .collect();
    // (A register past the function's would have a bit in the last
    // word, or none: refused here, where every one named goes by.)
    let known = |r: Reg| {
        assert!(
            r < f.nregs,
            "r{r} past the {} registers of {}",
            f.nregs,
            f.name
        )
    };
    // Per block: `read` and `written`, each `words` long.
    let mut read = vec![0u64; nblocks * words];
    let mut written = vec![0u64; nblocks * words];
    for (bi, blk) in f.blocks.iter().enumerate() {
        let read = &mut read[bi * words..(bi + 1) * words];
        let written = &mut written[bi * words..(bi + 1) * words];
        if let Some(r) = blk.term.uses() {
            known(r);
            set(read, r);
        }
        for (u, d) in uses_defs[bi].iter().rev() {
            for r in d {
                known(*r);
                clear(read, *r);
                set(written, *r);
            }
            for r in u {
                known(*r);
                set(read, *r);
            }
        }
    }
    let succs: Vec<Vec<BlockId>> = f.blocks.iter().map(successors).collect();
    // The union of the sets at the entry of `bi`'s successors.
    let out_of = |bi: usize, live_in: &[u64], out: &mut [u64]| {
        out.fill(0);
        for s in &succs[bi] {
            let from = &live_in[*s as usize * words..(*s as usize + 1) * words];
            for (o, v) in out.iter_mut().zip(from) {
                *o |= *v;
            }
        }
    };
    let mut live_in = vec![0u64; nblocks * words];
    let mut next = vec![0u64; words];
    let mut changed = true;
    while changed {
        changed = false;
        for bi in (0..nblocks).rev() {
            out_of(bi, &live_in, &mut next);
            let handler = (f.blocks[bi].handler)
                .filter(|_| !uses_defs[bi].is_empty())
                .map(|h| h.block as usize);
            for w in 0..words {
                let mut v = (next[w] & !written[bi * words + w]) | read[bi * words + w];
                if let Some(h) = handler {
                    v |= live_in[h * words + w];
                }
                next[w] = v;
            }
            let mine = &mut live_in[bi * words..(bi + 1) * words];
            if mine != &next[..] {
                mine.copy_from_slice(&next);
                changed = true;
            }
        }
    }
    // Each block's sets: the one at its end, then stepping backwards.
    let mut starts = Vec::with_capacity(nblocks + 1);
    let mut at = 0;
    for blk in &f.blocks {
        starts.push(at);
        at += (blk.insts.len() + 1) * words;
    }
    starts.push(at);
    let mut bits = vec![0u64; at];
    let mut live = vec![0u64; words];
    for (bi, blk) in f.blocks.iter().enumerate() {
        out_of(bi, &live_in, &mut live);
        if let Some(r) = blk.term.uses() {
            set(&mut live, r);
        }
        let row = |i: usize| starts[bi] + i * words..starts[bi] + (i + 1) * words;
        bits[row(blk.insts.len())].copy_from_slice(&live);
        let handler = blk.handler.map(|h| h.block as usize);
        for (i, (u, d)) in uses_defs[bi].iter().enumerate().rev() {
            for r in d {
                clear(&mut live, *r);
            }
            for r in u {
                set(&mut live, *r);
            }
            if let Some(h) = handler {
                for (l, v) in live.iter_mut().zip(&live_in[h * words..(h + 1) * words]) {
                    *l |= *v;
                }
            }
            bits[row(i)].copy_from_slice(&live);
        }
    }
    Liveness {
        words,
        starts,
        bits,
    }
}

/// `RegLive`'s `edges`: per block, per register.
type Edges = (Vec<Vec<BlockId>>, Vec<Vec<BlockId>>);

/// One register's liveness at a time, solved when first asked for: what
/// `liveness` says of that register, without `liveness`'s set of every
/// register at every instruction, which grows with the product of a
/// function's registers and instructions (a test runner's function over
/// many test files, #463). Its block-level solution (live at each block's
/// entry) is kept per register; a question scans one block.
pub struct RegLive<'f> {
    f: &'f Function,
    uses_defs: Vec<Vec<(Regs, Regs)>>,
    /// For the solver, made at the first question: the blocks that go to
    /// each block (by its end, or to it as their handler), and the blocks
    /// that read each register (an instruction's operand, the
    /// terminator's), ascending.
    edges: Option<Edges>,
    live_in: rustc_hash::FxHashMap<Reg, Vec<bool>>,
}

impl<'f> RegLive<'f> {
    pub fn new(f: &'f Function) -> RegLive<'f> {
        let uses_defs: Vec<Vec<(Regs, Regs)>> = f
            .blocks
            .iter()
            .map(|blk| blk.insts.iter().map(|i| (i.uses(), i.defs())).collect())
            .collect();
        RegLive {
            f,
            uses_defs,
            edges: None,
            live_in: rustc_hash::FxHashMap::default(),
        }
    }

    /// The same facts, asked of `f`, a copy of the function they were
    /// found for, which must equal it (debug builds compare their
    /// instructions, terminators and handlers). Copy propagation hands a round's
    /// to the QIR verifier with the round's input this way.
    pub fn on<'g>(self, f: &'g Function) -> RegLive<'g> {
        debug_assert!(
            self.f.nregs == f.nregs
                && self.f.blocks.len() == f.blocks.len()
                && self
                    .f
                    .blocks
                    .iter()
                    .zip(&f.blocks)
                    .all(|(a, b)| a.insts == b.insts && a.term == b.term && a.handler == b.handler),
            "RegLive::on: another function"
        );
        RegLive {
            f,
            uses_defs: self.uses_defs,
            edges: self.edges,
            live_in: self.live_in,
        }
    }

    /// Whether `r` may be read before being written from instruction `i`
    /// of block `b` on (`i` the block's length: its terminator), as
    /// `liveness(f).get(b, i, r)`.
    pub fn live_before(&mut self, b: usize, i: usize, r: Reg) -> bool {
        if !self.live_in.contains_key(&r) {
            if self.edges.is_none() {
                self.edges = Some(self.edges_of());
            }
            let solved = self.solve(r);
            self.live_in.insert(r, solved);
        }
        let live = self.scan(&self.live_in[&r], b, i, r);
        // (Debug builds check it against `liveness` where that is cheap.)
        #[cfg(debug_assertions)]
        {
            let insts: usize = self.f.blocks.iter().map(|b| b.insts.len() + 1).sum();
            if insts * self.f.nregs as usize <= 1 << 16 {
                assert_eq!(
                    live,
                    liveness(self.f).get(b, i, r),
                    "RegLive disagrees with liveness on r{r} at block {b}, instruction {i}"
                );
            }
        }
        live
    }

    /// Each block's predecessors (a handler's are the blocks it covers)
    /// and, for each register, the blocks that read it, in block order:
    /// what `solve` walks.
    fn edges_of(&self) -> Edges {
        let mut preds: Vec<Vec<BlockId>> = vec![Vec::new(); self.f.blocks.len()];
        let mut readers: Vec<Vec<BlockId>> = vec![Vec::new(); self.f.nregs as usize];
        for (b, blk) in self.f.blocks.iter().enumerate() {
            let b = b as BlockId;
            // (Its handler among them. Blocks come in order, so one that
            // names a target twice is the list's last.)
            for s in successors(blk) {
                if preds[s as usize].last() != Some(&b) {
                    preds[s as usize].push(b);
                }
            }
            let read = self.uses_defs[b as usize]
                .iter()
                .flat_map(|(u, _)| u.iter().copied());
            for r in read.chain(blk.term.uses()) {
                if readers[r as usize].last() != Some(&b) {
                    readers[r as usize].push(b);
                }
            }
        }
        (preds, readers)
    }

    /// `r` live at each block's entry: a fixpoint, as `liveness`'s.
    fn solve(&self, r: Reg) -> Vec<bool> {
        let (preds, readers) = self.edges.as_ref().expect("made before the first solve");
        // The least solution, from the blocks that read `r` back through
        // those that go to a block it is live into: a block is looked at
        // again only when one it goes to changed (a register read in a
        // few blocks of a large function costs those blocks, not the
        // function, #2162).
        let mut live_in = vec![false; self.f.blocks.len()];
        let mut work: Vec<BlockId> = readers[r as usize].clone();
        while let Some(b) = work.pop() {
            let b = b as usize;
            if !live_in[b] && self.scan(&live_in, b, 0, r) {
                live_in[b] = true;
                work.extend(&preds[b]);
            }
        }
        live_in
    }

    /// `r` live before instruction `i` of block `b`, given its liveness
    /// at the blocks' entries: `liveness`'s walk, for one register.
    fn scan(&self, live_in: &[bool], b: usize, i: usize, r: Reg) -> bool {
        let blk = &self.f.blocks[b];
        let mut live =
            successors(blk).iter().any(|s| live_in[*s as usize]) || blk.term.uses() == Some(r);
        // (A handler can be entered from any of the block's instructions.)
        let handler = blk.handler.is_some_and(|h| live_in[h.block as usize]);
        for (u, d) in self.uses_defs[b][i..].iter().rev() {
            if d.contains(&r) {
                live = false;
            }
            if u.contains(&r) || handler {
                live = true;
            }
        }
        live
    }
}

/// For each instruction (`result[b][i]`), the registers it reads for the
/// last time: it reads them once, and nothing reads them after it before
/// they are written again (by itself, possibly). Such a value can be moved out of its register.
pub fn last_reads_from(f: &Function, live: &[Vec<Vec<bool>>]) -> Vec<Vec<Vec<Reg>>> {
    last_reads_by(f, |b, i, r| live[b][i][r as usize])
}

/// `last_reads_from`, with the liveness as a question: whether `r` is
/// live from point `i` of block `b` on.
fn last_reads_by(f: &Function, live: impl Fn(usize, usize, Reg) -> bool) -> Vec<Vec<Vec<Reg>>> {
    f.blocks
        .iter()
        .enumerate()
        .map(|(bi, blk)| {
            blk.insts
                .iter()
                .enumerate()
                .map(|(ii, inst)| {
                    let uses = inst.uses();
                    let defs = inst.defs();
                    // Dead after it, or overwritten by it.
                    let mut out: Vec<Reg> = uses
                        .iter()
                        .copied()
                        .filter(|r| {
                            (!live(bi, ii + 1, *r) || defs.contains(r))
                                && uses.iter().filter(|u| *u == r).count() == 1
                        })
                        .collect();
                    out.sort_unstable();
                    out.dedup();
                    out
                })
                .collect()
        })
        .collect()
}

/// `last_reads_from` with its own liveness.
pub fn last_reads(f: &Function) -> Vec<Vec<Vec<Reg>>> {
    let live = liveness(f);
    last_reads_by(f, |b, i, r| live.get(b, i, r))
}

/// The natives `own_dying_receivers` owns a dying receiver for: each has
/// an owned twin in the runtime (`owned!`, the `qzo.` symbol) that
/// updates a uniquely referenced receiver in place and answers it. Six
/// have `OwnedCall`'s fast paths in the interpreter and the compiled
/// code; `Array#+` and `Array#concat` go by their twins (#2255: `xs +=
/// ys`, and each link of `a + b + c` after the first, append in place).
pub const IN_PLACE_NATIVES: [&str; 8] = [
    "Array#+",
    "Array#concat",
    "Array#push",
    "Array#set",
    "Hash#put",
    "Hash#delete",
    "Set#add",
    "Set#delete",
];

/// The natives whose answer for a receiver of their class is `Value::eq`'s
/// (the interpreter's equality of two values), so that `Object#!=` there,
/// which answers `!Value::eq` for any receiver that is not an object
/// (`obj_ne`), is their negation: the lowering rewrites a call of
/// `Object#!=` whose every receiver runs one of these for `==` into that
/// call and a `Not` (`quarz_lower::devirt::negate_eq`, #795). A key added
/// here must be covered by the test that compares the native with
/// `Value::eq` and with `!obj_ne` (`ne_negates_eq` in
/// `crates/quarz-cli/tests/builtins.rs`).
pub const NE_NEGATES_EQ: [&str; 2] = ["String#==", "Bytes#=="];

/// Whether field `index` of class `class` is one `FieldTake` may take
/// (#704): a `data` type's (its fields are set once, by its constructor)
/// value field (`field_slots`) of a class type (`RtField::classes`, by
/// resolved id) that is an `Array`, `Hash`, `Set`, `String` or `Bytes`
/// (the classes whose in-place updates test for a unique reference),
/// every class it names one of those or `Int`, `Float`, `Bool`, `Symbol`,
/// `Nil`, `Time` or `Duration`: the prelude's, which a program cannot
/// redefine (classes are not reopened) nor give a `deinitialize` (an
/// extension declares none), so their release runs nothing and where the
/// taken value's contents are released cannot be told from where the
/// object's would have been. Conservative: anything else (a class of the
/// program, a type parameter, a union) is not taken.
pub fn takeable_field(
    classes: &[crate::RtClass],
    builtin: &crate::RtBuiltin,
    class: crate::ClassId,
    index: u32,
) -> bool {
    let Some(c) = classes.get(class as usize) else {
        return false;
    };
    if c.kind != crate::RtClassKind::Data {
        return false;
    }
    let slots = crate::field_slots(&c.fields);
    let i = index as usize;
    let collections = [
        builtin.array,
        builtin.hash,
        builtin.set,
        builtin.string,
        builtin.bytes,
    ];
    let contents = [
        builtin.int,
        builtin.float,
        builtin.bool_,
        builtin.symbol,
        builtin.nil,
        builtin.time,
        builtin.duration,
    ];
    let named = &c.fields[i].classes;
    slots.kinds.get(i) == Some(&crate::FieldKind::Value)
        && named.first().is_some_and(|h| collections.contains(h))
        && named
            .iter()
            .all(|k| collections.contains(k) || contents.contains(k))
}

/// Whether `FieldGet` `inst` (at instruction `i` of block `b`) may be a
/// `FieldTake` (#704): a field `takeable_field` allows, of an object
/// whose class is known statically (`class`, exact: a `data` type has no
/// subclasses), read through a register that holds a count of its own
/// (not a borrowed element's, the only registers compiled code reads
/// without one: `ArrayGetReg`'s `borrow`) and is read for the last time
/// here, once, into another register. In a function with no handler:
/// conservative, as an unwind into one would enter with every register
/// owned, and a handler's code may read a register `mark_moves` thinks
/// dead on the normal path (the field would then be seen nil). The QIR
/// verifier checks the same (`verify::check_field_takes`).
pub fn field_take_allowed(
    f: &Function,
    classes: &[crate::RtClass],
    builtin: &crate::RtBuiltin,
    last: &[Vec<Vec<Reg>>],
    b: usize,
    i: usize,
) -> bool {
    let (Inst::FieldGet {
        dst,
        obj,
        index,
        class,
        ..
    }
    | Inst::FieldTake {
        dst,
        obj,
        index,
        class,
    }) = &f.blocks[b].insts[i]
    else {
        return false;
    };
    *class != u32::MAX
        && dst != obj
        && takeable_field(classes, builtin, *class, *index)
        && last[b][i].contains(obj)
        && f.blocks.iter().all(|blk| blk.handler.is_none())
        && !f.blocks.iter().any(|blk| {
            blk.insts
                .iter()
                .any(|x| matches!(x, Inst::ArrayGetReg { dst, borrow: true, .. } if dst == obj))
        })
}

/// Turn each `FieldGet` that `field_take_allowed` allows into a
/// `FieldTake`. Run after `mark_moves` and `own_dying_receivers` (which
/// inserts; nothing renumbers after): the last reads are computed here.
pub fn take_dying_fields(f: &mut Function, classes: &[crate::RtClass], builtin: &crate::RtBuiltin) {
    let last = last_reads(f);
    let mut sites = Vec::new();
    for (b, blk) in f.blocks.iter().enumerate() {
        for (i, inst) in blk.insts.iter().enumerate() {
            if matches!(inst, Inst::FieldGet { .. })
                && field_take_allowed(f, classes, builtin, &last, b, i)
            {
                sites.push((b, i));
            }
        }
    }
    for (b, i) in sites {
        if let Inst::FieldGet {
            dst,
            obj,
            index,
            class,
            ..
        } = f.blocks[b].insts[i].clone()
        {
            f.blocks[b].insts[i] = Inst::FieldTake {
                dst,
                obj,
                index,
                class,
            };
        }
    }
}

/// A call to one of the `IN_PLACE_NATIVES` that reads its receiver
/// register for the last time becomes an `OwnedCall` on it: the
/// collection moves into the call and is updated in place (`xs.push(v)`
/// as a method's result, say). An `OwnedCall` leaves its result in the
/// receiver's register, which is dead here; the result then moves from
/// there to the call's destination (a `Take` after the call, which is
/// marked `unused`), so that the dead register keeps no second reference
/// to the collection: one kept there until the register's number is
/// written again made the next update of the result copy it
/// (`x.delete(k).put(k, v)`, #2254). Run after `mark_moves`.
pub fn own_dying_receivers(f: &mut Function, in_place: &[bool]) {
    for blk in f.blocks.iter_mut() {
        // (Backwards: an insertion leaves the earlier indices as they are.)
        for at in (0..blk.insts.len()).rev() {
            let Inst::Call {
                dst,
                kind: crate::CallKind::Method(mid),
                recv: Some(r),
                args,
                splat: false,
                kw,
                kw_splat: None,
                block: None,
                own_block: _,
                moved,
                kw_moved,
                recv_classes: _,
                recv_class_objects: _,
                on_self: _,
            } = &mut blk.insts[at]
            else {
                continue;
            };
            if *moved & crate::MOVED_RECV == 0
                || !in_place.get(*mid as usize).copied().unwrap_or(false)
            {
                continue;
            }
            let (dst, r) = (*dst, *r);
            blk.insts[at] = Inst::OwnedCall {
                dst,
                method: *mid,
                recv: crate::VarLoc::Reg(r),
                args: std::mem::take(args),
                kw: std::mem::take(kw),
                unused: dst != r,
                // The call's own decision, its arguments' bits.
                moved: *moved & !crate::MOVED_RECV,
                kw_moved: *kw_moved,
            };
            if dst != r {
                blk.insts.insert(at + 1, Inst::Take { dst, src: r });
                let line = blk.lines[at];
                blk.lines.insert(at + 1, line);
            }
        }
    }
}

/// The keyword arguments a call reads for the last time (`dying`), bit
/// `i` for `kw[i]`, the first 64 (`Inst::Call::kw_moved`, #1180): the
/// same test as its positional arguments'. A compiled direct call asks
/// the same of each register itself (`last_reads_from`, the AOT's
/// `movable`), for every keyword it lays out.
fn kw_bits(kw: &[(u32, Reg)], dying: &dyn Fn(Reg) -> bool) -> u64 {
    let mut bits = 0u64;
    for (i, (_, r)) in kw.iter().enumerate().take(crate::MOVED_KWARGS) {
        if dying(*r) {
            bits |= 1 << i;
        }
    }
    bits
}

/// Write the moves into the function, for the interpreter and the
/// compiled backends alike: a `Move` that is its source's last read
/// becomes a `Take`, and a call records which of its receiver and
/// arguments it reads for the last time (`Inst::Call::moved`, and an
/// `OwnedCall`'s arguments in `Inst::OwnedCall::moved`). Run once,
/// after the optimizations that move instructions around.
///
/// The same answer as `last_reads`, computed with bit sets per block
/// rather than a set per instruction: this runs on every function of
/// every program, the prelude's included, at each start.
pub fn mark_moves(f: &mut Function, heap: &[bool]) {
    let nblocks = f.blocks.len();
    // A borrowed element (see `ArrayGetReg`'s `borrow`) owns nothing to
    // move.
    let borrowed = borrowed_regs(f);
    let words = (f.nregs as usize).div_ceil(64);
    let set = |s: &mut [u64], r: Reg| s[r as usize / 64] |= 1 << (r % 64);
    let unset = |s: &mut [u64], r: Reg| s[r as usize / 64] &= !(1 << (r % 64));
    let has = |s: &[u64], r: Reg| s[r as usize / 64] & (1 << (r % 64)) != 0;
    // Per block: the registers read before any write (`up`) and those
    // written (`kill`); then the live sets at entry to a fixed point:
    // in = up | (out & !kill) | handler's in (the handler can be entered
    // from any instruction).
    let mut up = vec![vec![0u64; words]; nblocks];
    let mut kill = vec![vec![0u64; words]; nblocks];
    // Each instruction's reads and writes, kept for the second walk.
    let ud: Vec<Vec<(Regs, Regs)>> = f
        .blocks
        .iter()
        .map(|blk| blk.insts.iter().map(|i| (i.uses(), i.defs())).collect())
        .collect();
    for (bi, blk) in f.blocks.iter().enumerate() {
        if let Some(r) = blk.term.uses() {
            set(&mut up[bi], r);
        }
        for (uses, defs) in ud[bi].iter().rev() {
            for r in defs {
                unset(&mut up[bi], *r);
                set(&mut kill[bi], *r);
            }
            for r in uses {
                set(&mut up[bi], *r);
            }
        }
    }
    let succ: Vec<Vec<BlockId>> = f.blocks.iter().map(successors).collect();
    let mut live_in = vec![vec![0u64; words]; nblocks];
    let out_of = |bi: usize, live_in: &[Vec<u64>], out: &mut Vec<u64>| {
        out.clear();
        out.resize(words, 0);
        for s in &succ[bi] {
            for (o, v) in out.iter_mut().zip(&live_in[*s as usize]) {
                *o |= v;
            }
        }
    };
    let mut out = Vec::with_capacity(words);
    let mut new = vec![0u64; words];
    let mut changed = true;
    while changed {
        changed = false;
        for bi in (0..nblocks).rev() {
            out_of(bi, &live_in, &mut out);
            let blk = &f.blocks[bi];
            for (w, n) in new.iter_mut().enumerate() {
                *n = up[bi][w] | (out[w] & !kill[bi][w]);
            }
            if let (Some(h), false) = (blk.handler, blk.insts.is_empty()) {
                for (n, v) in new.iter_mut().zip(&live_in[h.block as usize]) {
                    *n |= v;
                }
            }
            if new != live_in[bi] {
                live_in[bi].copy_from_slice(&new);
                changed = true;
            }
        }
    }
    // Each block backwards from its end: `live` is what is read after
    // the instruction at hand.
    let mut live = Vec::with_capacity(words);
    let mut dead = Vec::new();
    for (bi, (blk, ud)) in f.blocks.iter_mut().zip(&ud).enumerate() {
        out_of(bi, &live_in, &mut live);
        // Copies and constants nothing reads, into registers that never
        // hold a counted value (overwriting one releases it, which must
        // stay): dropped below.
        dead.clear();
        dead.resize(blk.insts.len(), false);
        let handler = blk.handler.map(|h| &live_in[h.block as usize]);
        if let Some(r) = blk.term.uses() {
            set(&mut live, r);
        }
        for (k, (inst, (uses, defs))) in blk.insts.iter_mut().zip(ud).enumerate().rev() {
            if let Inst::LoadConst { dst, .. } | Inst::Move { dst, .. } = inst {
                if !has(&live, *dst) && !uses.contains(dst) && !heap[*dst as usize] {
                    dead[k] = true;
                    continue;
                }
            }
            // Dead after it, or overwritten by it; read once by it (a
            // register passed twice, or as an `OwnedCall`'s receiver and
            // an argument, is copied); and owning its value (a borrowed
            // element owns nothing to move). A variable whose release is
            // observable is read by its `Release` after, so live here.
            let dying = |r: Reg| {
                (!has(&live, r) || defs.contains(&r))
                    && uses.iter().filter(|u| **u == r).count() == 1
                    && !borrowed[r as usize]
            };
            match inst {
                Inst::Move { dst, src } if dst != src && dying(*src) => {
                    *inst = Inst::Take {
                        dst: *dst,
                        src: *src,
                    };
                }
                // A result nothing reads is not stored (see the field);
                // the arguments read for the last time move in (#1028).
                Inst::OwnedCall {
                    dst,
                    args,
                    kw,
                    unused,
                    moved,
                    kw_moved,
                    ..
                } => {
                    *unused = !has(&live, *dst);
                    let mut bits = 0u64;
                    for (i, a) in args.iter().enumerate().take(crate::MOVED_ARGS) {
                        if dying(*a) {
                            bits |= 1 << i;
                        }
                    }
                    *moved = bits;
                    *kw_moved = kw_bits(kw, &dying);
                }
                Inst::Call {
                    recv,
                    args,
                    splat: false,
                    kw,
                    moved,
                    kw_moved,
                    ..
                } => {
                    *kw_moved = kw_bits(kw, &dying);
                    let mut bits = 0u64;
                    for (i, a) in args.iter().enumerate().take(crate::MOVED_ARGS) {
                        if dying(*a) {
                            bits |= 1 << i;
                        }
                    }
                    if recv.is_some_and(dying) {
                        bits |= crate::MOVED_RECV;
                    }
                    *moved = bits;
                }
                _ => {}
            }
            for r in defs {
                unset(&mut live, *r);
            }
            for r in uses {
                set(&mut live, *r);
            }
            if let Some(h) = handler {
                for (l, v) in live.iter_mut().zip(h) {
                    *l |= v;
                }
            }
        }
        // The lines go with their instructions (parallel to them).
        let mut k = 0;
        blk.insts.retain(|_| {
            k += 1;
            !dead[k - 1]
        });
        let mut k = 0;
        blk.lines.retain(|_| {
            k += 1;
            !dead.get(k - 1).copied().unwrap_or(false)
        });
    }
}

/// The registers that hold borrowed array elements (`ArrayGetReg` with
/// `borrow`: the lowering keeps such a register to itself).
pub fn borrowed_regs(f: &Function) -> Vec<bool> {
    let mut b = vec![false; f.nregs as usize];
    for blk in &f.blocks {
        for inst in &blk.insts {
            if let Inst::ArrayGetReg {
                dst, borrow: true, ..
            } = inst
            {
                b[*dst as usize] = true;
            }
        }
    }
    b
}

/// Which registers may ever hold a reference-counted value (the others
/// need no release at exit). The compiled backends release by it, and
/// register sharing keeps the two kinds apart so as not to widen it.
pub fn heap_possible(f: &Function, methods: &[RtMethod]) -> Vec<bool> {
    heap_possible_in(f.nregs, &f.blocks, &f.consts, f.kind, methods)
}

/// `heap_possible` of a function given by its parts: what the interpreter
/// keeps of one (`FuncInfo` and the blocks), which checks it against the
/// values its registers hold (`QUARZ_VERIFY`, #536 step 9).
pub fn heap_possible_in(
    nregs: u32,
    blocks: &[Block],
    consts: &[Constant],
    kind: FuncKind,
    methods: &[RtMethod],
) -> Vec<bool> {
    let mut heap = vec![false; nregs as usize];
    // Copies carry whatever their source may hold: to a fixpoint.
    let mut moves: Vec<(Reg, Reg)> = Vec::new();
    let mut mark = |r: Reg| heap[r as usize] = true;
    for blk in blocks {
        for inst in &blk.insts {
            // (A call through a typed entry leaves a number, but a result
            // that did not fit is boxed in the home for the interpreter,
            // so its register is still released at exit.)
            match inst {
                Inst::Move { dst, src } | Inst::Take { dst, src } => moves.push((*dst, *src)),
                // A parameter declared Int/Float is a number (checked
                // once; a BigInt sends the function to the interpreter,
                // and its home is released at exit).
                Inst::Arg { dst, index } => {
                    if !numeric_param_of(kind, methods, *index) {
                        mark(*dst);
                    }
                }
                Inst::LoadConst { dst, idx } => {
                    if !matches!(
                        consts[*idx as usize],
                        Constant::Nil | Constant::Bool(_) | Constant::Int(_) | Constant::Float(_)
                    ) {
                        mark(*dst);
                    }
                }
                Inst::BinOp { dst, op, .. } => {
                    // Arithmetic may overflow into a BigInt.
                    if !matches!(
                        op,
                        FastOp::Lt
                            | FastOp::Le
                            | FastOp::Gt
                            | FastOp::Ge
                            | FastOp::Eq
                            | FastOp::Ne
                            | FastOp::Cmp
                    ) {
                        mark(*dst);
                    }
                }
                Inst::HasArg { .. }
                | Inst::Not { .. }
                | Inst::IsNil { .. }
                | Inst::IsArray { .. }
                | Inst::IsHash { .. }
                | Inst::IsObject { .. }
                | Inst::Len { .. }
                | Inst::ClassIsA { .. }
                | Inst::ClassIs { .. }
                | Inst::IsA { .. }
                | Inst::Equal { .. }
                | Inst::CaseEq { .. } => {}
                Inst::FieldGetByName { dst, .. } | Inst::HashGetSym { dst, .. } => mark(*dst),
                Inst::SelfRef { dst }
                | Inst::BlockParam { dst }
                | Inst::FrameGet { dst, .. }
                | Inst::FieldGet { dst, .. }
                | Inst::FieldTake { dst, .. }
                | Inst::ConstGet { dst, .. }
                | Inst::ClassRef { dst, .. }
                | Inst::VariantSingleton { dst, .. }
                | Inst::Call { dst, .. }
                | Inst::OwnedCall { dst, .. }
                | Inst::As { dst, .. }
                | Inst::MakeBlock { dst, .. }
                | Inst::MethodRef { dst, .. }
                | Inst::SymbolProc { dst, .. }
                | Inst::MakeArray { dst, .. }
                | Inst::MakeHash { dst, .. }
                | Inst::MakeRange { dst, .. }
                | Inst::MakeRegexp { dst, .. }
                | Inst::Interpolate { dst, .. }
                | Inst::ToSym { dst, .. }
                | Inst::ToArray { dst, .. }
                | Inst::ArrayGet { dst, .. }
                | Inst::ArrayGetReg { dst, .. }
                | Inst::ArrayWords { dst, .. }
                | Inst::ArrayNewWords { dst, .. }
                | Inst::ArraySlice { dst, .. }
                | Inst::ArraySliceReg { dst, .. }
                | Inst::ObjectFields { dst, .. }
                | Inst::HashRest { dst, .. }
                | Inst::CatchException { dst }
                | Inst::CatchAny { dst } => mark(*dst),
                // A number.
                Inst::ArrayGetWord { .. } | Inst::BytesIndex { .. } => {}
                Inst::ArrayIndex { dst, word, .. } => {
                    if word.is_none() {
                        mark(*dst);
                    }
                }
                Inst::FrameSet { .. }
                | Inst::FieldSet { .. }
                | Inst::ArrayPush { .. }
                | Inst::ArrayPushWord { .. }
                | Inst::ClearRegs { .. }
                | Inst::Release { .. }
                | Inst::Rescuing { .. }
                | Inst::MarkUsable { .. }
                | Inst::NoMatch { .. } => {}
            }
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for (dst, src) in &moves {
            if heap[*src as usize] && !heap[*dst as usize] {
                heap[*dst as usize] = true;
                changed = true;
            }
        }
    }
    heap
}

/// Whether parameter `index` of a method is declared Int or Float (a
/// positional one without a default): compiled code checks it once and
/// keeps it unboxed.
pub fn numeric_param(f: &Function, methods: &[RtMethod], index: u32) -> bool {
    numeric_param_of(f.kind, methods, index)
}

/// `numeric_param` of a function of kind `kind`.
pub fn numeric_param_of(kind: FuncKind, methods: &[RtMethod], index: u32) -> bool {
    let FuncKind::Method(mid) = kind else {
        return false;
    };
    methods
        .get(mid as usize)
        .and_then(|m| m.params.get(index as usize))
        .is_some_and(|p| {
            p.kind == RtParamKind::Positional
                && !p.has_default
                && matches!(p.ty.as_deref(), Some("Int" | "Float"))
        })
}

/// The slots of the frame its closure is made in that block function
/// `func` (and the blocks made inside it, however nested) reads or
/// writes: what `Task.blocking` exports of that frame.
fn closure_frame_uses(functions: &[Function], func: u32) -> Vec<u32> {
    let mut out = Vec::new();
    let mut seen = std::collections::HashSet::new();
    // (function, frames between its closure's frame and the frame seen)
    let mut work: Vec<(u32, i64)> = vec![(func, 0)];
    while let Some((id, base)) = work.pop() {
        if !seen.insert((id, base)) {
            continue;
        }
        let Some(f) = functions.get(id as usize) else {
            continue;
        };
        let facts = f.frame_facts();
        let own = i64::from(f.frame_size > 0);
        for &(depth, slot) in &facts.uses {
            if i64::from(depth) - own + base == 0 {
                out.push(slot);
            }
        }
        for &b in &facts.blocks {
            work.push((b, base - own));
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// What `Task.blocking` may move out of its caller's frame rather than
/// copy (#478), written into the block's `Function::takes`: for a call
/// `Task.blocking { ... }` in a function that owns its frame (not a
/// REPL input, whose frame later inputs see), the frame slots the block
/// uses that
/// - no other block made in the function may use (it shares the frame;
///   another `Task.blocking` block, dropped after its call, is a read at
///   its call),
/// - the function never reads again after the call: no read
///   (`FrameGet`, an in-place update of the slot, a block made that uses
///   it) on any path from the call, its handler included, before the slot
///   is written.
///
/// The block's closure must be made just for the call (read by nothing
/// else). The runtime takes the values out of the slots, leaving `nil`,
/// and the moves verifier checks that nothing reads them.
pub fn blocking_takes(functions: &mut [Function], blocking: &[bool]) {
    let mut found: Vec<(u32, Vec<u32>)> = Vec::new();
    for f in functions.iter() {
        if f.frame_size == 0 || f.kind == FuncKind::Repl {
            continue;
        }
        let calls = blocking_calls(f, blocking);
        if calls.is_empty() {
            continue;
        }
        // The slots each block made here uses.
        let mut makes: Vec<(u32, Vec<u32>)> = Vec::new();
        for inst in f.blocks.iter().flat_map(|b| &b.insts) {
            if let Inst::MakeBlock { func, .. } = inst {
                makes.push((*func, closure_frame_uses(functions, *func)));
            }
        }
        let nslots = f.frame_size as usize;
        let live = slot_liveness(f, &makes, nslots);
        // Another `Task.blocking` block reads its slots at its own call
        // only (it is dropped after): the liveness accounts for that.
        let once: Vec<u32> = calls.iter().map(|c| c.2).collect();
        for &(bi, ii, func) in &calls {
            // Made once, for this call only.
            if makes.iter().filter(|(g, _)| *g == func).count() != 1 {
                continue;
            }
            let uses = &makes.iter().find(|(g, _)| *g == func).unwrap().1;
            let after = &live[bi][ii + 1];
            let handler = f.blocks[bi].handler.map(|h| &live[h.block as usize][0]);
            let takes: Vec<u32> = uses
                .iter()
                .copied()
                .filter(|&s| (s as usize) < nslots)
                .filter(|&s| {
                    !makes
                        .iter()
                        .any(|(g, u)| *g != func && !once.contains(g) && u.contains(&s))
                })
                .filter(|&s| !after[s as usize] && !handler.is_some_and(|h| h[s as usize]))
                .collect();
            if !takes.is_empty() {
                found.push((func, takes));
            }
        }
    }
    for (func, takes) in found {
        functions[func as usize].takes = takes;
    }
}

/// The `Task.blocking` calls of `f` given a block made by a `MakeBlock`
/// earlier in the same basic block, whose register nothing else reads:
/// (block, instruction, the block's function).
fn blocking_calls(f: &Function, blocking: &[bool]) -> Vec<(usize, usize, u32)> {
    let mut reads: std::collections::HashMap<Reg, usize> = std::collections::HashMap::new();
    for blk in &f.blocks {
        for inst in &blk.insts {
            for r in inst.uses() {
                *reads.entry(r).or_default() += 1;
            }
        }
        if let Some(r) = blk.term.uses() {
            *reads.entry(r).or_default() += 1;
        }
    }
    let mut out = Vec::new();
    for (bi, blk) in f.blocks.iter().enumerate() {
        for (ii, inst) in blk.insts.iter().enumerate() {
            let Inst::Call {
                kind: crate::CallKind::Method(m),
                block: Some(b),
                ..
            } = inst
            else {
                continue;
            };
            if !blocking.get(*m as usize).copied().unwrap_or(false) || reads.get(b) != Some(&1) {
                continue;
            }
            // The block's closure: the last write of its register before
            // the call, a `MakeBlock`.
            let made = blk.insts[..ii].iter().rev().find(|i| i.defs().contains(b));
            if let Some(Inst::MakeBlock { func, .. }) = made {
                out.push((bi, ii, *func));
            }
        }
    }
    out
}

/// Frame-slot liveness: `result[b][i][s]` says whether slot `s` of the
/// function's own frame may be read before being written from
/// instruction `i` of block `b` on (`insts.len()`: the terminator). A
/// block made that uses a slot reads it (the closure may run any time
/// after); a block's handler can be entered from any of its
/// instructions.
fn slot_liveness(f: &Function, makes: &[(u32, Vec<u32>)], n: usize) -> Vec<Vec<Vec<bool>>> {
    let reads = |inst: &Inst| -> Vec<u32> {
        match inst {
            Inst::FrameGet { depth: 0, slot, .. }
            | Inst::OwnedCall {
                recv: crate::VarLoc::Frame { depth: 0, slot },
                ..
            } => vec![*slot],
            Inst::MakeBlock { func, .. } => makes
                .iter()
                .find(|(g, _)| g == func)
                .map(|(_, u)| u.clone())
                .unwrap_or_default(),
            _ => Vec::new(),
        }
    };
    let nb = f.blocks.len();
    let mut live_in: Vec<Vec<bool>> = vec![vec![false; n]; nb];
    let mut result: Vec<Vec<Vec<bool>>> = f
        .blocks
        .iter()
        .map(|b| vec![vec![false; n]; b.insts.len() + 1])
        .collect();
    let mut changed = true;
    while changed {
        changed = false;
        for bi in (0..nb).rev() {
            let blk = &f.blocks[bi];
            let mut cur = vec![false; n];
            match &blk.term {
                Term::Jump(t) => or_into(&mut cur, &live_in[*t as usize]),
                Term::Branch { then, els, .. } => {
                    or_into(&mut cur, &live_in[*then as usize]);
                    or_into(&mut cur, &live_in[*els as usize]);
                }
                _ => {}
            }
            let handler = blk.handler.map(|h| live_in[h.block as usize].clone());
            if let Some(h) = &handler {
                or_into(&mut cur, h);
            }
            result[bi][blk.insts.len()] = cur.clone();
            for (ii, inst) in blk.insts.iter().enumerate().rev() {
                if let Inst::FrameSet { depth: 0, slot, .. } = inst {
                    if let Some(c) = cur.get_mut(*slot as usize) {
                        *c = false;
                    }
                }
                for s in reads(inst) {
                    if let Some(c) = cur.get_mut(s as usize) {
                        *c = true;
                    }
                }
                if let Some(h) = &handler {
                    or_into(&mut cur, h);
                }
                result[bi][ii] = cur.clone();
            }
            if cur != live_in[bi] {
                live_in[bi] = cur;
                changed = true;
            }
        }
    }
    result
}

fn or_into(a: &mut [bool], b: &[bool]) {
    for (x, y) in a.iter_mut().zip(b) {
        *x |= *y;
    }
}
