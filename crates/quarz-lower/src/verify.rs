//! A checker of the QIR the passes leave (docs/05 §3): after each pass of
//! `lower_checked`, the invariants of the instructions and of the values
//! flowing through registers that later passes and both back ends rely
//! on. A violation is a bug in the pass that just ran: lowering stops
//! there, with the function and the place, rather than let a back end
//! run code whose meaning is lost.
//!
//! On by default in a debug build, off in a release one; `QUARZ_VERIFY_IR`
//! (`0` or `1`) overrides either. One check runs whatever that says,
//! `check_unused_reads` (#793).

use std::sync::OnceLock;

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use quarz_ir::{
    BlockId, CallKind, FuncId, FuncKind, Function, HandlerKind, Inst, Reg, RtWorld, Term,
    INLINE_LINE_FLAG,
};

use crate::sroa::{successors, written};

/// The pass after which the functions are checked: what holds grows with
/// the passes run (moves exist only after `mark_moves`, borrows after
/// `mark_borrows`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Stage {
    Lowered,
    Cha,
    Devirt,
    Inline,
    Demote,
    Sroa,
    Copyprop,
    Release,
    Borrow,
    Regshare,
    Moves,
}

impl Stage {
    fn name(self) -> &'static str {
        match self {
            Stage::Lowered => "lowering",
            Stage::Cha => "cha",
            Stage::Devirt => "devirt",
            Stage::Inline => "inline",
            Stage::Demote => "demote",
            Stage::Sroa => "sroa",
            Stage::Copyprop => "copyprop",
            Stage::Release => "release",
            Stage::Borrow => "borrow",
            Stage::Regshare => "regshare",
            Stage::Moves => "mark_moves",
        }
    }
}

/// An invariant a function breaks: where (`inst` is `None` for the
/// block's terminator or the block itself) and what.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Violation {
    pub block: BlockId,
    pub inst: Option<usize>,
    pub line: u32,
    pub what: String,
}

/// What the code an `ensure` covers left in its registers where a copy of
/// the body starts for a jump (`Function::ensure_entries`; docs/03 §4:
/// what the jump releases is gone before the body runs, #2039). For each
/// entry, no register of its range that may hold a counted value (`heap`)
/// and is not kept can hold a value there: on every path to the block,
/// whatever was written to it was cleared, released or moved out after. A
/// forward flow of "may hold a value", joined by "on some path"
/// (`may_hold`, which says how a handler is entered).
///
/// It guards the lowering's emission against a later edit (a clear
/// dropped, code put between the clear and the body): it trusts what was
/// kept, and does not see a register made after the jump was lowered (a
/// temporary of code further down that runs again, #2134; not a pass's
/// variable first written there, which has its register since its pass
/// opened, #2096). It reads what
/// the lowering wrote, right after it: not the registers a
/// later pass adds (an inlined callee's, which `handler_clear` answers for
/// at a handler), nor an exception's road, where each pass ends in its own
/// cleanup handler (`close_pass`).
pub fn ensure_entries(f: &Function, heap: &[bool]) -> Vec<Violation> {
    let n = f.nregs as usize;
    let watched: Vec<bool> = (0..n)
        .map(|r| {
            heap.get(r).copied().unwrap_or(true)
                && (f.ensure_entries.iter())
                    .any(|e| (e.from..e.to).contains(&(r as Reg)) && !e.keep.contains(&(r as Reg)))
        })
        .collect();
    if !watched.iter().any(|w| *w) {
        return Vec::new();
    }
    let at_start = may_hold(
        f,
        &|_| true,
        Ends::Cleared,
        &|_, _| true,
        false,
        &Renamed::default(),
    );
    let mut out = Vec::new();
    for e in &f.ensure_entries {
        let Some(start) = at_start.get(e.block as usize) else {
            continue;
        };
        for r in e.from..e.to.min(f.nregs) {
            if watched[r as usize] && !e.keep.contains(&r) && start[r as usize] {
                out.push(Violation {
                    block: e.block,
                    inst: None,
                    line: 0,
                    what: format!(
                        "r{r} may hold a value where an `ensure` body copied for a jump starts (what the jump leaves of r{}..r{} is cleared before it)",
                        e.from, e.to
                    ),
                });
            }
        }
    }
    out
}

/// What ends a value for `may_hold`: a clear as well as a release or a
/// move out (what a register holds), or only the last two (what was
/// released: `released_at_exits`, for which a clear is no release). With
/// the second come the registers a clear does end, a loop's elements,
/// and two facts about the roads: a constant that is not counted holds
/// nothing, and neither does a register on the false edge of a branch on
/// it (a value that tests false is nil or false, neither counted), nor a
/// copy of it made in the branch's block, nor the result of a
/// `FieldGetByName` on the edge that says the field was not found.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Ends<'a> {
    Cleared,
    Released(&'a [bool]),
}

/// A constant that is not counted holds nothing to release.
fn uncounted_const(f: &Function, inst: &Inst, at: &mut [bool]) {
    if let Inst::LoadConst { dst, idx } = inst {
        if matches!(
            f.consts[*idx as usize],
            quarz_ir::Constant::Nil
                | quarz_ir::Constant::Bool(_)
                | quarz_ir::Constant::Int(_)
                | quarz_ir::Constant::Float(_)
        ) {
            at[*dst as usize] = false;
        }
    }
}

/// The registers that are a scope's variables through removed copies
/// alone, with the places those copies stood (`quarz_ir::Scope::renamed`,
/// #2140), for `may_hold`: such a register holds a value of the scope's
/// only once the road has passed one of its places since its last
/// write; before that it holds a temporary, which no exit is asked
/// about. The flow carries the second fact beside the first, for these
/// registers, at `nregs + r`: written and not yet at a place. Whatever
/// ends the one ends the other.
#[derive(Default)]
pub(crate) struct Renamed {
    /// The registers (none: the flow is over `nregs` facts).
    regs: Vec<Reg>,
    /// For a block, the places in it: before which instruction (the
    /// block's length: before its terminator), and whose.
    places: HashMap<usize, Vec<(usize, Reg)>>,
}

impl Renamed {
    /// Those of `f`'s scopes: a register that every scope with it as a
    /// variable of its own (not `lent`) has `renamed`.
    pub(crate) fn of(f: &Function) -> Renamed {
        let n = f.nregs as usize;
        let mut only = vec![false; n];
        for &(r, ..) in f.scopes.iter().flat_map(|s| &s.renamed) {
            only[r as usize] = true;
        }
        for s in &f.scopes {
            for r in s.vars.iter().filter(|r| !s.lent.contains(r)) {
                if !s.renamed.iter().any(|(q, ..)| q == r) {
                    only[*r as usize] = false;
                }
            }
        }
        let mut places: HashMap<usize, Vec<(usize, Reg)>> = HashMap::default();
        for &(r, b, i) in f.scopes.iter().flat_map(|s| &s.renamed) {
            if only[r as usize] {
                places.entry(b as usize).or_default().push((i as usize, r));
            }
        }
        Renamed {
            regs: (0..n as Reg).filter(|r| only[*r as usize]).collect(),
            places,
        }
    }

    /// How many facts the flow has for `n` registers.
    fn width(&self, n: usize) -> usize {
        if self.regs.is_empty() {
            n
        } else {
            2 * n
        }
    }

    /// The road is before instruction `ii` of block `bi`: what was
    /// written and waits for this place is the scope's from here.
    fn arrive(&self, bi: usize, ii: usize, at: &mut [bool], n: usize) {
        for &(i, r) in self.places.get(&bi).into_iter().flatten() {
            if i == ii && at[n + r as usize] {
                at[r as usize] = true;
            }
        }
    }
}

/// One instruction of `may_hold`'s flow: `holds_after`, and with
/// `Ends::Released` what `uncounted_const` adds; for the registers
/// `renamed`, a write makes the waiting fact and not the held one, and
/// what ends a held value ends both.
fn step(f: &Function, inst: &Inst, at: &mut [bool], inside: bool, ends: Ends, renamed: &Renamed) {
    let n = f.nregs as usize;
    let was: Vec<bool> = (renamed.regs.iter())
        .map(|&r| {
            let r = r as usize;
            let held = at[r];
            at[r] = held || at[n + r];
            held
        })
        .collect();
    holds_after(inst, at, inside, ends);
    if matches!(ends, Ends::Released(_)) {
        uncounted_const(f, inst, at);
    }
    if renamed.regs.is_empty() {
        return;
    }
    let writes = !matches!(inst, Inst::ClearRegs { .. } | Inst::Release { .. });
    let defs = inst.defs();
    for (&r, held) in renamed.regs.iter().zip(was) {
        let i = r as usize;
        let after = at[i];
        if writes && defs.contains(&r) {
            at[n + i] = after;
            at[i] = false;
        } else if !after {
            at[n + i] = false;
        } else {
            at[i] = held;
        }
    }
}

/// What an instruction leaves in the registers: nil in those it clears,
/// releases or moves out of, a value in those it writes. With `inside`
/// false the question is of values written elsewhere: a register written
/// here holds none of them, a copy or a move of one included (the code
/// that copies it has it from then on, as a value of its own).
fn holds_after(inst: &Inst, at: &mut [bool], inside: bool, ends: Ends) {
    match inst {
        Inst::ClearRegs { from, to } => {
            for r in *from..*to {
                let ended = match ends {
                    Ends::Cleared => true,
                    Ends::Released(elements) => elements[r as usize],
                };
                if ended {
                    at[r as usize] = false;
                }
            }
        }
        Inst::Release { src } => at[*src as usize] = false,
        Inst::Take { dst, src } => {
            at[*src as usize] = false;
            at[*dst as usize] = inside;
        }
        _ => {
            for r in inst.defs() {
                at[r as usize] = inside;
            }
        }
    }
}

/// For each block, the registers that may hold at its start a value
/// written in one of the blocks `inside`: a forward flow joined by "on
/// some path". A handler is entered from the instructions of the blocks
/// under it that may raise (`may_raise`) and from a terminator that
/// leaves with a flow, with what the registers held before: an
/// instruction that raises writes nothing. An exception goes to the
/// block's handler; a flow that is not one (a `break`, a `return`: from
/// any such instruction, as far as this knows) to the first `ensure`
/// along the chain, past the `rescue` clauses (`quarz_ir::flow_handler`),
/// whose blocks it never enters (so a clause's `CatchException` is not
/// counted among the instructions that may raise). A `raise` does not
/// return: nothing is held after it. `Unreachable` is given no edge: it
/// is an internal error (which compiled code does send to the block's
/// handler), not a flow the rule speaks of.
///
/// With `renamed` registers (`Renamed`: `released_of`'s alone) each
/// block's facts are twice the registers': a register's "held", and at
/// `nregs + r` its "written, not yet at a place its copy stood" (`step`,
/// `Renamed::arrive`), joined and carried into handlers as the first.
///
/// `unwound_into(handler, r)`: whether a flow that unwinds activations
/// on its way (an exception, a jump passing through from a block called
/// here) still finds `r` held when it enters the handler; the function's
/// own `BreakOut` and `ReturnOut` bring everything they hold.
///
/// With `roads` the flow is over two states of each block, and the
/// result has the second's after the first's (`blocks.len() + b`):
/// whether the block runs on the road of a jump of the function's own
/// (a `BreakOut` or a `ReturnOut` that entered an `ensure` of this
/// function, whose `Resume` passes that jump on). The jump enters the
/// handler in the second state from either; the code there keeps it,
/// through an exception that a `rescue` handler takes (the clause goes
/// on in the `ensure` body the jump runs: an approximation, which also
/// keeps the state where the `rescue` is around that `ensure` and the
/// jump is over; nothing is asked of that state that is not asked of
/// the first, but at a `Resume`). An exception that an `ensure` handler
/// takes, and a jump passing through from a block called here, enter in
/// the first state: what such a handler resumes is that flow. A
/// `Resume` of the second state passes the jump on (to the next
/// `ensure`, in the second state) when it resumes what a `CatchAny`
/// caught, and an exception on (as in the first state) otherwise.
fn may_hold(
    f: &Function,
    inside: &dyn Fn(usize) -> bool,
    ends: Ends,
    unwound_into: &dyn Fn(BlockId, Reg) -> bool,
    roads: bool,
    renamed: &Renamed,
) -> Vec<Vec<bool>> {
    let nregs = f.nregs as usize;
    // (The facts: one for each register, and with `renamed` a second.)
    let n = renamed.width(nregs);
    let reg = |fact: usize| (if fact >= nregs { fact - nregs } else { fact }) as Reg;
    let nblocks = f.blocks.len();
    let nodes = if roads { 2 * nblocks } else { nblocks };
    let mut at_start: Vec<Vec<bool>> = vec![vec![false; n]; nodes];
    // (Every block in the first state; one in the second once a jump's
    // road reaches it.)
    let mut work: Vec<usize> = (0..nblocks).rev().collect();
    let mut queued = vec![false; nodes];
    let mut reached = vec![false; nodes];
    queued[..nblocks].fill(true);
    reached[..nblocks].fill(true);
    // What a `CatchAny` caught: a flow that may be a jump.
    let mut flows = vec![false; nregs];
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        if let Inst::CatchAny { dst } = i {
            flows[*dst as usize] = true;
        }
    }
    while let Some(node) = work.pop() {
        queued[node] = false;
        let (bi, road) = (node % nblocks, node >= nblocks);
        let blk = &f.blocks[bi];
        let within = inside(bi);
        let mut at = at_start[node].clone();
        let mut raising = vec![false; n];
        let mut passing = vec![false; n];
        // (The function's own jump out, not one unwinding through it.)
        let mut jumping = vec![false; n];
        let join = |to: &mut [bool], at: &[bool]| {
            for (a, now) in to.iter_mut().zip(at) {
                *a |= *now;
            }
        };
        for (ii, inst) in blk.insts.iter().enumerate() {
            renamed.arrive(bi, ii, &mut at, nregs);
            // (A `rescue` clause's catch: only an exception arrives at
            // it, and it takes it. Nothing leaves from there.)
            let leaves = !matches!(inst, Inst::CatchException { .. }) && may_raise(f, inst);
            if blk.handler.is_some() && leaves {
                join(&mut raising, &at);
                join(&mut passing, &at);
            }
            step(f, inst, &mut at, within, ends, renamed);
            if let Inst::Call {
                kind: CallKind::Raise,
                ..
            } = inst
            {
                at.fill(false);
            }
        }
        renamed.arrive(bi, blk.insts.len(), &mut at, nregs);
        match blk.term {
            Term::Raise(_) => join(&mut raising, &at),
            // (On a jump's road, what a handler found by the jump goes
            // on as that jump; an exception a clause did not take goes
            // on as one.)
            Term::Resume(v) if road && flows[v as usize] => join(&mut jumping, &at),
            Term::Resume(_) if road => join(&mut raising, &at),
            // (What a handler caught and passes on: either.)
            Term::Resume(_) => {
                join(&mut raising, &at);
                join(&mut passing, &at);
            }
            Term::BreakOut(_) | Term::ReturnOut(_) => join(&mut jumping, &at),
            _ => {}
        }
        // (The state `to` is entered in: `on_road`, where the flow has
        // two.)
        let mut flow = |to: usize, on_road: bool, from: &[bool], work: &mut Vec<usize>| {
            let to = if roads && on_road { nblocks + to } else { to };
            let mut grew = !reached[to];
            reached[to] = true;
            for (t, s) in at_start[to].iter_mut().zip(from) {
                if *s && !*t {
                    *t = true;
                    grew = true;
                }
            }
            if grew && !queued[to] {
                queued[to] = true;
                work.push(to);
            }
        };
        // (Not `live::successors`: that has the handler too, with what
        // the block's last instruction wrote.)
        let next = match &blk.term {
            Term::Jump(t) => vec![*t],
            Term::Branch { then, els, .. } => vec![*then, *els],
            _ => vec![],
        };
        // Where a `Release` is what ends a hold, the branch's own fact
        // counts: on its false edge the condition is nil or false,
        // neither of which is counted, and so is what was copied from
        // it or to it in this block; a `FieldGetByName` that did not
        // find its field left nil.
        let falsy: Vec<Reg> = match (&blk.term, ends) {
            (Term::Branch { cond, .. }, Ends::Released(_)) => {
                let mut same = vec![*cond];
                let mut unfound: Option<Reg> = None;
                for inst in &blk.insts {
                    let defs = inst.defs();
                    if defs.contains(cond) {
                        same = vec![*cond];
                        unfound = None;
                    }
                    same.retain(|r| r == cond || !defs.contains(r));
                    if unfound.is_some_and(|d| defs.contains(&d)) {
                        unfound = None;
                    }
                    match inst {
                        Inst::Move { dst, src } if dst == cond => same.push(*src),
                        Inst::Move { dst, src } if same.contains(src) => same.push(*dst),
                        Inst::FieldGetByName { dst, found, .. } if found == cond => {
                            unfound = Some(*dst);
                        }
                        _ => {}
                    }
                }
                same.extend(unfound);
                same
            }
            _ => Vec::new(),
        };
        for (i, s) in next.into_iter().enumerate() {
            if i == 1 && !falsy.is_empty() {
                let mut on_false = at.clone();
                for r in &falsy {
                    on_false[*r as usize] = false;
                    if n > nregs {
                        on_false[nregs + *r as usize] = false;
                    }
                }
                flow(s as usize, road, &on_false, &mut work);
            } else {
                flow(s as usize, road, &at, &mut work);
            }
        }
        if let Some(h) = blk.handler {
            for (r, held) in raising.iter_mut().enumerate() {
                *held = *held && unwound_into(h.block, reg(r));
            }
            // (A `rescue` clause on a jump's road goes on along it.)
            let stays = road && h.kind == quarz_ir::HandlerKind::Rescue;
            flow(h.block as usize, stays, &raising, &mut work);
        }
        if let Some(h) = quarz_ir::flow_handler(&f.blocks, blk) {
            for (r, held) in passing.iter_mut().enumerate() {
                *held = *held && unwound_into(h, reg(r));
            }
            if roads {
                flow(h as usize, false, &passing, &mut work);
                // (The function's own jump, or one a handler passes on:
                // entered even with nothing held, for what the handler's
                // code writes.)
                let jumps = match blk.term {
                    Term::BreakOut(_) | Term::ReturnOut(_) => true,
                    Term::Resume(v) => road && flows[v as usize],
                    _ => false,
                };
                if jumps {
                    flow(h as usize, true, &jumping, &mut work);
                }
            } else {
                join(&mut passing, &jumping);
                flow(h as usize, false, &passing, &mut work);
            }
        }
    }
    at_start
}

/// What a handler finds of the code it covers, once `handler_clear` ran
/// and while the scopes stand (docs/03 §4: what an exception, a `break`
/// or a `return` releases is finalized before whatever catches it goes
/// on). At each handler's entry, after its catch and the clears that
/// follow it, no register may hold a value written in the code the
/// handler covers (the blocks it covers and, through the handlers among
/// them, those under these) that is one whose release is observed and
/// that the handler's code is not entitled to find:
/// - not the flow it caught, nor a register read from there on (its
///   reader answers for it);
/// - not a variable that lives on in the handler, nor a register of a
///   scope around the handler's, where a statement is still being
///   evaluated.
///
/// Taken from `scope` and `live`, as facts about the function and not as
/// the rule: which registers may hold an observed value (`releasable`,
/// which names more than the exact rule: a register it names without
/// cause is reported here, so `handler_clear` must clear by it too),
/// where a handler's code starts (`catch_of`), which variables live on
/// in it (`open_in`), the nesting of the scopes (`scope_of`) and what is
/// read later (`RegLive`), and which blocks a handler covers
/// (`scope::covered_by`, which `handler_clear` reads too: a wrong answer
/// there fools both, so a test checks it by itself). Computed here, and
/// not shared with `handler_clear`: where a value of the covered code may
/// still be held (`may_hold`), by any path: past a `rescue` clause in
/// between, which a flow that is not an exception does not enter, or
/// after code under an inner handler that ended normally. The
/// exemptions above are the pass's own: one that is wrong is wrong in
/// both, and this does not see it. A
/// copy that code outside the region makes of such a value is that code's
/// (a statement's value kept from an earlier round of a loop): its point
/// is not this rule's. A value that moved into a call counts as held (the moves
/// are not marked yet): `handler_clear` clears such a register too.
pub fn handler_entries(f: &Function, world: &RtWorld, observable: &[bool]) -> Vec<Violation> {
    let tables = crate::inline::Tables {
        methods: &world.methods,
        classes: &world.classes,
        observable,
    };
    handler_entries_in(f, &tables)
}

/// The registers `released_at_exits` asks a `Release` for: of those whose
/// release may be observed (`scope::releasable`),
///
/// - the variables of the function's scopes (`Function::scopes`, the
///   copies' among them, with the names copy propagation gave them);
/// - a register some `Release` names (a statement's unused value, the
///   array of a loop lowered in place), unless no observable value can
///   be in it (`inline::observable_regs`) or a loop reads its elements
///   `plain`.
///
/// A temporary with no `Release` of its own is not watched: its point is
/// not specified (a receiver made for a call, #2104; a literal
/// argument's elements, #2106).
///
/// The `plain` clause: the lowering sets `plain` on a loop's
/// `ArrayGetReg` when the checker found the release of the element not
/// observable (`FnBuilder::elem_plain`, from `Output::lexical_slots`),
/// and an array's release is its elements' (`World::release_observable`).
/// One such read is enough: a read of the same register that is not
/// `plain` says nothing of the value (`elem_plain` is false both for an
/// observable element and where it has no parameter to ask about, as
/// with `&:name`). It takes out a register watched through a `Release`
/// alone, never a scope's variable: what the rule then does not see is
/// where a temporary is released, which docs/03 section 4 leaves open
/// between its last use and its scope's end on a normal end (on a jump
/// or an exception, the unwinding and the handlers' clears release it
/// before the catcher goes on, `handler_entries`). The register it is
/// for: a variable the checker releases unobservably, made the loop's
/// array by copy propagation, which `observable_regs`, reading
/// instructions, has observable by a default's `MakeArray`. Such a
/// register holds no value of another type on another road unless it is
/// a scope's variable (a narrowed union, which stays watched): where
/// copy propagation takes a variable's copy away, the copy's other
/// reads, type tests among them, go to the source, and the source is
/// then a scope's variable (`scope::after_copies`). Assumed beyond
/// that, not checked: no temporary that is not a variable is both
/// tested for its type and looped over.
///
/// A scope's variable is not watched through a scope that has it `lent`
/// (`quarz_ir::Scope::lent`, which copy propagation ships for this rule
/// alone): the register a propagated copy of the scope's variable
/// stays in (a copied callee's parameter in the caller's register, a
/// `y = x`), where every `Release` of the copy went with it because the
/// source still held the value after it (`scope::after_copies`,
/// `scope::released_with_copy`). The value is its other owner's: the
/// caller's variable, which is watched through its own scope, or a
/// register of the caller with no scope (a top-level variable, a class
/// object, a temporary read again). Each such drop is checked where it
/// is made (`copyprop_round`: the source is live after the `Release`
/// and has the definitions it had at the copy), and a parameter with no
/// `Release` at all records nothing (a callee that never ends
/// normally: #2117's rows). Not checked, then: an exit inside the
/// copy's scope that should have had a `Release` of the parameter and
/// has none, while the copy's other releases were all dropped. The
/// lowering and the inliner release a scope's variables at every exit
/// they make inside it, and such a `Release` at an exit is not dropped
/// where it is the source's last read there (nothing is live after
/// it): the inliner's copied `return` releases the caller's variables
/// before the callee's, so the callee's parameter is not followed by a
/// read of the caller's own variable it was copied from. A build that
/// has that `Release` keeps the register watched; one that lost it is
/// not seen here, and is a fault only where the source has no scope
/// and no `Release` of its own (the copy gone, the parameter holds no
/// count: what could go early is the source's value).
pub(crate) fn watched(f: &Function, t: &crate::inline::Tables) -> Vec<bool> {
    use crate::scope::releasable;
    let n = f.nregs as usize;
    let mut watched = vec![false; n];
    for s in &f.scopes {
        for r in s.vars.iter().filter(|r| !s.lent.contains(r)) {
            watched[*r as usize] = true;
        }
    }
    let typed = crate::inline::observable_regs(f, t, false);
    let mut plain = vec![false; n];
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        if let Inst::ArrayGetReg {
            arr, plain: true, ..
        } = i
        {
            plain[*arr as usize] = true;
        }
    }
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        if let Inst::Release { src } = i {
            if typed[*src as usize] && !plain[*src as usize] {
                watched[*src as usize] = true;
            }
        }
    }
    let releasable = releasable(f, t);
    for (w, r) in watched.iter_mut().zip(&releasable) {
        *w = *w && *r;
    }
    watched
}

/// What register sharing relies on (its module doc; docs/03 section 4: a
/// variable whose release can be observed lives to the end of its
/// scope): a watched register (`watched`) is released on every path from
/// its write to an exit of its function by a `return`, a `break` or its
/// end. A read alone does not keep it, and a `ClearRegs` is no release:
/// a register nothing reads again is free for another's number, whose
/// next write or clear releases its value, before the scope ends (#2102,
/// #2114, #2117).
///
/// Run after copy propagation and before `release::drop_unobserved`,
/// which moves the releases nothing can tell from an earlier one up to a
/// last use: after it a missing `Release` is no longer a fault.
///
/// A forward flow of "holds a value not yet released", joined by "on
/// some path" (`may_hold`): set by a write, ended by a `Release`, by a
/// move out (`Take`, the exit's own operand), and by what `Ends::Released`
/// says. An element (a register written only by `ArrayGetReg` from one
/// array register: a loop's, a find pattern's) is ended by a clear when
/// that array is watched: the array's release is the one asked for.
/// Assumed, not checked: the array still holds the element at the clear
/// (the lowering clears an element before it releases its array).
///
/// Into a handler an exception carries the variables that live on in it
/// (`scope::open_in`: register sharing keeps them, `scope::held`) and the
/// registers the code under it does not write; a temporary written under
/// it is the handler's clear's (`handler_entries`). The function's own
/// jump out carries everything it holds (`may_hold`'s `unwound_into`).
/// The flow has two states of each block (`may_hold`'s `roads`): the
/// second is the road of a jump of the function's own that entered an
/// `ensure` here, exceptions taken by a `rescue` clause of that body
/// included.
///
/// A register that is a scope's variable through removed copies alone
/// (`quarz_ir::Scope::renamed`, which copy propagation ships for this
/// rule, as `lent`; `Renamed`) holds a value of the scope's only on a
/// road that has passed a place such a copy stood since the register's
/// last write: before the place it is what it was before the pass, a
/// temporary, which goes when its number is written again or with the
/// activation, and no exit is asked about it (#2140: an argument made
/// for a call that a `return` cuts short, where the callee is copied,
/// is the copy's parameter only from the copy's code on). The flow
/// carries "written, not yet at a place" beside "held" for these
/// registers; what ends the one ends the other. Trusted, as `lent` is:
/// the places, which `copyprop_round` checks each round against the
/// round's input and what it deleted (`scope::after_copies`).
///
/// Reported, with a watched register held: a `Return`; a `ReturnOut` or a
/// `BreakOut` under no `ensure` of this function; and, for what a jump
/// brought into an `ensure`, the `Resume` that passes it on out of the
/// function (the copied `return` under a block's own `ensure`).
///
/// But at such a `Resume` under a `rescue` handler of this function (the
/// `ensure` is inside a `begin` with a `rescue`), a register that
/// register sharing has live there is not asked for: one that is live
/// (`quarz_ir::live`, where a block's handler is a successor from every
/// instruction: usually through the handler, whose clause's cleanup
/// releases the function's variables), or one that lives on in a
/// handler and is kept to the end of that block (`regshare::held_on`,
/// the table register sharing reads as "live there, as if read",
/// computed here on this stage's code: of the passes between, only
/// `handler_clear` adds what ends an entry, a clear at a handler's
/// start of what is not live there, past which the register holds
/// nothing:
/// a `rescue` clause's exception that a `retry` carried round, written
/// before any read in the clause). The lowering gives that `Resume` no
/// release (`func::releasing_exits` takes the ones under no handler:
/// this one also hands an exception to the `rescue`, where the
/// variables live on), and none is needed for what register sharing
/// relies on:
/// - live at the `Resume` in that sense, the register is live in it at
///   every point of the road back to where it was last written or
///   cleared (a step that does not write a register keeps it live
///   before the step), the `ensure` body included, and register sharing
///   gives a register written at a point the number of none that is
///   live after it;
/// - past that `Resume` the jump runs nothing more of this function: it
///   goes by the `rescue` handlers, there is no `ensure` left
///   (`flow_handler`), and the activation ends, its registers released
///   and finalized before the caller goes on (the interpreter's
///   `unwind`, `Step::Done`; compiled code's exit block, `gen.rs`).
///
/// A register held there that is neither is reported. (Assumed with the
/// first point: no `ClearRegs` over a watched register that holds a
/// value on that road, which this rule does not take for an end; see
/// "Not checked".)
///
/// Not checked:
/// - an exit by an exception (a `raise`, after which nothing is held
///   here; a `Resume` for what an exception brought): the unwinding
///   releases the activation's registers, and `handler_entries` is the
///   rule for what a handler finds;
/// - a `Resume` that passes on a jump from a block called here (not this
///   function's own `ReturnOut` or `BreakOut`);
/// - a jump's road through an `ensure` body on which an exception passes
///   an `ensure` handler inside that body before a `rescue` clause of
///   the body takes it: that handler is entered in the first state and
///   what it resumes stays there, so what is held where the outer
///   `ensure` passes the jump on is asked for only on the roads that
///   reach that `Resume` without such an exception (none, when the inner
///   `begin` never ends normally; #2139);
/// - a write or a `ClearRegs` over a watched register that still holds
///   a value (for a `renamed` register a write also takes the value it
///   held out of the flow: it waits for a place again): the `Release`
///   before a reassignment (#2129: in QIR a declaration that a
///   `retry` reaches again is the same write);
/// - a register no `Release` names and no scope has, whatever it holds:
///   the partial result of a `select` or a `map` lowered in place, kept
///   to the method's end after a `break` in a function with a handler
///   (#2126).
pub(crate) fn released_at_exits(f: &Function, t: &crate::inline::Tables) -> Vec<Violation> {
    released_of(f, &watched(f, t), &crate::regshare::held_on(f, t))
}

/// The flow of `released_at_exits` for the registers `watched`: which
/// of the function's registers may hold a value not yet released, to
/// ask at a block's end (`released_of`) or before an instruction (the
/// inliner's `held_at_returns`).
pub(crate) struct Unreleased<'a> {
    f: &'a Function,
    elements: Vec<bool>,
    /// The registers asked about only past a place (`Renamed`: none
    /// before copy propagation, where the inliner asks).
    renamed: Renamed,
    /// `may_hold`'s result with its two states of each block.
    at_start: Vec<Vec<bool>>,
}

impl<'a> Unreleased<'a> {
    pub(crate) fn new(f: &'a Function, watched: &[bool]) -> Unreleased<'a> {
        use crate::scope::{covered_by, open_in};
        let n = f.nregs as usize;
        // What an exception carries into a handler: the variables that live
        // on in it (`scope::open_in`), and the registers the code it covers
        // does not write.
        let mut outer: HashMap<BlockId, Vec<bool>> = HashMap::default();
        for h in f.blocks.iter().filter_map(|b| b.handler.map(|h| h.block)) {
            outer.entry(h).or_insert_with(|| {
                let covered = covered_by(f, h);
                let mut outer = vec![true; n];
                for (_, b) in f.blocks.iter().enumerate().filter(|(i, _)| covered[*i]) {
                    for r in b.insts.iter().flat_map(|i| i.defs()) {
                        outer[r as usize] = false;
                    }
                }
                for r in open_in(f, h) {
                    outer[r as usize] = true;
                }
                outer
            });
        }
        // A loop's element: a register written only by `ArrayGetReg` from one
        // array (and by clears). The array holds its value, so a `ClearRegs`
        // ends it, as long as that array's own release is what this rule
        // checks (the array is watched).
        let mut source: Vec<Option<Option<Reg>>> = vec![None; n];
        for i in f.blocks.iter().flat_map(|b| &b.insts) {
            match i {
                Inst::ArrayGetReg { dst, arr, .. } => {
                    let s = &mut source[*dst as usize];
                    *s = match *s {
                        None => Some(Some(*arr)),
                        Some(Some(a)) if a == *arr => Some(Some(a)),
                        _ => Some(None),
                    };
                }
                Inst::ClearRegs { .. } | Inst::Release { .. } => {}
                _ => {
                    for r in i.defs() {
                        source[r as usize] = Some(None);
                    }
                }
            }
        }
        let elements: Vec<bool> = source
            .iter()
            .map(|s| matches!(s, Some(Some(a)) if watched[*a as usize]))
            .collect();
        let into = |h: BlockId, r: Reg| outer.get(&h).is_some_and(|o| o[r as usize]);
        let renamed = Renamed::of(f);
        let at_start = may_hold(
            f,
            &|_| true,
            Ends::Released(&elements),
            &into,
            true,
            &renamed,
        );
        Unreleased {
            f,
            elements,
            renamed,
            at_start,
        }
    }

    /// What may be held after the first `upto` instructions of the block
    /// of `node` (a block in one of `may_hold`'s two states).
    fn after(&self, node: usize, upto: usize) -> Vec<bool> {
        let f = self.f;
        let bi = node % f.blocks.len();
        let blk = &f.blocks[bi];
        let n = f.nregs as usize;
        let mut at = self.at_start[node].clone();
        for (ii, inst) in blk.insts[..upto].iter().enumerate() {
            self.renamed.arrive(bi, ii, &mut at, n);
            let ends = Ends::Released(&self.elements);
            step(f, inst, &mut at, true, ends, &self.renamed);
            if let Inst::Call {
                kind: CallKind::Raise,
                ..
            } = inst
            {
                at.fill(false);
            }
        }
        self.renamed.arrive(bi, upto, &mut at, n);
        // (The registers' "held": not the second fact of a `renamed`
        // one.)
        at.truncate(n);
        at
    }

    /// What may be held before instruction `ii` of block `bi`, in either
    /// state of the block.
    pub(crate) fn before(&self, bi: usize, ii: usize) -> Vec<bool> {
        let mut at = self.after(bi, ii);
        for (a, b) in at.iter_mut().zip(self.after(self.f.blocks.len() + bi, ii)) {
            *a |= b;
        }
        at
    }
}

/// `released_at_exits` for the registers `watched`.
pub(crate) fn released_of(
    f: &Function,
    watched: &[bool],
    held: &crate::scope::Held,
) -> Vec<Violation> {
    let n = f.nregs as usize;
    if !watched.iter().any(|w| *w) {
        return Vec::new();
    }
    let flow = Unreleased::new(f, watched);
    let at_start = &flow.at_start;
    let nblocks = f.blocks.len();
    let mut flows = vec![false; n];
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        if let Inst::CatchAny { dst } = i {
            flows[*dst as usize] = true;
        }
    }
    let mut out: Vec<Violation> = Vec::new();
    let mut seen: HashSet<(usize, usize)> = HashSet::default();
    let mut live = quarz_ir::live::RegLive::new(f);
    for node in 0..at_start.len() {
        let (bi, road) = (node % nblocks, node >= nblocks);
        let blk = &f.blocks[bi];
        // (A jump out under an `ensure` goes on there, and a `Resume`
        // under a handler to it: not exits yet. A `Resume` is an exit
        // for the jump it passes on: on a jump's road, of what a
        // `CatchAny` caught.)
        let carried = match blk.term {
            Term::Return(v) => Some(v),
            Term::ReturnOut(v) | Term::BreakOut(v)
                if quarz_ir::flow_handler(&f.blocks, blk).is_none() =>
            {
                Some(v)
            }
            Term::Resume(v)
                if road
                    && flows[v as usize]
                    && quarz_ir::flow_handler(&f.blocks, blk).is_none() =>
            {
                Some(v)
            }
            _ => continue,
        };
        let at = flow.after(node, blk.insts.len());
        // A `Resume` under a `rescue` handler of this function passes the
        // jump out with no release of its own (the same `Resume` hands
        // an exception to that handler, where the variables live on).
        // What is held there is not asked for where register sharing
        // has it live at that `Resume`: see the doc.
        let kept = matches!(blk.term, Term::Resume(_)) && blk.handler.is_some();
        let mut shared_live = |r: Reg| {
            live.live_before(bi, blk.insts.len(), r) || held[bi].contains(&(r, blk.insts.len()))
        };
        for r in 0..n {
            if at[r]
                && watched[r]
                && carried != Some(r as Reg)
                && !(kept && shared_live(r as Reg))
                && seen.insert((bi, r))
            {
                let scope = (f.scopes.iter())
                    .find(|s| s.vars.contains(&(r as Reg)))
                    .map_or(
                        String::from("a register with a `Release` of its own"),
                        |s| format!("a variable of the scope r{}..r{}", s.from, s.to),
                    );
                out.push(Violation {
                    block: bi as BlockId,
                    inst: None,
                    line: blk.term_line,
                    what: format!(
                        "r{r} ({scope}) may still hold a value at this exit: no `Release` on some path from its write"
                    ),
                });
            }
        }
    }
    out
}

/// `released_at_exits` for every function, after copy propagation;
/// panic as `check` does.
pub(crate) fn check_released_at_exits(functions: &[Function], tables: &crate::inline::Tables) {
    if !enabled() {
        return;
    }
    for (id, f) in functions.iter().enumerate() {
        let found = released_at_exits(f, tables);
        if let Some(v) = found.first() {
            let mut dump = String::new();
            quarz_ir::dump::dump_function(&mut dump, id as u32, f);
            panic!(
                "QIR verifier: {} after copy propagation: block {} (line {}): {}\n{dump}",
                f.name, v.block, v.line, v.what
            );
        }
    }
}

/// `scope::covered_by`, for the tests: the pass and the check both read
/// it, so a row checks it by itself.
pub fn covered_by(f: &Function, h: BlockId) -> Vec<bool> {
    crate::scope::covered_by(f, h)
}

/// `handler_entries` for every function, once `handler_clear` ran; panic
/// as `check` does.
pub(crate) fn check_handler_entries(functions: &[Function], tables: &crate::inline::Tables) {
    if !enabled() {
        return;
    }
    for (id, f) in functions.iter().enumerate() {
        if let Some(v) = handler_entries_in(f, tables).first() {
            let mut dump = String::new();
            quarz_ir::dump::dump_function(&mut dump, id as u32, f);
            panic!(
                "QIR verifier: {} after handler_clear: block {} (line {}): {}\n{dump}",
                f.name, v.block, v.line, v.what
            );
        }
    }
}

fn handler_entries_in(f: &Function, t: &crate::inline::Tables) -> Vec<Violation> {
    use crate::scope::{catch_of, covered_by, open_in, releasable, scope_of};
    let mut handlers: Vec<usize> = (f.blocks.iter())
        .filter_map(|b| b.handler.map(|h| h.block as usize))
        .collect();
    handlers.sort_unstable();
    handlers.dedup();
    if handlers.is_empty() || !t.observable.iter().any(|o| *o) {
        return Vec::new();
    }
    let releasable = releasable(f, t);
    let scope = |r: Reg| scope_of(f, r).map_or(0, |i| i + 1);
    let mut live = quarz_ir::live::RegLive::new(f);
    let mut out = Vec::new();
    for h in handlers {
        let Some((at, caught)) = catch_of(f, h as BlockId) else {
            continue;
        };
        let covered = covered_by(f, h as BlockId);
        let at_start = may_hold(
            f,
            &|b| covered[b],
            Ends::Cleared,
            &|_, _| true,
            false,
            &Renamed::default(),
        );
        let blk = &f.blocks[h];
        let mut held = at_start[h].clone();
        let mut point = 0;
        for (i, inst) in blk.insts.iter().enumerate() {
            if i > at && !matches!(inst, Inst::ClearRegs { .. }) {
                break;
            }
            holds_after(inst, &mut held, covered[h], Ends::Cleared);
            point = i + 1;
        }
        let open = open_in(f, h as BlockId);
        for r in 0..f.nregs {
            if held[r as usize]
                && releasable[r as usize]
                && r != caught
                && !open.contains(&r)
                && scope(r) <= scope(caught)
                && !live.live_before(h, point, r)
            {
                out.push(Violation {
                    block: h as BlockId,
                    inst: Some(point),
                    line: blk.lines.get(at).copied().unwrap_or(0),
                    what: format!(
                        "r{r} may hold a value whose release is observed where a handler's code starts: what the handler covers is released before it goes on"
                    ),
                });
            }
        }
    }
    out
}

/// Whether the verifier is on (`QUARZ_VERIFY_IR`, read once). (Off, one
/// check still runs: `check_unused_reads`.)
pub fn enabled() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| match std::env::var("QUARZ_VERIFY_IR").as_deref() {
        Ok("0") => false,
        Ok(_) => true,
        Err(_) => cfg!(debug_assertions),
    })
}

/// Check every function after `stage`; panic at the first one breaking
/// an invariant, with the function's QIR.
pub fn check(functions: &[Function], world: &RtWorld, stage: Stage) {
    check_from(functions, 0, world, stage);
}

/// `check` for functions numbered from `base` (a REPL round's, after
/// the functions of the rounds before it).
///
/// `check_unused_reads` runs first, whether the verifier is on or not.
pub fn check_from(functions: &[Function], base: FuncId, world: &RtWorld, stage: Stage) {
    check_from_with(functions, base, world, stage, enabled());
}

/// `check_from` with the verifier's switch given (`on`: `enabled()`, or
/// a test's own).
pub fn check_from_with(
    functions: &[Function],
    base: FuncId,
    world: &RtWorld,
    stage: Stage,
    on: bool,
) {
    if stage == Stage::Moves {
        check_unused_reads(functions, base, world);
    }
    if !on {
        return;
    }
    let nfuncs = base as usize + functions.len();
    for (i, f) in functions.iter().enumerate() {
        let id = base as usize + i;
        if let Some(what) = frame_violation(f) {
            let mut dump = String::new();
            quarz_ir::dump::dump_function(&mut dump, id as u32, f);
            panic!(
                "QIR verifier: {} after {}: {what}\n{dump}",
                f.name,
                stage.name()
            );
        }
        let found = verify(f, world, nfuncs, stage);
        if let Some(v) = found.first() {
            let mut dump = String::new();
            quarz_ir::dump::dump_function(&mut dump, id as u32, f);
            let at = match v.inst {
                Some(i) => format!("block {} inst {i}", v.block),
                None => format!("block {}", v.block),
            };
            panic!(
                "QIR verifier: {} after {}: {at} (line {}): {}\n{dump}",
                f.name,
                stage.name(),
                v.line,
                v.what
            );
        }
        if stage == Stage::Moves {
            if let Some((block, inst)) = field_take_not_allowed(f, world) {
                let mut dump = String::new();
                quarz_ir::dump::dump_function(&mut dump, id as u32, f);
                panic!(
                    "QIR verifier: {} after {}: block {block} inst {inst} is a FieldTake `live::field_take_allowed` does not allow (#704)\n{dump}",
                    f.name,
                    stage.name(),
                );
            }
        }
    }
}

/// The one check of every build, a release one and `QUARZ_VERIFY_IR=0`
/// included (#793, decided 2026-12-28): after the last pass, no function
/// whose copy drops its creator's `self` or the method's block reads
/// what it drops (`unused_read`). The rest of the verifier guards the
/// passes, which the tests exercise in debug builds; this one guards the
/// checker's record (`proc_uses`), and a use it missed is, in compiled
/// code, a method entered with `nil` for an object: invalid memory
/// access (seen with the record forced wrong, on a statically bound
/// call that is not inlined). It reads only the functions with a flag
/// of `Function::unused` set and the blocks they make.
///
/// Where it does not run, as before: a REPL input's functions and those
/// a compile-time `static` statement runs (`mark_moves` alone, no
/// `Stage::Moves` check before they run). Both run on the interpreter
/// only, where every read of a dropped `self` tests the value and
/// raises.
pub fn check_unused_reads(functions: &[Function], base: FuncId, world: &RtWorld) {
    for (i, f) in functions.iter().enumerate() {
        if let Some((g, block, inst, what)) = unused_read(functions, base, f, world) {
            let mut dump = String::new();
            quarz_ir::dump::dump_function(&mut dump, base + i as u32, f);
            panic!(
                "QIR verifier: {} after {}: {g} block {block} inst {inst} reads {what}, which the copy of this block drops (`Function::unused`: a use the checker's `proc_uses` missed)\n{dump}",
                f.name,
                Stage::Moves.name(),
            );
        }
    }
}

/// The first `FieldTake` of `f` that `live::field_take_allowed` does not
/// allow (#704): a field of a statically known `data` class, takeable,
/// through a register that holds a count of its own, read for the last
/// time there into another register, in a function with no handler.
fn field_take_not_allowed(f: &Function, world: &RtWorld) -> Option<(usize, usize)> {
    let last = quarz_ir::live::last_reads(f);
    for (b, blk) in f.blocks.iter().enumerate() {
        for (i, inst) in blk.insts.iter().enumerate() {
            if matches!(inst, Inst::FieldTake { .. })
                && !quarz_ir::live::field_take_allowed(
                    f,
                    &world.classes,
                    &world.builtin,
                    &last,
                    b,
                    i,
                )
            {
                return Some((b, i));
            }
        }
    }
    None
}

/// Whether a call without a receiver reads the caller's `self` at run
/// time. The runtime takes `self` as the receiver of every such call
/// (`ops.rs`, `ffi.rs`); these kinds never read it, so the copy of a block
/// that dropped `self` (`Function::unused`) may make them. A new call kind
/// is classified here.
fn receiverless_reads_self(kind: &CallKind, world: &RtWorld) -> bool {
    match kind {
        // A built-in `Kernel` function: its natives take no receiver.
        CallKind::Function(_) => false,
        // A top-level `def`, a method of a file's main pseudo-class: a
        // function has no `self` (docs/01 §9). Any other method: on `self`.
        CallKind::Method(m) => {
            let owner = world.methods[*m as usize].owner;
            world.classes[owner as usize].kind != quarz_ir::RtClassKind::Main
        }
        // `raise(...)`: its arguments only.
        CallKind::Raise => false,
        // `Class.new(...)` names its class: `CallOp::Construct` and the
        // generator's (tag 2) never read the receiver the runtime cloned.
        CallKind::Construct { .. } => false,
        // `yield` reads the method's block, not `self` (`unused_read`
        // checks that one).
        CallKind::Yield => false,
        // A call by name, `super`, `new` in a class method: on `self`.
        CallKind::Missing(_)
        | CallKind::Refused(_)
        | CallKind::Dead(_)
        | CallKind::Super(_)
        | CallKind::ConstructRecv { .. } => true,
        // These always have a receiver; were one missing, `self`.
        CallKind::ProcCall | CallKind::InstanceExec => true,
    }
}

/// The first read, in `f` or in a block it makes at any depth, of what
/// the copy of `f`'s block drops (`Function::unused`, #706): `self` (a
/// `SelfRef`, a receiverless call that reads it; not in a block whose
/// `self` is the receiver given at each call, `Function::self_given`) or
/// the method's block (a `BlockParam`, which a `super` passing it on
/// makes, or a `yield`). Such a read would see `nil`.
fn unused_read(
    functions: &[Function],
    base: FuncId,
    f: &Function,
    world: &RtWorld,
) -> Option<(String, usize, usize, &'static str)> {
    let unused = f.unused;
    if !unused.self_val && !unused.method_block {
        return None;
    }
    // (A function, and whether `self` there is still the creator's.)
    let mut work = vec![(f, !f.self_given)];
    let mut seen: HashSet<(*const Function, bool)> = HashSet::default();
    while let Some((g, creators_self)) = work.pop() {
        if !seen.insert((g as *const Function, creators_self)) {
            continue;
        }
        for (bi, b) in g.blocks.iter().enumerate() {
            for (ii, inst) in b.insts.iter().enumerate() {
                let (reads_self, reads_block) = match inst {
                    Inst::SelfRef { .. } => (true, false),
                    Inst::BlockParam { .. } => (false, true),
                    Inst::Call {
                        kind: CallKind::Yield,
                        ..
                    } => (false, true),
                    Inst::Call {
                        kind, recv: None, ..
                    } => (receiverless_reads_self(kind, world), false),
                    Inst::MakeBlock { func, .. } => {
                        // (A block's function is lowered with its maker's,
                        // in the same REPL round.)
                        if let Some(h) = (*func as usize)
                            .checked_sub(base as usize)
                            .and_then(|i| functions.get(i))
                        {
                            work.push((h, creators_self && !h.self_given));
                        }
                        (false, false)
                    }
                    _ => (false, false),
                };
                if reads_self && creators_self && unused.self_val {
                    return Some((g.name.clone(), bi, ii, "`self`"));
                }
                if reads_block && unused.method_block {
                    return Some((g.name.clone(), bi, ii, "the method's block"));
                }
            }
        }
    }
    None
}

/// The invariants `f` breaks after `stage` (`nfuncs` functions in all).
pub fn verify(f: &Function, world: &RtWorld, nfuncs: usize, stage: Stage) -> Vec<Violation> {
    let mut v = Checker {
        f,
        world,
        out: Vec::new(),
        early: Vec::new(),
    };
    v.structure(nfuncs, stage);
    // The value flow is checked on sound structure only (marks of a later
    // pass found early do not make it unsound).
    if v.out.is_empty() {
        v.words();
        v.resumes();
        v.construct_results();
        v.own_blocks();
        if !f.ensure_entries.is_empty() {
            let heap = quarz_ir::live::heap_possible(f, &world.methods);
            let found = ensure_entries(f, &heap);
            v.out.extend(found);
        }
        if stage >= Stage::Release {
            v.moves(stage);
        }
        if stage >= Stage::Moves {
            v.read_once();
        }
        // (Not after mark_moves for now: `own_dying_receivers` may then
        // update the array in place at a borrowed element's last read.)
        if (Stage::Borrow..Stage::Moves).contains(&stage) {
            v.borrows();
        }
    }
    let mut out = v.early;
    out.append(&mut v.out);
    out
}

struct Checker<'a> {
    f: &'a Function,
    world: &'a RtWorld,
    out: Vec<Violation>,
    /// The marks of a later pass found before it (A6).
    early: Vec<Violation>,
}

impl Checker<'_> {
    fn report_early(&mut self, block: usize, inst: usize, what: String) {
        self.report(block, Some(inst), what);
        let v = self.out.pop().expect("the violation");
        self.early.push(v);
    }

    fn report(&mut self, block: usize, inst: Option<usize>, what: String) {
        let b = &self.f.blocks[block];
        let line = match inst {
            Some(i) => b.lines.get(i).copied().unwrap_or(0),
            None => b.term_line,
        };
        let line = match line & INLINE_LINE_FLAG {
            0 => line,
            _ => self
                .f
                .inlined
                .get((line & !INLINE_LINE_FLAG) as usize)
                .map_or(0, |o| o.call_line & !INLINE_LINE_FLAG),
        };
        self.out.push(Violation {
            block: block as BlockId,
            inst,
            line,
            what,
        });
    }

    /// A (structure): targets, registers, lines and indices in range,
    /// handler-only instructions in their handlers, the marks of later
    /// passes absent before them (F: `nregs` covers every register).
    fn structure(&mut self, nfuncs: usize, stage: Stage) {
        let f = self.f;
        let nblocks = f.blocks.len();
        let nregs = f.nregs;
        // The scopes name registers the function has; none is left once
        // `regshare` renumbered them.
        for s in &f.scopes {
            if stage >= Stage::Regshare {
                self.report(0, None, "a scope left after regshare".into());
            } else if s.from > s.to || s.to > nregs || s.vars.iter().any(|v| *v >= nregs) {
                self.report(
                    0,
                    None,
                    format!(
                        "a scope of {}..{} and {:?} of {nregs} registers",
                        s.from, s.to, s.vars
                    ),
                );
            }
        }
        // The kind of handler each block is the entry of.
        let mut handler_of: Vec<Option<HandlerKind>> = vec![None; nblocks];
        for (bi, b) in f.blocks.iter().enumerate() {
            if let Some(h) = b.handler {
                if h.block as usize >= nblocks {
                    self.report(bi, None, format!("handler block {} out of range", h.block));
                    continue;
                }
                if h.block as usize == bi {
                    self.report(bi, None, "the block is its own handler".into());
                }
                handler_of[h.block as usize] = Some(h.kind);
            }
        }
        for (bi, b) in f.blocks.iter().enumerate() {
            if b.lines.len() != b.insts.len() {
                self.report(
                    bi,
                    None,
                    format!("{} lines for {} instructions", b.lines.len(), b.insts.len()),
                );
            }
            for (ii, inst) in b.insts.iter().enumerate() {
                if let Some(&l) = b.lines.get(ii) {
                    if l & INLINE_LINE_FLAG != 0
                        && (l & !INLINE_LINE_FLAG) as usize >= f.inlined.len()
                    {
                        self.report(
                            bi,
                            Some(ii),
                            format!("inlined line {} out of range", l & !INLINE_LINE_FLAG),
                        );
                    }
                }
                for r in inst.defs().into_iter().chain(inst.uses()) {
                    if r >= nregs {
                        self.report(bi, Some(ii), format!("r{r} past the {nregs} registers"));
                    }
                }
                if let Inst::ClearRegs { from, to } = inst {
                    if from > to || *to > nregs {
                        self.report(
                            bi,
                            Some(ii),
                            format!("ClearRegs {from}..{to} of {nregs} registers"),
                        );
                    }
                }
                self.indices(bi, ii, inst, nfuncs);
                match inst {
                    Inst::CatchException { .. } if handler_of[bi] != Some(HandlerKind::Rescue) => {
                        self.report(
                            bi,
                            Some(ii),
                            "CatchException outside a rescue handler".into(),
                        )
                    }
                    Inst::CatchAny { .. } if handler_of[bi] != Some(HandlerKind::Ensure) => {
                        self.report(bi, Some(ii), "CatchAny outside an ensure handler".into())
                    }
                    Inst::Take { .. } if stage < Stage::Moves => {
                        self.report_early(bi, ii, "Take before mark_moves".into())
                    }
                    Inst::FieldTake { .. } if stage < Stage::Moves => {
                        self.report_early(bi, ii, "FieldTake before mark_moves".into())
                    }
                    Inst::Call {
                        moved, kw_moved, ..
                    } if (*moved != 0 || *kw_moved != 0) && stage < Stage::Moves => {
                        self.report_early(bi, ii, "moved operands before mark_moves".into())
                    }
                    Inst::OwnedCall { unused: true, .. } if stage < Stage::Moves => {
                        self.report_early(bi, ii, "an unused OwnedCall before mark_moves".into())
                    }
                    Inst::OwnedCall {
                        moved, kw_moved, ..
                    } if (*moved != 0 || *kw_moved != 0) && stage < Stage::Moves => {
                        self.report_early(bi, ii, "moved arguments before mark_moves".into())
                    }
                    Inst::ArrayGetReg { borrow: true, .. } if stage < Stage::Borrow => {
                        self.report_early(bi, ii, "a borrowed element before mark_borrows".into())
                    }
                    _ => {}
                }
            }
            match &b.term {
                Term::Jump(t) if *t as usize >= nblocks => {
                    self.report(bi, None, format!("jump to block {t} out of range"))
                }
                Term::Branch { then, els, .. }
                    if *then as usize >= nblocks || *els as usize >= nblocks =>
                {
                    self.report(
                        bi,
                        None,
                        format!("branch to block {then}/{els} out of range"),
                    )
                }
                _ => {}
            }
            if let Some(r) = b.term.uses() {
                if r >= nregs {
                    self.report(bi, None, format!("r{r} past the {nregs} registers"));
                }
            }
        }
    }

    /// The indices an instruction holds into the function's and the
    /// program's tables.
    fn indices(&mut self, bi: usize, ii: usize, inst: &Inst, nfuncs: usize) {
        let f = self.f;
        let w = self.world;
        let nmethods = w.methods.len() as u32;
        let nclasses = w.classes.len() as u32;
        let mut bad: Vec<String> = Vec::new();
        let method = |m: u32, bad: &mut Vec<String>| {
            if m >= nmethods {
                bad.push(format!("method {m} out of range"));
            }
        };
        let class = |c: u32, bad: &mut Vec<String>| {
            if c >= nclasses {
                bad.push(format!("class {c} out of range"));
            }
        };
        match inst {
            Inst::LoadConst { idx, .. } if *idx as usize >= f.consts.len() => {
                bad.push(format!("constant {idx} out of range"))
            }
            Inst::FieldGet {
                class: c, index, ..
            }
            | Inst::FieldSet {
                class: c, index, ..
            } if *c != u32::MAX => {
                if *c >= nclasses {
                    bad.push(format!("class {c} out of range"));
                } else if *index as usize >= w.classes[*c as usize].fields.len() {
                    bad.push(format!(
                        "field {index} of {}'s {}",
                        w.classes[*c as usize].name,
                        w.classes[*c as usize].fields.len()
                    ));
                }
            }
            Inst::Call { kind, .. } => match kind {
                CallKind::Method(m) | CallKind::Super(m) | CallKind::Function(m) => {
                    method(*m, &mut bad)
                }
                CallKind::Construct { class: c, init }
                | CallKind::ConstructRecv { class: c, init } => {
                    class(*c, &mut bad);
                    if let Some(m) = init {
                        method(*m, &mut bad);
                    }
                }
                _ => {}
            },
            Inst::OwnedCall { method: m, .. } | Inst::BytesIndex { method: m, .. } => {
                method(*m, &mut bad)
            }
            Inst::BinOp { method: m, .. } => method(*m, &mut bad),
            Inst::ClassRef { class: c, .. }
            | Inst::ClassIsA { class: c, .. }
            | Inst::ClassIs { class: c, .. }
            | Inst::VariantSingleton { class: c, .. } => class(*c, &mut bad),
            Inst::MakeBlock { func, .. } if *func as usize >= nfuncs => {
                bad.push(format!("function {func} out of range"))
            }
            Inst::ConstGet { id, .. } if *id as usize >= w.consts.len() => {
                bad.push(format!("constant {id} out of the program's"))
            }
            Inst::Arg { index, .. } | Inst::HasArg { index, .. } => {
                let n = match f.kind {
                    FuncKind::Method(m) => w.methods.get(m as usize).map(|m| m.params.len()),
                    FuncKind::Block => Some(f.param_kinds.len()),
                    _ => None,
                };
                if let Some(n) = n {
                    if *index as usize >= n {
                        bad.push(format!("parameter {index} of {n}"));
                    }
                }
            }
            _ => {}
        }
        for what in bad {
            self.report(bi, Some(ii), what);
        }
    }

    /// B (value flow): what a word read or append works on was made for
    /// it, and no borrowed element is updated in place.
    fn words(&mut self) {
        let f = self.f;
        let insts = || f.blocks.iter().flat_map(|b| &b.insts);
        let words =
            insts().any(|i| matches!(i, Inst::ArrayGetWord { .. } | Inst::ArrayPushWord { .. }));
        // (Only a function borrowing elements can update one.)
        let borrows = insts().any(|i| matches!(i, Inst::ArrayGetReg { borrow: true, .. }));
        if !words && !borrows {
            return;
        }
        let defs = Defs::new(f);
        for (bi, b) in f.blocks.iter().enumerate() {
            for (ii, inst) in b.insts.iter().enumerate() {
                match inst {
                    Inst::ArrayGetWord { arr, float, .. } => {
                        let ok =
                            |i: &Inst| matches!(i, Inst::ArrayWords { float: g, .. } if g == float);
                        if let Some(what) = self.made_by(&defs, bi, ii, *arr, &ok, true) {
                            self.report(bi, Some(ii), format!("ArrayGetWord reads r{arr}, {what}"));
                        }
                    }
                    Inst::ArrayPushWord { arr, float, .. } => {
                        let ok = |i: &Inst| matches!(i, Inst::ArrayNewWords { float: g, .. } if g == float);
                        // (Its own array: no copy refers to it.)
                        if let Some(what) = self.made_by(&defs, bi, ii, *arr, &ok, false) {
                            self.report(bi, Some(ii), format!("ArrayPushWord on r{arr}, {what}"));
                        }
                    }
                    _ => {}
                }
                let updated = match inst {
                    _ if !borrows => None,
                    Inst::ArrayPush { arr, .. } => Some(*arr),
                    Inst::OwnedCall {
                        recv: quarz_ir::VarLoc::Reg(r),
                        ..
                    } => Some(*r),
                    _ => None,
                };
                if let Some(r) = updated {
                    for (sb, si) in defs.at(bi, ii, r).into_iter().flatten() {
                        if matches!(
                            f.blocks[sb].insts[si],
                            Inst::ArrayGetReg { borrow: true, .. }
                        ) {
                            self.report(
                                bi,
                                Some(ii),
                                format!("updates r{r}, a borrowed element (block {sb} inst {si})"),
                            );
                        }
                    }
                }
            }
        }
    }

    /// `None` when every definition of `r` reaching instruction `ii` of
    /// block `bi` is one `ok` accepts, or a copy (`Move`/`Take`) of such
    /// a register; else what reaches instead.
    fn made_by(
        &self,
        defs: &Defs,
        bi: usize,
        ii: usize,
        r: Reg,
        ok: &dyn Fn(&Inst) -> bool,
        copies: bool,
    ) -> Option<String> {
        let f = self.f;
        let mut seen: Vec<((usize, usize), Reg)> = Vec::new();
        let mut todo: Vec<(usize, usize, Reg)> = vec![(bi, ii, r)];
        while let Some((b, i, r)) = todo.pop() {
            for site in defs.at(b, i, r) {
                let Some(site) = site else {
                    return Some(format!("nil on entry (r{r} not written on some path)"));
                };
                if seen.contains(&(site, r)) {
                    continue;
                }
                seen.push((site, r));
                let inst = &f.blocks[site.0].insts[site.1];
                match inst {
                    i if ok(i) => {}
                    Inst::Move { src, .. } | Inst::Take { src, .. } if copies => {
                        todo.push((site.0, site.1, *src))
                    }
                    // An append changes the array in place (a write for
                    // the definitions): what it appended to.
                    Inst::ArrayPushWord { arr, .. } if *arr == r => {
                        todo.push((site.0, site.1, *arr))
                    }
                    other => {
                        return Some(format!(
                            "made by {} at block {} inst {}",
                            inst_name(other),
                            site.0,
                            site.1
                        ))
                    }
                }
            }
        }
        None
    }

    /// A7: `Inst::Call::own_block`, which says which call a `break` out
    /// of its block ends (docs/01 §5, #1237), held by every pass:
    /// 1. a call whose block operand is, on every path reaching it (one at
    ///    least), a non-lambda `MakeBlock` (or a copy of one) has
    ///    `own_block`;
    /// 2. a call with `own_block` has a block operand.
    ///
    /// Rule 1 does not see a block the lowering hands over in another
    /// form (`block_value`): a `shareable` copy (`share_proc`) or a quoted
    /// block. The lowering sets `own_block` there all the same, beside
    /// the block (`Args::own_block`), and the checker refuses a `break`
    /// in a shareable block ("`break` cannot leave a shareable block",
    /// `Checker::check_expr`) and in one given to `def_method`. Where a
    /// copy or a shared register makes the definitions unclear, rule 1
    /// does not apply; it never refuses a call that is right.
    fn own_blocks(&mut self) {
        let f = self.f;
        let has_block = f.blocks.iter().flat_map(|b| &b.insts).any(|i| {
            matches!(
                i,
                Inst::Call { block: Some(_), .. }
                    | Inst::Call {
                        own_block: true,
                        ..
                    }
            )
        });
        if !has_block {
            return;
        }
        let defs = Defs::new(f);
        // (Whether one was found: in a handler nothing enters, its region
        // raising nothing, no definition reaches the call, and `made_by`
        // has none to refuse.)
        let seen = std::cell::Cell::new(false);
        let literal = |i: &Inst| {
            let made = matches!(
                i,
                Inst::MakeBlock {
                    is_lambda: false,
                    ..
                }
            );
            seen.set(seen.get() || made);
            made
        };
        let mut found = Vec::new();
        for (bi, b) in f.blocks.iter().enumerate() {
            for (ii, inst) in b.insts.iter().enumerate() {
                let Inst::Call {
                    block, own_block, ..
                } = inst
                else {
                    continue;
                };
                seen.set(false);
                match block {
                    None if *own_block => found.push((bi, ii, "own_block without a block")),
                    Some(r)
                        if !*own_block
                            && self.made_by(&defs, bi, ii, *r, &literal, true).is_none()
                            && seen.get() =>
                    {
                        found.push((bi, ii, "a literal block without own_block"))
                    }
                    _ => {}
                }
            }
        }
        for (bi, ii, what) in found {
            self.report(bi, Some(ii), format!("{what} (#1237)"));
        }
    }

    /// A5: what a `Resume` continues was caught by a `CatchAny`.
    /// A construction's result register is not read by the handler its
    /// block raises into (#939). Compiled code builds an object inline in
    /// that register before its `initialize` runs, so a raise there leaves
    /// the half-built object in it, where the interpreter's `op_call` (and
    /// `qz_construct`) leave the old value; that is unobservable only when
    /// nothing on the exceptional path reads the register. Lowering puts a
    /// call's result in a fresh temporary (moved into the variable after),
    /// copy propagation only redirects reads of a move's destination to its
    /// source, and register sharing counts a handler's live set throughout
    /// its region, so no pass makes the result a register the handler
    /// reads: this checks it.
    fn construct_results(&mut self) {
        let f = self.f;
        let calls = |b: &quarz_ir::Block| {
            b.insts.iter().any(|i| {
                matches!(
                    i,
                    Inst::Call {
                        kind: CallKind::Construct { .. },
                        ..
                    }
                )
            })
        };
        if !f.blocks.iter().any(|b| b.handler.is_some() && calls(b)) {
            return;
        }
        let live = quarz_ir::live::liveness(f);
        for (bi, b) in f.blocks.iter().enumerate() {
            let Some(h) = b.handler else {
                continue;
            };
            for (ii, inst) in b.insts.iter().enumerate() {
                if let Inst::Call {
                    dst,
                    kind: CallKind::Construct { .. },
                    ..
                } = inst
                {
                    if live.get(h.block as usize, 0, *dst) {
                        self.report(
                            bi,
                            Some(ii),
                            format!(
                                "a construction's result r{dst} is read by its handler b{}: a raise in `initialize` would leave it half built",
                                h.block
                            ),
                        );
                    }
                }
            }
        }
    }

    fn resumes(&mut self) {
        let f = self.f;
        if !f.blocks.iter().any(|b| matches!(b.term, Term::Resume(_))) {
            return;
        }
        let defs = Defs::new(f);
        for (bi, b) in f.blocks.iter().enumerate() {
            if let Term::Resume(r) = b.term {
                let caught = defs.at(bi, b.insts.len(), r).iter().all(|site| {
                    site.is_some_and(|(sb, si)| {
                        matches!(f.blocks[sb].insts[si], Inst::CatchAny { .. })
                    })
                });
                if !caught {
                    self.report(
                        bi,
                        None,
                        format!("Resume of r{r}, not what a CatchAny caught"),
                    );
                }
            }
        }
    }
}

impl Checker<'_> {
    /// C9: no register is read after its value moved out of it (`Take`,
    /// a moved operand, once `mark_moves` ran) or its scope ended
    /// (`Release`) before something wrote it again: a forward dataflow
    /// of each register's "moved" state, joined by "moved on some path",
    /// handlers entered from every point of the blocks they cover.
    fn moves(&mut self, stage: Stage) {
        let f = self.f;
        let n = f.nregs as usize;
        let nblocks = f.blocks.len();
        let moves = stage >= Stage::Moves;
        let releases = f.blocks.iter().flat_map(|b| &b.insts).any(|i| {
            matches!(i, Inst::Release { .. })
                || (moves
                    && matches!(
                        i,
                        Inst::Take { .. }
                            | Inst::Call { moved: 1.., .. }
                            | Inst::Call { kw_moved: 1.., .. }
                            | Inst::OwnedCall { kw_moved: 1.., .. }
                    ))
        });
        if !releases {
            return;
        }
        // What an instruction leaves moved, after its writes.
        // What an instruction moves out of its operands (done before it
        // writes its results: a call's result may go to an operand it
        // moved, and is there when it raises).
        let moved_out = |inst: &Inst, state: &mut [bool]| match inst {
            Inst::Take { src, .. } if moves => state[*src as usize] = true,
            Inst::Call {
                recv,
                args,
                kw,
                moved,
                kw_moved,
                ..
            } if moves && (*moved != 0 || *kw_moved != 0) => {
                for (i, a) in args.iter().enumerate().take(quarz_ir::MOVED_ARGS) {
                    if moved & (1 << i) != 0 {
                        state[*a as usize] = true;
                    }
                }
                if let Some(r) = recv.filter(|_| moved & quarz_ir::MOVED_RECV != 0) {
                    state[r as usize] = true;
                }
                for (i, (_, r)) in kw.iter().enumerate().take(quarz_ir::MOVED_KWARGS) {
                    if kw_moved & (1 << i) != 0 {
                        state[*r as usize] = true;
                    }
                }
            }
            // (Its keyword arguments; its positional ones are left to the
            // interpreter's shadow, as before #1180.)
            Inst::OwnedCall { kw, kw_moved, .. } if moves && *kw_moved != 0 => {
                for (i, (_, r)) in kw.iter().enumerate().take(quarz_ir::MOVED_KWARGS) {
                    if kw_moved & (1 << i) != 0 {
                        state[*r as usize] = true;
                    }
                }
            }
            _ => {}
        };
        let transfer = |inst: &Inst, state: &mut [bool]| {
            moved_out(inst, state);
            for r in inst.defs() {
                state[r as usize] = false;
            }
            if let Inst::Release { src } = inst {
                state[*src as usize] = true;
            }
        };
        let mut entry: Vec<Vec<bool>> = vec![vec![false; n]; nblocks];
        let mut done = vec![false; nblocks];
        let mut todo: Vec<usize> = vec![0];
        let or_into = |to: &mut Vec<bool>, from: &[bool]| -> bool {
            let mut changed = false;
            for (t, v) in to.iter_mut().zip(from) {
                if *v && !*t {
                    *t = true;
                    changed = true;
                }
            }
            changed
        };
        // To a fixed point: each block's entry state, from its
        // predecessors' exits and, for a handler, every point of what it
        // covers.
        while let Some(b) = todo.pop() {
            let blk = &f.blocks[b];
            let mut state = entry[b].clone();
            // What a handler of the block may see: the state where
            // something raises (before an instruction that may, or at a
            // terminator that leaves with a flow).
            let mut any = vec![false; n];
            for inst in &blk.insts {
                if may_raise(f, inst) {
                    // What it moved out is gone when it raises; what it
                    // writes is not written.
                    let mut raised = state.clone();
                    moved_out(inst, &mut raised);
                    or_into(&mut any, &raised);
                }
                transfer(inst, &mut state);
            }
            // A terminator leaving with a flow: an exception reaches any
            // handler, `break`/`return` out of a block only an ensure one
            // (`flow_target`).
            if matches!(blk.term, Term::Raise(_) | Term::Resume(_)) {
                or_into(&mut any, &state);
            }
            let mut targets: Vec<(usize, &[bool])> = Vec::new();
            if let Some(h) = flow_target(f, blk) {
                targets.push((h as usize, &state));
            }
            for s in crate::sroa::successors(blk) {
                if blk.handler.is_some_and(|h| h.block == s) {
                    targets.push((s as usize, &any));
                } else {
                    targets.push((s as usize, &state));
                }
            }
            for (s, st) in targets {
                if or_into(&mut entry[s], st) || !done[s] {
                    done[s] = true;
                    todo.push(s);
                }
            }
        }
        // The reads, against the fixed point.
        for (bi, blk) in f.blocks.iter().enumerate() {
            if !done[bi] && bi != 0 {
                continue;
            }
            let mut state = entry[bi].clone();
            for (ii, inst) in blk.insts.iter().enumerate() {
                for r in inst.uses() {
                    if state[r as usize] {
                        self.report(bi, Some(ii), format!("reads r{r}, {}", self.why_moved()));
                    }
                }
                transfer(inst, &mut state);
            }
            if let Some(r) = blk.term.uses() {
                if state[r as usize] {
                    self.report(bi, None, format!("reads r{r}, {}", self.why_moved()));
                }
            }
        }
    }

    fn why_moved(&self) -> &'static str {
        "moved out or released before (on some path)"
    }

    /// C10, C11: a `Take` moves to another register; an operand moved
    /// into a call is read by it once and is not a borrowed element; the
    /// result of an `OwnedCall` marked unused is not read.
    fn read_once(&mut self) {
        let f = self.f;
        let borrowed = quarz_ir::live::borrowed_regs(f);
        let mut live: Option<quarz_ir::live::Liveness> = None;
        for (bi, blk) in f.blocks.iter().enumerate() {
            for (ii, inst) in blk.insts.iter().enumerate() {
                match inst {
                    Inst::Take { dst, src } if dst == src => {
                        self.report(bi, Some(ii), format!("Take of r{src} into itself"))
                    }
                    Inst::Call {
                        recv,
                        args,
                        kw,
                        kw_splat,
                        block,
                        moved,
                        ..
                    } if *moved != 0 => {
                        let mut operands: Vec<Reg> = recv.iter().copied().collect();
                        operands.extend(args.iter().copied());
                        operands.extend(kw.iter().map(|(_, r)| *r));
                        operands.extend(kw_splat.iter().copied());
                        operands.extend(block.iter().copied());
                        let mut moved_regs: Vec<Reg> = args
                            .iter()
                            .enumerate()
                            .take(quarz_ir::MOVED_ARGS)
                            .filter(|(i, _)| moved & (1 << i) != 0)
                            .map(|(_, r)| *r)
                            .collect();
                        moved_regs.extend(recv.filter(|_| moved & quarz_ir::MOVED_RECV != 0));
                        for r in moved_regs {
                            let n = operands.iter().filter(|o| **o == r).count();
                            if n != 1 {
                                self.report(
                                    bi,
                                    Some(ii),
                                    format!("moves r{r}, which it reads {n} times"),
                                );
                            }
                            if borrowed[r as usize] {
                                self.report(
                                    bi,
                                    Some(ii),
                                    format!("moves r{r}, a borrowed element"),
                                );
                            }
                        }
                    }
                    Inst::OwnedCall {
                        dst, unused: true, ..
                    } => {
                        let live = live.get_or_insert_with(|| quarz_ir::live::liveness(f));
                        if live.get(bi, ii + 1, *dst) {
                            self.report(
                                bi,
                                Some(ii),
                                format!("an unused OwnedCall's r{dst} is read"),
                            );
                        }
                    }
                    _ => {}
                }
            }
        }
    }
}

impl Checker<'_> {
    /// D13: a borrowed element register (`ArrayGetReg` with `borrow`)
    /// still meets what `borrow::mark_in` required of it: written only by
    /// borrowed reads of one array, `Release` and `ClearRegs`; never moved
    /// out, returned, raised or updated in place; the array live and
    /// unchanged wherever it is; no handler in the function.
    fn borrows(&mut self) {
        let f = self.f;
        let mut arrays: Vec<Option<Reg>> = vec![None; f.nregs as usize];
        let mut any = false;
        for blk in &f.blocks {
            for inst in &blk.insts {
                if let Inst::ArrayGetReg {
                    dst,
                    arr,
                    borrow: true,
                    ..
                } = inst
                {
                    arrays[*dst as usize] = Some(*arr);
                    any = true;
                }
            }
        }
        if !any {
            return;
        }
        if let Some(bi) = f.blocks.iter().position(|b| b.handler.is_some()) {
            self.report(
                bi,
                None,
                "a borrowed element in a function with handlers".into(),
            );
            return;
        }
        for (bi, blk) in f.blocks.iter().enumerate() {
            for (ii, inst) in blk.insts.iter().enumerate() {
                let written: Vec<Reg> = match inst {
                    Inst::ArrayGetReg {
                        dst,
                        arr,
                        borrow: true,
                        ..
                    } => {
                        if arrays[*dst as usize] != Some(*arr) {
                            self.report(
                                bi,
                                Some(ii),
                                format!("r{dst} borrows elements of two arrays"),
                            );
                        }
                        Vec::new()
                    }
                    Inst::Release { .. } | Inst::ClearRegs { .. } => Vec::new(),
                    _ => inst.defs().to_vec(),
                };
                for r in written {
                    if arrays[r as usize].is_some() {
                        self.report(
                            bi,
                            Some(ii),
                            format!("writes r{r}, a borrowed element's register"),
                        );
                    }
                }
                let consumed: Vec<Reg> = match inst {
                    Inst::Take { src, .. } => vec![*src],
                    Inst::ArrayPush { arr, .. } => vec![*arr],
                    Inst::OwnedCall {
                        recv: quarz_ir::VarLoc::Reg(r),
                        ..
                    } => vec![*r],
                    Inst::Call {
                        recv, args, moved, ..
                    } => {
                        let mut v: Vec<Reg> = args
                            .iter()
                            .enumerate()
                            .take(quarz_ir::MOVED_ARGS)
                            .filter(|(i, _)| moved & (1 << i) != 0)
                            .map(|(_, r)| *r)
                            .collect();
                        v.extend(recv.filter(|_| moved & quarz_ir::MOVED_RECV != 0));
                        v
                    }
                    _ => Vec::new(),
                };
                for r in consumed {
                    if arrays[r as usize].is_some() {
                        self.report(
                            bi,
                            Some(ii),
                            format!("moves or updates r{r}, a borrowed element"),
                        );
                    }
                }
            }
            if let Term::Return(r)
            | Term::Raise(r)
            | Term::BreakOut(r)
            | Term::ReturnOut(r)
            | Term::Resume(r) = blk.term
            {
                if arrays[r as usize].is_some() {
                    self.report(
                        bi,
                        None,
                        format!("r{r}, a borrowed element, leaves the function"),
                    );
                }
            }
        }
        // The array holds the element wherever the element is live.
        let live = quarz_ir::live::liveness(f);
        for (bi, blk) in f.blocks.iter().enumerate() {
            for ii in 0..live.points(bi) {
                let here = live.at(bi, ii);
                let inst = blk.insts.get(ii);
                for (e, a) in arrays.iter().enumerate() {
                    let Some(a) = *a else { continue };
                    if !here.has(e as Reg) {
                        continue;
                    }
                    let changes = inst.is_some_and(|i| {
                        i.defs().contains(&a)
                            || matches!(i, Inst::ArrayPush { arr, .. } if *arr == a)
                            || matches!(i, Inst::OwnedCall { recv: quarz_ir::VarLoc::Reg(r), .. } if *r == a)
                    });
                    if !here.has(a) || changes {
                        let inst = (ii < blk.insts.len()).then_some(ii);
                        self.report(
                            bi,
                            inst,
                            format!("r{e} borrows from r{a}, which does not hold it here"),
                        );
                        return;
                    }
                }
            }
        }
    }
}

/// The `ensure` that `b`'s terminator goes to with a `break` or a
/// `return` out of a block, its own or one a handler passes on: past the
/// rescues, which such a flow does not enter.
fn flow_target(f: &Function, b: &quarz_ir::Block) -> Option<BlockId> {
    match b.term {
        Term::BreakOut(_) | Term::ReturnOut(_) | Term::Resume(_) => {
            quarz_ir::flow_handler(&f.blocks, b)
        }
        _ => None,
    }
}

/// Reaching definitions, one register at a time, with handler edges: a
/// handler is entered from where a block it covers may leave with a flow
/// (an instruction that `may_raise`, a terminator that does), so what
/// enters it is what the register held there (unlike `sroa`'s, which
/// gives up there). An approximation in the direction of refusing more,
/// in two ways: a raising instruction's own write counts as made as well
/// as not made, and a `break` or `return` that a call passes on out of its
/// block enters a rescue too, which it only passes on its way to an
/// ensure. (The function's own goes straight to the ensure,
/// `flow_target`.)
struct Defs<'a> {
    f: &'a Function,
    /// The blocks jumping or branching to each block, and those whose
    /// terminator leaves for it with a flow.
    preds: Vec<Vec<usize>>,
    /// The blocks each handler block covers.
    covered: Vec<Vec<usize>>,
}

impl<'a> Defs<'a> {
    fn new(f: &'a Function) -> Defs<'a> {
        let n = f.blocks.len();
        let mut preds = vec![Vec::new(); n];
        let mut covered = vec![Vec::new(); n];
        for (bi, b) in f.blocks.iter().enumerate() {
            for s in successors(b) {
                if b.handler.is_some_and(|h| h.block == s) {
                    covered[s as usize].push(bi);
                } else {
                    preds[s as usize].push(bi);
                }
            }
            if let Some(h) = flow_target(f, b) {
                preds[h as usize].push(bi);
            }
        }
        Defs { f, preds, covered }
    }

    /// The writes of `r` reaching instruction `ii` of block `bi` (`ii`
    /// the instruction count: the terminator), `None` for the nil it
    /// holds on entry to the function along some path.
    fn at(&self, bi: usize, ii: usize, r: Reg) -> Vec<Option<(usize, usize)>> {
        let mut out = Vec::new();
        let mut entered = vec![false; self.f.blocks.len()];
        let mut todo: Vec<(usize, usize)> = vec![(bi, ii)];
        while let Some((b, end)) = todo.pop() {
            let insts = &self.f.blocks[b].insts;
            if let Some(k) = (0..end.min(insts.len()))
                .rev()
                .find(|&k| written(&insts[k]).contains(&r))
            {
                out.push(Some((b, k)));
                continue;
            }
            // What enters `b`.
            if entered[b] {
                continue;
            }
            entered[b] = true;
            if b == 0 {
                out.push(None);
            }
            for &p in &self.preds[b] {
                todo.push((p, self.f.blocks[p].insts.len()));
            }
            // A handler: at each point a block it covers may leave from,
            // the last write before it, or else what entered the block.
            for &p in &self.covered[b] {
                let blk = &self.f.blocks[p];
                let mut last: Option<usize> = None;
                let mut enters = false;
                let mut leaves = |last: Option<usize>| match last {
                    Some(k) => out.push(Some((p, k))),
                    None => enters = true,
                };
                for (k, inst) in blk.insts.iter().enumerate() {
                    let raises = may_raise(self.f, inst);
                    if raises {
                        leaves(last);
                    }
                    if written(inst).contains(&r) {
                        last = Some(k);
                        if raises {
                            leaves(last);
                        }
                    }
                }
                // (`Unreachable` too: running one is an internal error,
                // which is raised.)
                if matches!(
                    blk.term,
                    Term::Raise(_) | Term::Resume(_) | Term::Unreachable
                ) {
                    leaves(last);
                }
                if enters {
                    todo.push((p, 0));
                }
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }
}

/// A frame access `f` cannot make, whatever instruction carries it
/// (`Function::frame_facts` lists them all): a slot of its own frame
/// past its size, or one at all in a method without a frame (a method
/// has no frame around it; a block without one uses its closure's, and
/// a REPL input the session's). What a pass that drops a frame
/// (`demote`) must not leave behind.
fn frame_violation(f: &Function) -> Option<String> {
    let method = matches!(f.kind, FuncKind::Method(_));
    f.frame_facts().uses.into_iter().find_map(|(depth, slot)| {
        if depth != 0 {
            None
        } else if f.frame_size > 0 && slot >= f.frame_size {
            Some(format!("frame slot {slot} of {}", f.frame_size))
        } else if f.frame_size == 0 && method {
            Some(format!("frame slot {slot} of a method without a frame"))
        } else {
            None
        }
    })
}

/// Whether running `inst` may end in a flow a handler catches: anything
/// but the moves of values between registers and the like.
pub(crate) fn may_raise(f: &Function, inst: &Inst) -> bool {
    if let Inst::LoadConst { idx, .. } = inst {
        // Only a regexp is compiled (and may fail) when loaded.
        return matches!(
            f.consts.get(*idx as usize),
            Some(quarz_ir::Constant::Regexp { .. })
        );
    }
    !matches!(
        inst,
        Inst::Move { .. }
            | Inst::Take { .. }
            | Inst::Release { .. }
            | Inst::ClearRegs { .. }
            | Inst::SelfRef { .. }
            | Inst::Arg { .. }
            | Inst::HasArg { .. }
            | Inst::BlockParam { .. }
            | Inst::IsNil { .. }
            | Inst::Not { .. }
            | Inst::ClassRef { .. }
            | Inst::ClassIs { .. }
            | Inst::ClassIsA { .. }
            | Inst::IsA { .. }
            | Inst::IsArray { .. }
            | Inst::IsHash { .. }
            | Inst::IsObject { .. }
            | Inst::Len { .. }
            | Inst::MakeBlock { .. }
            | Inst::SymbolProc { .. }
            | Inst::CatchAny { .. }
            | Inst::Rescuing { .. }
            | Inst::MarkUsable { .. }
    )
}

/// The instruction's kind, for messages.
fn inst_name(inst: &Inst) -> String {
    let s = format!("{inst:?}");
    s.split([' ', '{', '(']).next().unwrap_or("").to_string()
}

/// E14: check what register sharing did to each function it renumbered
/// (`maps`, from `regshare::share_registers`, against the functions
/// `before` it); panic as `check` does.
pub(crate) fn check_regshare(
    before: &[Function],
    after: &[Function],
    maps: &[Option<Vec<Reg>>],
    world: &RtWorld,
    tables: &crate::inline::Tables,
) {
    for (id, ((old, new), map)) in before.iter().zip(after).zip(maps).enumerate() {
        let mut found = match map {
            Some(map) => regshare(old, new, map, world),
            None => Vec::new(),
        };
        if let Some(map) = map {
            let held = crate::regshare::held_on(old, tables);
            found.extend(kept_in_handlers(old, map, &held));
        }
        if let Some(v) = found.first() {
            let mut dump = String::new();
            quarz_ir::dump::dump_function(&mut dump, id as u32, old);
            panic!(
                "QIR verifier: {} after regshare: block {} (line {}): {}\nbefore it:\n{dump}",
                old.name, v.block, v.line, v.what
            );
        }
    }
}

/// Registers of `old` written where a variable lives on in a handler
/// (`held`, `scope::held`) and given its number by `map`: the write would
/// release the variable before its scope ends (#1971). A copy of the
/// variable itself holds the same value.
pub fn kept_in_handlers(old: &Function, map: &[Reg], held: &crate::scope::Held) -> Vec<Violation> {
    let m = |r: Reg| map[r as usize];
    let mut out = Vec::new();
    for (bi, (blk, regs)) in old.blocks.iter().zip(held).enumerate() {
        for &(v, end) in regs {
            for (ii, inst) in blk.insts[..end].iter().enumerate() {
                let copy = matches!(inst, Inst::Move { src, .. } if *src == v);
                if let Some(d) = inst.defs().into_iter().find(|d| !copy && m(*d) == m(v)) {
                    out.push(Violation {
                        block: bi as BlockId,
                        inst: Some(ii),
                        line: blk.lines[ii],
                        what: format!(
                            "r{d} is written over the variable r{v}, which lives on in the handler (both are r{})",
                            m(v)
                        ),
                    });
                }
            }
        }
    }
    out
}

/// What register sharing must keep, `old` renumbered by `map` into
/// `new`: counted and non-counted registers apart, and a borrowed
/// element's register to itself; a result apart from its operands; and
/// every register a `ClearRegs` cleared that is read after it or may
/// hold a counted value still cleared.
pub fn regshare(old: &Function, new: &Function, map: &[Reg], world: &RtWorld) -> Vec<Violation> {
    let mut out = Vec::new();
    let mut report = |block: usize, what: String| {
        out.push(Violation {
            block: block as BlockId,
            inst: None,
            line: 0,
            what,
        })
    };
    let heap = quarz_ir::live::heap_possible(old, &world.methods);
    let borrowed = quarz_ir::live::borrowed_regs(old);
    // The registers `old` mentions, by new number.
    let mut mentioned = vec![false; old.nregs as usize];
    for b in &old.blocks {
        for i in &b.insts {
            for r in i.uses().into_iter().chain(i.defs()) {
                mentioned[r as usize] = true;
            }
        }
        if let Some(r) = b.term.uses() {
            mentioned[r as usize] = true;
        }
    }
    let mut kinds: Vec<Option<(bool, Option<Reg>)>> = vec![None; new.nregs as usize];
    for r in 0..old.nregs {
        if !mentioned[r as usize] {
            continue;
        }
        let n = map[r as usize] as usize;
        let kind = (heap[r as usize], borrowed[r as usize].then_some(r));
        match kinds[n] {
            None => kinds[n] = Some(kind),
            Some((h, _)) if h != kind.0 => report(
                0,
                format!("r{n} holds a counted and a non-counted register (r{r})"),
            ),
            Some((_, b)) if b.is_some() || kind.1.is_some() => report(
                0,
                format!("r{n} holds a borrowed element's register and another (r{r})"),
            ),
            _ => {}
        }
    }
    let live = quarz_ir::live::liveness(old);
    let m = |r: Reg| map[r as usize];
    for (bi, (ob, nb)) in old.blocks.iter().zip(&new.blocks).enumerate() {
        let mut j = 0;
        let mut i = 0;
        while i < ob.insts.len() {
            let inst = &ob.insts[i];
            if let Inst::ClearRegs { .. } = inst {
                // A run of clears renumbered into a run of clears.
                // (Moves between them that sharing dropped do not end it.)
                let start = i;
                while i < ob.insts.len()
                    && match ob.insts[i] {
                        Inst::ClearRegs { .. } => true,
                        Inst::Move { dst, src } | Inst::Take { dst, src } => m(dst) == m(src),
                        _ => false,
                    }
                {
                    i += 1;
                }
                let mut cleared: Vec<Reg> = Vec::new();
                while j < nb.insts.len() {
                    let Inst::ClearRegs { from, to } = nb.insts[j] else {
                        break;
                    };
                    cleared.extend(from..to);
                    j += 1;
                }
                // Nor more: a number cleared is not one an old register
                // live after the run has, unless the run cleared it.
                let old_cleared: Vec<Reg> = ob.insts[start..i]
                    .iter()
                    .flat_map(|inst| match inst {
                        Inst::ClearRegs { from, to } => *from..*to,
                        _ => 0..0,
                    })
                    .collect();
                for r in 0..old.nregs {
                    if live.get(bi, i, r) && cleared.contains(&m(r)) && !old_cleared.contains(&r) {
                        report(bi, format!("clears r{} (r{r}), live after it", m(r)));
                    }
                }
                for (k, inst) in ob.insts.iter().enumerate().take(i).skip(start) {
                    let Inst::ClearRegs { from, to } = *inst else {
                        continue;
                    };
                    for r in from..to {
                        let kept = live.get(bi, k + 1, r) || heap[r as usize];
                        if kept && !cleared.contains(&m(r)) {
                            report(bi, format!("no longer clears r{r} (now r{})", m(r)));
                        }
                    }
                }
                continue;
            }
            i += 1;
            if let Inst::Move { dst, src } | Inst::Take { dst, src } = inst {
                if m(*dst) == m(*src) {
                    continue;
                }
            }
            let renumbered = crate::inline::rewrite_with(inst, &m, &|c| c);
            if nb.insts.get(j) != Some(&renumbered) {
                report(
                    bi,
                    format!("instruction {} is not renumbered as it was", i - 1),
                );
                return out;
            }
            j += 1;
            if !matches!(inst, Inst::Move { .. } | Inst::Take { .. }) {
                let uses = inst.uses();
                let defs = inst.defs();
                for (k, a) in defs.iter().enumerate() {
                    for b in &defs[k + 1..] {
                        if a != b && m(*a) == m(*b) {
                            report(
                                bi,
                                format!("instruction {}'s results r{a} and r{b} share", i - 1),
                            );
                        }
                    }
                }
                for d in defs {
                    for u in &uses {
                        if d != *u && m(d) == m(*u) {
                            report(
                                bi,
                                format!(
                                    "instruction {}'s result r{d} shares with its operand r{u}",
                                    i - 1
                                ),
                            );
                        }
                    }
                }
            }
        }
        if j != nb.insts.len() {
            report(bi, "instructions added".into());
        }
        let mut term = ob.term.clone();
        term.map_uses(&mut |r| m(r));
        if nb.term != term || nb.handler != ob.handler {
            report(
                bi,
                "the terminator or handler is not renumbered as it was".into(),
            );
        }
    }
    if old.blocks.len() != new.blocks.len() {
        report(0, "blocks added or removed".into());
    }
    // (d) Interference. The pairs a dropped move joins hold one value
    // where both are live (exempted everywhere); any other two registers
    // live at one point hold different numbers, and a register written
    // takes no number another live after the write has. A handler's live
    // set counts throughout its block. Live in an unreachable block (the
    // code after a `rescue` ending in `return`, say) is not live, nor are
    // two registers no path to a point has written (both nil): sharing
    // only separates a register written from those live after the write.
    let joined = |a: Reg, b: Reg, at: &Inst| {
        matches!(at, Inst::Move { dst, src } | Inst::Take { dst, src }
            if (*dst, *src) == (a, b) || (*dst, *src) == (b, a))
    };
    let mut dropped: HashSet<(Reg, Reg)> = HashSet::default();
    for b in &old.blocks {
        for inst in &b.insts {
            if let Inst::Move { dst, src } | Inst::Take { dst, src } = inst {
                if dst != src && m(*dst) == m(*src) {
                    dropped.insert((*dst.min(src), *dst.max(src)));
                }
            }
        }
    }
    let written = Written::of(old);
    let mut reachable = vec![false; old.blocks.len()];
    let mut work = vec![0usize];
    while let Some(b) = work.pop() {
        if !std::mem::replace(&mut reachable[b], true) {
            work.extend(
                quarz_ir::live::successors(&old.blocks[b])
                    .into_iter()
                    .map(|s| s as usize),
            );
        }
    }
    for (bi, ob) in old.blocks.iter().enumerate() {
        let handler = ob
            .handler
            .filter(|_| !ob.insts.is_empty())
            .map(|h| live.at(h.block as usize, 0));
        let at = |k: usize| -> Vec<Reg> {
            (0..old.nregs)
                .filter(|r| live.get(bi, k, *r) || handler.is_some_and(|l| l.has(*r)))
                .collect()
        };
        let unwritten = |k: usize, r: Reg| !written.has(bi, k, r);
        for k in 0..=ob.insts.len() {
            let regs = if reachable[bi] { at(k) } else { Vec::new() };
            let mut by_number: HashMap<Reg, Vec<Reg>> = HashMap::default();
            for r in regs.iter().copied() {
                let sharing = by_number.entry(m(r)).or_default();
                for &q in sharing.iter() {
                    if !dropped.contains(&(q.min(r), q.max(r)))
                        && !(unwritten(k, q) && unwritten(k, r))
                    {
                        report(
                            bi,
                            format!(
                                "r{q} and r{r}, both live at instruction {k}, share r{}",
                                m(r)
                            ),
                        );
                    }
                }
                sharing.push(r);
            }
            let Some(inst) = ob.insts.get(k) else {
                continue;
            };
            let after = at(k + 1);
            let writes: Vec<Reg> = match inst {
                // A clear writes only what it keeps.
                Inst::ClearRegs { from, to } => (*from..*to)
                    .filter(|r| live.get(bi, k + 1, *r) || heap[*r as usize])
                    .collect(),
                _ => inst.defs().to_vec(),
            };
            for d in writes {
                for &l in &after {
                    if l != d && m(l) == m(d) && !joined(d, l, inst) {
                        report(
                            bi,
                            format!(
                                "instruction {k} writes r{d} while r{l}, live after it, shares r{}",
                                m(d)
                            ),
                        );
                    }
                }
            }
        }
    }
    // What the back end reads of the new function agrees.
    let new_heap = quarz_ir::live::heap_possible(new, &world.methods);
    for (n, kind) in kinds.iter().enumerate() {
        if let Some((h, _)) = kind {
            if new_heap.get(n).copied().unwrap_or(false) != *h {
                report(
                    0,
                    format!("r{n}'s registers and the new function disagree on counting"),
                );
            }
        }
    }
    out
}

/// The registers some path from the entry writes before each point of
/// a function (a point numbered as `live::liveness` numbers them: `k`
/// is before instruction `k` of its block, `insts.len()` before the
/// terminator). A handler is entered with what its region may have
/// written.
///
/// Kept per block, not per point (#1809: a set of every register at
/// every point grew with the product of a function's registers and
/// instructions): the registers written on some path into the block, as
/// sets of `u64` words (`live::mark_moves`'s form), and the index of the
/// block's first instruction writing each register it writes.
struct Written {
    entry: Vec<Vec<u64>>,
    first_def: Vec<HashMap<Reg, usize>>,
}

impl Written {
    /// The least solution of: a block's entry holds what each
    /// predecessor's entry holds and what that predecessor writes (over
    /// `live::successors`, a handler's edges included), the entry block's
    /// nothing more.
    fn of(f: &Function) -> Written {
        let nblocks = f.blocks.len();
        let words = (f.nregs as usize).div_ceil(64);
        let mut gen = vec![vec![0u64; words]; nblocks];
        let mut first_def: Vec<HashMap<Reg, usize>> = Vec::with_capacity(nblocks);
        for (bi, b) in f.blocks.iter().enumerate() {
            let mut first: HashMap<Reg, usize> = HashMap::default();
            for (k, inst) in b.insts.iter().enumerate() {
                for r in inst.defs() {
                    gen[bi][r as usize / 64] |= 1 << (r % 64);
                    first.entry(r).or_insert(k);
                }
            }
            first_def.push(first);
        }
        let succ: Vec<Vec<BlockId>> = f.blocks.iter().map(quarz_ir::live::successors).collect();
        let mut entry = vec![vec![0u64; words]; nblocks];
        // Every block once, then a block again when its entry grew.
        let mut queued = vec![true; nblocks];
        let mut work: Vec<usize> = (0..nblocks).rev().collect();
        let mut out = vec![0u64; words];
        while let Some(b) = work.pop() {
            queued[b] = false;
            for (w, o) in out.iter_mut().enumerate() {
                *o = entry[b][w] | gen[b][w];
            }
            for &s in &succ[b] {
                let s = s as usize;
                let mut grew = false;
                for (e, o) in entry[s].iter_mut().zip(&out) {
                    if *o & !*e != 0 {
                        *e |= *o;
                        grew = true;
                    }
                }
                if grew && !queued[s] {
                    queued[s] = true;
                    work.push(s);
                }
            }
        }
        Written { entry, first_def }
    }

    /// Whether some path from the entry writes `r` before point `k` of
    /// block `b`.
    fn has(&self, b: usize, k: usize, r: Reg) -> bool {
        self.entry[b][r as usize / 64] & (1 << (r % 64)) != 0
            || self.first_def[b].get(&r).is_some_and(|&d| d < k)
    }
}

/// E15: check one round of copy propagation (`copyprop_round`), with the
/// reaching definitions and liveness the round found on its input; panic
/// as `check` does, naming the round.
pub(crate) fn check_copyprop_round(id: u32, s: crate::copyprop::Shown) {
    let (old, round) = (s.old, s.round);
    if let Some(v) = round_with(old, s.new, s.deleted, Some((s.reach, s.live))).first() {
        let mut dump = String::new();
        quarz_ir::dump::dump_function(&mut dump, id, old);
        panic!(
            "QIR verifier: {} after copyprop (round {}): block {} inst {} (line {}): {}\nbefore it:\n{dump}",
            old.name,
            round + 1,
            v.block,
            v.inst.unwrap_or(0),
            v.line,
            v.what
        );
    }
}

/// What one round of copy propagation (`copyprop::propagate_in`) must
/// keep: `new` is `old` without the sites `deleted` (each a move between
/// two registers or a `Release`) and with some reads renamed, and each
/// deleted move `Move d <- s` explains its renamed reads and its deleted
/// releases as the pass decides them, asked of `old`, the function the
/// pass asked:
///
/// - Structure: the function's other fields (name, kind, file, registers,
///   frame, parameters, arity, constants, inlined origins, takes, unused,
///   whether `self` is given)
///   equal (but for the scopes, which are the old ones with each deleted
///   move's source beside the variable it copied, `scope::after_copies`), and the same blocks, handlers, terminator lines and
///   terminators (but for the register one reads), each block with a
///   line per instruction; the kept instructions pair off in order, with
///   their lines, each equal to its old one with
///   its reads renamed by one map. A changed read of `o` at `p`, now of
///   `n`, is a redirect `(p, o, n)`. At most one deleted move writes a
///   register, and no deleted move reads a register one writes (the
///   round's discipline: a chain's later links wait).
/// - Each deleted move: a read of `d` that may see anything (in a
///   handler, or after one) is a `Release` of `d` deleted with it as
///   `copyprop::handler_release_goes` allows (on every path into it,
///   exception edges included, the copy holds or `d` is nil, and `s` is
///   live after it); and at every other read of `d` its write reaches,
///   it is the one write of `d` reaching it, `s` has the definitions it
///   had at the move, and the copy still holds (`sroa::Holds`); and the
///   read is either redirected to `s` (an instruction that does not
///   consume `d`, a terminator, or a `Release` of `d` that may release
///   `s`: `copyprop::releases_only_src`), or it is a `Release` of `d` that
///   may not, deleted with the copy while `s` is still live after it.
/// - Every `Release` deleted with a copy, a handler's included, leaves
///   `s` live after it in `new` too, where only the reads the round
///   keeps count (`copyprop::kept_read_after`, #1976).
/// - Nothing else: every redirect and every deleted `Release` is
///   explained by exactly one deleted move.
///
/// A register no deleted move reaches then holds the same value in both
/// at every point, so each kept instruction computes what it did. What
/// the reference counts keep (a moved or deleted release) rests on the
/// pass's own conditions, asked here as the pass asks them: the check
/// shares `sroa::reaching`, `sroa::Holds`, `copyprop::consumes`,
/// `copyprop::releases_only_src`, `copyprop::handler_release_goes`,
/// `copyprop::kept_read_after` and
/// `live::RegLive` with the pass, so a
/// bug inside one of those is not found by it; a bug in how the pass
/// uses them, or in what it rewrites, is. In lowering
/// (`check_copyprop_round`) it is also given the round's own reaching
/// definitions and liveness, found on its input (#1823: building them
/// again cost a debug build 19% on a large program): a corruption of
/// those after they were built goes unseen, as the pass relied on it
/// too. They are a round's only, never another's; `RegLive::on` checks,
/// in debug builds, that the copy they are asked of is the function they
/// were found for. This function builds its own. `deleted` is the pass's
/// witness, checked, not trusted: a wrong one makes the structure fail.
/// It refuses right rewrites the pass never makes (two links of a chain
/// in one round): the pass's own statement, not the weakest sound one.
pub fn copyprop_round(
    old: &Function,
    new: &Function,
    deleted: &[(usize, usize)],
) -> Vec<Violation> {
    round_with(old, new, deleted, None)
}

/// `copyprop_round`, with the reaching definitions and liveness of `old`
/// given, or built.
fn round_with(
    old: &Function,
    new: &Function,
    deleted: &[(usize, usize)],
    facts: Option<(&crate::sroa::Reaching, quarz_ir::live::RegLive)>,
) -> Vec<Violation> {
    let mut out = Vec::new();
    let mut report = |block: usize, inst: Option<usize>, what: String| {
        let line = inst
            .and_then(|i| old.blocks.get(block).and_then(|b| b.lines.get(i)))
            .copied()
            .unwrap_or(0);
        out.push(Violation {
            block: block as BlockId,
            inst,
            line,
            what,
        })
    };
    // Structure. (Every field named, so that a new one is compared too.)
    let Function {
        name,
        kind,
        file,
        nregs,
        frame_size,
        param_kinds,
        kw_names,
        arity,
        consts,
        blocks,
        inlined,
        takes,
        unused,
        self_given,
        scopes,
        ensure_entries: _,
    } = old;
    if (
        name,
        kind,
        file,
        nregs,
        frame_size,
        param_kinds,
        kw_names,
        arity,
    ) != (
        &new.name,
        &new.kind,
        &new.file,
        &new.nregs,
        &new.frame_size,
        &new.param_kinds,
        &new.kw_names,
        &new.arity,
    ) || (consts, inlined, takes, unused, self_given)
        != (
            &new.consts,
            &new.inlined,
            &new.takes,
            &new.unused,
            &new.self_given,
        )
        || blocks.len() != new.blocks.len()
    {
        report(
            0,
            None,
            "the function's fields or its blocks changed".into(),
        );
        return out;
    }
    if let Some(bi) = (0..blocks.len()).find(|&bi| {
        let (ob, nb) = (&blocks[bi], &new.blocks[bi]);
        ob.lines.len() != ob.insts.len() || nb.lines.len() != nb.insts.len()
    }) {
        report(
            bi,
            None,
            "a block's lines are not one per instruction".into(),
        );
        return out;
    }
    let moved: Vec<((usize, usize), (Reg, Reg))> = (deleted.iter())
        .filter_map(|&(bi, ii)| match old.blocks.get(bi)?.insts.get(ii)? {
            Inst::Move { dst, src } => Some(((bi, ii), (*dst, *src))),
            _ => None,
        })
        .collect();
    let at: Vec<(usize, usize)> = moved.iter().map(|m| m.0).collect();
    let copies: Vec<(Reg, Reg)> = moved.iter().map(|m| m.1).collect();
    // (As the pass: `lent` and `renamed` are recorded only where the
    // verifier runs.)
    let released = crate::scope::released_in(old);
    let (gone, places) = if enabled() {
        (
            crate::scope::released_with_copy(old, deleted),
            Some(crate::scope::Places {
                sites: &at,
                deleted,
                released: &released,
            }),
        )
    } else {
        (Vec::new(), None)
    };
    if new.scopes != crate::scope::after_copies(scopes, &copies, &gone, places) {
        report(
            0,
            None,
            "the scopes are not the old ones after the copies".into(),
        );
        return out;
    }
    let deleted_set: HashSet<(usize, usize)> = deleted.iter().copied().collect();
    let mut moves: Vec<((usize, usize), Reg, Reg)> = Vec::new();
    let mut deleted_releases: Vec<(usize, usize)> = Vec::new();
    for &(bi, ii) in deleted {
        match old.blocks.get(bi).and_then(|b| b.insts.get(ii)) {
            Some(Inst::Move { dst, src }) if dst != src => moves.push(((bi, ii), *dst, *src)),
            Some(Inst::Release { .. }) => deleted_releases.push((bi, ii)),
            Some(i) => {
                report(
                    bi,
                    Some(ii),
                    format!(
                        "{} deleted: only copies between two registers and releases are",
                        inst_name(i)
                    ),
                );
                return out;
            }
            None => {
                report(
                    bi,
                    None,
                    format!("instruction {ii} deleted, which does not exist"),
                );
                return out;
            }
        }
    }
    // The redirects, by old site (a terminator's at its block's length).
    let mut redirects: HashSet<((usize, usize), Reg, Reg)> = HashSet::default();
    // A read renamed by one map: the redirects it makes, or `None`.
    let renamed = |o_uses: &[Reg], n_uses: &[Reg]| -> Option<Vec<(Reg, Reg)>> {
        if o_uses.len() != n_uses.len() {
            return None;
        }
        let mut map: Vec<(Reg, Reg)> = Vec::new();
        for (o, n) in o_uses.iter().zip(n_uses) {
            match map.iter().find(|(k, _)| k == o) {
                Some((_, v)) if v != n => return None,
                Some(_) => {}
                None => map.push((*o, *n)),
            }
        }
        Some(map)
    };
    for (bi, (ob, nb)) in old.blocks.iter().zip(&new.blocks).enumerate() {
        if ob.handler != nb.handler || ob.term_line != nb.term_line {
            report(
                bi,
                None,
                "the block's handler or terminator line changed".into(),
            );
            return out;
        }
        let kept: Vec<usize> = (0..ob.insts.len())
            .filter(|ii| !deleted_set.contains(&(bi, *ii)))
            .collect();
        if kept.len() != nb.insts.len() {
            report(
                bi,
                None,
                format!("{} instructions kept, {} left", kept.len(), nb.insts.len()),
            );
            return out;
        }
        for (ii, (n, nl)) in kept.into_iter().zip(nb.insts.iter().zip(&nb.lines)) {
            let o = &ob.insts[ii];
            let map = renamed(&o.uses(), &n.uses());
            let same = map.as_ref().is_some_and(|map| {
                let mut c = o.clone();
                c.map_uses(&mut |r| map.iter().find(|(k, _)| *k == r).map_or(r, |(_, v)| *v));
                c == *n
            });
            if !same || ob.lines[ii] != *nl {
                report(
                    bi,
                    Some(ii),
                    format!("{} is not as it was but for its reads", inst_name(o)),
                );
                return out;
            }
            for (o_r, n_r) in map.unwrap() {
                if o_r != n_r {
                    redirects.insert(((bi, ii), o_r, n_r));
                }
            }
        }
        let (ot, nt) = (ob.term.uses(), nb.term.uses());
        let mut t = ob.term.clone();
        if let (Some(o_r), Some(n_r)) = (ot, nt) {
            t.map_uses(&mut |r| if r == o_r { n_r } else { r });
        }
        if t != nb.term {
            report(
                bi,
                None,
                "the terminator is not as it was but for its read".into(),
            );
            return out;
        }
        if let (Some(o_r), Some(n_r)) = (ot, nt) {
            if o_r != n_r {
                redirects.insert(((bi, ob.insts.len()), o_r, n_r));
            }
        }
    }
    let dsts: HashSet<Reg> = moves.iter().map(|m| m.1).collect();
    if dsts.len() != moves.len() {
        report(0, None, "two deleted moves write one register".into());
        return out;
    }
    if let Some(&(site, _, src)) = moves.iter().find(|m| dsts.contains(&m.2)) {
        report(
            site.0,
            Some(site.1),
            format!("a deleted move reads r{src}, which a deleted move writes"),
        );
        return out;
    }
    // Each deleted move, asked of `old` as the pass asked it.
    let own;
    let (reach, mut live) = match facts {
        Some(f) => f,
        None => {
            own = crate::sroa::reaching(old);
            (&own, quarz_ir::live::RegLive::new(old))
        }
    };
    let mut claimed: HashSet<((usize, usize), Reg, Reg)> = HashSet::default();
    let mut claimed_releases: HashSet<(usize, usize)> = HashSet::default();
    // The liveness of the round's result, for the reads it keeps
    // (`copyprop::kept_read_after`, #1976).
    let kept_new = crate::copyprop::without_dead_moves(new);
    let mut live_new = quarz_ir::live::RegLive::new(&kept_new);
    let mut deleted_sorted = deleted.to_vec();
    deleted_sorted.sort_unstable();
    for &(site, d, s) in &moves {
        let at = |p: (usize, usize)| {
            format!(
                "the copy of r{s} into r{d} (block {} inst {}) at block {} inst {}",
                site.0, site.1, p.0, p.1
            )
        };
        // A read that may see anything (in a handler, or after one) is a
        // `Release` deleted with the copy as the pass allows it
        // (`copyprop::handler_release_goes`, then `kept_read_after` on the
        // round's result, as for every deleted release), or the copy may
        // not go.
        let (unknown, unknown_terms) = reach.unknown_reads(old, d);
        let unknown: HashSet<(usize, usize)> = unknown.into_iter().collect();
        let unknown_ok = unknown_terms.is_empty()
            && unknown.iter().all(|&u| {
                crate::copyprop::handler_release_goes(old, reach, &mut live, site, d, s, u)
                    && deleted_set.contains(&u)
                    && crate::copyprop::kept_read_after(
                        &mut live_new,
                        crate::copyprop::site_in_result(&deleted_sorted, (u.0, u.1 + 1)),
                        s,
                    )
                    && claimed_releases.insert(u)
            });
        if !unknown_ok {
            report(
                site.0,
                Some(site.1),
                format!(
                    "the copy of r{s} into r{d} is deleted, and a read of r{d} may see anything"
                ),
            );
            continue;
        }
        let src_defs = crate::sroa::defs_at(reach, site.0, site.1, s);
        let mut holds = crate::sroa::Holds::new(reach, site, &[d, s]);
        let (mut reads, terms) = reach.reads_of(old, site, d);
        reads.dedup();
        let terms: Vec<(usize, usize)> = terms
            .into_iter()
            .map(|b| (b, old.blocks[b].insts.len()))
            .collect();
        for (p, is_term) in reads
            .into_iter()
            .filter(|p| !unknown.contains(p))
            .map(|p| (p, false))
            .chain(terms.into_iter().map(|p| (p, true)))
        {
            if crate::sroa::defs_at(reach, p.0, p.1, d).len() != 1 {
                report(
                    p.0,
                    Some(p.1),
                    format!("{}: another write of r{d} reaches the read", at(p)),
                );
                continue;
            }
            if crate::sroa::defs_at(reach, p.0, p.1, s) != src_defs {
                report(
                    p.0,
                    Some(p.1),
                    format!("{}: r{s} has other definitions at the read", at(p)),
                );
                continue;
            }
            if !holds.at(p.0, p.1) {
                report(
                    p.0,
                    Some(p.1),
                    format!("{}: the copy no longer holds at the read", at(p)),
                );
                continue;
            }
            let redirect = (p, d, s);
            if is_term {
                if redirects.contains(&redirect) {
                    claimed.insert(redirect);
                } else {
                    report(
                        p.0,
                        None,
                        format!("{}: the terminator's read is not redirected to r{s}", at(p)),
                    );
                }
                continue;
            }
            let inst = &old.blocks[p.0].insts[p.1];
            let ok = if matches!(inst, Inst::Release { .. }) {
                // (A redirect is of a kept instruction: one deleted has none.)
                if crate::copyprop::releases_only_src(reach, &mut live, s, p) {
                    redirects.contains(&redirect) && claimed.insert(redirect)
                } else {
                    live.live_before(p.0, p.1 + 1, s)
                        && deleted_set.contains(&p)
                        && crate::copyprop::kept_read_after(
                            &mut live_new,
                            crate::copyprop::site_in_result(&deleted_sorted, (p.0, p.1 + 1)),
                            s,
                        )
                        && claimed_releases.insert(p)
                }
            } else {
                !crate::copyprop::consumes(inst, d)
                    && redirects.contains(&redirect)
                    && claimed.insert(redirect)
            };
            if !ok {
                report(
                    p.0,
                    Some(p.1),
                    format!(
                        "{}: {} is not rewritten as the copy's removal allows",
                        at(p),
                        inst_name(inst)
                    ),
                );
            }
        }
    }
    // Nothing else.
    for r in redirects.iter().filter(|r| !claimed.contains(*r)) {
        let ((bi, ii), o, n) = *r;
        report(
            bi,
            Some(ii),
            format!("a read of r{o} redirected to r{n} that no deleted copy explains"),
        );
    }
    for &(bi, ii) in deleted_releases
        .iter()
        .filter(|p| !claimed_releases.contains(*p))
    {
        report(
            bi,
            Some(ii),
            "a release deleted that no deleted copy explains".into(),
        );
    }
    out
}

/// `f` with each register `r` renumbered `map[r]` (as register sharing
/// does, but dropping no move): for tests of `regshare`.
pub fn renumber(f: &Function, map: &[Reg]) -> Function {
    let mut g = f.clone();
    // (A clear's end may be one past the last register.)
    let m = |r: Reg| map.get(r as usize).copied().unwrap_or(r);
    for b in &mut g.blocks {
        for inst in &mut b.insts {
            *inst = crate::inline::rewrite_with(inst, &m, &|c| c);
        }
        b.term.map_uses(&mut |r| m(r));
    }
    g
}
