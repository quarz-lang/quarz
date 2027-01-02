//! Building one QIR function from an AST body.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use quarz_ir::*;
use quarz_syntax::ast::{self, Arg, Block as AstBlock, Expr, ExprKind, LValue, ParamKind, StrPart};
use quarz_syntax::token::OpAssign;
use quarz_syntax::Span;
use quarz_types::{
    CallTarget, ConstTarget, Forward, Output, SelfOwner, Type, VarRef, World, OUTER_SELF_SLOT,
};

use crate::capture::captured_slots;
use crate::iter::{self, Kind, Shape, Source};
use crate::{Lowerer, UnitInput};
use quarz_types::testable::rt_type;

mod quote;

/// Key for constant-pool deduplication (floats by bit pattern).
#[derive(Clone, PartialEq, Eq, Hash)]
enum ConstKey {
    Nil,
    Bool(bool),
    Int(i64),
    BigInt(String, u8),
    Float(u64),
    Str(String),
    Symbol(String),
    Regexp(String, String),
    Bytes(Vec<u8>),
}

struct LoopCtx {
    next: BlockId,
    exit: BlockId,
    result: Reg,
    /// Number of handler regions open outside the loop.
    depth: usize,
    /// For a block body lowered in place: where `next v` leaves its value.
    next_value: Option<Reg>,
    /// The blocks lowered in place (`FnBuilder::inline`) whose variables
    /// `break` and `next` release on their way out: from these indices
    /// on (the loop's target releases the others it leaves).
    break_from: usize,
    next_from: usize,
    /// Whether a `break` jumps to `exit`.
    broken: bool,
    /// Whether a `next` jumps to `next`.
    nexted: bool,
}

/// The variables of a scope in the order the lowering releases them at
/// its end: as they were made, but the parameters, the first `nparams`,
/// last. (An order of this implementation: none is specified, #2060.)
fn params_last(lexical: &[Reg], nparams: usize) -> Vec<Reg> {
    let (params, locals) = lexical.split_at(nparams.min(lexical.len()));
    locals.iter().chain(params).copied().collect()
}

/// A block lowered in place (see `iter`): its variables are registers of
/// the enclosing function.
struct InlineLevel {
    slot_regs: HashMap<u32, Reg>,
    /// The block's frame, for `Output::lexical_slots`.
    owner: SelfOwner,
    /// Whether it keeps its `self` (`FnBuilder::keep_self`), in a
    /// register as its variables are.
    self_kept: bool,
    /// Its variables that live to the end of each pass of the body.
    lexical: Vec<Reg>,
    /// How many of `lexical`, from its start, are parameters.
    nparams: usize,
    /// Its variables given their registers when the pass opened and not
    /// seen yet (`declare_pass_vars`): `seen_lexical` moves each to
    /// `lexical` at its first use, so that the order there stays the
    /// source's; until then a jump out of the pass takes it from here
    /// (`level_vars`). So does one that an `ensure` body inside the pass
    /// names and that is not seen yet where that `begin` opens
    /// (`declare_ensure_vars`, #2137). The level's own list, not one of
    /// the function's with the level's index: an `ensure` body is
    /// lowered with the levels inside its region taken off
    /// `FnBuilder::inline`, where an index names another level.
    ahead: Vec<Reg>,
    /// The loops and `retry` targets around it (a pass runs its body
    /// once, unless a loop inside it repeats some of it).
    loops: usize,
    retries: usize,
    /// The handler regions around it (`FnBuilder::handlers`).
    regions: usize,
    /// What `self` and its class are around it (`FnBuilder::self_override`,
    /// `class_id`), which an `instance_exec` block changes.
    outer_self: (Option<Reg>, Option<ClassId>),
    /// The first register of the call it is given to: its receiver, its
    /// arguments and the result it builds are made from there on.
    call_from: Reg,
    /// The first of its registers (its `ClearRegs` range starts there).
    regs_from: Reg,
    /// The array a loop lowered in place reads (`inline_iter`; its view
    /// as words for an array of integers or floats, the bytes of
    /// `each_byte`), which the loop holds
    /// from one pass to the next and releases at its end: a jump that
    /// leaves the loop releases it too (`release_levels`, #2122).
    held: Vec<Reg>,
    /// The register that loop reads its counted elements into, cleared
    /// where the array is released (#2123).
    elem: Option<Reg>,
    /// The result a `map`, `select` or `reject` lowered in place is
    /// building, a register of the call: the loop's end gives it as the
    /// call's value; a jump that leaves the loop clears it, which lets
    /// go of what it had collected, as a method called with the block
    /// lets go of its partial result (docs/03 §4, #2126). (Cleared, not
    /// released: the register has no `Release` on the loop's other
    /// roads, where its value is the call's.)
    built: Option<Reg>,
}

/// What ends with a pass of a block lowered in place that is lowered
/// whole, for the exits only `FnBuilder::finish` sees.
struct EndedPass {
    /// The pass's registers.
    from: Reg,
    to: Reg,
    /// `InlineLevel::ends`.
    regs: Vec<(Reg, bool)>,
}

/// The instruction that ends `src`: a `Release`, or a clear
/// (`FnBuilder::release_levels` says which for what, and why).
fn end_reg(src: Reg, release: bool) -> Inst {
    if release {
        Inst::Release { src }
    } else {
        Inst::ClearRegs {
            from: src,
            to: src + 1,
        }
    }
}

impl InlineLevel {
    /// What a way out of the loop ends, in order, `vars` being the
    /// block's variables: each register, and whether it is released or
    /// cleared (`end_reg`).
    fn ends(&self, vars: Vec<Reg>) -> Vec<(Reg, bool)> {
        (vars.into_iter().map(|r| (r, true)))
            .chain(self.elem.map(|r| (r, false)))
            .chain(self.held.iter().map(|r| (*r, true)))
            .chain(self.built.map(|r| (r, false)))
            .collect()
    }

    fn new(
        owner: SelfOwner,
        loops: usize,
        retries: usize,
        regions: usize,
        outer_self: (Option<Reg>, Option<ClassId>),
        call_from: Reg,
        regs_from: Reg,
    ) -> InlineLevel {
        InlineLevel {
            slot_regs: HashMap::default(),
            owner,
            self_kept: false,
            lexical: Vec::new(),
            nparams: 0,
            ahead: Vec::new(),
            loops,
            retries,
            regions,
            outer_self,
            call_from,
            regs_from,
            held: Vec::new(),
            elem: None,
            built: None,
        }
    }
}

/// A protected region: its handler, and its `ensure` body when a jump out
/// of the region must run it first.
struct Region<'a> {
    handler: Option<Handler>,
    ensure: Option<&'a [Expr]>,
    /// The exception (or flow) the region's code handles, which a jump
    /// out of it ends (`Inst::Rescuing`).
    rescuing: Option<Reg>,
    /// The function's register count where the region opened: the
    /// registers of the code it covers are made from there on.
    regs_from: Reg,
}

/// Evaluated call arguments.
struct Args {
    pos: Vec<Reg>,
    splat: bool,
    kw: Vec<(u32, Reg)>,
    kw_splat: Option<Reg>,
    block: Option<Reg>,
    /// `block` is the block written at the call, made for it
    /// (`Inst::Call::own_block`); not one passed with `&`.
    own_block: bool,
}

/// The arguments a `...` stands for, read (`FnBuilder::forwarded`).
struct ForwardedArgs {
    /// The positional ones, `*rest` splatted.
    items: Vec<ArrayItem>,
    kw: Vec<(u32, Reg)>,
    /// `**opts`.
    kw_splat: Option<Reg>,
    /// Whether the method's block is passed on.
    block: bool,
}

pub struct FnBuilder<'a> {
    /// For the call being lowered through a union: the hidden keyword
    /// arguments of the members reaching a `Meta::ClassDef` native told
    /// its call (`classdef_kw`), taken by `emit_call_by`.
    member_kw: Vec<(MethodId, Vec<(u32, Reg)>)>,
    /// The `Quoted` values made for calls being lowered (call id, its
    /// register), released after their call (docs/14 §6).
    quoted_regs: Vec<(u32, Reg)>,
    lw: &'a mut Lowerer,
    world: &'a World,
    out: &'a Output,
    /// A node lowered with a record apart from its own: a compound
    /// assignment's logical call (`Output::op_logical_calls`).
    record_for: Option<(u32, &'a quarz_types::CallRecord)>,
    func: Function,
    cur: BlockId,
    dead: bool,
    const_index: HashMap<ConstKey, u32>,
    /// The constants holding a deferred `JSON.decode[T]` descriptor's
    /// marker, with their `Lowerer::decode_deferred` numbers: put in the
    /// block's function's record (`Lowerer::decode_markers`).
    decode_markers: Vec<(u32, usize)>,
    /// The field handles' `get`/`set` on a captured variable in this
    /// block, with the frame slot as its `FrameGet` reads it and the type
    /// the checker gave the variable there: put in the block's function's
    /// record (`Lowerer::handle_uses`, #918).
    handle_uses: crate::HandleUses,
    /// Whether each enclosing function level (outermost first, this one
    /// last) allocates a heap frame.
    levels: Vec<bool>,
    /// For each pair of consecutive levels, how many blocks lowered in
    /// place sit between them (the checker counts those as levels too).
    gaps: Vec<u32>,
    /// The slot of this function's heap frame where `self` goes when a
    /// closure reads it there (`OUTER_SELF_SLOT` among `captured`): the
    /// one after the captured variables'. And whether `keep_self` stored
    /// it, there or in a register.
    self_place: Option<u32>,
    self_kept: bool,
    /// Each frame around this function's own, outermost first (the blocks
    /// lowered in place among them, as the checker counts depths): the
    /// slot where it keeps its `self`, if it does.
    outer_self_places: Vec<Option<u32>>,
    captured: HashSet<u32>,
    all_captured: bool,
    slot_regs: HashMap<u32, Reg>,
    /// The blocks currently being lowered in place, outermost first.
    inline: Vec<InlineLevel>,
    /// The passes lowered whole so far, an inner one before its outer.
    ended_passes: Vec<EndedPass>,
    /// This function's frame, for `Output::lexical_slots` (none for an
    /// initializer).
    owner: Option<SelfOwner>,
    /// Its variables that live to the end of the function (`Inst::Release`
    /// before it returns) rather than their last use.
    lexical: Vec<Reg>,
    /// How many of `lexical`, from its start, are parameters.
    nparams: usize,
    /// #1576's conversions as emitted: block, index, the local's register,
    /// span.
    drain_calls: Vec<(BlockId, usize, Reg, Span)>,
    /// The lexical variables assigned so far (in lowering order).
    assigned: HashSet<Reg>,
    /// The function's own lexical variables given a register ahead of
    /// where they are first seen (`declare_ensure_vars`): `lexical` takes
    /// each there, so that its order stays the source's (an order of
    /// this implementation, #2060). (A level's: `InlineLevel::ahead`.)
    deferred_lexical: Vec<Reg>,
    /// What `leave_scopes` cleared before the `ensure` body `leave_regions`
    /// copies next (`Function::ensure_entries`): the range and what was
    /// kept.
    ensure_entry: Option<(Reg, Reg, Vec<Reg>)>,
    /// Inside an `instance_exec` block lowered in place: the register
    /// holding the receiver, which `self` means here.
    self_override: Option<Reg>,
    loops: Vec<LoopCtx>,
    handlers: Vec<Region<'a>>,
    /// Where a `retry` in each enclosing `rescue` clause goes, with the
    /// handler regions open there (`handlers`), whose inner ones it
    /// leaves.
    retry_targets: Vec<(BlockId, usize)>,
    /// The exceptions the enclosing `rescue` clauses are handling,
    /// innermost last (`retry` ends the innermost).
    rescuing: Vec<Reg>,
    method: Option<MethodId>,
    class_id: Option<ClassId>,
    /// While the method's parameters are bound (their defaults lowered):
    /// a later parameter holds no value yet.
    binding_params: bool,
    /// `self` here is the method's (`Inst::Call::on_self`): not in a
    /// block with a receiver or a generated method's block, nor in one
    /// nested in such a block.
    own_self: bool,
    is_block: bool,
    is_lambda: bool,
    file: u32,
    /// Source line of the expression being lowered.
    line: u32,
    /// The line of the last expression that did something (a literal
    /// does not, `worked`): what the release that ends a statement or a
    /// scope, and the function's end, show in the backtrace of a
    /// `deinitialize` they run. `line` is by then the enclosing
    /// expression's, 0 in a method's own body (#2329).
    last_line: u32,
    /// How many instructions that count for `last_line` were emitted.
    worked: u32,
    /// Its column, for #1333's count (`count_by_name`).
    col: u32,
    /// Why the next call made by name is (`note_by_name`): its node and
    /// category, read by `emit` when it emits the call (#1333's count).
    by_name: Option<(u32, String, crate::by_name::ByName)>,
}

impl<'a> FnBuilder<'a> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        lw: &'a mut Lowerer,
        world: &'a World,
        out: &'a Output,
        name: String,
        kind: FuncKind,
        file: u32,
        outer_levels: &[bool],
        gaps: Vec<u32>,
        captured: HashSet<u32>,
        all_captured: bool,
        method: Option<MethodId>,
        class_id: Option<ClassId>,
    ) -> FnBuilder<'a> {
        let has_frame = all_captured || !captured.is_empty();
        let mut levels = outer_levels.to_vec();
        levels.push(has_frame);
        let mut func = Function::new(name, kind, file);
        func.blocks.push(quarz_ir::Block::default());
        let mut self_place = None;
        if has_frame && !all_captured {
            let vars = captured.iter().filter(|s| **s != OUTER_SELF_SLOT);
            func.frame_size = vars.max().map_or(0, |s| s + 1);
            if captured.contains(&OUTER_SELF_SLOT) {
                self_place = Some(func.frame_size);
                func.frame_size += 1;
            }
        }
        FnBuilder {
            member_kw: Vec::new(),
            quoted_regs: Vec::new(),
            lw,
            world,
            out,
            record_for: None,
            func,
            cur: 0,
            dead: false,
            const_index: HashMap::default(),
            decode_markers: Vec::new(),
            handle_uses: Vec::new(),
            levels,
            gaps,
            self_place,
            self_kept: false,
            outer_self_places: Vec::new(),
            captured,
            all_captured,
            slot_regs: HashMap::default(),
            inline: Vec::new(),
            ended_passes: Vec::new(),
            owner: None,
            lexical: Vec::new(),
            nparams: 0,
            drain_calls: Vec::new(),
            deferred_lexical: Vec::new(),
            ensure_entry: None,
            assigned: HashSet::default(),
            self_override: None,
            loops: Vec::new(),
            handlers: vec![Region {
                handler: None,
                ensure: None,
                rescuing: None,
                regs_from: 0,
            }],
            retry_targets: Vec::new(),
            rescuing: Vec::new(),
            binding_params: false,
            own_self: true,
            method,
            class_id,
            is_block: false,
            is_lambda: false,
            file,
            line: 0,
            last_line: 0,
            worked: 0,
            col: 0,
            by_name: None,
        }
    }

    /// Keep the `self` of frame `owner`, this function's or that of the
    /// block being lowered in place, when a block with a receiver inside
    /// it calls methods on it (`OUTER_SELF_SLOT`). Before anything of the
    /// frame that may hold such a block, a parameter's default included.
    fn keep_self(&mut self, owner: SelfOwner) {
        if !self.out.self_frames.contains(&owner) {
            return;
        }
        match self.inline.last_mut() {
            Some(l) => l.self_kept = true,
            None => {
                // (The prompt's top level, which keeps all its variables
                // in its frame, has no place after them, and no `self` a
                // function there would use.)
                assert!(!self.all_captured, "the prompt's top level keeps no `self`");
                self.self_kept = true;
            }
        }
        let s = self.self_reg();
        self.store_var(
            VarRef {
                depth: 0,
                slot: OUTER_SELF_SLOT,
            },
            s,
        );
    }

    /// The slots where the frames around a block written here keep their
    /// `self`, for its own function (`outer_self_places`).
    fn self_places(&self) -> Vec<Option<u32>> {
        let mut places = self.outer_self_places.clone();
        places.push(self.self_place.filter(|_| self.self_kept));
        // (A block that a closure reads a variable of is not lowered in
        // place.)
        places.extend(self.inline.iter().map(|_| None));
        places
    }

    /// Whether the frame `depth` up keeps its `self`, checked where one is
    /// resolved: without it the read would give nil for an object.
    fn check_self_kept(&self, depth: u32) {
        let (d, k) = (depth as usize, self.inline.len());
        let kept = if d < k {
            self.inline[k - 1 - d].self_kept
        } else if d == k {
            self.self_kept
        } else {
            let outer = &self.outer_self_places;
            (outer.len().checked_sub(d - k)).is_some_and(|at| outer[at].is_some())
        };
        assert!(
            kept,
            "internal error: the enclosing `self` read at line {} in {} is not kept",
            self.line, self.func.name
        );
    }

    fn col_of(&self, span: Span) -> u32 {
        match self.lw.files.get(self.file as usize) {
            Some(f) if !f.text.is_empty() => f.line_col(span.start).col as u32,
            _ => 0,
        }
    }

    fn line_of(&self, span: Span) -> u32 {
        match self.lw.files.get(self.file as usize) {
            Some(f) if !f.text.is_empty() => f.line_col(span.start).line as u32,
            _ => 0,
        }
    }

    /// The function, its lexical variables released at each exit (but the
    /// one it returns), a flow leaving through `ensure` bodies after the
    /// last of them.
    fn finish(mut self) -> Function {
        // #1576: a conversion that reads its local for the last time, on
        // the function as lowered, before any pass moves an instruction
        // (`quarz_ir::live::last_reads`, what `mark_moves` decides by).
        if !self.drain_calls.is_empty() {
            let live = quarz_ir::live::liveness(&self.func);
            for (b, i, v, span) in std::mem::take(&mut self.drain_calls) {
                // (Not live after the call: nothing reads the local again
                // before it is written.)
                if v < self.func.nregs
                    && (live.try_at(b as usize, i + 1)).is_some_and(|after| !after.has(v))
                {
                    self.lw
                        .drain_warnings
                        .push((self.file, span.start, span.end));
                }
            }
        }
        let lexical = params_last(&self.lexical, self.nparams);
        for (bi, v) in releasing_exits(&self.func) {
            // (A flow going on out of a block lowered in place, which no
            // handler of the function is around: `open_pass` made no
            // handler to end its passes. Those it is in end first.)
            // (With what their loops hold, as any other way out of a loop
            // ends it, #2304.)
            let passes: Vec<(Reg, bool)> = match self.func.blocks[bi].term {
                Term::Resume(flow) => (self.ended_passes.iter())
                    .filter(|p| (p.from..p.to).contains(&flow))
                    .flat_map(|p| p.regs.iter().copied())
                    .collect(),
                _ => Vec::new(),
            };
            let blk = &mut self.func.blocks[bi];
            for (src, release) in (passes.into_iter()).chain(lexical.iter().map(|r| (*r, true))) {
                if src != v {
                    blk.insts.push(end_reg(src, release));
                    blk.lines.push(blk.term_line);
                }
            }
        }
        self.func.scopes.push(Scope {
            from: 0,
            to: self.func.nregs,
            vars: lexical,
            lent: Vec::new(),
            renamed: Vec::new(),
        });
        self.func
    }

    /// Release the lexical variables of a block lowered in place at the end
    /// of a pass of its body (where control is now). Each is cleared after
    /// its release, as in the pass's cleanup handler (`close_pass`): a
    /// `retry` or a loop runs the region again, where a released register
    /// must hold nil. Its scope is over (`Function::scopes`).
    fn release_inline(&mut self, level: InlineLevel) {
        let vars = params_last(&level.lexical, level.nparams);
        self.release_cleared(&vars);
        self.ended_passes.push(EndedPass {
            from: level.regs_from,
            to: self.func.nregs,
            regs: level.ends(vars.clone()),
        });
        self.func.scopes.push(Scope {
            from: level.regs_from,
            to: self.func.nregs,
            vars,
            lent: Vec::new(),
            renamed: Vec::new(),
        });
    }

    /// Release and clear `regs`, in order.
    fn release_cleared(&mut self, regs: &[Reg]) {
        for &src in regs {
            self.emit(Inst::Release { src });
            self.emit(Inst::ClearRegs {
                from: src,
                to: src + 1,
            });
        }
    }

    /// Open the cleanup region of a pass of a block lowered in place, when
    /// a handler of this function is around it: an exception that leaves
    /// the pass ends it before that handler's code runs, as the block's
    /// own activation would end (docs/03 §4, #1946). With no handler
    /// around, the activation's unwinding releases everything, and the
    /// function is lowered as if there were no region (`None`).
    ///
    /// The blocks made from here to `close_pass` are covered. Besides an
    /// exception, the handler takes the `return` of a block that is a
    /// function of its own (`Term::ReturnOut`), which leaves as a flow. A
    /// jump out of the pass does not go through it:
    /// - a `next`, and a `break` whose target is the pass's own end, leave
    ///   the pass's release to that target, which is outside the region
    ///   (`release_inline`);
    /// - a method's or a lambda's `return`, and a counted loop's `break`,
    ///   release the pass where control is (`leave_scopes`), in a block
    ///   that is covered. Neither a `Release` nor a `ClearRegs` can raise,
    ///   and both leave nil. (An `ensure` inside the pass runs before them
    ///   and may raise: the handler then releases what is left.)
    fn open_pass(&mut self) -> Option<BlockId> {
        if !self.handlers.iter().any(|r| r.handler.is_some()) {
            return None;
        }
        let block = self.new_block();
        self.handlers.push(Region {
            handler: Some(Handler {
                block,
                kind: HandlerKind::Ensure,
            }),
            ensure: None,
            rescuing: None,
            regs_from: self.func.nregs,
        });
        Some(block)
    }

    /// Close the region `open_pass` opened, and lower its handler: it
    /// releases the pass's variables, clears the pass's registers
    /// (`level.regs_from..to`), releases the array a loop reads (a block's
    /// `return` passes here too, and every way out has that `Release`,
    /// #2304), clears the registers of the call the block was given to
    /// (its receiver, its arguments, the result being built), and goes on
    /// to the next handler out, a pass around this one having its own.
    /// A register not reached yet or already released holds nil.
    ///
    /// `flow` is one of the pass's own registers, made at its end: the
    /// `ClearRegs` at the pass's start writes it, so it is live with what
    /// the scopes around the pass hold and `regshare` gives it none of
    /// their numbers, which writing it here would release.
    ///
    /// A variable of a scope around the call may have got its register
    /// inside it (`(xs = f).each { .. }`), and is left alone: the handler
    /// it goes to may read it, or it goes with its own pass.
    fn close_pass(&mut self, cleanup: Option<(BlockId, Reg)>, level: &InlineLevel, to: Reg) {
        let Some((block, flow)) = cleanup else { return };
        self.handlers.pop();
        let (cur, dead) = (self.cur, self.dead);
        let last_line = self.last_line;
        self.switch(block);
        self.emit(Inst::CatchAny { dst: flow });
        self.release_cleared(&params_last(&level.lexical, level.nparams));
        let mut keep: Vec<Reg> = self
            .slot_regs
            .values()
            .chain(self.inline.iter().flat_map(|l| l.slot_regs.values()))
            .copied()
            .collect();
        keep.push(flow);
        self.clear_but(level.regs_from, to, &keep);
        // (The loop's element and array, as a jump that leaves the loop
        // ends them: `release_levels`.)
        if let Some(elem) = level.elem {
            self.emit(Inst::ClearRegs {
                from: elem,
                to: elem + 1,
            });
        }
        for &src in &level.held {
            self.emit(Inst::Release { src });
        }
        self.clear_but(level.call_from, level.regs_from, &keep);
        self.term(Term::Resume(flow));
        self.cur = cur;
        self.dead = dead;
        self.last_line = last_line;
    }

    /// Release the variables of the blocks lowered in place `from..to`
    /// (`FnBuilder::inline`), innermost first, each followed by what its
    /// loop holds from one pass to the next: the jump leaves the loop,
    /// whose end would have ended them.
    /// - The array (`InlineLevel::held`) is released. Left to a
    ///   `ClearRegs`, or to the function's end, it would have no `Release`
    ///   on this road, and register sharing could give its register away
    ///   while the loop's last pass runs (#2122).
    /// - The element's register (`InlineLevel::elem`) is cleared, before
    ///   the array that holds its value. It is the parameter's register
    ///   only where copy propagation made them one. Where the parameter
    ///   stays a copy (the element is read after the body, as `select`
    ///   does to keep it, or the body's code keeps them apart), nothing
    ///   else would empty it, and the last element read would live as
    ///   long as the function wherever the register is counted: in the
    ///   interpreter always, in compiled code where the element is not
    ///   borrowed (#2123). A clear and not a `Release`, which would be a
    ///   read: the element could then no longer be moved out in its pass.
    /// - The result a `map`, `select` or `reject` was building
    ///   (`InlineLevel::built`) is cleared: what it had collected goes
    ///   with the loop (#2126). A clear and not a `Release`: its other
    ///   roads give the value to the call's result.
    fn release_levels(&mut self, from: usize, to: usize) {
        let regs: Vec<(Reg, bool)> = (from..to)
            .rev()
            .flat_map(|i| self.inline[i].ends(self.level_vars(i)))
            .collect();
        for (src, release) in regs {
            self.emit(end_reg(src, release));
        }
    }

    /// Leave the handler regions above `depth` (`leave_regions`) and the
    /// blocks lowered in place from `from` on, which a jump out of them
    /// does. `keep` are the registers the jump carries a value in.
    ///
    /// Before each `ensure` body the jump runs, what it releases of the
    /// code that `ensure` covers is gone (docs/03 §4, #2039): the
    /// variables of the blocks lowered in place inside the region are
    /// released, and every other register made since the region opened is
    /// cleared at once (`clear_region`): those blocks' temporaries, the
    /// receiver and arguments of the calls they were given to, what a
    /// statement the jump cuts short had made. A region with no `ensure`
    /// body (a `rescue`, a pass's own) is not in the jump's way: its
    /// blocks end with the next `ensure` out, or with the last step, which
    /// ends the blocks left and clears their registers (the call the
    /// outermost was given to is its scope's, which is not left here).
    /// The order among what one step releases is not specified. (A
    /// variable of a block left that is first written further down, in a
    /// loop or a retried `begin` the jump is in, has its register since
    /// its pass opened and is among those ended here: `declare_pass_vars`,
    /// #2096. A temporary made further down is not reached: #2134.)
    fn leave_scopes(&mut self, depth: usize, from: usize, keep: &[Reg]) -> Vec<Region<'a>> {
        let mut kept = self.inline.len();
        let mut restore = Vec::new();
        while self.handlers.len() > depth {
            let inner = self.handlers.len() - 1;
            let region = &self.handlers[inner];
            if region.ensure.is_some() {
                let lo = region.regs_from;
                let start = (from..kept)
                    .find(|&i| self.inline[i].regions > inner)
                    .unwrap_or(kept);
                self.release_levels(start, kept);
                kept = start;
                let keep = self.clear_region(lo, kept, keep);
                self.ensure_entry = Some((lo, self.func.nregs, keep));
            }
            restore.extend(self.leave_regions(inner));
        }
        let start = from.min(kept);
        self.end_levels(start, kept, keep);
        restore.reverse();
        restore
    }

    /// Clear the registers from `lo` on, but `keep` and the variables of
    /// the function and of the blocks lowered in place before `levels`,
    /// which live on (one first assigned in the code left has its
    /// register there). What was kept.
    fn clear_region(&mut self, lo: Reg, levels: usize, keep: &[Reg]) -> Vec<Reg> {
        let mut keep: Vec<Reg> = keep.to_vec();
        keep.extend(
            (self.slot_regs.values()).chain(
                self.inline[..levels]
                    .iter()
                    .flat_map(|l| l.slot_regs.values()),
            ),
        );
        let top = self.func.nregs;
        self.clear_but(lo, top, &keep);
        keep.retain(|&k| k >= lo && k < top);
        keep.sort_unstable();
        keep.dedup();
        keep
    }

    /// End the blocks lowered in place `from..to`: their variables are
    /// released, then their other registers cleared at once (a value one
    /// still holds goes here, not when the function ends), with those of
    /// the calls the inner ones were given to. The call registers of the
    /// outermost are its scope's, which is not left here.
    fn end_levels(&mut self, from: usize, to: usize, keep: &[Reg]) {
        if from >= to {
            return;
        }
        self.release_levels(from, to);
        let lo = self.inline[from].regs_from;
        self.clear_region(lo, from, keep);
    }

    /// Clear the registers `lo..top`, but `keep`.
    fn clear_but(&mut self, mut lo: Reg, top: Reg, keep: &[Reg]) {
        let mut cuts: Vec<Reg> = keep
            .iter()
            .copied()
            .filter(|&k| k >= lo && k < top)
            .collect();
        cuts.sort_unstable();
        cuts.dedup();
        for k in cuts {
            if lo < k {
                self.emit(Inst::ClearRegs { from: lo, to: k });
            }
            lo = k + 1;
        }
        if lo < top {
            self.emit(Inst::ClearRegs { from: lo, to: top });
        }
    }

    // ----- entry points ------------------------------------------------------------------

    pub fn method(
        lw: &'a mut Lowerer,
        world: &'a World,
        out: &'a Output,
        mid: MethodId,
        body: &'a [Expr],
    ) -> Function {
        let m = world.method(mid);
        let defaults: Vec<&Expr> = m
            .params
            .iter()
            .filter_map(|p| p.default.as_deref())
            .collect();
        let nparams = m.params.len() as u32 + u32::from(m.block.is_some());
        let captured = captured_slots(body, &defaults, out, world, nparams);
        // Display only (#1664): `Foo.boom` for a class method, `Foo#boom`
        // for an instance method, as diagnostics write them.
        let sep = if m.singleton { "." } else { "#" };
        let name = format!("{}{sep}{}", world.class(m.owner).name, m.name);
        let mut b = FnBuilder::new(
            lw,
            world,
            out,
            name,
            FuncKind::Method(mid),
            m.file,
            &[],
            Vec::new(),
            captured,
            false,
            Some(mid),
            Some(m.owner),
        );
        b.owner = Some(SelfOwner::Method(mid));
        // (Before the parameters: a default may hold a block with a
        // receiver that reads the method's `self` from the slot.)
        b.keep_self(SelfOwner::Method(mid));
        // Parameters: bound by the runtime into argument slots in order;
        // the `&block` parameter comes last.
        b.binding_params = true;
        for (i, p) in m.params.iter().enumerate() {
            let slot = i as u32;
            let r = VarRef { depth: 0, slot };
            match &p.default {
                Some(default) => {
                    let has = b.reg();
                    b.emit(Inst::HasArg {
                        dst: has,
                        index: slot,
                    });
                    let given = b.new_block();
                    let missing = b.new_block();
                    let join = b.new_block();
                    b.term(Term::Branch {
                        cond: has,
                        then: given,
                        els: missing,
                    });
                    b.switch(given);
                    let v = b.reg();
                    b.emit(Inst::Arg {
                        dst: v,
                        index: slot,
                    });
                    b.store_var(r, v);
                    b.term(Term::Jump(join));
                    b.switch(missing);
                    let v = b.expr(default);
                    b.store_var(r, v);
                    b.term(Term::Jump(join));
                    b.switch(join);
                }
                None => {
                    let v = b.reg();
                    b.emit(Inst::Arg {
                        dst: v,
                        index: slot,
                    });
                    b.store_var(r, v);
                }
            }
        }
        if m.block.is_some() {
            let slot = m.params.len() as u32;
            let v = b.reg();
            b.emit(Inst::BlockParam { dst: v });
            b.store_var(VarRef { depth: 0, slot }, v);
        }
        b.binding_params = false;
        b.nparams = b.lexical.len();
        // `def initialize(@x: Int)`.
        for (i, p) in m.params.iter().enumerate() {
            if p.assigns_ivar {
                if let Some(idx) = world.field_index(m.owner, &p.name) {
                    let v = b.load_var(VarRef {
                        depth: 0,
                        slot: i as u32,
                    });
                    let obj = b.self_reg();
                    let class = b.class_id.unwrap_or(u32::MAX);
                    b.field_set(obj, class, idx as u32, v);
                }
            }
        }
        if out.usable_on_entry.contains(&SelfOwner::Method(mid)) {
            b.mark_usable();
        }
        let v = b.body(body);
        b.term(Term::Return(v));
        b.finish()
    }

    /// In `initialize`: the object is usable from here on (docs/03 §4),
    /// which matters only to an object that may have a `deinitialize`.
    /// (A subclass defining one in a later REPL input finds the
    /// `initialize`s lowered before it unmarked.)
    fn mark_usable(&mut self) {
        let Some(class) = self.class_id else { return };
        let world = self.world;
        let may = *self
            .lw
            .may_deinitialize
            .entry(class)
            .or_insert_with(|| crate::observable::may_deinitialize(world, class));
        if may {
            let obj = self.self_reg();
            self.emit(Inst::MarkUsable { obj });
        }
    }

    /// A constant initializer or field default: one expression evaluated
    /// with `self` set by the runtime.
    pub fn init(
        lw: &'a mut Lowerer,
        world: &'a World,
        out: &'a Output,
        name: String,
        file: u32,
        class_id: Option<ClassId>,
        value: &'a Expr,
    ) -> Function {
        let captured = captured_slots(std::slice::from_ref(value), &[], out, world, 0);
        let mut b = FnBuilder::new(
            lw,
            world,
            out,
            name,
            FuncKind::Init,
            file,
            &[],
            Vec::new(),
            captured,
            false,
            None,
            class_id,
        );
        b.keep_self(SelfOwner::InitExpr(value.id));
        let v = b.expr(value);
        b.term(Term::Return(v));
        b.finish()
    }

    pub fn top_level(
        lw: &'a mut Lowerer,
        world: &'a World,
        out: &'a Output,
        unit: &'a UnitInput<'a>,
    ) -> Function {
        let captured = captured_slots(unit.body, &[], out, world, 0);
        let kind = if unit.repl {
            FuncKind::Repl
        } else {
            FuncKind::TopLevel
        };
        let mut b = FnBuilder::new(
            lw,
            world,
            out,
            "<main>".to_string(),
            kind,
            unit.file,
            &[],
            Vec::new(),
            captured,
            unit.repl,
            None,
            Some(unit.main_class),
        );
        b.owner = Some(SelfOwner::Unit(unit.file));
        b.keep_self(SelfOwner::Unit(unit.file));
        let v = b.body(unit.body);
        b.term(Term::Return(v));
        b.finish()
    }

    /// Lower a block literal or lambda to its own function.
    fn block_function(&mut self, block: &'a AstBlock, call_id: u32, is_lambda: bool) -> FuncId {
        let params: Vec<&ast::Param> = block
            .params
            .list
            .iter()
            .filter(|p| p.kind != ParamKind::Block)
            .collect();
        let defaults: Vec<&Expr> = params.iter().filter_map(|p| p.default.as_ref()).collect();
        let captured = captured_slots(
            &block.body,
            &defaults,
            self.out,
            self.world,
            params.len() as u32,
        );
        // (A lambda with a receiver, `-> { label }` as a `Base.() ->
        // String`, has the `self` it is run on: no `receiver_blocks`
        // entry says so, its type does.)
        let own_self = self.on_methods_self()
            && self.self_is_methods(call_id)
            && (!is_lambda
                || matches!(
                    self.node_type(call_id),
                    Some(quarz_types::Type::Proc(None, ..))
                ));
        // Its `self` is the receiver given at each call, never its
        // creator's (`Function::self_given`).
        let self_given = !self.self_is_methods(call_id)
            || (is_lambda
                && matches!(
                    self.node_type(call_id),
                    Some(quarz_types::Type::Proc(Some(_), ..))
                ));
        let id = self.lw.alloc_func();
        let name = format!(
            "{} in {}",
            if is_lambda { "lambda" } else { "block" },
            self.func.name
        );
        let self_places = self.self_places();
        let mut b = FnBuilder::new(
            &mut *self.lw,
            self.world,
            self.out,
            name,
            FuncKind::Block,
            self.file,
            &self.levels,
            {
                let mut gaps = self.gaps.clone();
                gaps.push(self.inline.len() as u32);
                gaps
            },
            captured,
            false,
            self.method,
            self.class_id,
        );
        b.is_block = true;
        b.is_lambda = is_lambda;
        b.own_self = own_self;
        b.owner = Some(SelfOwner::Block(call_id));
        b.outer_self_places = self_places;
        b.func.self_given = self_given;
        // A task's block or a shareable procedure: what its copy need not
        // keep of its creator (#706).
        if let Some(u) = self.out.proc_uses.get(&call_id) {
            b.func.unused = quarz_ir::Unused {
                self_val: !u.uses_self,
                method_block: !u.uses_block,
            };
        }
        b.func.param_kinds = params
            .iter()
            .map(|p| match p.kind {
                ParamKind::Positional => RtParamKind::Positional,
                ParamKind::Rest => RtParamKind::Rest,
                ParamKind::KeywordOnly => RtParamKind::KeywordOnly,
                ParamKind::KeywordRest => RtParamKind::KeywordRest,
                ParamKind::Block => RtParamKind::Block,
            })
            .collect();
        b.func.kw_names = params
            .iter()
            .filter(|p| p.kind == ParamKind::KeywordOnly)
            .map(|p| p.name.clone())
            .collect();
        let required = params
            .iter()
            .filter(|p| p.kind == ParamKind::Positional && p.default.is_none())
            .count() as i32;
        // (Keywords leave the arity alone: it counts positional arguments.)
        let optional = params.iter().any(|p| {
            p.kind == ParamKind::Rest || (p.kind == ParamKind::Positional && p.default.is_some())
        });
        b.func.arity = if optional { -(required + 1) } else { required };
        // (Before the parameters, as a method's: a keyword's default may
        // read it.)
        b.keep_self(SelfOwner::Block(call_id));
        for (i, p) in params.iter().enumerate() {
            let slot = i as u32;
            let r = VarRef { depth: 0, slot };
            match &p.default {
                Some(default) => {
                    let has = b.reg();
                    b.emit(Inst::HasArg {
                        dst: has,
                        index: slot,
                    });
                    let given = b.new_block();
                    let missing = b.new_block();
                    let join = b.new_block();
                    b.term(Term::Branch {
                        cond: has,
                        then: given,
                        els: missing,
                    });
                    b.switch(given);
                    let v = b.reg();
                    b.emit(Inst::Arg {
                        dst: v,
                        index: slot,
                    });
                    b.store_var(r, v);
                    b.term(Term::Jump(join));
                    b.switch(missing);
                    let v = b.expr(default);
                    b.store_var(r, v);
                    b.term(Term::Jump(join));
                    b.switch(join);
                }
                None => {
                    let v = b.reg();
                    b.emit(Inst::Arg {
                        dst: v,
                        index: slot,
                    });
                    b.store_var(r, v);
                }
            }
        }
        b.nparams = b.lexical.len();
        // A block given to `def_initialize` whose object is usable from
        // the start (docs/14 §5; an `initialize`'s, below).
        if self.out.init_blocks.contains_key(&call_id)
            && self
                .out
                .usable_on_entry
                .contains(&SelfOwner::Block(call_id))
        {
            b.mark_usable();
        }
        let v = b.body(&block.body);
        b.term(Term::Return(v));
        let markers = std::mem::take(&mut b.decode_markers);
        let uses = std::mem::take(&mut b.handle_uses);
        let f = b.finish();
        if !markers.is_empty() {
            self.lw.decode_markers.insert(id, markers);
        }
        if !uses.is_empty() {
            self.lw.handle_uses.insert(id, uses);
        }
        self.lw
            .block_calls
            .insert(id, (call_id, block.span, self.method));
        // A generated method's body (docs/14 §5): its call resolves to the
        // generating native itself (`lifted_blocks` alone may name a call
        // a union receiver resolves to a user method of the name too).
        if self.out.lifted_blocks.contains_key(&call_id)
            && matches!(self.out.calls.get(&call_id), Some(CallTarget::Method { method })
            if {
                let m = self.world.method(*method);
                m.owner == self.world.builtin.meta_classdef
                    && m.is_native
                    && matches!(
                        m.name.as_str(),
                        "def_method" | "def_class_method" | "def_initialize" | "def_field"
                    )
            })
        {
            self.lw.lifted_funcs.insert(id);
        }
        self.lw.set_func(id, f);
        id
    }

    // ----- building blocks ------------------------------------------------------------------

    fn reg(&mut self) -> Reg {
        let r = self.func.nregs;
        self.func.nregs += 1;
        r
    }

    /// At the end of a pass of a block lowered in place: when a jump
    /// (`next`, or a `break` to the same place) gets here too, the last
    /// expression of the body may not have run, and what the pass
    /// releases is at the line of the call the block is given to. (A
    /// `break` out of an iteration releases on its own way out instead,
    /// at its own line.)
    fn pass_joined(&mut self, jumped: bool) {
        if jumped {
            self.last_line = self.line;
        }
    }

    /// The expression being lowered does something at its line
    /// (`last_line`).
    fn did_work(&mut self) {
        self.worked += 1;
        self.last_line = self.line;
    }

    fn emit(&mut self, mut inst: Inst) {
        if self.dead {
            return;
        }
        // An `&:name` or a `.:name` with no method and no table: a call
        // with no method, as one is (nothing calls by name, #1333).
        let unmade = match &inst {
            Inst::SymbolProc {
                dst,
                name,
                method: None,
                among,
                ..
            } if among.is_empty() => Some((*dst, *name, crate::by_name::ByName::SymbolProc)),
            Inst::MethodRef {
                dst,
                name,
                method: None,
                ..
            } => Some((*dst, *name, crate::by_name::ByName::MethodRef)),
            _ => None,
        };
        if let Some((dst, name, why)) = unmade {
            let name = self.const_str(name);
            self.note_by_name(u32::MAX, &name, why);
            inst = Inst::Call {
                dst,
                kind: CallKind::Missing(name),
                recv: None,
                args: Vec::new(),
                splat: false,
                kw: Vec::new(),
                kw_splat: None,
                block: None,
                own_block: false,
                moved: 0,
                kw_moved: 0,
                recv_classes: None,
                recv_class_objects: None,
                on_self: false,
            };
        }
        // A call with no method recorded (`Missing`, which no table of
        // `emit_call` replaced): on a dead path, by the checker's records
        // (`dead_send`), never made, a `Dead` call (#1333, #1391).
        if let Inst::Call {
            kind: kind @ CallKind::Missing(_),
            ..
        } = &mut inst
        {
            if let CallKind::Missing(name) = kind {
                if self.dead_send(name) {
                    *kind = CallKind::Dead(std::mem::take(name));
                    self.by_name = None;
                }
            }
        }
        if quarz_ir::by_name::reporting() || quarz_ir::by_name::strict() {
            self.count_by_name(&inst);
        }
        // Otherwise, lowered for a `static` statement, it may be of a
        // program the checker refuses (still checking it): `Refused`, a
        // compile-time run stopping there. A program run or built was
        // accepted: it stays `Missing`, an internal error if reached (a
        // missing entry, never a fallback).
        if self.lw.static_mode {
            if let Inst::Call {
                kind: kind @ CallKind::Missing(_),
                ..
            } = &mut inst
            {
                if let CallKind::Missing(name) = kind {
                    *kind = CallKind::Refused(std::mem::take(name));
                }
            }
        }
        let line = match inst {
            Inst::ClearRegs { .. } | Inst::Release { .. } => self.last_line,
            // (Runs nothing and releases nothing a variable held: a
            // literal, `self`, a copy; an assignment says so itself.)
            Inst::LoadConst { .. }
            | Inst::SelfRef { .. }
            | Inst::Arg { .. }
            | Inst::Move { .. } => self.line,
            _ => {
                self.did_work();
                self.line
            }
        };
        let b = &mut self.func.blocks[self.cur as usize];
        b.insts.push(inst);
        b.lines.push(line);
    }

    /// Says why the next call of `name` with no method is made: the site
    /// that chose `CallKind::Missing` for node `id` (#1333's count, and
    /// whether it is dead, `dead_send`).
    fn note_by_name(&mut self, id: u32, name: &str, why: crate::by_name::ByName) {
        self.by_name = Some((id, name.to_string(), why));
    }

    /// Whether a call by name of `name` about to be emitted is on a dead
    /// path, by the checker's records: inside a dead call (`dead_depth`),
    /// or its site's category a dead context (`by_name_category`, its
    /// receiver read by `call_by_name_why`). The one predicate.
    fn dead_send(&self, name: &str) -> bool {
        if self.lw.dead_depth > 0 {
            return true;
        }
        match &self.by_name {
            Some((id, n, why)) if n == name => {
                self.by_name_category(*why) == crate::by_name::ByName::DeadContext
            }
            _ => false,
        }
    }

    /// The category of a call by name of node `id` that its site says is
    /// `why`: a call on a dead path (its node typed `Nothing`) is that
    /// first, whatever made it by name. The one place that decides it.
    fn by_name_category(&self, why: crate::by_name::ByName) -> crate::by_name::ByName {
        // (Inside a dead call only: a call typed `Nothing` is one that does
        // not return, `die(m)`, made after its receiver and arguments.)
        if self.lw.dead_depth > 0 {
            crate::by_name::ByName::DeadContext
        } else {
            why
        }
    }

    /// `why` for a call by name, unless its receiver is on a dead path
    /// (typed `Nothing`: a block's parameter of a dead call, `x.m` with `x`
    /// narrowed to `Nil` inside `x && ...`): a dead context.
    fn call_by_name_why(
        &self,
        call: &ast::Call,
        why: crate::by_name::ByName,
    ) -> crate::by_name::ByName {
        if self.lw.dead_depth > 0 || self.recv_dead(call.recv.as_ref(), call.safe_nav) {
            crate::by_name::ByName::DeadContext
        } else {
            why
        }
    }

    /// Whether a call, or an assignment's target, on receiver `recv` is
    /// never made: the receiver typed `Nothing` (a block's parameter of a
    /// dead call, `x` narrowed to `Nil` inside `if x`), or `&.` on one
    /// typed `Nil`. Not a call typed `Nothing` itself, which does not
    /// return but is made (`die(m)`); a node with no type recorded is not
    /// taken as dead. The one predicate (#1333).
    fn recv_dead(&self, recv: Option<&Expr>, safe_nav: bool) -> bool {
        let t = recv.and_then(|r| self.out.node_types.get(&r.id));
        t.is_some_and(|t| t.is_nothing()) || (safe_nav && t.is_some_and(|t| *t == self.world.nil()))
    }

    /// Lowers what `f` lowers as a dead call's (`recv_dead`): inside
    /// `dead_depth`, so that its calls are `Dead` (`dead_send`), with its
    /// receiver lowered outside it (`dead_recvs`), as it is made.
    fn in_dead<T>(&mut self, recv: Option<&Expr>, f: impl FnOnce(&mut Self) -> T) -> T {
        self.lw.dead_depth += 1;
        self.lw.dead_recvs.extend(recv.map(|r| r.id));
        let r = f(self);
        if recv.is_some() {
            self.lw.dead_recvs.pop();
        }
        self.lw.dead_depth -= 1;
        r
    }

    /// Counts `inst` if it is a call with no method (`Missing`, or made
    /// `Dead`; an `&:name` or a `.:name` with no method is one, `emit`)
    /// (`quarz_ir::by_name`): reported as a site, or kept for `strict`. A
    /// call's pending reason is taken by the next call emitted, whichever
    /// it is (a site whose `Missing` a table replaced leaves none behind).
    fn count_by_name(&mut self, inst: &Inst) {
        use crate::by_name::ByName;
        let pending = match inst {
            Inst::Call { .. } => self.by_name.take(),
            _ => None,
        };
        let (name, why) = match inst {
            // (A call made `Dead`: still a site of its category, counted
            // so that what moved to `Dead` shows in #1333's table.)
            Inst::Call {
                kind: CallKind::Dead(name),
                ..
            } => (name.clone(), ByName::DeadContext),
            Inst::Call {
                kind: CallKind::Missing(name),
                ..
            } => {
                let why = match pending {
                    Some((_, n, why)) if n == *name => self.by_name_category(why),
                    _ => ByName::Other,
                };
                (name.clone(), why)
            }
            _ => return,
        };
        let file = (self.lw.files.get(self.file as usize))
            .map(|f| f.name.clone())
            .unwrap_or_default();
        if quarz_ir::by_name::strict() {
            self.lw.by_name_sites.push(crate::by_name::Site {
                file,
                line: self.line,
                col: self.col,
                name,
                why,
            });
        } else {
            quarz_ir::by_name::report(&[
                ("kind", "site"),
                ("file", &file),
                ("line", &self.line.to_string()),
                ("col", &self.col.to_string()),
                ("name", &name),
                ("why", why.as_str()),
                ("in", &self.func.name),
            ]);
        }
    }

    fn new_block(&mut self) -> BlockId {
        let id = self.func.blocks.len() as BlockId;
        self.func.blocks.push(quarz_ir::Block {
            insts: Vec::new(),
            lines: Vec::new(),
            term: Term::Unreachable,
            term_line: self.line,
            handler: self.handlers.last().unwrap().handler,
        });
        id
    }

    fn switch(&mut self, b: BlockId) {
        self.cur = b;
        self.dead = false;
    }

    fn term(&mut self, t: Term) {
        if self.dead {
            return;
        }
        let line = match t {
            Term::Return(_) if self.line == 0 => self.last_line,
            _ => self.line,
        };
        let b = &mut self.func.blocks[self.cur as usize];
        b.term = t;
        b.term_line = line;
        self.dead = true;
    }

    fn const_idx(&mut self, c: Constant) -> u32 {
        let key = match &c {
            Constant::Nil => ConstKey::Nil,
            Constant::Bool(b) => ConstKey::Bool(*b),
            Constant::Int(i) => ConstKey::Int(*i),
            Constant::BigInt { digits, base } => ConstKey::BigInt(digits.clone(), *base),
            Constant::Float(f) => ConstKey::Float(f.to_bits()),
            Constant::Str(s) => ConstKey::Str(s.clone()),
            Constant::Symbol(s) => ConstKey::Symbol(s.clone()),
            Constant::Regexp { source, flags } => ConstKey::Regexp(source.clone(), flags.clone()),
            Constant::Bytes(b) => ConstKey::Bytes(b.clone()),
        };
        if let Some(i) = self.const_index.get(&key) {
            return *i;
        }
        let i = self.func.consts.len() as u32;
        self.func.consts.push(c);
        self.const_index.insert(key, i);
        i
    }

    /// The value of constant `cid` when its initializer is a literal
    /// (an integer, float, plain string, boolean or symbol).
    fn literal_const(&self, cid: quarz_types::ConstId) -> Option<Constant> {
        let info = self.world.consts.get(cid as usize)?;
        let value = info.value.as_ref()?;
        let is_float =
            matches!(&info.ty, Some(Type::Class(id, _)) if *id == self.world.builtin.float);
        Some(match &value.kind {
            ExprKind::Int(lit) => match lit.value {
                Some(i) if is_float => Constant::Float(i as f64),
                Some(i) if matches!(&info.ty, Some(Type::Class(id, _)) if *id == self.world.builtin.int) => {
                    Constant::Int(i)
                }
                _ => return None,
            },
            ExprKind::Float(f) if is_float => Constant::Float(*f),
            ExprKind::True => Constant::Bool(true),
            ExprKind::False => Constant::Bool(false),
            ExprKind::Symbol(name) => Constant::Symbol(name.clone()),
            ExprKind::Str(parts) => {
                let mut text = String::new();
                for p in parts {
                    match p {
                        StrPart::Lit(s) => text.push_str(s),
                        StrPart::Interp(_) => return None,
                    }
                }
                Constant::Str(text)
            }
            _ => return None,
        })
    }

    /// The operands of a chain of `String#+` (`a + b + c`, at least two
    /// `+`), which is built in one buffer like an interpolation.
    fn concat_chain(&self, e: &'a Expr, call: &'a ast::Call) -> Option<Vec<&'a Expr>> {
        let mut leaves: Vec<&'a Expr> = Vec::new();
        let mut depth = 0;
        let (mut cur_e, mut cur) = (e, call);
        loop {
            let Some(CallTarget::Method { method }) = self.out.calls.get(&cur_e.id) else {
                return None;
            };
            if self.varies(cur_e.id) {
                return None;
            }
            let m = self.world.method(*method);
            if !(m.is_native && m.owner == self.world.builtin.string && m.name == "+")
                || cur.block.is_some()
                || cur.safe_nav
                || cur.args.len() != 1
            {
                return None;
            }
            let Some(Arg::Positional(arg)) = cur.args.first() else {
                return None;
            };
            let recv = cur.recv.as_ref()?;
            leaves.push(arg);
            depth += 1;
            match &recv.kind {
                ExprKind::Call(inner) if self.is_string_plus(recv, inner) => {
                    cur_e = recv;
                    cur = inner;
                }
                _ => {
                    leaves.push(recv);
                    break;
                }
            }
        }
        if depth < 2 {
            return None;
        }
        leaves.reverse();
        Some(leaves)
    }

    fn is_string_plus(&self, e: &Expr, call: &ast::Call) -> bool {
        let Some(CallTarget::Method { method }) = self.out.calls.get(&e.id) else {
            return false;
        };
        if self.varies(e.id) {
            return false;
        }
        let m = self.world.method(*method);
        m.is_native
            && m.owner == self.world.builtin.string
            && m.name == "+"
            && call.block.is_none()
            && !call.safe_nav
            && call.args.len() == 1
            && matches!(call.args.first(), Some(Arg::Positional(_)))
            && call.recv.is_some()
    }

    /// The value a call passes for its block literal `b`, made in `dst`:
    /// the closure, or the `Quoted` holding it when the block is given
    /// for a `Quoted` parameter (docs/14 §6).
    fn block_value(&mut self, call_id: u32, b: &'a AstBlock, dst: Reg) -> Reg {
        let proc_reg = self.share_proc(call_id, dst);
        if self.out.quoted_blocks.contains_key(&call_id) {
            // A snapshot at the call: the closure reads the values its
            // tree's captures hold, as a shareable block's does.
            let proc_reg = if self.out.shareable_procs.contains(&call_id) {
                proc_reg
            } else {
                self.call_proc_native(proc_reg, "__snapshot")
            };
            let q = self.quoted(call_id, b, proc_reg);
            self.quoted_regs.push((call_id, q));
            q
        } else {
            proc_reg
        }
    }

    /// A value baked at compile time (`Baked`, docs/14 §5), made here as
    /// the generated methods' captures are (`lift::Baker`).
    fn baked_value(&mut self, v: &quarz_types::world::Baked) -> Reg {
        let dst = self.reg();
        let mut insts = Vec::new();
        let layouts = std::mem::take(&mut self.lw.layouts);
        let mut baker = crate::lift::Baker::new(&layouts, self.func.nregs);
        baker.bake(&mut insts, dst, v);
        let (nregs, consts) = baker.finish();
        self.lw.layouts = layouts;
        self.func.nregs = nregs;
        for inst in insts {
            let inst = match inst {
                Inst::LoadConst { dst, idx } => Inst::LoadConst {
                    dst,
                    idx: self.const_idx(consts[idx as usize].clone()),
                },
                other => other,
            };
            self.emit(inst);
        }
        dst
    }

    /// A `static(...)`'s value as a constant the final lowering adds after
    /// the checker's (`Lowerer::add_quoted_const`): its initializer makes
    /// the baked value, once; every evaluation reads it (docs/14 §8).
    fn static_constant(
        &mut self,
        site: ast::NodeId,
        v: &quarz_types::world::Baked,
        span: Span,
    ) -> Reg {
        // One per site: a quoted block's tree and its closure share it.
        if let Some(&cid) = self.lw.static_consts.get(&site) {
            let dst = self.reg();
            self.emit(Inst::ConstGet { dst, id: cid });
            return dst;
        }
        let id = self.lw.alloc_func();
        let mut init = FnBuilder::new(
            &mut *self.lw,
            self.world,
            self.out,
            format!("static value in {}", self.func.name),
            FuncKind::Init,
            self.file,
            &[],
            Vec::new(),
            HashSet::default(),
            false,
            None,
            self.class_id,
        );
        let r = init.baked_value(v);
        init.term(Term::Return(r));
        let f = init.finish();
        self.lw.set_func(id, f);
        let line = self.line_of(span);
        let cid = self.lw.add_quoted_const(self.world, self.file, line, id);
        self.lw.static_consts.insert(site, cid);
        let dst = self.reg();
        self.emit(Inst::ConstGet { dst, id: cid });
        dst
    }

    fn load_const(&mut self, c: Constant) -> Reg {
        let idx = self.const_idx(c);
        let dst = self.reg();
        self.emit(Inst::LoadConst { dst, idx });
        dst
    }

    fn nil(&mut self) -> Reg {
        self.load_const(Constant::Nil)
    }

    /// Whether `call` is written `Kernel.name(...)`: a call of the built-in
    /// function (`Checker::check_kernel_call`).
    fn kernel_receiver(&self, call: &ast::Call) -> bool {
        // (By its type, as the checker decides: an alias of the constant
        // too.)
        call.recv.as_ref().is_some_and(|r| {
            matches!(&r.kind, ast::ExprKind::Const(_))
                && matches!(
                    self.out.node_types.get(&r.id),
                    Some(quarz_types::Type::ClassObject(c, _)) if *c == self.world.builtin.kernel
                )
        })
    }

    /// Whether `call` is written `Foo.bar(...)` (or `cog.bar(...)`) and
    /// goes to a top-level `def`: a cog's public function.
    fn cog_function_call(&self, call: &ast::Call, target: Option<&CallTarget>) -> bool {
        let Some(CallTarget::Method { method }) = target else {
            return false;
        };
        !call.safe_nav
            && call
                .recv
                .as_ref()
                .is_some_and(|r| matches!(r.kind, ast::ExprKind::Const(_)))
            && self.world.class(self.world.method(*method).owner).kind
                == quarz_types::world::ClassKind::Main
    }

    /// `self.class`: the class of the method's `self` (`Self.new`).
    fn class_of_self(&mut self) -> Reg {
        let recv = self.self_reg();
        let method = self
            .world
            .class(self.world.builtin.object)
            .methods
            .get("class")
            .and_then(|ids| ids.first().copied())
            .expect("Object#class");
        let dst = self.reg();
        // (`Object#class` itself, not an override a class may write:
        // the class that builds must be `self`'s own.)
        self.emit(Inst::Call {
            dst,
            kind: CallKind::Function(method),
            recv: Some(recv),
            args: Vec::new(),
            splat: false,
            kw: Vec::new(),
            kw_splat: None,
            block: None,
            own_block: false,
            moved: 0,
            kw_moved: 0,
            recv_classes: None,
            recv_class_objects: None,
            on_self: false,
        });
        dst
    }

    fn self_reg(&mut self) -> Reg {
        let dst = self.reg();
        match self.self_override {
            Some(src) => self.emit(Inst::Move { dst, src }),
            None => self.emit(Inst::SelfRef { dst }),
        }
        dst
    }

    fn sym_const(&mut self, name: &str) -> u32 {
        self.const_idx(Constant::Symbol(name.to_string()))
    }

    fn str_const(&mut self, s: &str) -> u32 {
        self.const_idx(Constant::Str(s.to_string()))
    }

    /// The string constant `idx` (a name an instruction holds).
    fn const_str(&self, idx: u32) -> String {
        match self.func.consts.get(idx as usize) {
            Some(Constant::Str(s)) => s.clone(),
            _ => String::new(),
        }
    }

    // ----- leaving protected regions ---------------------------------------------------------

    /// Emit the `ensure` bodies of the regions opened since `depth`
    /// (innermost first), as a jump out of them must run them. The
    /// regions are popped so that the bodies run under the outer
    /// handlers; the caller restores them after its terminator.
    fn leave_regions(&mut self, depth: usize) -> Vec<Region<'a>> {
        let mut popped = Vec::new();
        while self.handlers.len() > depth {
            let region = self.handlers.pop().unwrap();
            if let Some(body) = region.ensure {
                // Continue in a block covered by the outer handler.
                let b = self.new_block();
                self.term(Term::Jump(b));
                self.switch(b);
                if let Some((from, to, keep)) = self.ensure_entry.take() {
                    self.func.ensure_entries.push(EnsureEntry {
                        block: b,
                        from,
                        to,
                        keep,
                    });
                }
                self.ensure_body(body);
            }
            if let Some(src) = region.rescuing {
                self.emit(Inst::Rescuing { src, enter: false });
            }
            popped.push(region);
        }
        popped.reverse();
        popped
    }

    /// The `ensure` body of the region just popped (at
    /// `self.handlers.len()`), lowered where it is written: outside the
    /// blocks lowered in place and the loops inside the region (a
    /// `return` or `break` from such a block runs it), whose variables,
    /// `self` and loop targets are not its own.
    fn ensure_body(&mut self, body: &'a [Expr]) {
        let at = self.handlers.len();
        let keep = self
            .inline
            .iter()
            .position(|l| l.regions > at)
            .unwrap_or(self.inline.len());
        let inner = self.inline.split_off(keep);
        let saved_self = (self.self_override, self.class_id);
        if let Some(l) = inner.first() {
            (self.self_override, self.class_id) = l.outer_self;
        }
        let kept_loops = self
            .loops
            .iter()
            .position(|l| l.depth > at)
            .unwrap_or(self.loops.len());
        let loops = self.loops.split_off(kept_loops);
        self.body(body);
        self.loops.extend(loops);
        (self.self_override, self.class_id) = saved_self;
        self.inline.extend(inner);
    }

    /// Give the variables of this scope (and of the blocks lowered in place
    /// around it) that the `ensure` body `body` declares their registers
    /// now: a copy of it on a jump out of a block lowered in place inside
    /// the region (`ensure_body`) may be where they are first seen, and a
    /// register made there falls in that block's `ClearRegs` range, which
    /// would reset it on the block's next run.
    fn declare_ensure_vars(&mut self, body: &'a [Expr]) {
        let refs = self.body_vars(body);
        let own = self.lexical.len();
        let levels: Vec<usize> = self.inline.iter().map(|l| l.lexical.len()).collect();
        for r in refs {
            self.resolve(r);
        }
        // (Listed for release where first seen, `seen_lexical`.)
        for reg in self.lexical.split_off(own) {
            self.deferred_lexical.push(reg);
        }
        // (A level's wait in its own list: a jump out of the level
        // releases them, #2137.)
        for (i, n) in levels.into_iter().enumerate() {
            let regs = self.inline[i].lexical.split_off(n);
            self.inline[i].ahead.extend(regs);
        }
    }

    /// The variables `body` reads or writes, but those of the blocks
    /// written inside it: each as a reference from where `body` starts
    /// (depth 0: the frame `body` is in).
    fn body_vars(&self, body: &'a [Expr]) -> Vec<VarRef> {
        let mut refs: Vec<VarRef> = Vec::new();
        let out = self.out;
        let mut visit = |site: crate::capture::Site, nest: crate::capture::Nest| {
            if let crate::capture::Site::Var(span) | crate::capture::Site::Write(span) = site {
                if let Some(r) = out.var_refs.get(&span) {
                    if r.depth >= nest.actual {
                        refs.push(VarRef {
                            depth: r.depth - nest.actual,
                            slot: r.slot,
                        });
                    }
                }
            }
        };
        let mut cx = crate::capture::Cx {
            out,
            world: self.world,
            visit: &mut visit,
            real_blocks: 0,
        };
        for e in body {
            crate::capture::walk_expr(e, crate::capture::Nest { actual: 0, real: 0 }, &mut cx);
        }
        refs
    }

    /// Give the variables of the pass just opened (the innermost block
    /// lowered in place) that its body declares their registers now, as
    /// `declare_ensure_vars` does an `ensure` body's: a jump out of the
    /// pass (a `return`, a `break`, a `next` of a loop around it) may be
    /// written before a variable's first use and run after it, in a later
    /// round of a loop or of a retried `begin` inside the pass. The
    /// variable must then be among those the jump releases
    /// (`level_vars`), with its register below the count the jump's clear
    /// goes up to (`clear_region`), #2096. A nested block's own variables
    /// are its pass's.
    fn declare_pass_vars(&mut self, body: &'a [Expr]) {
        let mut refs = self.body_vars(body);
        refs.retain(|r| r.depth == 0);
        let level = self.inline.len() - 1;
        let n = self.inline[level].lexical.len();
        for r in refs {
            self.resolve(r);
        }
        // (Listed where first seen, `seen_lexical`: until then a jump
        // takes them from `ahead`.)
        let l = &mut self.inline[level];
        l.ahead = l.lexical.split_off(n);
    }

    /// The variables a jump out of the block lowered in place `i`
    /// releases: those listed so far and those given their registers
    /// when the pass opened and not seen yet (`InlineLevel::ahead`),
    /// which hold a value when an earlier round wrote them; the
    /// parameters last.
    fn level_vars(&self, i: usize) -> Vec<Reg> {
        let l = &self.inline[i];
        let vars: Vec<Reg> = l.lexical.iter().chain(&l.ahead).copied().collect();
        params_last(&vars, l.nparams)
    }

    /// A variable's register is used: list it for release now if it was
    /// given ahead (`InlineLevel::ahead`, `deferred_lexical`).
    fn seen_lexical(&mut self, reg: Reg) {
        for l in self.inline.iter_mut().rev() {
            if let Some(i) = l.ahead.iter().position(|r| *r == reg) {
                l.ahead.remove(i);
                l.lexical.push(reg);
                return;
            }
        }
        if self.deferred_lexical.is_empty() {
            return;
        }
        if let Some(i) = self.deferred_lexical.iter().position(|r| *r == reg) {
            self.deferred_lexical.swap_remove(i);
            self.lexical.push(reg);
        }
    }

    /// `return` from the function, running the `ensure` bodies it leaves.
    fn return_through_ensures(&mut self, mut v: Reg) {
        if (0..self.inline.len()).any(|i| !self.level_vars(i).is_empty()) {
            // The value may be one of the variables released.
            let r = self.reg();
            self.emit(Inst::Move { dst: r, src: v });
            v = r;
        }
        let restore = self.leave_scopes(1, 0, &[v]);
        self.term(Term::Return(v));
        self.handlers.extend(restore);
    }

    /// `return v` written in a block that is a function of its own: the
    /// flow leaves through the handlers open here at run time (their
    /// `ensure` bodies may read what is outside them), so only the blocks
    /// lowered in place inside the innermost of them that is not a plain
    /// `rescue` end here, as
    /// `leave_scopes` ends them for a jump: their variables released,
    /// innermost first, before the function's own (`releasing_exits`).
    /// (#2033: the element a pass borrowed outlived its array in the
    /// interpreter.)
    fn return_out(&mut self, mut v: Reg) {
        // (A `rescue` around the `return` is not in the flow's way: a
        // `return` enters no `rescue` clause, so the passes around such a
        // region end here too, #2037.)
        let inner = (self.handlers.iter())
            .rposition(|r| {
                !(r.ensure.is_none()
                    && r.rescuing.is_none()
                    && matches!(r.handler, Some(h) if h.kind == HandlerKind::Rescue))
            })
            .map_or(0, |d| d + 1);
        let kept = self.inline.len();
        let start = (0..kept)
            .find(|&i| self.inline[i].regions >= inner)
            .unwrap_or(kept);
        if start < kept {
            if (start..kept).any(|i| !self.level_vars(i).is_empty()) {
                // The value may be one of the variables released.
                let r = self.reg();
                self.emit(Inst::Move { dst: r, src: v });
                v = r;
            }
            self.end_levels(start, kept, &[v]);
        }
        self.term(Term::ReturnOut(v));
    }

    /// Run `f`'s code handling the exception `src` holds (a `rescue`
    /// clause's, or one an `ensure` clause runs for): it is Ruby's `$!`
    /// until the code ends, however it ends.
    fn handling(&mut self, src: Reg, f: impl FnOnce(&mut Self) -> Reg) -> Reg {
        self.emit(Inst::Rescuing { src, enter: true });
        // The handler block belongs to the outer region.
        let left = self.new_block();
        self.handlers.push(Region {
            handler: Some(Handler {
                block: left,
                kind: HandlerKind::Ensure,
            }),
            ensure: None,
            rescuing: Some(src),
            regs_from: self.func.nregs,
        });
        let entry = self.new_block();
        self.term(Term::Jump(entry));
        self.switch(entry);
        let v = f(self);
        self.handlers.pop().expect("the handling region");
        let done = self.new_block();
        self.term(Term::Jump(done));
        self.switch(done);
        self.emit(Inst::Rescuing { src, enter: false });
        // Left by an exception or another flow: ended, then the flow goes on.
        self.switch(left);
        let flow = self.reg();
        self.emit(Inst::CatchAny { dst: flow });
        self.emit(Inst::Rescuing { src, enter: false });
        self.term(Term::Resume(flow));
        self.switch(done);
        v
    }

    // ----- variables -----------------------------------------------------------------------

    fn var_ref(&self, span: Span) -> Option<VarRef> {
        self.out.var_refs.get(&span).copied()
    }

    fn is_captured(&self, slot: u32) -> bool {
        self.all_captured || self.captured.contains(&slot)
    }

    fn slot_reg(&mut self, slot: u32) -> Reg {
        if let Some(r) = self.slot_regs.get(&slot).copied() {
            self.seen_lexical(r);
            return r;
        }
        let r = self.reg();
        // Registers start as nil; a variable read before assignment is nil.
        self.slot_regs.insert(slot, r);
        if let Some(owner) = self.owner {
            if self.out.lexical_slots.contains(&(owner, slot)) {
                self.lexical.push(r);
            }
        }
        r
    }

    /// Where a variable lives: a register of this function (its own
    /// uncaptured variables, and every variable of a block lowered in
    /// place) or a slot of a heap frame.
    fn resolve(&mut self, r: VarRef) -> VarLoc {
        let k = self.inline.len();
        if r.slot == OUTER_SELF_SLOT {
            self.check_self_kept(r.depth);
        }
        if (r.depth as usize) < k {
            let level = k - 1 - r.depth as usize;
            if let Some(reg) = self.inline[level].slot_regs.get(&r.slot).copied() {
                self.seen_lexical(reg);
                return VarLoc::Reg(reg);
            }
            let reg = self.reg();
            let lv = &mut self.inline[level];
            lv.slot_regs.insert(r.slot, reg);
            if self.out.lexical_slots.contains(&(lv.owner, r.slot)) {
                lv.lexical.push(reg);
            }
            return VarLoc::Reg(reg);
        }
        let d = r.depth - k as u32;
        if d == 0 && !self.is_captured(r.slot) {
            return VarLoc::Reg(self.slot_reg(r.slot));
        }
        // (An enclosing `self`: where that frame keeps it.)
        let slot = match r.slot {
            OUTER_SELF_SLOT if d == 0 => self.self_place,
            OUTER_SELF_SLOT => self.outer_self_places[self.outer_self_places.len() - d as usize],
            slot => Some(slot),
        };
        let slot = slot.expect("checked above");
        // An outer level: step over the blocks lowered in place between
        // the real levels (nothing nested refers to their variables).
        let n = self.levels.len() - 1;
        let mut j = n;
        let mut rem = d;
        while rem > 0 {
            rem -= 1;
            let gap = self.gaps[j - 1];
            debug_assert!(
                rem >= gap,
                "variable of an inlined block referenced from a nested function"
            );
            rem -= gap;
            j -= 1;
        }
        let depth = self.levels[j + 1..=n].iter().filter(|h| **h).count() as u32;
        VarLoc::Frame { depth, slot }
    }

    /// A generating call written in the body of a generic method (not
    /// in a block of it): the classes its type parameters stand for in
    /// this run, passed under `quarz_ir::TYPE_ARG_VALUES` (docs/14 §5).
    /// A type parameter `T` is carried when exactly one parameter of the
    /// method mentions it, a `Type[T]` the method never assigns, no bound
    /// relates `T` to another of the method's type parameters, and `T`
    /// has no lower bound:
    /// every value of a type mentioning `T` the method has then comes
    /// from that class (`as` cannot check a `T`), so the generated
    /// signature may say it.
    /// Whether `m` is a `Meta::ClassDef` native told its call: its node
    /// (`def_field`, the handles, `statement_values`) or the type arguments
    /// carried into what it generates (`def_method`, ...).
    fn classdef_told(&self, m: MethodId) -> bool {
        let m = self.world.method(m);
        m.owner == self.world.builtin.meta_classdef
            && matches!(
                m.name.as_str(),
                "def_field"
                    | "field_ref"
                    | "method_ref"
                    | "class_method_ref"
                    | "statement_values"
                    | "def_method"
                    | "def_class_method"
                    | "def_initialize"
            )
    }

    /// What `classdef_told` natives are told, as keyword arguments under
    /// names no parameter has: the call's node (the handle it makes
    /// carries it, for the runner to find its `U`, `Output::type_args`,
    /// docs/14 §5), or the carried type arguments.
    fn classdef_kw(&mut self, call: ast::NodeId, m: MethodId) -> Vec<(u32, Reg)> {
        let info = self.world.method(m);
        let mut a = Args {
            pos: Vec::new(),
            splat: false,
            kw: Vec::new(),
            kw_splat: None,
            block: None,
            own_block: false,
        };
        if matches!(
            info.name.as_str(),
            "def_field" | "field_ref" | "method_ref" | "class_method_ref" | "statement_values"
        ) {
            let site = self.load_const(Constant::Int(call as i64));
            let s = self.sym_const(quarz_ir::FIELD_REF_SITE);
            a.kw.push((s, site));
            // (`def_field`'s block, its field's initializer, is generated
            // as a method's body is, #890; and its handle, like
            // `field_ref`'s, is typed with them, #918.)
            if matches!(info.name.as_str(), "def_field" | "field_ref") {
                self.pass_carried_type_args(call, &mut a);
            }
        } else if info.is_native {
            self.pass_carried_type_args(call, &mut a);
        }
        a.kw
    }

    fn pass_carried_type_args(&mut self, call: ast::NodeId, a: &mut Args) {
        let Some(mid) = self.method else {
            return;
        };
        if self.is_block || !self.inline.is_empty() || self.binding_params {
            return;
        }
        let m = self.world.method(mid);
        let Some(def) = m.body.clone() else {
            return;
        };
        let body: &[Expr] = def.body.as_deref().unwrap_or(&[]);
        let defaults: Vec<&Expr> = def
            .params
            .list
            .iter()
            .filter_map(|p| p.default.as_ref())
            .collect();
        let others = |tp: &quarz_types::TypeParamInfo, of: &quarz_types::TypeParamInfo| {
            of.bounds
                .iter()
                .chain(of.lower.iter())
                .any(|b| b.mentions_param(tp.id))
        };
        let mut carried = Vec::new();
        let mut slots = Vec::new();
        for tp in &m.type_params {
            let mut mentions = m
                .params
                .iter()
                .enumerate()
                .filter(|(_, p)| p.ty.mentions_param(tp.id));
            let (Some((i, p)), None) = (mentions.next(), mentions.next()) else {
                continue;
            };
            if !matches!(&p.ty, Type::TypeOf(inner) if **inner == Type::Param(tp.id)) {
                continue;
            }
            if m.block
                .as_ref()
                .is_some_and(|(_, t)| t.mentions_param(tp.id))
            {
                continue;
            }
            // (`U <: T` would let a `T` in through a `U`; `T <: U` a
            // `Type[U]` value assigned to the `Type[T]` parameter.)
            if m.type_params
                .iter()
                .any(|o| o.id != tp.id && (others(tp, o) || others(o, tp)))
            {
                continue;
            }
            // (`T >: Dog` holds a `Dog` where `T` is a subclass of it.)
            if tp.lower.is_some() {
                continue;
            }
            if crate::capture::assigns_slot(body, &defaults, self.out, self.world, i as u32) {
                continue;
            }
            carried.push((tp.id, tp.bounds.clone()));
            slots.push(i as u32);
        }
        if carried.is_empty() {
            return;
        }
        let items: Vec<ArrayItem> = slots
            .into_iter()
            .map(|slot| ArrayItem {
                reg: self.load_var(VarRef { depth: 0, slot }),
                splat: false,
            })
            .collect();
        let dst = self.reg();
        self.emit(Inst::MakeArray { dst, items });
        let s = self.sym_const(quarz_ir::TYPE_ARG_VALUES);
        a.kw.push((s, dst));
        self.lw.carried_type_params.insert(call, carried);
    }

    fn load_var(&mut self, r: VarRef) -> Reg {
        self.load_var_read(r, false)
    }

    /// `load_var` for a read node the checker typed: `plain` when its
    /// value's release cannot be observed (`Output::plain_reads`), on the
    /// `FrameGet` that reads it (a register's move takes its writers').
    fn load_var_read(&mut self, r: VarRef, plain: bool) -> Reg {
        let dst = self.reg();
        match self.resolve(r) {
            VarLoc::Reg(src) => self.emit(Inst::Move { dst, src }),
            VarLoc::Frame { depth, slot } => self.emit(Inst::FrameGet {
                dst,
                depth,
                slot,
                plain,
            }),
            VarLoc::Field { .. } => unreachable!("a variable is never a field"),
        }
        dst
    }

    fn store_var(&mut self, r: VarRef, src: Reg) {
        self.did_work();
        match self.resolve(r) {
            VarLoc::Reg(dst) => {
                // A lexical variable's old value ends here: released by
                // its assignment, which reads it, so it is not moved out
                // at an earlier last read (into a loop's copy, say).
                if dst != src && self.may_hold_value(dst) {
                    self.emit(Inst::Release { src: dst });
                }
                self.emit(Inst::Move { dst, src })
            }
            VarLoc::Frame { depth, slot } => self.emit(Inst::FrameSet { depth, slot, src }),
            VarLoc::Field { .. } => unreachable!("a variable is never a field"),
        }
    }

    /// Whether the lexical variable `dst` may hold a value when assigned:
    /// not on its first assignment, unless a loop or a `retry` inside its
    /// scope may run it again (the variable of a block lowered in place
    /// is nil at the start of each pass).
    fn may_hold_value(&mut self, dst: Reg) -> bool {
        let (own_level, loops, retries) = match self.inline.last() {
            Some(level) => (level.lexical.contains(&dst), level.loops, level.retries),
            None => (self.lexical.contains(&dst), 0, 0),
        };
        let lexical =
            self.lexical.contains(&dst) || self.inline.iter().any(|l| l.lexical.contains(&dst));
        if !lexical {
            return false;
        }
        let first = self.assigned.insert(dst);
        !(first && own_level && self.loops.len() == loops && self.retry_targets.len() == retries)
    }

    fn var_loc(&mut self, r: VarRef) -> VarLoc {
        self.resolve(r)
    }

    /// The variables a pattern binds, with their values now: what a
    /// failed match puts back. (Its binding sites only, where the pattern
    /// code stores: not the variables read in a pin or a value, which it
    /// does not change and which a nested block may refer to from a frame
    /// of its own.)
    fn save_pattern_vars(&mut self, pat: &ast::Pattern) -> Vec<(VarRef, Reg)> {
        fn sites(p: &ast::Pattern, out: &mut Vec<Span>) {
            use ast::PatternKind as K;
            let array = |ap: &ast::ArrayPattern, span: Span, out: &mut Vec<Span>| {
                for q in ap.pre.iter().chain(&ap.post) {
                    sites(q, out);
                }
                if matches!(ap.rest, Some(Some(_))) {
                    out.push(span);
                }
            };
            let hash = |hp: &ast::HashPattern, span: Span, out: &mut Vec<Span>| {
                for pair in &hp.pairs {
                    match &pair.pattern {
                        Some(q) => sites(q, out),
                        None => out.push(pair.span),
                    }
                }
                if matches!(hp.rest, Some(ast::HashPatternRest::Bind(_))) {
                    out.push(span);
                }
            };
            match &p.kind {
                K::Bind(_) => out.push(p.span),
                K::Capture(inner, _) => {
                    sites(inner, out);
                    out.push(p.span);
                }
                K::Alt(ps) => ps.iter().for_each(|q| sites(q, out)),
                K::ConstArray(_, ap) => array(ap, p.span, out),
                K::Array(ap) => array(ap, p.span, out),
                K::ConstHash(_, hp) => hash(hp, p.span, out),
                K::Hash(hp) => hash(hp, p.span, out),
                K::Find {
                    pre_rest,
                    middle,
                    post_rest,
                } => {
                    if pre_rest.is_some() {
                        out.push(p.span);
                    }
                    middle.iter().for_each(|q| sites(q, out));
                    if post_rest.is_some() {
                        out.push(Span::empty(p.span.end as usize));
                    }
                }
                K::Value(_) | K::Pin(_) | K::Const(_) | K::Range { .. } => {}
            }
        }
        let mut spans = Vec::new();
        sites(pat, &mut spans);
        let mut refs: Vec<VarRef> = spans.iter().filter_map(|s| self.var_ref(*s)).collect();
        refs.sort_by_key(|r| (r.depth, r.slot));
        refs.dedup();
        refs.into_iter()
            .map(|r| {
                let old = self.load_var(r);
                (r, old)
            })
            .collect()
    }

    fn store_site(&mut self, span: Span, src: Reg) {
        if let Some(r) = self.var_ref(span) {
            self.store_var(r, src);
        }
    }

    // ----- expressions ---------------------------------------------------------------------

    fn body(&mut self, exprs: &'a [Expr]) -> Reg {
        let mut last = None;
        for (i, e) in exprs.iter().enumerate() {
            let r = self.expr(e);
            // A value released observably that nothing uses goes at the
            // end of its statement.
            if i + 1 < exprs.len() && self.out.released_stmts.contains(&e.id) {
                self.emit(Inst::Release { src: r });
            }
            last = Some(r);
        }
        match last {
            Some(r) => r,
            None => self.nil(),
        }
    }

    fn expr(&mut self, e: &'a Expr) -> Reg {
        let saved = (self.line, self.col);
        self.line = self.line_of(e.span);
        let worked = self.worked;
        if quarz_ir::by_name::reporting() || quarz_ir::by_name::strict() {
            self.col = self.col_of(e.span);
        }
        // (The receiver of a dead call is evaluated: outside its depth.)
        let recv_of_dead = self.lw.dead_recvs.last() == Some(&e.id);
        if recv_of_dead {
            self.lw.dead_depth -= 1;
        }
        let mut r = self.expr_inner(e);
        if recv_of_dead {
            self.lw.dead_depth += 1;
        }
        if self.out.usable_after.contains(&e.id) {
            self.mark_usable();
        }
        // The result of something declared to return `Nil`.
        if self.out.discarded.contains(&e.id) {
            r = self.nil();
        }
        if self.worked != worked {
            self.last_line = self.line;
        }
        (self.line, self.col) = saved;
        r
    }

    fn expr_inner(&mut self, e: &'a Expr) -> Reg {
        use ExprKind::*;
        match &e.kind {
            // The expansion the checker chose (see `Output::for_loops`):
            // nested `each` calls when its value is not used.
            For(f) => {
                if self.out.for_loops.contains(&e.id) {
                    self.expr(&f.each);
                    self.nil()
                } else {
                    self.expr(&f.comprehension)
                }
            }
            Nil => self.nil(),
            True => self.load_const(Constant::Bool(true)),
            False => self.load_const(Constant::Bool(false)),
            SelfRef => self.self_reg(),
            Int(lit) => {
                let as_float = self.out.float_literals.contains(&e.id);
                let as_integer = self.out.integer_literals.contains(&e.id);
                match lit.value {
                    Some(i) if as_float => self.load_const(Constant::Float(i as f64)),
                    Some(_) if as_integer => self.load_const(Constant::BigInt {
                        digits: lit.digits.clone(),
                        base: lit.base,
                    }),
                    Some(i) => self.load_const(Constant::Int(i)),
                    None if as_float => {
                        let f = if lit.base == 10 {
                            lit.digits.parse::<f64>().unwrap_or(f64::INFINITY)
                        } else {
                            f64::INFINITY
                        };
                        self.load_const(Constant::Float(f))
                    }
                    None => self.load_const(Constant::BigInt {
                        digits: lit.digits.clone(),
                        base: lit.base,
                    }),
                }
            }
            Float(f) => self.load_const(Constant::Float(*f)),
            Bytes(bytes) => self.load_const(Constant::Bytes(bytes.clone())),
            Str(parts) => self.str_parts(parts),
            // A symbol given where an enum is expected: the variant
            // (#879).
            Symbol(_) if self.out.symbol_variants.contains_key(&e.id) => {
                let dst = self.reg();
                let class = self.out.symbol_variants[&e.id];
                self.emit(Inst::VariantSingleton { dst, class });
                dst
            }
            Symbol(name) => self.load_const(Constant::Symbol(name.clone())),
            DSymbol(parts) => {
                let s = self.str_parts(parts);
                let dst = self.reg();
                self.emit(Inst::ToSym { dst, src: s });
                dst
            }
            Regexp { parts, flags } => {
                if parts.iter().all(|p| matches!(p, StrPart::Lit(_))) {
                    let source: String = parts
                        .iter()
                        .map(|p| match p {
                            StrPart::Lit(s) => s.as_str(),
                            _ => "",
                        })
                        .collect();
                    self.load_const(Constant::Regexp {
                        source,
                        flags: flags.clone(),
                    })
                } else {
                    let source = self.str_parts(parts);
                    let dst = self.reg();
                    self.emit(Inst::MakeRegexp {
                        dst,
                        source,
                        flags: flags.clone(),
                    });
                    dst
                }
            }
            Magic(m) => match m {
                ast::Magic::File => {
                    let name = self
                        .lw
                        .files
                        .get(self.file as usize)
                        .map(|f| f.name.clone())
                        .unwrap_or_default();
                    self.load_const(Constant::Str(name))
                }
                ast::Magic::Line => {
                    let line = self.line;
                    self.load_const(Constant::Int(i64::from(line)))
                }
                ast::Magic::Method => match self.method {
                    Some(mid) => {
                        let name = self.world.method(mid).name.clone();
                        self.load_const(Constant::Str(name))
                    }
                    None => self.nil(),
                },
            },
            Array(items) => {
                let mut regs = Vec::new();
                for a in items {
                    match a {
                        Arg::Positional(x) => regs.push(ArrayItem {
                            reg: self.expr(x),
                            splat: false,
                        }),
                        Arg::Splat(x) => regs.push(ArrayItem {
                            reg: self.expr(x),
                            splat: true,
                        }),
                        _ => {}
                    }
                }
                let dst = self.reg();
                self.emit(Inst::MakeArray { dst, items: regs });
                dst
            }
            Hash(entries) => {
                let mut items = Vec::new();
                for en in entries {
                    match en {
                        ast::HashEntry::Pair { key, value } => {
                            let k = self.expr(key);
                            let v = self.expr(value);
                            items.push(HashItem::Pair(k, v));
                        }
                        ast::HashEntry::DoubleSplat(x) => {
                            let h = self.expr(x);
                            items.push(HashItem::Splat(h));
                        }
                    }
                }
                let dst = self.reg();
                self.emit(Inst::MakeHash { dst, items });
                dst
            }
            Range { lo, hi, exclusive } => {
                let lo = lo.as_ref().map(|x| self.expr(x));
                let hi = hi.as_ref().map(|x| self.expr(x));
                let dst = self.reg();
                self.emit(Inst::MakeRange {
                    dst,
                    lo,
                    hi,
                    exclusive: *exclusive,
                });
                dst
            }
            Lambda(block) => {
                let func = self.block_function(block, e.id, true);
                let dst = self.reg();
                self.emit(Inst::MakeBlock {
                    dst,
                    func,
                    destructure: None,
                    is_lambda: true,
                });
                self.share_proc(e.id, dst)
            }
            Local(_) => match self.var_ref(e.span) {
                Some(r) => {
                    let plain = self.plain_read(e.id);
                    self.load_var_read(r, plain)
                }
                None => self.nil(),
            },
            IVar(name) => {
                let index = self.ivar_index(e.id, name);
                let obj = self.self_reg();
                let class = self.class_id.unwrap_or(u32::MAX);
                let plain = self.plain_read(e.id);
                self.field_get_read(obj, class, index, plain)
            }
            Const(_) | TypeApp(_) => match self.out.const_targets.get(&e.id) {
                Some(ConstTarget::Class(cid)) => {
                    let dst = self.reg();
                    self.emit(Inst::ClassRef { dst, class: *cid });
                    dst
                }
                Some(ConstTarget::VariantSingleton(cid)) => {
                    let dst = self.reg();
                    self.emit(Inst::VariantSingleton { dst, class: *cid });
                    dst
                }
                Some(ConstTarget::Const(cid)) => {
                    // A constant initialized by a literal is the literal.
                    if let Some(c) = self.literal_const(*cid) {
                        return self.load_const(c);
                    }
                    let dst = self.reg();
                    self.emit(Inst::ConstGet { dst, id: *cid });
                    dst
                }
                None => self.nil(),
            },
            Call(call) => {
                let v = self.call(e, call);
                // The `Quoted` passed for its block goes with the call:
                // what it holds (its captures, its closure's copies) does
                // not stay referenced until the register is reused, which
                // would keep a collection updated in place shared.
                if let Some(i) = self.quoted_regs.iter().position(|(id, _)| *id == e.id) {
                    let (_, r) = self.quoted_regs.swap_remove(i);
                    let idx = self.const_idx(Constant::Nil);
                    self.emit(Inst::LoadConst { dst: r, idx });
                }
                v
            }
            MethodRef { recv, name, form } => {
                // `.:name` (#1980), by whose the method the checker chose
                // is (`World::reference_self`): a function takes no
                // receiver (the procedure calls it itself, the `function`
                // mark); one of an `extension Kernel` is the `Kernel`
                // module's, as for the bare call; otherwise it is
                // `self.:name`. (No method: a reference the checker
                // refused, lowered for a compile-time run, as `self.:name`
                // refused is.)
                let whose = match (form, self.out.calls.get(&e.id)) {
                    (quarz_syntax::ast::RefForm::Implicit, Some(CallTarget::Method { method })) => {
                        Some(self.world.reference_self(*method))
                    }
                    _ => None,
                };
                // (`Kernel.:puts`, `Key.:f`, `cog.:f`: a function named
                // through a module; the mark, and the module object as a
                // receiver the procedure does not use.)
                let function = matches!(
                    self.out.calls.get(&e.id),
                    Some(CallTarget::Method { method })
                        if self.world.reference_self(*method) == quarz_types::RefSelf::Function
                );
                let r = match whose {
                    Some(quarz_types::RefSelf::Function) => self.nil(),
                    Some(quarz_types::RefSelf::Kernel) => {
                        let dst = self.reg();
                        self.emit(Inst::ClassRef {
                            dst,
                            class: self.world.builtin.kernel,
                        });
                        dst
                    }
                    Some(quarz_types::RefSelf::This) | None => self.expr(recv),
                };
                let name = self.str_const(name);
                let dst = self.reg();
                // The method the checker typed it by, dispatched as a call
                // of it is: by name and arity, a subclass's overload of
                // other types could be found.
                // (By name when the checks of a block found different
                // methods, `Output::varied_symbols`.)
                // Found differently by the checks of a block (once per
                // type of what it is given): chosen by the receiver's
                // class, as a union call is.
                if let Some(table) = self.varied_table(e.id) {
                    let join = self.new_block();
                    for (ty, m) in table {
                        let test = self.reg();
                        self.emit(Inst::IsA {
                            dst: test,
                            src: r,
                            ty,
                        });
                        let (yes, no) = (self.new_block(), self.new_block());
                        self.term(Term::Branch {
                            cond: test,
                            then: yes,
                            els: no,
                        });
                        self.switch(yes);
                        self.emit(Inst::MethodRef {
                            dst,
                            recv: r,
                            name,
                            method: Some(m),
                            function,
                        });
                        self.term(Term::Jump(join));
                        self.switch(no);
                    }
                    let n = match &e.kind {
                        MethodRef { name, .. } => name.clone(),
                        _ => unreachable!(),
                    };
                    self.unchecked_receiver(r, &n);
                    self.switch(join);
                    return dst;
                }
                // (By name only where the checks could not choose by a
                // class, natives finding their own overload.)
                let method = match self.out.calls.get(&e.id) {
                    _ if self.class_object_base(e.id).is_some() => self.class_object_base(e.id),
                    Some(CallTarget::Method { method })
                        if !self.out.union_conflicts.contains(&e.id) =>
                    {
                        Some(*method)
                    }
                    _ => None,
                };
                // (No method and no conflict: a `.:name` the checker found
                // no method for, in a program it refused, run at compile
                // time only. A refused call, never one by name, #1333.)
                if method.is_none() && !self.out.union_conflicts.contains(&e.id) {
                    let n = match &e.kind {
                        MethodRef { name, .. } => name.clone(),
                        _ => unreachable!(),
                    };
                    self.emit(Inst::Call {
                        dst,
                        kind: CallKind::Refused(n),
                        recv: None,
                        args: Vec::new(),
                        splat: false,
                        kw: Vec::new(),
                        kw_splat: None,
                        block: None,
                        own_block: false,
                        moved: 0,
                        kw_moved: 0,
                        recv_classes: None,
                        recv_class_objects: None,
                        on_self: false,
                    });
                    return dst;
                }
                self.emit(Inst::MethodRef {
                    dst,
                    recv: r,
                    name,
                    method,
                    function,
                });
                dst
            }
            Yield(args) => {
                let a = self.args(args);
                let dst = self.reg();
                self.emit(Inst::Call {
                    dst,
                    kind: CallKind::Yield,
                    recv: None,
                    args: a.pos,
                    splat: a.splat,
                    kw: a.kw,
                    kw_splat: a.kw_splat,
                    block: a.block,
                    own_block: a.own_block,
                    moved: 0,
                    kw_moved: 0,
                    recv_classes: None,
                    recv_class_objects: None,
                    on_self: false,
                });
                dst
            }
            Super { args, block } => self.super_call(e, args.as_deref(), block.as_deref()),
            Assign { target, value } => self.assign(e, target, value),
            OpAssign {
                target,
                op,
                value,
                reader_id,
                op_id,
            } => self.op_assign(e, target, *op, value, (*reader_id, *op_id)),
            MultiAssign { targets, value } => {
                let v = self.expr(value);
                self.assign_multi(targets, v);
                v
            }
            TypedDecl { value, .. } => {
                let v = self.expr(value);
                self.store_site(e.span, v);
                v
            }
            And(a, b) => {
                let l = self.expr(a);
                if let Some(c) = self.out.logical_calls.get(&e.id) {
                    return self.logical_call(e, l, c);
                }
                let res = self.reg();
                self.emit(Inst::Move { dst: res, src: l });
                let rhs = self.new_block();
                let join = self.new_block();
                self.term(Term::Branch {
                    cond: l,
                    then: rhs,
                    els: join,
                });
                self.switch(rhs);
                let r = self.expr(b);
                self.emit(Inst::Move { dst: res, src: r });
                self.term(Term::Jump(join));
                self.switch(join);
                res
            }
            Or(a, b) => {
                let l = self.expr(a);
                if let Some(c) = self.out.logical_calls.get(&e.id) {
                    return self.logical_call(e, l, c);
                }
                let res = self.reg();
                self.emit(Inst::Move { dst: res, src: l });
                let rhs = self.new_block();
                let join = self.new_block();
                self.term(Term::Branch {
                    cond: l,
                    then: join,
                    els: rhs,
                });
                self.switch(rhs);
                let r = self.expr(b);
                self.emit(Inst::Move { dst: res, src: r });
                self.term(Term::Jump(join));
                self.switch(join);
                res
            }
            // `static(call)` (docs/14 §8): the value the compiler computed,
            // baked; before it did (in code run at compile time), the call.
            Static(inner) => match self.out.static_values.get(&e.id) {
                // In the final lowering, made once, by a constant of its own
                // (as a quoted block's tree, docs/14 §6).
                Some(v) if self.lw.quoted_once => {
                    let v = v.clone();
                    self.static_constant(e.id, &v, e.span)
                }
                Some(v) => {
                    // Made in place by a compile-time run: lowered again
                    // for the program, which makes it once.
                    if self.lw.static_mode {
                        self.lw.static_fallback = true;
                    }
                    self.baked_value(v)
                }
                None => {
                    // Lowered again once the value is known; its run here
                    // may not reflect on a class whose statements are
                    // pending (`Meta.__static_enter`, docs/14 §8).
                    self.lw.static_fallback = true;
                    self.meta_static_scope("__static_enter");
                    // Left whichever way the call ends, as an `ensure`
                    // would: a rescued exception leaves no scope open.
                    let res = self.reg();
                    let join = self.new_block();
                    let leave = self.new_block();
                    self.handlers.push(Region {
                        handler: Some(Handler {
                            block: leave,
                            kind: HandlerKind::Ensure,
                        }),
                        ensure: None,
                        rescuing: None,
                        regs_from: self.func.nregs,
                    });
                    let entry = self.new_block();
                    self.term(Term::Jump(entry));
                    self.switch(entry);
                    let v = self.expr(inner);
                    self.emit(Inst::Move { dst: res, src: v });
                    self.handlers.pop().expect("the static region");
                    let after = self.new_block();
                    self.term(Term::Jump(after));
                    self.switch(after);
                    self.meta_static_scope("__static_leave");
                    self.term(Term::Jump(join));
                    self.switch(leave);
                    let flow = self.reg();
                    self.emit(Inst::CatchAny { dst: flow });
                    self.meta_static_scope("__static_leave");
                    self.term(Term::Resume(flow));
                    self.switch(join);
                    res
                }
            },
            Not(a) => {
                let v = self.expr(a);
                // On a union with `!` in some members: a type test per
                // such member, the built-in negation for the others.
                if let Some(targets) = self.out.not_dispatch.get(&e.id) {
                    let res = self.reg();
                    let join = self.new_block();
                    for (ty, method) in targets {
                        let is = self.reg();
                        self.emit(Inst::IsA {
                            dst: is,
                            src: v,
                            ty: self.dispatch_type(ty),
                        });
                        let (yes, no) = (self.new_block(), self.new_block());
                        self.term(Term::Branch {
                            cond: is,
                            then: yes,
                            els: no,
                        });
                        self.switch(yes);
                        let d = self.reg();
                        self.emit(Inst::Call {
                            dst: d,
                            kind: CallKind::Method(*method),
                            recv: Some(v),
                            args: vec![],
                            splat: false,
                            kw: vec![],
                            kw_splat: None,
                            block: None,
                            own_block: false,
                            moved: 0,
                            kw_moved: 0,
                            recv_classes: None,
                            recv_class_objects: None,
                            on_self: false,
                        });
                        self.emit(Inst::Move { dst: res, src: d });
                        self.term(Term::Jump(join));
                        self.switch(no);
                    }
                    let d = self.reg();
                    self.emit(Inst::Not { dst: d, src: v });
                    self.emit(Inst::Move { dst: res, src: d });
                    self.term(Term::Jump(join));
                    self.switch(join);
                    return res;
                }
                let dst = self.reg();
                // A type with its own `!` is called (by the table when the
                // members of a union have different ones).
                if let Some(CallTarget::Method { method }) = self.out.calls.get(&e.id) {
                    let kind = CallKind::Method(*method);
                    self.emit_call(
                        e.id,
                        Inst::Call {
                            dst,
                            kind,
                            recv: Some(v),
                            args: vec![],
                            splat: false,
                            kw: vec![],
                            kw_splat: None,
                            block: None,
                            own_block: false,
                            moved: 0,
                            kw_moved: 0,
                            recv_classes: None,
                            recv_class_objects: None,
                            on_self: false,
                        },
                    );
                    return dst;
                }
                self.emit(Inst::Not { dst, src: v });
                dst
            }
            If { cond, then, els } => {
                let res = self.reg();
                let c = self.expr(cond);
                let then_b = self.new_block();
                let else_b = self.new_block();
                let join = self.new_block();
                self.term(Term::Branch {
                    cond: c,
                    then: then_b,
                    els: else_b,
                });
                self.switch(then_b);
                let v = self.body(then);
                self.emit(Inst::Move { dst: res, src: v });
                self.term(Term::Jump(join));
                self.switch(else_b);
                let v = match els {
                    Some(els) => self.body(els),
                    None => self.nil(),
                };
                self.emit(Inst::Move { dst: res, src: v });
                self.term(Term::Jump(join));
                self.switch(join);
                res
            }
            While {
                cond,
                body,
                negate,
                do_while,
            } => {
                let res = self.nil();
                let cond_b = self.new_block();
                let body_b = self.new_block();
                let exit_b = self.new_block();
                self.term(Term::Jump(if *do_while { body_b } else { cond_b }));
                self.switch(cond_b);
                let c = self.expr(cond);
                if *negate {
                    self.term(Term::Branch {
                        cond: c,
                        then: exit_b,
                        els: body_b,
                    });
                } else {
                    self.term(Term::Branch {
                        cond: c,
                        then: body_b,
                        els: exit_b,
                    });
                }
                self.switch(body_b);
                self.loops.push(LoopCtx {
                    next: cond_b,
                    exit: exit_b,
                    result: res,
                    depth: self.handlers.len(),
                    next_value: None,
                    break_from: self.inline.len(),
                    next_from: self.inline.len(),
                    broken: false,
                    nexted: false,
                });
                self.body(body);
                self.loops.pop();
                self.term(Term::Jump(cond_b));
                self.switch(exit_b);
                res
            }
            Case {
                subject,
                whens,
                els,
            } => {
                let res = self.reg();
                let subject = subject.as_ref().map(|s| self.expr(s));
                let join = self.new_block();
                for w in whens {
                    let body_b = self.new_block();
                    for c in &w.conds {
                        let Arg::Positional(ce) = c else { continue };
                        let cv = self.expr(ce);
                        let matched = match subject {
                            Some(s) => self.case_eq(ce.id, cv, s),
                            None => cv,
                        };
                        let next = self.new_block();
                        self.term(Term::Branch {
                            cond: matched,
                            then: body_b,
                            els: next,
                        });
                        self.switch(next);
                    }
                    let after = self.cur;
                    let after_dead = self.dead;
                    self.switch(body_b);
                    let v = self.body(&w.body);
                    self.emit(Inst::Move { dst: res, src: v });
                    self.term(Term::Jump(join));
                    self.cur = after;
                    self.dead = after_dead;
                }
                let v = match els {
                    Some(els) => self.body(els),
                    None => self.nil(),
                };
                self.emit(Inst::Move { dst: res, src: v });
                self.term(Term::Jump(join));
                self.switch(join);
                res
            }
            CaseIn { subject, arms, els } => {
                let res = self.reg();
                let v = self.expr(subject);
                let join = self.new_block();
                for arm in arms {
                    let fail = self.new_block();
                    self.pattern(&arm.pattern, v, fail);
                    if let Some(g) = &arm.guard {
                        let c = self.expr(&g.cond);
                        let ok = self.new_block();
                        if g.negate {
                            self.term(Term::Branch {
                                cond: c,
                                then: fail,
                                els: ok,
                            });
                        } else {
                            self.term(Term::Branch {
                                cond: c,
                                then: ok,
                                els: fail,
                            });
                        }
                        self.switch(ok);
                    }
                    let r = self.body(&arm.body);
                    self.emit(Inst::Move { dst: res, src: r });
                    self.term(Term::Jump(join));
                    self.switch(fail);
                }
                match els {
                    Some(els) => {
                        let r = self.body(els);
                        self.emit(Inst::Move { dst: res, src: r });
                        self.term(Term::Jump(join));
                    }
                    None => {
                        self.emit(Inst::NoMatch {
                            src: v,
                            is_assert: false,
                        });
                        self.term(Term::Unreachable);
                    }
                }
                self.switch(join);
                res
            }
            MatchPattern {
                value,
                pattern,
                raises,
            } => {
                let v = self.expr(value);
                // A failed match leaves the variables as they were (docs/01
                // §11): those its pattern names are kept aside, and put back
                // where it fails.
                let saved = self.save_pattern_vars(pattern);
                let fail = self.new_block();
                let ok = self.new_block();
                let failed = self.new_block();
                self.pattern(pattern, v, failed);
                self.term(Term::Jump(ok));
                self.switch(failed);
                for (r, old) in &saved {
                    self.store_var(*r, *old);
                }
                self.term(Term::Jump(fail));
                if *raises {
                    self.switch(fail);
                    self.emit(Inst::NoMatch {
                        src: v,
                        is_assert: true,
                    });
                    self.term(Term::Unreachable);
                    self.switch(ok);
                    self.nil()
                } else {
                    let res = self.reg();
                    let join = self.new_block();
                    self.switch(fail);
                    let f = self.load_const(Constant::Bool(false));
                    self.emit(Inst::Move { dst: res, src: f });
                    self.term(Term::Jump(join));
                    self.switch(ok);
                    let t = self.load_const(Constant::Bool(true));
                    self.emit(Inst::Move { dst: res, src: t });
                    self.term(Term::Jump(join));
                    self.switch(join);
                    res
                }
            }
            Begin(block) => self.begin(block),
            Return(value) => {
                let v = match value {
                    Some(x) => self.expr(x),
                    None => self.nil(),
                };
                if self.is_block && !self.is_lambda {
                    self.return_out(v);
                } else {
                    self.return_through_ensures(v);
                }
                self.nil()
            }
            Break(value) => {
                let v = match value {
                    Some(x) => self.expr(x),
                    None => self.nil(),
                };
                if let Some(l) = self.loops.last_mut() {
                    l.broken = true;
                    let (result, exit, depth, from) = (l.result, l.exit, l.depth, l.break_from);
                    self.emit(Inst::Move {
                        dst: result,
                        src: v,
                    });
                    let restore = self.leave_scopes(depth, from, &[result]);
                    self.term(Term::Jump(exit));
                    self.handlers.extend(restore);
                } else if self.is_lambda {
                    self.return_through_ensures(v);
                } else {
                    self.term(Term::BreakOut(v));
                }
                self.nil()
            }
            Next(value) => {
                let v = match value {
                    Some(x) => self.expr(x),
                    None => self.nil(),
                };
                if let Some(l) = self.loops.last_mut() {
                    l.nexted = true;
                    let (next, depth, next_value, from) =
                        (l.next, l.depth, l.next_value, l.next_from);
                    if let Some(dst) = next_value {
                        self.emit(Inst::Move { dst, src: v });
                    }
                    let keep: Vec<Reg> = next_value.into_iter().collect();
                    let restore = self.leave_scopes(depth, from, &keep);
                    self.term(Term::Jump(next));
                    self.handlers.extend(restore);
                } else {
                    self.return_through_ensures(v);
                }
                self.nil()
            }
            Retry => {
                match self.retry_targets.last() {
                    Some(&(b, depth)) => {
                        // Out of the regions opened in the clause (a
                        // `begin` there): their `ensure` bodies run.
                        let restore = self.leave_regions(depth);
                        // Back to the `begin`: the clause's exception is
                        // handled no more.
                        if let Some(&exc) = self.rescuing.last() {
                            self.emit(Inst::Rescuing {
                                src: exc,
                                enter: false,
                            });
                        }
                        self.term(Term::Jump(b));
                        self.handlers.extend(restore);
                    }
                    None => self.term(Term::Unreachable),
                }
                self.nil()
            }
            Seq(exprs) => self.body(exprs),
            Using(_) | Require { .. } => self.nil(),
            ClassDef(_)
            | ModuleDef(_)
            | DataDef(_)
            | EnumDef(_)
            | ExtensionDef(_)
            | MethodDef(_)
            | FieldDecl(_)
            | AttrDecl { .. }
            | Mixin { .. }
            | Visibility { .. }
            | Alias { .. }
            | TypeAlias { .. }
            | ConstAssign { .. }
            | Extern { .. } => self.nil(),
        }
    }

    /// `b << "text #{x}"` on a `String::Builder`: the interpolation is
    /// appended to the builder as it is built (no string is made, no
    /// call is dispatched); the result is the builder, as `<<`'s. Only for
    /// a call the checker resolved to `String::Builder`'s native for one
    /// receiver type (not a union's members' table):
    /// the receiver is then a `String::Builder`, a class of values the
    /// runtime holds itself, with no subclass, which the interpreter's
    /// `Inst::Interpolate` relies on (#1333).
    fn builder_append(&mut self, e: &'a Expr, call: &'a ast::Call) -> Option<Reg> {
        let recv = call.recv.as_ref()?;
        if call.safe_nav || call.block.is_some() || call.args.len() != 1 {
            return None;
        }
        if self.table_of(e.id).is_some() {
            return None;
        }
        let ast::Arg::Positional(arg) = &call.args[0] else {
            return None;
        };
        let ExprKind::Str(parts) = &arg.kind else {
            return None;
        };
        if parts.iter().all(|p| matches!(p, StrPart::Lit(_))) {
            return None;
        }
        let Some(CallTarget::Method { method }) = self.out.calls.get(&e.id) else {
            return None;
        };
        let m = self.world.method(*method);
        let key = m.is_native.then(|| m.native_key(self.world))?;
        if !matches!(
            key.as_str(),
            "String::Builder#<<" | "String::Builder#push" | "String::Builder#append"
        ) {
            return None;
        }
        let builder = self.expr(recv);
        let mut pieces = Vec::new();
        for p in parts {
            match p {
                StrPart::Lit(s) => {
                    let idx = self.str_const(s);
                    pieces.push(StrPiece::Lit(idx));
                }
                StrPart::Interp(x) => {
                    let r = self.interp_piece(x);
                    pieces.push(StrPiece::Val(r));
                }
            }
        }
        let dst = self.reg();
        self.emit(Inst::Interpolate {
            dst,
            parts: pieces,
            into: Some(builder),
        });
        Some(dst)
    }

    /// An interpolated piece: its value, or, for a value of a class the
    /// checker found an extension's `to_s` active for there
    /// (`Output::interp_to_s`), what that makes of it.
    fn interp_piece(&mut self, e: &'a Expr) -> Reg {
        let r = self.expr(e);
        let Some(mut table) = self.out.interp_to_s.get(&e.id).cloned() else {
            return r;
        };
        // (Classes after the last that has an extension's `to_s` need no
        // test: the value itself, as for any other.)
        while table.last().is_some_and(|(_, m)| m.is_none()) {
            table.pop();
        }
        if table.is_empty() {
            return r;
        }
        let dst = self.reg();
        self.emit(Inst::Move { dst, src: r });
        let join = self.new_block();
        for (class, method) in table {
            let test = self.reg();
            self.emit(Inst::ClassIsA {
                dst: test,
                src: r,
                class,
            });
            let (yes, no) = (self.new_block(), self.new_block());
            self.term(Term::Branch {
                cond: test,
                then: yes,
                els: no,
            });
            self.switch(yes);
            let Some(method) = method else {
                self.term(Term::Jump(join));
                self.switch(no);
                continue;
            };
            self.emit(Inst::Call {
                dst,
                kind: CallKind::Method(method),
                recv: Some(r),
                args: Vec::new(),
                splat: false,
                kw: Vec::new(),
                kw_splat: None,
                block: None,
                own_block: false,
                moved: 0,
                kw_moved: 0,
                recv_classes: None,
                recv_class_objects: None,
                on_self: false,
            });
            self.term(Term::Jump(join));
            self.switch(no);
        }
        self.term(Term::Jump(join));
        self.switch(join);
        dst
    }

    fn str_parts(&mut self, parts: &'a [StrPart]) -> Reg {
        if parts.iter().all(|p| matches!(p, StrPart::Lit(_))) {
            let s: String = parts
                .iter()
                .map(|p| match p {
                    StrPart::Lit(s) => s.as_str(),
                    _ => "",
                })
                .collect();
            return self.load_const(Constant::Str(s));
        }
        let mut pieces = Vec::new();
        for p in parts {
            match p {
                StrPart::Lit(s) => {
                    let idx = self.str_const(s);
                    pieces.push(StrPiece::Lit(idx));
                }
                StrPart::Interp(e) => {
                    let r = self.interp_piece(e);
                    pieces.push(StrPiece::Val(r));
                }
            }
        }
        let dst = self.reg();
        self.emit(Inst::Interpolate {
            dst,
            parts: pieces,
            into: None,
        });
        dst
    }

    /// Where declared field `index` of `class` lives: its first physical
    /// field, and the data class stored by value there, if any.
    fn ivar_layout(&self, class: ClassId, index: u32) -> (u32, Option<ClassId>) {
        match self
            .lw
            .layouts
            .get(class as usize)
            .and_then(|l| l.ivars.get(index as usize))
        {
            Some(iv) => (iv.slot, iv.flat),
            None => (index, None),
        }
    }

    fn flat_size(&self, d: ClassId) -> u32 {
        self.lw.layouts[d as usize].slots.len() as u32
    }

    /// Read declared field `index` of the object in `obj`: the physical
    /// field, or, for a data value held in place, that value rebuilt
    /// from its physical fields (an allocation that scalar replacement
    /// removes when only its fields are read).
    fn field_get(&mut self, obj: Reg, class: ClassId, index: u32) -> Reg {
        self.field_get_read(obj, class, index, false)
    }

    /// `field_get` for a read node the checker typed: `plain` when its
    /// value's release cannot be observed (`Output::plain_reads`), on the
    /// one `FieldGet` that reads it (a flattened field's parts make a new
    /// value, and carry nothing).
    fn field_get_read(&mut self, obj: Reg, class: ClassId, index: u32, plain: bool) -> Reg {
        let (slot, flat) = self.ivar_layout(class, index);
        let Some(d) = flat else {
            let dst = self.reg();
            self.emit(Inst::FieldGet {
                dst,
                obj,
                index: slot,
                class,
                plain,
            });
            return dst;
        };
        let n = self.flat_size(d);
        let args: Vec<Reg> = (0..n)
            .map(|k| {
                let r = self.reg();
                self.emit(Inst::FieldGet {
                    dst: r,
                    obj,
                    index: slot + k,
                    class,
                    plain: false,
                });
                r
            })
            .collect();
        let dst = self.reg();
        self.emit(Inst::Call {
            dst,
            kind: CallKind::Construct {
                class: d,
                init: self.lw.layouts[d as usize].init,
            },
            recv: None,
            args,
            splat: false,
            kw: Vec::new(),
            kw_splat: None,
            block: None,
            own_block: false,
            moved: 0,
            kw_moved: 0,
            recv_classes: None,
            recv_class_objects: None,
            on_self: false,
        });
        dst
    }

    /// Write `src` to declared field `index` of the object in `obj`: the
    /// physical field, or, for a data value held in place, its physical
    /// fields copied one by one.
    fn field_set(&mut self, obj: Reg, class: ClassId, index: u32, src: Reg) {
        let (slot, flat) = self.ivar_layout(class, index);
        let Some(d) = flat else {
            self.emit(Inst::FieldSet {
                obj,
                index: slot,
                src,
                class,
            });
            return;
        };
        for k in 0..self.flat_size(d) {
            let t = self.reg();
            self.emit(Inst::FieldGet {
                dst: t,
                obj: src,
                index: k,
                class: d,
                plain: false,
            });
            self.emit(Inst::FieldSet {
                obj,
                index: slot + k,
                src: t,
                class,
            });
        }
    }

    /// A `data` construction through the generated constructor (`init`,
    /// `Synth::DataInit`) with fields left out (`None` in `slots`, the
    /// arguments in the constructor's order), each of whose defaults may
    /// be evaluated at the call (`default_at_call`): the defaults are
    /// lowered at the call, in field order after the arguments, so that
    /// the construction has every field and is made inline, as one
    /// written in full is (`sroa`, the AOT's `alloc_data`), not through
    /// the runtime's binding (#921, #940, #971). Such a default runs no
    /// code of the program and names nothing, so its value is the one the
    /// constructor would make (a new array, hash or string each time, as
    /// the constructor's would be); it is the same node, typed alike (an
    /// integer literal for a `Float` field is a float, `[]` for an
    /// `Array[Symbol]` field an `Array[Symbol]`), read from the checker's
    /// tables for that node, which hold every unit's, whether its file
    /// was checked now or read back from the cache. Any other default (a
    /// constant, a call, an interpolation) leaves the call as it is:
    /// `None`, nothing lowered.
    fn fill_literal_defaults(
        &mut self,
        class: ClassId,
        init: MethodId,
        slots: Vec<Option<Reg>>,
    ) -> Option<Vec<Reg>> {
        let fields = &self.world.class(class).fields;
        let params = self.world.method(init).params.len();
        if slots.len() != params || params != fields.len() {
            return None;
        }
        let defaults: Vec<Option<&'a Expr>> = slots
            .iter()
            .zip(fields)
            .map(|(slot, f)| match slot {
                Some(_) => Some(None),
                None => f
                    .default
                    .as_deref()
                    .filter(|d| default_at_call(d))
                    .map(Some),
            })
            .collect::<Option<_>>()?;
        let mut args = Vec::with_capacity(params);
        for (slot, d) in slots.into_iter().zip(defaults) {
            args.push(match (slot, d) {
                (Some(r), _) => r,
                (None, Some(d)) => self.expr(d),
                (None, None) => unreachable!("a left-out field has a default"),
            });
        }
        Some(args)
    }

    /// A `data` construction by keywords (`Point.new(y: 2, x: 1)`, no
    /// `*` or `**`): its arguments in the constructor's order, the
    /// positional ones first and each keyword's value at its field's
    /// index, for `fill_literal_defaults` (#971). The values are already
    /// evaluated, in the order they are written (`args`); `None` for a
    /// name the constructor does not take, which the checker refuses.
    fn keyword_data_slots(
        &self,
        init: MethodId,
        call: &'a ast::Call,
        a: &Args,
    ) -> Option<Vec<Option<Reg>>> {
        let params = &self.world.method(init).params;
        let mut slots: Vec<Option<Reg>> = vec![None; params.len()];
        if a.pos.len() > params.len() {
            return None;
        }
        for (i, r) in a.pos.iter().enumerate() {
            slots[i] = Some(*r);
        }
        let names: Vec<&str> = call
            .args
            .iter()
            .filter_map(|x| match x {
                Arg::Keyword { name, .. } => Some(name.as_str()),
                _ => None,
            })
            .collect();
        if names.len() != a.kw.len() {
            return None;
        }
        for (name, (_, r)) in names.into_iter().zip(&a.kw) {
            let i = params.iter().position(|p| p.name == name)?;
            if slots[i].is_some() {
                return None;
            }
            slots[i] = Some(*r);
        }
        Some(slots)
    }

    /// The physical fields a data constructor of `class` takes, from
    /// the declared fields' values.
    fn flatten_args(&mut self, class: ClassId, args: Vec<Reg>) -> Vec<Reg> {
        let flats: Vec<Option<ClassId>> = match self.lw.layouts.get(class as usize) {
            Some(l)
                if l.ivars.len() == args.len() && l.ivars.iter().any(|iv| iv.flat.is_some()) =>
            {
                l.ivars.iter().map(|iv| iv.flat).collect()
            }
            _ => return args,
        };
        let mut out = Vec::new();
        for (r, flat) in args.into_iter().zip(flats) {
            match flat {
                None => out.push(r),
                Some(d) => {
                    for k in 0..self.flat_size(d) {
                        let t = self.reg();
                        self.emit(Inst::FieldGet {
                            dst: t,
                            obj: r,
                            index: k,
                            class: d,
                            plain: false,
                        });
                        out.push(t);
                    }
                }
            }
        }
        out
    }

    fn ivar_index(&self, node: u32, name: &str) -> u32 {
        if let Some(i) = self.out.ivar_fields.get(&node) {
            return *i as u32;
        }
        self.class_id
            .and_then(|c| self.world.field_index(c, name))
            .unwrap_or(0) as u32
    }

    // ----- calls -------------------------------------------------------------------------

    /// The arguments a `...` of node `id` stands for, as the checker
    /// decided (`Output::forwards`): the positional ones (`*rest`
    /// splatted), the keywords, `**opts`, and whether the method's block
    /// is passed on (the block the method was given).
    fn forwarded(&mut self, id: u32) -> ForwardedArgs {
        // (None where the checker reported the `...` as an error: code
        // with errors is lowered, never run, `Runner::bad_reach`.)
        let Some(f) = self.out.forwards.get(&id) else {
            return ForwardedArgs {
                items: Vec::new(),
                kw: Vec::new(),
                kw_splat: None,
                block: false,
            };
        };
        let mut items = Vec::new();
        let mut kw = Vec::new();
        let mut kw_splat = None;
        for (r, kind) in &f.args {
            let v = self.load_var(*r);
            match kind {
                Forward::Keyword(name) => {
                    let s = self.sym_const(name);
                    kw.push((s, v));
                }
                Forward::Rest => items.push(ArrayItem {
                    reg: v,
                    splat: true,
                }),
                Forward::KeywordRest => kw_splat = Some(v),
                Forward::Positional => items.push(ArrayItem {
                    reg: v,
                    splat: false,
                }),
            }
        }
        ForwardedArgs {
            items,
            kw,
            kw_splat,
            block: f.block,
        }
    }

    /// Positional arguments as a call takes them: one array when one of
    /// them is splatted.
    fn positional(&mut self, items: Vec<ArrayItem>) -> (Vec<Reg>, bool) {
        if items.iter().any(|i| i.splat) {
            let dst = self.reg();
            self.emit(Inst::MakeArray { dst, items });
            (vec![dst], true)
        } else {
            (items.into_iter().map(|i| i.reg).collect(), false)
        }
    }

    fn args(&mut self, args: &'a [Arg]) -> Args {
        // `f(...)`: what the method was given (`forwarded`).
        if let [Arg::Forward { id, .. }] = args {
            let ForwardedArgs {
                items,
                mut kw,
                kw_splat,
                block,
            } = self.forwarded(*id);
            // (`**opts` in its place among the keywords, as written.)
            if let Some(h) = kw_splat {
                let s = self.sym_const(quarz_ir::KW_SPLAT);
                kw.push((s, h));
            }
            let (pos, splat) = self.positional(items);
            let block = block.then(|| {
                let dst = self.reg();
                self.emit(Inst::BlockParam { dst });
                dst
            });
            return Args {
                pos,
                splat,
                kw,
                kw_splat: None,
                block,
                own_block: false,
            };
        }
        let has_splat = args.iter().any(|a| matches!(a, Arg::Splat(_)));
        let mut items = Vec::new();
        let mut kw = Vec::new();
        let mut block = None;
        for a in args {
            match a {
                Arg::Positional(e) => {
                    let r = self.expr(e);
                    items.push(ArrayItem {
                        reg: r,
                        splat: false,
                    });
                }
                Arg::Splat(e) => {
                    let r = self.expr(e);
                    items.push(ArrayItem {
                        reg: r,
                        splat: true,
                    });
                }
                Arg::Keyword { name, value, .. } => {
                    let v = self.expr(value);
                    let s = self.sym_const(name);
                    kw.push((s, v));
                }
                // In its place among the keywords: when one of them and an
                // entry name the same key, the later wins (docs/01 §9).
                Arg::DoubleSplat(e) => {
                    let h = self.expr(e);
                    let s = self.sym_const(quarz_ir::KW_SPLAT);
                    kw.push((s, h));
                }
                Arg::BlockPass(e) => {
                    block = Some(match &e.kind {
                        ExprKind::Symbol(name) => {
                            let pass = self.out.block_pass.get(&e.id);
                            let method = match pass {
                                _ if self.class_object_base(e.id).is_some() => {
                                    self.class_object_base(e.id)
                                }
                                Some(quarz_types::BlockPass::Symbol(_, m, _))
                                    if !self.out.varied_symbols.contains(&e.id) =>
                                {
                                    Some(*m)
                                }
                                _ => None,
                            };
                            let discard =
                                matches!(pass, Some(quarz_types::BlockPass::Symbol(_, _, true)));
                            // Found differently by the checks of a block: by
                            // the argument's class at run time.
                            let among = self.varied_table(e.id).unwrap_or_default();
                            let name = self.str_const(name);
                            let dst = self.reg();
                            self.emit(Inst::SymbolProc {
                                dst,
                                name,
                                method,
                                discard,
                                among,
                            });
                            // Where a shareable procedure is expected: one
                            // (`Closure::shareable`), #706.
                            self.share_proc(e.id, dst)
                        }
                        _ => self.expr(e),
                    });
                }
                // (Only ever the whole list, above.)
                Arg::Forward { .. } => unreachable!("`...` beside other arguments"),
            }
        }
        let (pos, splat) = if has_splat {
            let dst = self.reg();
            self.emit(Inst::MakeArray { dst, items });
            (vec![dst], true)
        } else {
            (items.into_iter().map(|i| i.reg).collect(), false)
        };
        let kw_splat = None;
        Args {
            pos,
            splat,
            kw,
            kw_splat,
            block,
            own_block: false,
        }
    }

    fn call(&mut self, e: &'a Expr, call: &'a ast::Call) -> Reg {
        // A call the checker refused (`Output::refused_calls`): never made,
        // and nothing of it lowered, its receiver, arguments and block
        // included (a block the checker may not have typed). Only a
        // compile-time run of the refused program reaches it (#1333).
        if self.out.refused_calls.contains(&e.id) {
            let dst = self.reg();
            self.emit(Inst::Call {
                dst,
                kind: CallKind::Refused(call.name.clone()),
                recv: None,
                args: Vec::new(),
                splat: false,
                kw: Vec::new(),
                kw_splat: None,
                block: None,
                own_block: false,
                moved: 0,
                kw_moved: 0,
                recv_classes: None,
                recv_class_objects: None,
                on_self: false,
            });
            return dst;
        }
        // (A call on a dead receiver, `recv_dead`, is never made: it and
        // what it holds are a dead context, `dead_send`. What follows an
        // argument typed `Nothing` is not lowered: `emit` stops at a dead
        // block.)
        if self.recv_dead(call.recv.as_ref(), call.safe_nav) {
            return self.in_dead(call.recv.as_ref(), |s| s.call_inner(e, call));
        }
        self.call_inner(e, call)
    }

    fn call_inner(&mut self, e: &'a Expr, call: &'a ast::Call) -> Reg {
        // `xs.map! { }` stores what `map` returns, whatever its shape.
        if self.out.bang_assign.contains(&e.id) {
            return self.bang_assign(e, call);
        }
        if let Some(shape) = iter::shape(e, call, self.out, self.world) {
            return self.inline_iter(e, call, shape);
        }
        if iter::exec_shape(e, call, self.out, self.world).is_some() {
            return self.inline_exec(e, call);
        }
        if self.is_builtin_nil_p(e, call) {
            // `x.nil?`, which no class redefines: a test of the value, not
            // a call (compiled code then answers it from what it knows).
            let src = match &call.recv {
                Some(x) => self.expr(x),
                None => self.self_reg(),
            };
            let dst = self.reg();
            self.emit(Inst::IsNil { dst, src });
            return dst;
        }
        if let Some(leaves) = self.concat_chain(e, call) {
            let parts: Vec<StrPiece> = leaves
                .into_iter()
                .map(|l| StrPiece::Val(self.expr(l)))
                .collect();
            let dst = self.reg();
            self.emit(Inst::Interpolate {
                dst,
                parts,
                into: None,
            });
            return dst;
        }
        if let Some(dst) = self.builder_append(e, call) {
            return dst;
        }
        let target = self.out.calls.get(&e.id);
        // `Foo.bar(...)`, a cog's public function: called as its own files
        // call it, the module no receiver (docs/10 §6).
        let explicit = call
            .recv
            .as_ref()
            .filter(|_| !self.cog_function_call(call, target));
        let recv = match explicit {
            // `Self.new(...)` in an instance method (docs/01 §9): built by
            // `self`'s class, as `new` in a class method by its receiver.
            Some(r)
                if matches!(&r.kind, ExprKind::Const(p) if p.names == ["Self"])
                    && self.out.self_new.contains(&e.id) =>
            {
                Some(self.class_of_self())
            }
            // (A class no class inherits from: built as written.)
            Some(r)
                if matches!(&r.kind, ExprKind::Const(p) if p.names == ["Self"])
                    && matches!(target, Some(CallTarget::Constructor { .. })) =>
            {
                None
            }
            Some(r) => Some(self.expr(r)),
            // A function an `extension Kernel` gives, called bare: on the
            // `Kernel` module, as `Kernel.name` (#885); nothing of the
            // caller's `self`.
            None if matches!(
                target,
                Some(CallTarget::Method { method }) if self.world.kernel_extension_function(*method)
            ) =>
            {
                let dst = self.reg();
                self.emit(Inst::ClassRef {
                    dst,
                    class: self.world.builtin.kernel,
                });
                Some(dst)
            }
            // An implicit-self call inside a block with a receiver that
            // goes to an enclosing `self`: read it from the frame keeping it.
            None if self.out.outer_self_calls.contains(&e.id) => {
                Some(self.load_var(self.out.var_refs[&e.span]))
            }
            // In an `instance_exec` block lowered in place, `self` is the
            // receiver's register, not the activation's `self`.
            None if self.self_override.is_some()
                && matches!(
                    self.out.calls.get(&e.id),
                    Some(
                        CallTarget::Method { .. } | CallTarget::ProcCall | CallTarget::InstanceExec
                    ) | None
                ) =>
            {
                Some(self.self_reg())
            }
            None => None,
        };
        // `recv&.name`: nil when the receiver is nil.
        let (res, nil_join) = if call.safe_nav {
            let recv = recv.unwrap();
            let res = self.reg();
            let is_nil = self.reg();
            self.emit(Inst::IsNil {
                dst: is_nil,
                src: recv,
            });
            let nil_b = self.new_block();
            let go = self.new_block();
            let join = self.new_block();
            self.term(Term::Branch {
                cond: is_nil,
                then: nil_b,
                els: go,
            });
            self.switch(nil_b);
            let n = self.nil();
            self.emit(Inst::Move { dst: res, src: n });
            self.term(Term::Jump(join));
            self.switch(go);
            (Some(res), Some(join))
        } else {
            (None, None)
        };
        let value = self.call_value(e, call, target, recv);
        // `a != b` as `!(a == b)` with an extension's `==` (docs/01 §3).
        let value = if self.out.ne_negated.get(&e.id) == Some(&true) {
            let dst = self.reg();
            self.emit(Inst::Not { dst, src: value });
            dst
        } else {
            value
        };
        match (res, nil_join) {
            (Some(res), Some(join)) => {
                self.emit(Inst::Move {
                    dst: res,
                    src: value,
                });
                self.term(Term::Jump(join));
                self.switch(join);
                res
            }
            _ => value,
        }
    }

    /// Whether the call `id` resolves to a native method, which may
    /// update its receiver in place when nothing else refers to it.
    /// Whether the call is to a native with an in-place variant: only
    /// the collections have them (an owned call to anything else, a
    /// number's `+` say, is a slower ordinary call).
    /// Whether the checks of call `id` (a block's, once per type of what
    /// it is given, or a union receiver's members) found different
    /// methods: the recorded one is the last check's.
    fn varies(&self, id: u32) -> bool {
        self.conflict_of(id)
            // (Checks that found overloads of one native, merged into one
            // entry, #1450: the entry's method is one of them.)
            || (self.record_for.is_none_or(|(r, _)| r != id)
                && self
                    .out
                    .union_methods
                    .get(&id)
                    .is_some_and(|ms| ms.iter().any(|m| *m != ms[0])))
            || self
                .table_of(id)
                .is_some_and(|t| t.iter().any(|(_, m)| *m != t[0].1))
    }

    /// Node `id`'s call table (`union_calls`), or the record it is
    /// lowered with (`record_for`).
    fn table_of(&self, id: u32) -> Option<&'a Vec<(quarz_types::Type, MethodId)>> {
        match self.record_for {
            Some((r, rec)) if r == id => rec.table.as_ref(),
            _ => self.out.union_calls.get(&id),
        }
    }

    fn conflict_of(&self, id: u32) -> bool {
        match self.record_for {
            Some((r, rec)) if r == id => rec.conflict,
            _ => self.out.union_conflicts.contains(&id),
        }
    }

    /// Whether the call's table (`table_of`) holds more than one method:
    /// the members of a union, or a block's checks, answer differently,
    /// so `emit_call` tests the receiver's class and no shortcut for one
    /// method is taken (#1333: never a call by name).
    fn several_methods(&self, id: u32) -> bool {
        self.table_of(id)
            .is_some_and(|t| t.iter().any(|(_, m)| *m != t[0].1))
    }

    /// The type the checker gave node `id`, unless its checks gave it
    /// different ones (`Output::varied_types`).
    /// Whether the checker typed read node `id` (an `xs[i]`, a variable's
    /// or a field's read) so that releasing its value cannot be observed
    /// (`Output::plain_reads`), on every check (`varied_types`).
    fn plain_read(&self, id: u32) -> bool {
        self.out.plain_reads.contains(&id) && !self.out.varied_types.contains(&id)
    }

    fn node_type(&self, id: u32) -> Option<&quarz_types::Type> {
        if self.out.varied_types.contains(&id) {
            return None;
        }
        self.out.node_types.get(&id)
    }

    fn is_owned_native(&self, id: &u32) -> bool {
        let Some(CallTarget::Method { method }) = self.out.calls.get(id) else {
            return false;
        };
        // (Members of a union with different methods: dispatched.)
        if self.several_methods(*id) || self.varies(*id) {
            return false;
        }
        let m = self.world.method(*method);
        let b = &self.world.builtin;
        m.is_native && [b.array, b.hash, b.set].contains(&m.owner)
    }

    /// Whether native `method` may update the value in place
    /// (`Inst::OwnedCall`), `recv` being the expression read from the
    /// place, `args` the call's arguments, `in_reg` whether the place is a
    /// plain register. The value is taken out of its place while the
    /// native runs, which leaves the place nil (#927): a plain register no
    /// code of the program can read meanwhile may always be; a field or a
    /// captured local (`VarLoc::Frame`, captured by a block before or
    /// after) only when the native runs no code of the program
    /// (`World::owned_native`, asked with the receiver's and the
    /// arguments' types). A call with a block is never owned (the
    /// callers' `block.is_none()`). A release in the native only queues an
    /// element's `deinitialize`, which runs after the result is stored
    /// back. The other producer of `OwnedCall`,
    /// `quarz_ir::live::own_dying_receivers`, owns only a receiver in a
    /// register read for the last time: no other code can read it, so it
    /// needs no such check.
    fn owned_in_place(
        &self,
        method: MethodId,
        recv: &Expr,
        args: &[ast::Arg],
        in_reg: bool,
    ) -> bool {
        if !self.world.method(method).is_native {
            return false;
        }
        if in_reg {
            return true;
        }
        let arg_types: Vec<Option<&Type>> = args
            .iter()
            .map(|a| match a {
                ast::Arg::Positional(e) => self.node_type(e.id),
                _ => None,
            })
            .collect();
        self.node_type(recv.id)
            .is_some_and(|t| self.world.owned_native(method, t, &arg_types))
    }

    /// `x.foo!(args)` as `x = x.foo(args)` (the checker resolved `foo`):
    /// an in-place update for a native, a call and a store otherwise.
    fn bang_assign(&mut self, e: &'a Expr, call: &'a ast::Call) -> Reg {
        let recv = call.recv.as_ref().unwrap();
        let Some(CallTarget::Method { method }) = self.out.calls.get(&e.id) else {
            return self.nil();
        };
        let method = *method;
        // A chain `x.foo!.bar!`: the inner call has stored into the place
        // already; this one uses its value and stores again.
        let mut root = recv;
        while let ExprKind::Call(inner) = &root.kind {
            if !self.out.bang_assign.contains(&root.id) {
                break;
            }
            match inner.recv.as_ref() {
                Some(r) => root = r,
                None => break,
            }
        }
        let chained = !std::ptr::eq(root, recv);
        let mut a = self.args(&call.args);
        if let Some(b) = &call.block {
            let func = self.block_function(b, e.id, false);
            let destructure = self.out.block_destructure.get(&e.id).map(|n| *n as u32);
            let dst = self.reg();
            self.emit(Inst::MakeBlock {
                dst,
                func,
                destructure,
                is_lambda: false,
            });
            a.block = Some(self.block_value(e.id, b, dst));
            a.own_block = true;
        }
        let simple = a.block.is_none() && !a.splat && a.kw_splat.is_none();
        // The members of a union receiver have different methods: the call
        // is dispatched by its table (`emit_call`), and not made in place.
        let several = self.several_methods(e.id);
        let kind = CallKind::Method(method);
        let owned = simple
            && self.world.method(method).is_native
            && !chained
            && !several
            && !self.varies(e.id);
        match &root.kind {
            ExprKind::Local(_) => {
                let r = self.var_ref(root.span);
                let loc = r.filter(|_| owned).map(|r| self.var_loc(r));
                if let Some(loc) = loc.filter(|loc| {
                    self.owned_in_place(method, root, &call.args, matches!(loc, VarLoc::Reg(_)))
                }) {
                    let dst = self.reg();
                    self.emit(Inst::OwnedCall {
                        dst,
                        method,
                        recv: loc,
                        args: a.pos,
                        kw: a.kw,
                        unused: false,
                        moved: 0,
                        kw_moved: 0,
                    });
                    return dst;
                }
                let recv_reg = if chained {
                    self.expr(recv)
                } else {
                    match r {
                        Some(r) => self.load_var(r),
                        None => self.nil(),
                    }
                };
                let dst = self.reg();
                self.emit_call(
                    e.id,
                    Inst::Call {
                        dst,
                        kind: kind.clone(),
                        recv: Some(recv_reg),
                        args: a.pos,
                        splat: a.splat,
                        kw: a.kw,
                        kw_splat: a.kw_splat,
                        block: a.block,
                        own_block: a.own_block,
                        moved: 0,
                        kw_moved: 0,
                        recv_classes: None,
                        recv_class_objects: None,
                        on_self: false,
                    },
                );
                if let Some(r) = r {
                    self.store_var(r, dst);
                }
                dst
            }
            ExprKind::IVar(name) => {
                let index = self.ivar_index(root.id, name);
                let class = self.class_id.unwrap_or(u32::MAX);
                let (slot, flat) = self.ivar_layout(class, index);
                if owned && flat.is_none() && self.owned_in_place(method, root, &call.args, false) {
                    let obj = self.self_reg();
                    let dst = self.reg();
                    self.emit(Inst::OwnedCall {
                        dst,
                        method,
                        recv: VarLoc::Field { obj, index: slot },
                        args: a.pos,
                        kw: a.kw,
                        unused: false,
                        moved: 0,
                        kw_moved: 0,
                    });
                    return dst;
                }
                let recv_reg = if chained {
                    self.expr(recv)
                } else {
                    let obj = self.self_reg();
                    self.field_get(obj, class, index)
                };
                let dst = self.reg();
                self.emit_call(
                    e.id,
                    Inst::Call {
                        dst,
                        kind: kind.clone(),
                        recv: Some(recv_reg),
                        args: a.pos,
                        splat: a.splat,
                        kw: a.kw,
                        kw_splat: a.kw_splat,
                        block: a.block,
                        own_block: a.own_block,
                        moved: 0,
                        kw_moved: 0,
                        recv_classes: None,
                        recv_class_objects: None,
                        on_self: false,
                    },
                );
                let obj = self.self_reg();
                self.field_set(obj, class, index, dst);
                dst
            }
            _ => self.nil(),
        }
    }

    /// Emit a call; one on a union receiver whose members answer with
    /// different methods (`Output::union_calls`) tests the receiver's type
    /// for each member and calls its method: an extension's, active where
    /// the call is, would not be found by name at run time, nor through
    /// a common ancestor's method.
    fn emit_call(&mut self, id: u32, inst: Inst) {
        let base = self.class_object_base(id);
        let conflict = self.conflict_of(id);
        // (No accepted call has checks that disagree: the checker gives it a
        // table, or one entry for overloads of one native, or refuses it,
        // #1450. `union_conflicts` is written for a call only where that
        // refusal is reported.)
        let table = self.table_of(id).cloned();
        // (#1576: a conversion the checker found on a local whose builder
        // never leaves it; where it lands, if as one call on that register.)
        // The receiver is a copy of the local (`load_var`'s `Move`): the
        // local's own register is what must not be read again; one a block
        // captures (a frame slot, `FrameGet`) is never a site.
        let site = match (&inst, self.out.drain_sites.get(&id)) {
            (Inst::Call { recv: Some(r), .. }, Some(site)) if !self.dead => {
                let insts = &self.func.blocks[self.cur as usize].insts;
                let var = insts.iter().rev().find_map(|i| match i {
                    Inst::Move { dst, src } if dst == r => Some(Some(*src)),
                    i if i.defs().contains(r) => Some(None),
                    _ => None,
                });
                var.flatten()
                    .map(|v| (self.cur, insts.len(), *r, v, site.span))
            }
            _ => None,
        };
        self.emit_call_by(base, conflict, table, inst);
        if let Some((b, i, r, v, span)) = site {
            let landed = self
                .func
                .blocks
                .get(b as usize)
                .and_then(|blk| blk.insts.get(i));
            if matches!(landed, Some(Inst::Call { recv: Some(x), .. }) if *x == r) {
                self.drain_calls.push((b, i, v, span));
            }
        }
    }

    /// `emit_call` with the node's record given: the common class method
    /// of class objects, whether the checks conflict, and the table.
    fn emit_call_by(
        &mut self,
        base: Option<MethodId>,
        conflict: bool,
        table: Option<Vec<(Type, MethodId)>>,
        mut inst: Inst,
    ) {
        // (Only this call's: the next call sets its own.)
        let member_kw = std::mem::take(&mut self.member_kw);
        // An implicit call (`foo` in a block given to a union receiver,
        // checked once per member's receiver) whose checks found different
        // methods: on `self`, tested as any receiver is. (Not a function,
        // `Kernel`'s or a top-level `def`, which has no receiver.)
        if let Inst::Call {
            kind: CallKind::Method(m),
            recv: recv @ None,
            ..
        } = &mut inst
        {
            let several = table
                .as_ref()
                .is_some_and(|t| t.iter().any(|(_, m)| *m != t[0].1));
            let function = self.world.takes_no_self(*m);
            if (base.is_some() || conflict || several) && !function {
                *recv = Some(self.self_reg());
            }
        }
        let name = match &inst {
            Inst::Call {
                kind: CallKind::Missing(n),
                recv: Some(_),
                ..
            } => n.clone(),
            Inst::Call {
                kind: CallKind::Method(m),
                recv: Some(_),
                ..
            } => self.world.method(*m).name.clone(),
            _ => {
                self.emit(inst);
                return;
            }
        };
        // Class objects whose class methods override one: a call of it,
        // dispatched on the receiver's class.
        if let Some(base) = base {
            if let Inst::Call { kind, .. } = &mut inst {
                *kind = CallKind::Method(base);
            }
            self.emit(inst);
            return;
        }
        // (A call whose checks disagree is refused by the checker, #1450:
        // no accepted program has one. A refused one is lowered only for a
        // compile-time run of a program with errors held aside, which runs
        // no code that reaches it (`static_run`: "did not run: it may
        // reach ..., which has errors"): the instruction stays as the
        // checks left it, never run.)
        let Some(table) = table else {
            self.emit(inst);
            return;
        };
        // One method whatever the type: called as the checker resolved it.
        let mut methods: Vec<MethodId> = table.iter().map(|(_, m)| *m).collect();
        methods.sort_unstable();
        methods.dedup();
        if let [only] = methods[..] {
            if let Inst::Call { kind, .. } = &mut inst {
                *kind = CallKind::Method(only);
            }
            self.emit(inst);
            return;
        }
        let Inst::Call {
            recv: Some(recv), ..
        } = &inst
        else {
            unreachable!()
        };
        let recv = *recv;
        let join = self.new_block();
        for (ty, method) in table.iter() {
            let mut call = inst.clone();
            if let Inst::Call { kind, kw, .. } = &mut call {
                *kind = CallKind::Method(*method);
                if let Some((_, extra)) = member_kw.iter().find(|(m, _)| m == method) {
                    kw.extend(extra.iter().copied());
                }
            }
            let test = self.reg();
            self.emit(Inst::IsA {
                dst: test,
                src: recv,
                ty: self.dispatch_type(ty),
            });
            let (yes, no) = (self.new_block(), self.new_block());
            self.term(Term::Branch {
                cond: test,
                then: yes,
                els: no,
            });
            self.switch(yes);
            self.emit(call);
            self.term(Term::Jump(join));
            self.switch(no);
        }
        // A value of a class no check saw here: not called by name, which
        // could find an overload of other types (docs/05 §9).
        self.unchecked_receiver(recv, &name);
        self.switch(join);
    }

    /// A call of `Meta.__static_enter` or `__static_leave`, which bracket a
    /// `static(...)` run inside a compile-time run (docs/14 §8).
    fn meta_static_scope(&mut self, name: &str) {
        let Some(meta) = self
            .world
            .classes
            .iter()
            .find(|c| c.name == "Meta")
            .map(|c| c.id)
        else {
            return;
        };
        let Some(&mid) = self
            .world
            .class(meta)
            .singleton_methods
            .get(name)
            .and_then(|ids| ids.first())
        else {
            return;
        };
        let recv = self.reg();
        self.emit(Inst::ClassRef {
            dst: recv,
            class: meta,
        });
        let dst = self.reg();
        self.emit(Inst::Call {
            dst,
            kind: CallKind::Method(mid),
            recv: Some(recv),
            args: Vec::new(),
            splat: false,
            kw: Vec::new(),
            kw_splat: None,
            block: None,
            own_block: false,
            moved: 0,
            kw_moved: 0,
            recv_classes: None,
            recv_class_objects: None,
            on_self: false,
        });
    }

    /// A receiver of a class none of the checks of a call (or `.:name`,
    /// `&:name`) saw: a TypeError, where a lookup by name could find a
    /// method of other types. Ends the block: the call's result is written
    /// by no path through here, so the join does not follow it (#2338).
    fn unchecked_receiver(&mut self, recv: Reg, name: &str) {
        let dst = self.reg();
        self.emit(Inst::As {
            dst,
            src: recv,
            ty: RtType::Nothing,
            optional: false,
            name: format!("a receiver `{name}` was checked for"),
        });
        self.term(Term::Unreachable);
    }

    /// For node `id`'s table on class objects whose class methods override
    /// one (`World::class_object_base`): that one, to call (or name) it.
    fn class_object_base(&self, id: u32) -> Option<MethodId> {
        if self.conflict_of(id) {
            return None;
        }
        self.world.class_object_base(self.table_of(id)?)
    }

    /// The methods the checks of node `id` found by the receiver's type
    /// (`Output::union_calls`), when they differ: each with the run-time
    /// test of its type, subclasses first.
    fn varied_table(&self, id: u32) -> Option<Vec<(RtType, MethodId)>> {
        if self.out.union_conflicts.contains(&id) || self.class_object_base(id).is_some() {
            return None;
        }
        let table = self.out.union_calls.get(&id)?;
        if table.iter().all(|(_, m)| *m == table[0].1) {
            return None;
        }
        Some(
            table
                .iter()
                .map(|(t, m)| (self.dispatch_type(t), *m))
                .collect(),
        )
    }

    /// The run-time test of a member of a union a call dispatches on: as
    /// `rt_type`, but a `Meta::ClassDef` (`self` in a `static def`) is a
    /// class value at run time, the class whose body runs the statement
    /// (#403).
    /// A class value is tested for its class (`Type[Runner]`: `Runner` or
    /// a subclass; `Meta::ClassDef[Base]`: `Base` or a subclass), so that
    /// such members apart are told apart.
    fn dispatch_type(&self, t: &Type) -> RtType {
        let b = &self.world.builtin;
        match t {
            Type::Class(c, args) if *c == b.meta_classdef => match args.first() {
                Some(Type::Class(of, _)) if *of != b.object => RtType::ClassOf(*of),
                _ => RtType::ClassObject,
            },
            Type::ClassObject(of, _) if *of != b.object => RtType::ClassOf(*of),
            // (By the class the checker's record keys the entry by, as a
            // run-time class test sees it: a tuple is its `Array`, never
            // tested by its length, #1398. Every value of the entry's class
            // goes to the entry, which #1344's rule reads its narrowing
            // from.)
            t => rt_type(&self.world.runtime_reading(t)),
        }
    }

    /// Whether `call` is `Object#nil?` (no arguments, no block, no `&.`):
    /// no class or extension may define its own (declare.rs), so it is a
    /// test of the value whatever the receiver's type.
    fn is_builtin_nil_p(&self, e: &Expr, call: &ast::Call) -> bool {
        if call.name != "nil?" || !call.args.is_empty() || call.block.is_some() || call.safe_nav {
            return false;
        }
        let Some(CallTarget::Method { method }) = self.out.calls.get(&e.id) else {
            return false;
        };
        let m = self.world.method(*method);
        m.is_native && m.owner == self.world.builtin.object
    }

    /// `recv.instance_exec(args) { ... }` with a literal block: the body
    /// in this function, `self` being the receiver's register (its class
    /// known from the receiver's static type), `break`/`next` jumping to
    /// the join with the call's value.
    ///
    /// A receiver whose release may be observed (the checker's answer,
    /// `RECEIVER_SLOT`) belongs to the pass, as it would to the block's
    /// activation (docs/03 §4, #1978): a variable of the pass holds it,
    /// released after the block's own and its parameters at every end of
    /// the pass. Not `self`, which the method holds throughout. A variable
    /// is held too, as the block may assign it. A receiver the checker
    /// does not mark (an array of integers, say) is not held: holding it
    /// would make the block's in-place update of it a copy.
    fn inline_exec(&mut self, e: &'a Expr, call: &'a ast::Call) -> Reg {
        let call_from = self.func.nregs;
        let block = call.block.as_ref().unwrap();
        let recv = match &call.recv {
            Some(r) => self.expr(r),
            None => self.self_reg(),
        };
        let recv_class = match &call.recv {
            Some(r) => match self.node_type(r.id) {
                Some(Type::Class(id, _)) => Some(*id),
                // A `Self` (`self`, `k = self`): the method's own object,
                // of its class (#1966), whatever blocks with a receiver
                // are around; none in a module's method, whose `Self`
                // has no fields the block could read.
                Some(Type::Param(p)) if *p == quarz_types::declare::SELF_PARAM => self
                    .method
                    .map(|m| self.world.method(m).owner)
                    .filter(|c| self.world.class(*c).kind != quarz_types::ClassKind::Module),
                _ => None,
            },
            None => self.class_id,
        };
        let args: Vec<Reg> = call
            .args
            .iter()
            .map(|a| match a {
                Arg::Positional(x) => self.expr(x),
                _ => unreachable!(),
            })
            .collect();
        let result = self.nil();
        let join = self.new_block();
        // The body's registers start as nil (it may run again in a loop).
        let clear_from = self.func.nregs;
        let clear_at = (self.cur, self.func.blocks[self.cur as usize].insts.len());
        self.emit(Inst::ClearRegs {
            from: clear_from,
            to: clear_from,
        });
        let held = (call.recv.as_ref())
            .is_some_and(|r| {
                r.kind != ast::ExprKind::SelfRef
                    && (self.out.lexical_slots)
                        .contains(&(SelfOwner::Block(e.id), quarz_types::check::RECEIVER_SLOT))
            })
            .then(|| self.reg());
        let saved_override = self.self_override.replace(held.unwrap_or(recv));
        let saved_class = self.class_id;
        self.class_id = recv_class;
        let regions = self.handlers.len();
        let cleanup = self.open_pass();
        if cleanup.is_some() {
            let entry = self.new_block();
            self.term(Term::Jump(entry));
            self.switch(entry);
        }
        let level = InlineLevel::new(
            SelfOwner::Block(e.id),
            self.loops.len(),
            self.retry_targets.len(),
            regions,
            (saved_override, saved_class),
            call_from,
            clear_from,
        );
        self.inline.push(level);
        for pi in 0..block.params.list.len() {
            let src = match args.get(pi) {
                Some(r) => *r,
                None => self.nil(),
            };
            self.store_var(
                VarRef {
                    depth: 0,
                    slot: pi as u32,
                },
                src,
            );
        }
        if let Some(held) = held {
            self.emit(Inst::Move {
                dst: held,
                src: recv,
            });
        }
        let l = self.inline.last_mut().expect("the inline level");
        // (With the parameters, after them: the last to go.)
        l.lexical.extend(held);
        l.nparams = l.lexical.len();
        self.keep_self(SelfOwner::Block(e.id));
        self.declare_pass_vars(&block.body);
        self.loops.push(LoopCtx {
            next: join,
            exit: join,
            result,
            depth: regions,
            next_value: Some(result),
            break_from: self.inline.len(),
            next_from: self.inline.len(),
            broken: false,
            nexted: false,
        });
        let v = self.body(&block.body);
        let left = self.loops.pop().is_some_and(|l| l.broken || l.nexted);
        self.emit(Inst::Move {
            dst: result,
            src: v,
        });
        self.term(Term::Jump(join));
        let level = self.inline.pop().expect("the inline level");
        let cleanup = cleanup.map(|b| (b, self.reg()));
        self.self_override = saved_override;
        self.class_id = saved_class;
        let clear_to = self.func.nregs;
        if let Inst::ClearRegs { to, .. } =
            &mut self.func.blocks[clear_at.0 as usize].insts[clear_at.1]
        {
            *to = clear_to;
        }
        self.close_pass(cleanup, &level, clear_to);
        self.switch(join);
        self.pass_joined(left);
        self.release_inline(level);
        result
    }

    /// The `Int` operator method `op` (for a typed `BinOp`).
    /// `Int`'s method for operator `op` on an `Int` operand (`==`/`!=`
    /// take any object): what a `BinOp` the lowering makes on `Int`s itself
    /// (a range loop's counter, a pattern's length) calls when its inline
    /// path does not apply, by id (#1333). The prelude declares every one.
    fn int_op(&self, op: FastOp) -> MethodId {
        let name = op.name();
        let int = self.world.builtin.int;
        let object = self.world.builtin.object;
        self.world
            .methods
            .iter()
            .find(|m| {
                m.owner == int
                    && m.name == name
                    && !m.singleton
                    && m.params.len() == 1
                    && matches!(&m.params[0].ty, Type::Class(c, a) if (*c == int || *c == object) && a.is_empty())
            })
            .map(|m| m.id)
            .unwrap_or_else(|| panic!("internal error: the prelude has no `Int#{name}(Int)`"))
    }

    /// Whether the checker types `e` an array whose elements are all
    /// objects (`World::instances_are_objects`).
    fn elems_are_objects(&self, e: &Expr) -> bool {
        match self.node_type(e.id) {
            Some(quarz_types::Type::Class(c, args)) if *c == self.world.builtin.array => {
                matches!(args.first(), Some(quarz_types::Type::Class(elem, _))
                    if self.world.instances_are_objects(*elem))
            }
            _ => false,
        }
    }

    /// Whether releasing an element that the iteration `e` gives `block`
    /// cannot be observed: what the checker found of the parameter that
    /// takes it (`Output::lexical_slots`, `World::release_observable` on
    /// every check). Without such a parameter, or with more than the
    /// iteration gives values (one of them would hold a part of the
    /// element), `false`: not known here.
    fn elem_plain(&self, e: &Expr, block: Option<&ast::Block>, kind: Kind) -> bool {
        let (at, given) = match kind {
            Kind::Reduce => (1, 2),
            Kind::EachWithIndex => (0, 2),
            _ => (0, 1),
        };
        let owner = SelfOwner::Block(e.id);
        block.is_some_and(|b| (at + 1..=given).contains(&b.params.list.len()))
            && !self.out.lexical_slots.contains(&(owner, at as u32))
    }

    /// Whether the checker types `e` `Array[Int]` (`Some(false)`) or
    /// `Array[Float]` (`Some(true)`).
    fn words_of(&self, e: &Expr) -> Option<bool> {
        let bi = &self.world.builtin;
        match self.node_type(e.id) {
            Some(quarz_types::Type::Class(c, args)) if *c == bi.array => match args.first() {
                Some(quarz_types::Type::Class(x, a)) if *x == bi.int && a.is_empty() => Some(false),
                Some(quarz_types::Type::Class(x, a)) if *x == bi.float && a.is_empty() => {
                    Some(true)
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// `Bytes#[](index: Int)`, the native `BytesIndex` calls for what it
    /// does not read in place.
    fn bytes_index_method(&self) -> MethodId {
        self.bytes_method("[]", 1)
    }

    /// The prelude's `Bytes#name` taking `params` parameters, an `Int`
    /// each (`each_byte`'s loop, #972).
    fn bytes_method(&self, name: &str, params: usize) -> MethodId {
        let bi = &self.world.builtin;
        self.world
            .class(bi.bytes)
            .methods
            .get(name)
            .and_then(|ids| {
                ids.iter().copied().find(|&m| {
                    let ps = &self.world.method(m).params;
                    ps.len() == params
                        && ps.iter().all(|p| matches!(&p.ty, quarz_types::Type::Class(c, a) if *c == bi.int && a.is_empty()))
                })
            })
            .unwrap_or_else(|| panic!("Bytes#{name}"))
    }

    /// `n.times { }`, `xs.each { }`, `(lo..hi).map { }` and the other
    /// shapes of `iter`: a counted loop in this function, with the block
    /// body lowered in place (`break` and `next` become jumps).
    fn inline_iter(&mut self, e: &'a Expr, call: &'a ast::Call, shape: Shape) -> Reg {
        let call_from = self.func.nregs;
        let block = call.block.as_ref();
        let kind = shape.kind;
        // The receiver (or the range's bounds), then the arguments.
        let mut lo = None;
        let mut hi = None;
        let mut arr = None;
        let mut exclusive = false;
        match shape.source {
            Some(Source::Range) => {
                let ExprKind::Range {
                    lo: l,
                    hi: h,
                    exclusive: ex,
                } = &call.recv.as_ref().unwrap().kind
                else {
                    unreachable!()
                };
                lo = Some(self.expr(l.as_ref().unwrap()));
                hi = Some(self.expr(h.as_ref().unwrap()));
                exclusive = *ex;
            }
            Some(Source::Array | Source::Bytes) => {
                arr = Some(self.expr(call.recv.as_ref().unwrap()))
            }
            None => {
                let r = match &call.recv {
                    Some(x) => self.expr(x),
                    None => self.self_reg(),
                };
                if kind == Kind::Times {
                    hi = Some(r);
                    exclusive = true;
                } else {
                    lo = Some(r);
                }
            }
        }
        let args: Vec<Reg> = call
            .args
            .iter()
            .filter_map(|a| match a {
                Arg::Positional(x) => Some(self.expr(x)),
                // `&:name` (see `Shape::symbol`).
                Arg::BlockPass(_) => None,
                _ => unreachable!(),
            })
            .collect();
        if kind == Kind::Upto {
            hi = Some(args[0]);
        }
        if let (Some(a), Some(Source::Bytes)) = (arr, shape.source) {
            // A `Bytes`'s size, once: the value is immutable. (`Len` is
            // an array's: compiled code takes its operand for one after.)
            let len = self.reg();
            let size = self.bytes_method("size", 0);
            self.emit(Inst::Call {
                dst: len,
                kind: CallKind::Method(size),
                recv: Some(a),
                args: Vec::new(),
                splat: false,
                kw: Vec::new(),
                kw_splat: None,
                block: None,
                own_block: false,
                moved: 0,
                kw_moved: 0,
                recv_classes: None,
                recv_class_objects: None,
                on_self: false,
            });
            hi = Some(len);
            exclusive = true;
        } else if let Some(a) = arr {
            let len = self.reg();
            self.emit(Inst::Len { dst: len, src: a });
            hi = Some(len);
            exclusive = true;
            // An `Array[Int]` or `Array[Float]`: its elements as words,
            // read with no check in the loop.
            if let Some(float) = shape.words {
                let w = self.reg();
                self.emit(Inst::ArrayWords {
                    dst: w,
                    arr: a,
                    float,
                });
                arr = Some(w);
            }
        }
        let lo = match lo {
            Some(r) => r,
            None => self.load_const(Constant::Int(0)),
        };
        let hi = hi.unwrap();
        // The counter, the call's result, the block's value per
        // iteration, and the accumulator or the array being built.
        let i = self.reg();
        self.emit(Inst::Move { dst: i, src: lo });
        let result = self.nil();
        let acc = match kind {
            Kind::Reduce => {
                let r = self.reg();
                self.emit(Inst::Move {
                    dst: r,
                    src: args[0],
                });
                Some(r)
            }
            Kind::Count => {
                let r = self.reg();
                let zero = self.load_const(Constant::Int(0));
                self.emit(Inst::Move { dst: r, src: zero });
                Some(r)
            }
            _ => None,
        };
        // The array built, storing words when it is an `Array[Int]` or
        // `Array[Float]` (`map` makes as many elements as an array has).
        let out_words = match kind {
            Kind::Map => self.words_of(e),
            Kind::Select | Kind::Reject => match shape.source {
                Some(Source::Array) => shape.words,
                Some(Source::Range) => Some(false),
                Some(Source::Bytes) | None => None,
            },
            _ => None,
        };
        let out = matches!(kind, Kind::Map | Kind::Select | Kind::Reject).then(|| {
            let r = self.reg();
            match out_words {
                Some(float) => {
                    let capacity = match (kind, arr) {
                        (Kind::Map, Some(_)) => hi,
                        _ => self.load_const(Constant::Int(0)),
                    };
                    self.emit(Inst::ArrayNewWords {
                        dst: r,
                        capacity,
                        float,
                    });
                }
                None => self.emit(Inst::MakeArray {
                    dst: r,
                    items: Vec::new(),
                }),
            }
            r
        });
        let push = |arr: Reg, src: Reg| match out_words {
            Some(float) => Inst::ArrayPushWord { arr, src, float },
            None => Inst::ArrayPush { arr, src },
        };
        let cond_b = self.new_block();
        let body_b = self.new_block();
        let next_b = self.new_block();
        let done_b = self.new_block();
        let exit_b = self.new_block();
        let regions = self.handlers.len();
        let cleanup = self.open_pass();
        // (`body_b` is the one block of the pass made before its region is
        // open: the blocks keep the order they have in a function with no
        // handler, by which `regshare` numbers the registers.)
        self.func.blocks[body_b as usize].handler = self.handlers.last().unwrap().handler;
        // The register an array's counted elements are read into, which
        // the loop holds from one pass to the next and clears where it is
        // left (`InlineLevel::elem`).
        let counted_elem =
            (arr.is_some() && shape.words.is_none() && shape.source != Some(Source::Bytes))
                .then(|| self.reg());
        self.term(Term::Jump(cond_b));
        self.switch(cond_b);
        let c = self.reg();
        let op = if exclusive { FastOp::Lt } else { FastOp::Le };
        let method = self.int_op(op);
        self.emit(Inst::BinOp {
            dst: c,
            op,
            lhs: i,
            rhs: hi,
            method,
        });
        self.term(Term::Branch {
            cond: c,
            then: body_b,
            els: done_b,
        });
        self.switch(body_b);
        let elem = match (arr, shape.words) {
            // A byte, read in place (`BytesIndex`; `i` is in range).
            (Some(a), _) if shape.source == Some(Source::Bytes) => {
                let x = self.reg();
                let method = self.bytes_index_method();
                self.emit(Inst::BytesIndex {
                    dst: x,
                    bytes: a,
                    index: i,
                    method,
                });
                x
            }
            (Some(a), Some(float)) => {
                let x = self.reg();
                self.emit(Inst::ArrayGetWord {
                    dst: x,
                    arr: a,
                    index: i,
                    float,
                });
                x
            }
            (Some(a), None) => {
                let x = counted_elem.expect("the element's register");
                let objects = call
                    .recv
                    .as_ref()
                    .is_some_and(|r| self.elems_are_objects(r));
                let plain = self.elem_plain(e, block, kind);
                self.emit(Inst::ArrayGetReg {
                    dst: x,
                    arr: a,
                    index: i,
                    borrow: false,
                    objects,
                    plain,
                });
                x
            }
            (None, _) => i,
        };
        // A range's index counts from 0, not from its start.
        let index = match (kind, shape.source) {
            (Kind::EachWithIndex, Some(Source::Range)) => {
                let k = self.reg();
                let sub = self.int_op(FastOp::Sub);
                self.emit(Inst::BinOp {
                    dst: k,
                    op: FastOp::Sub,
                    lhs: i,
                    rhs: lo,
                    method: sub,
                });
                k
            }
            _ => i,
        };
        // Every register the body uses (its variables, its temporaries
        // and its value) starts each iteration as nil, which also
        // releases what the previous iteration left: `acc = acc.push(x)`
        // then finds `acc` unshared and pushes in place. The range is
        // known once the body is lowered.
        let clear_from = self.func.nregs;
        let clear_at = (self.cur, self.func.blocks[self.cur as usize].insts.len());
        self.emit(Inst::ClearRegs {
            from: clear_from,
            to: clear_from,
        });
        let val = self.reg();
        let yielded: Vec<Reg> = match kind {
            Kind::EachWithIndex => vec![elem, index],
            Kind::Reduce => vec![acc.unwrap(), elem],
            _ => vec![elem],
        };
        let level = InlineLevel::new(
            SelfOwner::Block(e.id),
            self.loops.len(),
            self.retry_targets.len(),
            regions,
            (self.self_override, self.class_id),
            call_from,
            clear_from,
        );
        self.inline.push(level);
        let nparams = block.map_or(0, |b| b.params.list.len());
        for pi in 0..nparams {
            let src = match yielded.get(pi) {
                Some(r) => *r,
                None => self.nil(),
            };
            self.store_var(
                VarRef {
                    depth: 0,
                    slot: pi as u32,
                },
                src,
            );
        }
        // A block with a receiver in the body calls methods of the
        // enclosing `self`, which the block keeps, as in a block
        // lowered in place by `yield`.
        let l = self.inline.last_mut().expect("the inline level");
        l.nparams = l.lexical.len();
        // (A range's element is its index; a byte or a word is not
        // counted, and has no register to clear.)
        let held: Vec<Reg> = arr.into_iter().collect();
        l.held = held.clone();
        l.elem = counted_elem;
        l.built = out;
        self.keep_self(SelfOwner::Block(e.id));
        if let Some(block) = block {
            self.declare_pass_vars(&block.body);
        }
        // `break` leaves through a block that clears the registers the
        // body used, as the loop's end does.
        let break_b = self.new_block();
        self.loops.push(LoopCtx {
            next: next_b,
            exit: break_b,
            result,
            depth: regions,
            next_value: Some(val),
            break_from: self.inline.len() - 1,
            next_from: self.inline.len(),
            broken: false,
            nexted: false,
        });
        let v = match (block, shape.symbol) {
            (Some(block), _) => self.body(&block.body),
            // `&:name`: the method called on the element.
            (None, Some(m)) => {
                let d = self.reg();
                self.emit(Inst::Call {
                    dst: d,
                    kind: CallKind::Method(m),
                    recv: Some(elem),
                    args: Vec::new(),
                    splat: false,
                    kw: Vec::new(),
                    kw_splat: None,
                    block: None,
                    own_block: false,
                    moved: 0,
                    kw_moved: 0,
                    recv_classes: None,
                    recv_class_objects: None,
                    on_self: false,
                });
                d
            }
            (None, None) => unreachable!("an inlined iteration without a block"),
        };
        let (broken, nexted) = (self.loops.pop()).map_or((false, false), |l| (l.broken, l.nexted));
        self.emit(Inst::Move { dst: val, src: v });
        self.term(Term::Jump(next_b));
        let level = self.inline.pop().expect("the inline level");
        let cleanup = cleanup.map(|b| (b, self.reg()));
        let clear_to = self.func.nregs;
        if let Inst::ClearRegs { to, .. } =
            &mut self.func.blocks[clear_at.0 as usize].insts[clear_at.1]
        {
            *to = clear_to;
        }
        self.close_pass(cleanup, &level, clear_to);
        // (Left unreachable when nothing breaks: no predecessor of
        // `exit_b`, which would hold copies across it.)
        if broken {
            self.switch(break_b);
            self.emit(Inst::ClearRegs {
                from: clear_from,
                to: clear_to,
            });
            self.term(Term::Jump(exit_b));
        }
        self.switch(next_b);
        self.pass_joined(nexted);
        self.release_inline(level);
        match kind {
            Kind::Map => self.emit(push(out.unwrap(), val)),
            Kind::Select | Kind::Reject => {
                let push_b = self.new_block();
                let skip_b = self.new_block();
                let (then, els) = if kind == Kind::Select {
                    (push_b, skip_b)
                } else {
                    (skip_b, push_b)
                };
                self.term(Term::Branch {
                    cond: val,
                    then,
                    els,
                });
                self.switch(push_b);
                self.emit(push(out.unwrap(), elem));
                self.term(Term::Jump(skip_b));
                self.switch(skip_b);
            }
            Kind::Reduce => self.emit(Inst::Move {
                dst: acc.unwrap(),
                src: val,
            }),
            Kind::Count => {
                let inc_b = self.new_block();
                let skip_b = self.new_block();
                self.term(Term::Branch {
                    cond: val,
                    then: inc_b,
                    els: skip_b,
                });
                self.switch(inc_b);
                let one = self.load_const(Constant::Int(1));
                let n = self.reg();
                let add = self.int_op(FastOp::Add);
                self.emit(Inst::BinOp {
                    dst: n,
                    op: FastOp::Add,
                    lhs: acc.unwrap(),
                    rhs: one,
                    method: add,
                });
                self.emit(Inst::Move {
                    dst: acc.unwrap(),
                    src: n,
                });
                self.term(Term::Jump(skip_b));
                self.switch(skip_b);
            }
            Kind::Any | Kind::All => {
                // The first accepted (`any?`) or rejected (`all?`) element
                // decides: the result is set and the loop left.
                let stop_b = self.new_block();
                let go_b = self.new_block();
                let (then, els) = if kind == Kind::Any {
                    (stop_b, go_b)
                } else {
                    (go_b, stop_b)
                };
                self.term(Term::Branch {
                    cond: val,
                    then,
                    els,
                });
                self.switch(stop_b);
                let decided = self.load_const(Constant::Bool(kind == Kind::Any));
                self.emit(Inst::Move {
                    dst: result,
                    src: decided,
                });
                // The registers the body used, as the loop's normal end
                // clears them: a reference left there would keep a
                // collection shared.
                self.emit(Inst::ClearRegs {
                    from: clear_from,
                    to: clear_to,
                });
                if let Some(x) = counted_elem {
                    self.emit(Inst::ClearRegs { from: x, to: x + 1 });
                }
                for &src in &held {
                    self.emit(Inst::Release { src });
                }
                self.term(Term::Jump(exit_b));
                self.switch(go_b);
            }
            _ => {}
        }
        // An inclusive end may be `Int::MAX`, one past which does not
        // fit: the loop stops at the end instead of counting past it,
        // and goes on to the body (`i <= hi` holds after `i < hi`).
        let again = if exclusive {
            cond_b
        } else {
            let more = self.reg();
            let lt = self.int_op(FastOp::Lt);
            self.emit(Inst::BinOp {
                dst: more,
                op: FastOp::Lt,
                lhs: i,
                rhs: hi,
                method: lt,
            });
            let inc_b = self.new_block();
            self.term(Term::Branch {
                cond: more,
                then: inc_b,
                els: done_b,
            });
            self.switch(inc_b);
            body_b
        };
        let one = self.load_const(Constant::Int(1));
        let next_i = self.reg();
        let add = self.int_op(FastOp::Add);
        self.emit(Inst::BinOp {
            dst: next_i,
            op: FastOp::Add,
            lhs: i,
            rhs: one,
            method: add,
        });
        self.emit(Inst::Move {
            dst: i,
            src: next_i,
        });
        self.term(Term::Jump(again));
        self.switch(done_b);
        self.emit(Inst::ClearRegs {
            from: clear_from,
            to: clear_to,
        });
        match kind {
            Kind::Map | Kind::Select | Kind::Reject => self.emit(Inst::Move {
                dst: result,
                src: out.unwrap(),
            }),
            Kind::Reduce | Kind::Count => self.emit(Inst::Move {
                dst: result,
                src: acc.unwrap(),
            }),
            Kind::Any | Kind::All => {
                let v = self.load_const(Constant::Bool(kind == Kind::All));
                self.emit(Inst::Move {
                    dst: result,
                    src: v,
                });
            }
            _ => {}
        }
        // The array lives to the end of the loop, so that its elements
        // can be borrowed (see `borrow`), and the last element read goes
        // just before it. Each road to the loop's exit does both once:
        // here, where `any?` or `all?` stops, and where a jump leaves the
        // loop (`release_levels`). (An exception that leaves the pass
        // under a handler clears both, with the call's other registers:
        // `close_pass`.)
        if let Some(x) = counted_elem {
            self.emit(Inst::ClearRegs { from: x, to: x + 1 });
        }
        for &src in &held {
            self.emit(Inst::Release { src });
        }
        self.term(Term::Jump(exit_b));
        self.switch(exit_b);
        result
    }

    /// The run-time type of an `as`/`is_a?` test: with elements checked
    /// where the value may be of the class without being of the type.
    fn test_type(&self, e: &Expr, ty: &Type) -> RtType {
        // (The checker's record, `testable::run_time_test`; a site it did
        // not record is decided by its static type: the class alone.)
        match self.out.run_time_tests.get(&e.id) {
            Some(t) => t.clone(),
            None => rt_type(ty),
        }
    }

    fn call_value(
        &mut self,
        e: &'a Expr,
        call: &'a ast::Call,
        target: Option<&CallTarget>,
        mut recv: Option<Reg>,
    ) -> Reg {
        match target {
            Some(CallTarget::IsA(ty)) => {
                let src = recv.unwrap_or_else(|| self.self_reg());
                let dst = self.reg();
                self.emit(Inst::IsA {
                    dst,
                    src,
                    ty: self.test_type(e, ty),
                });
                return dst;
            }
            Some(CallTarget::As { ty, optional }) => {
                let src = recv.unwrap_or_else(|| self.self_reg());
                let dst = self.reg();
                self.emit(Inst::As {
                    dst,
                    src,
                    ty: self.test_type(e, ty),
                    optional: *optional,
                    name: self.world.type_name(ty),
                });
                return dst;
            }
            // `raise K, m`: `K.new(m)` raised (`K.new("K")` or `K.new()`
            // without a message), its `initialize` and field defaults run.
            Some(CallTarget::Raise {
                new: Some((class, init, named)),
            }) => {
                let (class, init, named) = (*class, *init, *named);
                let msg = match call.args.get(1) {
                    Some(Arg::Positional(m)) => vec![self.expr(m)],
                    _ if named => {
                        let name = self.world.class(class).name.clone();
                        vec![self.load_const(Constant::Str(name))]
                    }
                    _ => Vec::new(),
                };
                let exc = self.reg();
                self.emit_call(
                    e.id,
                    Inst::Call {
                        dst: exc,
                        kind: CallKind::Construct {
                            class,
                            init: Some(init),
                        },
                        recv: None,
                        args: msg,
                        splat: false,
                        kw: Vec::new(),
                        kw_splat: None,
                        block: None,
                        own_block: false,
                        moved: 0,
                        kw_moved: 0,
                        recv_classes: None,
                        recv_class_objects: None,
                        on_self: false,
                    },
                );
                let dst = self.reg();
                self.emit_call(
                    e.id,
                    Inst::Call {
                        dst,
                        kind: CallKind::Raise,
                        recv: None,
                        args: vec![exc],
                        splat: false,
                        kw: Vec::new(),
                        kw_splat: None,
                        block: None,
                        own_block: false,
                        moved: 0,
                        kw_moved: 0,
                        recv_classes: None,
                        recv_class_objects: None,
                        on_self: false,
                    },
                );
                return dst;
            }
            _ => {}
        }
        let mut a = self.args(&call.args);
        // `def_field`/`field_ref` are told their call's node, under a name
        // no parameter has: the handle they make carries it, for the
        // runner to find its `U` (`Output::type_args`, docs/14 §5).
        // Through a union whose member reaches one of those natives
        // (`Meta::ClassDef[B] | Runner`, #403): that member's call gets
        // them, in the dispatch (`emit_call_by`).
        // (When the members call different methods, each call gets its
        // own: the other member's method is not given them.)
        self.member_kw.clear();
        let per_member = self
            .out
            .union_calls
            .get(&e.id)
            .is_some_and(|t| t.iter().any(|(_, m)| *m != t[0].1));
        if per_member {
            let table = self.out.union_calls[&e.id].clone();
            for (_, m) in table {
                if self.classdef_told(m) && !self.member_kw.iter().any(|(k, _)| *k == m) {
                    let kw = self.classdef_kw(e.id, m);
                    self.member_kw.push((m, kw));
                }
            }
        }
        if let Some(CallTarget::Method { method }) = target {
            let m = self.world.method(*method);
            if !per_member && self.classdef_told(*method) {
                let kw = self.classdef_kw(e.id, *method);
                a.kw.extend(kw);
            }
            // `JSON.decode[T]`: `T`'s descriptor, which the native walks
            // (the checker made sure there is one).
            if quarz_types::json_decode::is_decode(self.world, m) {
                let t = self.out.call_type_args.get(&e.id).and_then(|args| {
                    let p = m.type_params.first()?.id;
                    args.iter().find(|(q, _)| *q == p).map(|(_, t)| t.clone())
                });
                // (A `T` mentioning a type parameter carried into a
                // generated method: a marker, which the statement's run
                // turns into the descriptor, `json_decode::deferred`.)
                let r = match t {
                    Some(t) if t.mentions_any_param() => {
                        // (A constant of its own, not shared with a string
                        // the program writes: it is found by its index.)
                        let n = self.lw.decode_deferred.len();
                        self.lw.decode_deferred.push(t);
                        let idx = self.func.consts.len() as u32;
                        self.func.consts.push(Constant::Str(
                            quarz_types::json_decode::DEFERRED.to_string(),
                        ));
                        self.decode_markers.push((idx, n));
                        let dst = self.reg();
                        self.emit(Inst::LoadConst { dst, idx });
                        Some(dst)
                    }
                    Some(t) => quarz_types::json_decode::descriptor(self.world, &t)
                        .ok()
                        .map(|d| self.load_const(Constant::Str(d))),
                    None => None,
                };
                if let Some(r) = r {
                    let s = self.sym_const(quarz_ir::JSON_DECODE_TYPE);
                    a.kw.push((s, r));
                }
            }
        }
        if let Some(b) = &call.block {
            let func = self.block_function(b, e.id, false);
            let destructure = self.out.block_destructure.get(&e.id).map(|n| *n as u32);
            let dst = self.reg();
            self.emit(Inst::MakeBlock {
                dst,
                func,
                destructure,
                is_lambda: false,
            });
            a.block = Some(self.block_value(e.id, b, dst));
            a.own_block = true;
        }
        // Checks of the call (a block's, once per type) that found
        // different methods: the recorded one is the last check's, so no
        // shortcut taken for it (a field read, an operator on numbers);
        // `emit_call` tests the receiver.
        let varies = self.varies(e.id);
        let kind = match target {
            Some(CallTarget::Method { method }) if varies || self.several_methods(e.id) => {
                CallKind::Method(*method)
            }
            // A class written by name whose class method the checker found
            // in a module an active extension brought (#580): that method,
            // with the class object as `self`, not looked up again on it.
            Some(CallTarget::Method { method }) if self.out.lexical_class_calls.contains(&e.id) => {
                CallKind::Function(*method)
            }
            // A built-in `Kernel` function called on the implicit receiver:
            // this one, which a method of the receiver's class of the same
            // signature does not take over (docs/01 §3).
            Some(CallTarget::Method { method })
                if (call.recv.is_none() || self.kernel_receiver(call)) && {
                    let m = self.world.method(*method);
                    m.is_native && m.owner == self.world.builtin.kernel
                } =>
            {
                // (`Kernel.puts`: the module is no receiver.)
                recv = None;
                CallKind::Function(*method)
            }
            Some(CallTarget::Method { method }) => {
                let m = self.world.method(*method);
                // A field handle's `get`/`set` (on a variable the block
                // captures, which the checker requires): the type the block
                // was checked with, for the handle's check at its use
                // (`Runner::check_handles`, #918).
                if m.owner == self.world.builtin.meta_field_ref
                    && matches!(m.name.as_str(), "get" | "set")
                {
                    if let Some(r) = call.recv.as_ref() {
                        if let (ExprKind::Local(_), Some(v)) = (&r.kind, self.var_ref(r.span)) {
                            if let VarLoc::Frame { depth, slot } = self.var_loc(v) {
                                let ty = self.node_type(r.id).cloned();
                                self.handle_uses.push((depth, slot, ty));
                            }
                        }
                    }
                }
                // A generated field reader: a call, which `cha::rewrite`
                // makes a field access once the whole program shows that
                // nothing overrides it (a later unit may). Its receiver
                // is explicit for that.
                if matches!(m.synth, quarz_types::Synth::FieldGet(_)) && recv.is_none() {
                    recv = Some(self.self_reg());
                }
                // `~x` of `Int`'s native: `x ^ -1` (#1283), the same bits
                // in two's complement, so it is done as `^` is.
                if m.is_native
                    && m.owner == self.world.builtin.int
                    && m.name == "~"
                    && a.pos.is_empty()
                    && !a.splat
                    && a.kw.is_empty()
                    && a.kw_splat.is_none()
                    && a.block.is_none()
                {
                    {
                        let xor = self.int_op(FastOp::BitXor);
                        let lhs = recv.unwrap_or_else(|| self.self_reg());
                        let ones = self.load_const(Constant::Int(-1));
                        let dst = self.reg();
                        self.emit(Inst::BinOp {
                            dst,
                            op: FastOp::BitXor,
                            lhs,
                            rhs: ones,
                            method: xor,
                        });
                        return dst;
                    }
                }
                let fast = m.is_native
                    && (m.owner == self.world.builtin.int || m.owner == self.world.builtin.float)
                    && FastOp::from_name(&m.name).is_some();
                if fast
                    && a.pos.len() == 1
                    && !a.splat
                    && a.kw.is_empty()
                    && a.kw_splat.is_none()
                    && a.block.is_none()
                {
                    let lhs = recv.unwrap_or_else(|| self.self_reg());
                    let dst = self.reg();
                    self.emit(Inst::BinOp {
                        dst,
                        op: FastOp::from_name(&m.name).unwrap(),
                        lhs,
                        rhs: a.pos[0],
                        method: *method,
                    });
                    return dst;
                }
                // `xs[i]` with an Int: `ArrayIndex` (as the number for an
                // `Array[Int]` or `Array[Float]`).
                let array_index = m.is_native
                    && m.owner == self.world.builtin.array
                    && m.name == "[]"
                    && matches!(&m.params[..], [p] if matches!(&p.ty, quarz_types::Type::Class(c, a) if *c == self.world.builtin.int && a.is_empty()));
                if let (true, Some(arr), Some(r)) = (array_index, recv, &call.recv) {
                    if a.pos.len() == 1
                        && !a.splat
                        && a.kw.is_empty()
                        && a.kw_splat.is_none()
                        && a.block.is_none()
                    {
                        let int = self.world.builtin.int;
                        let float = self.world.builtin.float;
                        let word = match self.node_type(r.id) {
                            Some(quarz_types::Type::Class(_, args)) => match args.first() {
                                Some(quarz_types::Type::Class(c, x))
                                    if *c == int && x.is_empty() =>
                                {
                                    Some(false)
                                }
                                Some(quarz_types::Type::Class(c, x))
                                    if *c == float && x.is_empty() =>
                                {
                                    Some(true)
                                }
                                _ => None,
                            },
                            _ => None,
                        };
                        let plain = self.plain_read(e.id);
                        let dst = self.reg();
                        self.emit(Inst::ArrayIndex {
                            dst,
                            arr,
                            index: a.pos[0],
                            word,
                            plain,
                        });
                        return dst;
                    }
                }
                // `b[i]` with an Int on a `Bytes`: `BytesIndex`, the byte
                // read in place, the native called otherwise (#972).
                let bytes_index = m.is_native
                    && m.owner == self.world.builtin.bytes
                    && m.name == "[]"
                    && matches!(&m.params[..], [p] if matches!(&p.ty, quarz_types::Type::Class(c, a) if *c == self.world.builtin.int && a.is_empty()));
                if let (true, Some(b)) = (bytes_index, recv) {
                    if a.pos.len() == 1
                        && !a.splat
                        && a.kw.is_empty()
                        && a.kw_splat.is_none()
                        && a.block.is_none()
                    {
                        let dst = self.reg();
                        self.emit(Inst::BytesIndex {
                            dst,
                            bytes: b,
                            index: a.pos[0],
                            method: *method,
                        });
                        return dst;
                    }
                }
                CallKind::Method(*method)
            }
            Some(CallTarget::Constructor { class, init }) => {
                // A data constructor takes the physical fields.
                let data_init = init
                    .is_some_and(|m| self.world.method(m).synth == quarz_types::Synth::DataInit);
                if data_init && !a.splat && a.kw_splat.is_none() {
                    let init = init.unwrap();
                    // Keywords in the constructor's order (#971), the
                    // fields left out filled at the call when they can be;
                    // otherwise the call binds them as before.
                    let slots = if a.kw.is_empty() {
                        let n = self.world.method(init).params.len();
                        let mut slots: Vec<Option<Reg>> = a.pos.iter().map(|r| Some(*r)).collect();
                        slots.resize(n.max(slots.len()), None);
                        Some(slots)
                    } else {
                        self.keyword_data_slots(init, call, &a)
                    };
                    if let Some(args) =
                        slots.and_then(|s| self.fill_literal_defaults(*class, init, s))
                    {
                        a.pos = args;
                        a.kw.clear();
                    }
                    if a.kw.is_empty() {
                        a.pos = self.flatten_args(*class, std::mem::take(&mut a.pos));
                    }
                }
                // `new` on the receiver of a class method that subclasses
                // may inherit (in a later unit too): the class it is called
                // on decides (`cha::rewrite` makes it a plain construction
                // for a class with no subclass).
                if self.out.self_new.contains(&e.id) {
                    let (class, init) = (*class, *init);
                    let recv = Some(recv.unwrap_or_else(|| self.self_reg()));
                    let dst = self.reg();
                    self.emit(Inst::Call {
                        dst,
                        kind: CallKind::ConstructRecv { class, init },
                        recv,
                        args: a.pos,
                        splat: a.splat,
                        kw: a.kw,
                        kw_splat: a.kw_splat,
                        block: a.block,
                        own_block: a.own_block,
                        moved: 0,
                        kw_moved: 0,
                        recv_classes: None,
                        recv_class_objects: None,
                        on_self: false,
                    });
                    return dst;
                }
                CallKind::Construct {
                    class: *class,
                    init: *init,
                }
            }
            Some(CallTarget::ProcCall) => CallKind::ProcCall,
            Some(CallTarget::InstanceExec) => CallKind::InstanceExec,
            Some(CallTarget::Raise { .. }) => CallKind::Raise,
            Some(CallTarget::Super { method }) => CallKind::Super(*method),
            Some(CallTarget::IsA(_)) | Some(CallTarget::As { .. }) => {
                unreachable!()
            }
            None => {
                let why = self.call_by_name_why(call, crate::by_name::ByName::Unresolved);
                self.note_by_name(e.id, &call.name, why);
                CallKind::Missing(call.name.clone())
            }
        };
        let recv_classes = match (&kind, &call.recv) {
            (CallKind::Method(_), Some(r)) if recv.is_some() => self.recv_classes(r.id),
            _ => None,
        };
        let recv_class_objects = match (&kind, &call.recv) {
            (CallKind::Method(_), Some(r)) if recv.is_some() => self.recv_class_objects(r.id),
            _ => None,
        };
        // A call on the method's `self`: implicit (not one going to an
        // enclosing `self` from a block with a receiver) or `self.`.
        let on_self = matches!(kind, CallKind::Method(_))
            && match &call.recv {
                None => !self.out.outer_self_calls.contains(&e.id),
                Some(r) => matches!(r.kind, ExprKind::SelfRef),
            }
            && self.on_methods_self();
        let dst = self.reg();
        self.emit_call(
            e.id,
            Inst::Call {
                dst,
                kind,
                recv,
                args: a.pos,
                splat: a.splat,
                kw: a.kw,
                kw_splat: a.kw_splat,
                block: a.block,
                own_block: a.own_block,
                moved: 0,
                kw_moved: 0,
                recv_classes,
                recv_class_objects,
                on_self,
            },
        );
        dst
    }

    /// Whether `self` where the lowering is is the method's (`own_self`,
    /// and no block with a receiver lowered in place around).
    fn on_methods_self(&self) -> bool {
        self.own_self
            && self.self_override.is_none()
            && self.inline.iter().all(|l| match l.owner {
                SelfOwner::Block(id) => self.self_is_methods(id),
                _ => true,
            })
    }

    /// Whether the block given to call `id` has the `self` of the code
    /// it is written in: not a block with a receiver, nor one a
    /// generating native lifts into a method of its own, nor one given to
    /// `instance_exec`.
    fn self_is_methods(&self, id: u32) -> bool {
        // (A keyword `instance_exec`'s block runs on its receiver without
        // a `receiver_blocks` entry.)
        !self.out.receiver_blocks.contains(&id)
            && !self.out.lifted_blocks.contains_key(&id)
            && !matches!(self.out.calls.get(&id), Some(CallTarget::InstanceExec))
    }

    /// The classes receiver `id`'s static type says it is an instance of
    /// (`Inst::Call::recv_classes`): a class's instance type, or a union
    /// of such; `None` when any member is something else (a module, a
    /// type parameter, a class object, a tuple, a procedure), or the
    /// checks gave the node different types. The receiver is then of one
    /// of the classes or a subclass, which bounds what a compile-time run
    /// may reach (docs/14 §7).
    fn recv_classes(&self, id: u32) -> Option<Box<[ClassId]>> {
        let class = |t: &quarz_types::Type| match t {
            quarz_types::Type::Class(c, _)
                if self.world.class(*c).kind != quarz_types::ClassKind::Module
                    && !self.world.class_is_a(*c, self.world.builtin.class_) =>
            {
                Some(*c)
            }
            _ => None,
        };
        match self.node_type(id)? {
            quarz_types::Type::Union(ts) => ts.iter().map(class).collect(),
            t => class(t).map(|c| Box::from([c])),
        }
    }

    /// The classes receiver `id`'s static type says it is the class
    /// object of (`Inst::Call::recv_class_objects`): `Type[C]`, its type
    /// arguments erased (a class value carries none), or a union of such;
    /// `None` when any member is something else (an instance type, which
    /// a union with it keeps unbounded, as by name; a type parameter's
    /// class object, `Type::TypeOf`, which stays unbounded for now and so
    /// refuses more than docs/14 §8's rule, #1178), or the checks gave
    /// the node different types.
    fn recv_class_objects(&self, id: u32) -> Option<Box<[ClassId]>> {
        let class = |t: &quarz_types::Type| match t {
            quarz_types::Type::ClassObject(c, _) => Some(*c),
            _ => None,
        };
        match self.node_type(id)? {
            quarz_types::Type::Union(ts) => ts.iter().map(class).collect(),
            t => class(t).map(|c| Box::from([c])),
        }
    }

    /// `pattern === value` for the pattern of node `id` (a `when` value, or
    /// a value pattern or a pin of `case/in`, docs/01 §11): the call of a pattern
    /// the checker typed as a procedure (`Output::proc_patterns`, #1085),
    /// else `Inst::CaseEq` (`Interp::case_eq`).
    fn case_eq(&mut self, id: u32, pattern: Reg, value: Reg) -> Reg {
        let dst = self.reg();
        if self.out.proc_patterns.contains(&id) {
            self.emit(Inst::Call {
                dst,
                kind: CallKind::ProcCall,
                recv: Some(pattern),
                args: vec![value],
                splat: false,
                kw: Vec::new(),
                kw_splat: None,
                block: None,
                own_block: false,
                moved: 0,
                kw_moved: 0,
                recv_classes: None,
                recv_class_objects: None,
                on_self: false,
            });
        } else {
            self.emit(Inst::CaseEq {
                dst,
                pattern,
                value,
            });
        }
        dst
    }

    fn super_call(
        &mut self,
        e: &'a Expr,
        args: Option<&'a [Arg]>,
        block: Option<&'a AstBlock>,
    ) -> Reg {
        let Some(CallTarget::Super { method }) = self.out.calls.get(&e.id) else {
            return self.nil();
        };
        let method = *method;
        // What is written, and nothing else (#1080): a bare `super` is
        // `super()` (docs/01 §3), and the method's block goes only with
        // `...` (`forwarded`) or `&`.
        let mut a = match args {
            Some(args) => self.args(args),
            None => Args {
                pos: Vec::new(),
                splat: false,
                kw: Vec::new(),
                kw_splat: None,
                block: None,
                own_block: false,
            },
        };
        if let Some(b) = block {
            let func = self.block_function(b, e.id, false);
            let destructure = self.out.block_destructure.get(&e.id).map(|n| *n as u32);
            let dst = self.reg();
            self.emit(Inst::MakeBlock {
                dst,
                func,
                destructure,
                is_lambda: false,
            });
            a.block = Some(self.block_value(e.id, b, dst));
            a.own_block = true;
        }
        // In a block with a receiver, the method's `self`, from its hidden
        // slot (`outer_self_calls`), whether the block is lowered in place
        // or as a function of its own (#384); elsewhere the frame's.
        let recv = if self.out.outer_self_calls.contains(&e.id) {
            Some(self.load_var(self.out.var_refs[&e.span]))
        } else {
            None
        };
        let on_self = recv.is_some() || self.on_methods_self();
        let dst = self.reg();
        self.emit(Inst::Call {
            dst,
            kind: CallKind::Super(method),
            recv,
            args: a.pos,
            splat: a.splat,
            kw: a.kw,
            kw_splat: a.kw_splat,
            block: a.block,
            own_block: a.own_block,
            moved: 0,
            kw_moved: 0,
            recv_classes: None,
            recv_class_objects: None,
            on_self,
        });
        dst
    }

    // ----- assignment ------------------------------------------------------------------------

    fn assign(&mut self, e: &'a Expr, target: &'a LValue, value: &'a Expr) -> Reg {
        // A target whose receiver is on a dead path (`recv_dead`): the
        // writer is never made, as for a call (#1333's last unresolved
        // sites).
        let recv = match target {
            LValue::Attr { recv, safe_nav, .. } => Some((recv, *safe_nav)),
            LValue::Index { recv, .. } => Some((recv, false)),
            _ => None,
        };
        if let Some((r, safe_nav)) = recv {
            if self.recv_dead(Some(r), safe_nav) {
                return self.in_dead(Some(r), |s| s.assign_inner(e, target, value));
            }
        }
        self.assign_inner(e, target, value)
    }

    fn assign_inner(&mut self, e: &'a Expr, target: &'a LValue, value: &'a Expr) -> Reg {
        match target {
            LValue::Local { span, .. } => {
                let r = self.var_ref(*span);
                // `x = x.meth(args)`: move the value out of `x` so that a
                // uniquely referenced collection is updated in place.
                if let (Some(r), ExprKind::Call(call)) = (r, &value.kind) {
                    if let Some(Expr {
                        kind: ExprKind::Local(_),
                        span: rspan,
                        ..
                    }) = &call.recv
                    {
                        let same = self.var_ref(*rspan) == Some(r);
                        if same && call.block.is_none() && !call.safe_nav {
                            // Only natives update in place; a user method is
                            // better off called directly (or inlined).
                            if let Some(CallTarget::Method { method }) = self
                                .out
                                .calls
                                .get(&value.id)
                                .filter(|_| self.is_owned_native(&value.id))
                            {
                                let method = *method;
                                let a = self.args(&call.args);
                                let loc = self.var_loc(r);
                                let recv_expr = call.recv.as_ref().unwrap();
                                if a.block.is_none()
                                    && !a.splat
                                    && a.kw_splat.is_none()
                                    && self.owned_in_place(
                                        method,
                                        recv_expr,
                                        &call.args,
                                        matches!(loc, VarLoc::Reg(_)),
                                    )
                                {
                                    let dst = self.reg();
                                    self.emit(Inst::OwnedCall {
                                        dst,
                                        method,
                                        recv: loc,
                                        args: a.pos,
                                        kw: a.kw,
                                        unused: false,
                                        moved: 0,
                                        kw_moved: 0,
                                    });
                                    return dst;
                                }
                                // Fall back to a plain call with the
                                // already evaluated arguments.
                                let recv = self.load_var(r);
                                let dst = self.reg();
                                self.emit(Inst::Call {
                                    dst,
                                    kind: CallKind::Method(method),
                                    recv: Some(recv),
                                    args: a.pos,
                                    splat: a.splat,
                                    kw: a.kw,
                                    kw_splat: a.kw_splat,
                                    block: a.block,
                                    own_block: a.own_block,
                                    moved: 0,
                                    kw_moved: 0,
                                    recv_classes: None,
                                    recv_class_objects: None,
                                    on_self: false,
                                });
                                self.store_var(r, dst);
                                return dst;
                            }
                        }
                    }
                }
                let v = self.expr(value);
                if let Some(r) = r {
                    self.store_var(r, v);
                }
                v
            }
            LValue::IVar(name) => {
                let index = self.ivar_index(e.id, name);
                // `@x = @x.meth(args)`: update the field's value in place
                // when nothing else refers to it.
                if let ExprKind::Call(call) = &value.kind {
                    if let Some(Expr {
                        kind: ExprKind::IVar(rname),
                        ..
                    }) = &call.recv
                    {
                        if rname == name && call.block.is_none() && !call.safe_nav {
                            if let Some(CallTarget::Method { method }) = self
                                .out
                                .calls
                                .get(&value.id)
                                .filter(|_| self.is_owned_native(&value.id))
                            {
                                let method = *method;
                                let a = self.args(&call.args);
                                let class = self.class_id.unwrap_or(u32::MAX);
                                let (slot, flat) = self.ivar_layout(class, index);
                                let recv_expr = call.recv.as_ref().unwrap();
                                if a.block.is_none()
                                    && !a.splat
                                    && a.kw_splat.is_none()
                                    && flat.is_none()
                                    && self.owned_in_place(method, recv_expr, &call.args, false)
                                {
                                    let obj = self.self_reg();
                                    let dst = self.reg();
                                    self.emit(Inst::OwnedCall {
                                        dst,
                                        method,
                                        recv: VarLoc::Field { obj, index: slot },
                                        args: a.pos,
                                        kw: a.kw,
                                        unused: false,
                                        moved: 0,
                                        kw_moved: 0,
                                    });
                                    return dst;
                                }
                                let obj = self.self_reg();
                                let recv = self.field_get(obj, class, index);
                                let dst = self.reg();
                                self.emit(Inst::Call {
                                    dst,
                                    kind: CallKind::Method(method),
                                    recv: Some(recv),
                                    args: a.pos,
                                    splat: a.splat,
                                    kw: a.kw,
                                    kw_splat: a.kw_splat,
                                    block: a.block,
                                    own_block: a.own_block,
                                    moved: 0,
                                    kw_moved: 0,
                                    recv_classes: None,
                                    recv_class_objects: None,
                                    on_self: false,
                                });
                                let obj = self.self_reg();
                                self.field_set(obj, class, index, dst);
                                return dst;
                            }
                        }
                    }
                }
                let v = self.expr(value);
                let obj = self.self_reg();
                let class = self.class_id.unwrap_or(u32::MAX);
                self.field_set(obj, class, index, v);
                v
            }
            LValue::Const(_) => self.nil(),
            LValue::Attr {
                recv,
                name,
                safe_nav,
            } => {
                let r = self.expr(recv);
                if *safe_nav {
                    let res = self.reg();
                    let is_nil = self.reg();
                    self.emit(Inst::IsNil {
                        dst: is_nil,
                        src: r,
                    });
                    let nil_b = self.new_block();
                    let go = self.new_block();
                    let join = self.new_block();
                    self.term(Term::Branch {
                        cond: is_nil,
                        then: nil_b,
                        els: go,
                    });
                    self.switch(nil_b);
                    let n = self.nil();
                    self.emit(Inst::Move { dst: res, src: n });
                    self.term(Term::Jump(join));
                    self.switch(go);
                    let v = self.expr(value);
                    self.send_resolved(e.id, r, &format!("{name}="), vec![v]);
                    self.emit(Inst::Move { dst: res, src: v });
                    self.term(Term::Jump(join));
                    self.switch(join);
                    return res;
                }
                let v = self.expr(value);
                self.send_resolved(e.id, r, &format!("{name}="), vec![v]);
                v
            }
            LValue::Index { recv, args } => {
                let r = self.expr(recv);
                let a = self.args(args);
                let v = self.expr(value);
                self.index_set(e.id, r, a, v);
                v
            }
        }
    }

    /// The call `id` the checker resolved, by its method (a union's
    /// members answering differently are dispatched by `emit_call`'s
    /// table); by name when it did not.
    fn resolved_kind(&mut self, id: u32, name: &str) -> CallKind {
        match self.out.calls.get(&id) {
            Some(CallTarget::Method { method }) => CallKind::Method(*method),
            _ => {
                self.note_by_name(id, name, crate::by_name::ByName::Unresolved);
                CallKind::Missing(name.to_string())
            }
        }
    }

    /// A call with positional arguments only, as the checker resolved it.
    fn send_resolved(&mut self, id: u32, recv: Reg, name: &str, args: Vec<Reg>) -> Reg {
        let dst = self.reg();
        let kind = self.resolved_kind(id, name);
        self.emit_call(
            id,
            Inst::Call {
                dst,
                kind,
                recv: Some(recv),
                args,
                splat: false,
                kw: Vec::new(),
                kw_splat: None,
                block: None,
                own_block: false,
                moved: 0,
                kw_moved: 0,
                recv_classes: None,
                recv_class_objects: None,
                on_self: false,
            },
        );
        dst
    }

    /// A call of `Proc`'s native `name` (`__snapshot`, `__copy_captures`)
    /// on `recv`, a procedure the lowering made: by the prelude's method
    /// id, never by name (#1333). `Proc` has no subclass, so the id is the
    /// method that runs.
    fn call_proc_native(&mut self, recv: Reg, name: &str) -> Reg {
        let proc_ = self.world.builtin.proc_;
        let found: Vec<MethodId> = (self
            .world
            .class(proc_)
            .methods
            .get(name)
            .into_iter()
            .flatten())
        .copied()
        .filter(|&m| !self.world.method(m).singleton)
        .collect();
        let [mid] = found.as_slice() else {
            panic!(
                "internal error: `Proc#{name}` is {} method(s) of the prelude, not one",
                found.len()
            )
        };
        let dst = self.reg();
        self.emit(Inst::Call {
            dst,
            kind: CallKind::Method(*mid),
            recv: Some(recv),
            args: Vec::new(),
            splat: false,
            kw: Vec::new(),
            kw_splat: None,
            block: None,
            own_block: false,
            moved: 0,
            kw_moved: 0,
            recv_classes: None,
            recv_class_objects: None,
            on_self: false,
        });
        dst
    }

    /// A call with no method recorded, with positional arguments only
    /// (`CallKind::Missing`, `emit`).
    fn missing(&mut self, recv: Reg, name: &str, args: Vec<Reg>) -> Reg {
        let dst = self.reg();
        self.emit(Inst::Call {
            dst,
            kind: CallKind::Missing(name.to_string()),
            recv: Some(recv),
            args,
            splat: false,
            kw: Vec::new(),
            kw_splat: None,
            block: None,
            own_block: false,
            moved: 0,
            kw_moved: 0,
            recv_classes: None,
            recv_class_objects: None,
            on_self: false,
        });
        dst
    }

    fn index_set(&mut self, id: u32, recv: Reg, a: Args, value: Reg) {
        let (args, splat) = if a.splat {
            let dst = self.reg();
            self.emit(Inst::MakeArray {
                dst,
                items: vec![
                    ArrayItem {
                        reg: a.pos[0],
                        splat: true,
                    },
                    ArrayItem {
                        reg: value,
                        splat: false,
                    },
                ],
            });
            (vec![dst], true)
        } else {
            let mut args = a.pos;
            args.push(value);
            (args, false)
        };
        let dst = self.reg();
        let kind = self.resolved_kind(id, "[]=");
        self.emit_call(
            id,
            Inst::Call {
                dst,
                kind,
                recv: Some(recv),
                args,
                splat,
                kw: Vec::new(),
                kw_splat: None,
                block: None,
                own_block: false,
                moved: 0,
                kw_moved: 0,
                recv_classes: None,
                recv_class_objects: None,
                on_self: false,
            },
        );
    }

    /// A compound assignment's read (`f.w` in `f.w += 1`, `o[i]` in
    /// `o[i] += 1`): a call of its own on its node (`reader_id`, #1517), as
    /// the checker recorded it (its method, its table on a union).
    fn op_read(
        &mut self,
        reader_id: u32,
        recv: Reg,
        name: &str,
        args: Vec<Reg>,
        splat: bool,
    ) -> Reg {
        let kind = self.resolved_kind(reader_id, name);
        let dst = self.reg();
        self.emit_call(
            reader_id,
            Inst::Call {
                dst,
                kind,
                recv: Some(recv),
                args,
                splat,
                kw: Vec::new(),
                kw_splat: None,
                block: None,
                own_block: false,
                moved: 0,
                kw_moved: 0,
                recv_classes: None,
                recv_class_objects: None,
                on_self: false,
            },
        );
        dst
    }

    fn op_assign(
        &mut self,
        e: &'a Expr,
        target: &'a LValue,
        op: OpAssign,
        value: &'a Expr,
        ids: (u32, u32),
    ) -> Reg {
        // A target whose receiver is on a dead path (typed `Nothing`, or
        // `&.` on `Nil`): the reader, the operator and the writer are never
        // made, as for a call (`dead_send`, #1333's unresolved sites).
        let recv = match target {
            LValue::Attr { recv, safe_nav, .. } => Some((recv, *safe_nav)),
            LValue::Index { recv, .. } => Some((recv, false)),
            _ => None,
        };
        if let Some((r, safe_nav)) = recv {
            if self.recv_dead(Some(r), safe_nav) {
                return self.in_dead(Some(r), |s| s.op_assign_inner(e, target, op, value, ids));
            }
        }
        self.op_assign_inner(e, target, op, value, ids)
    }

    fn op_assign_inner(
        &mut self,
        e: &'a Expr,
        target: &'a LValue,
        op: OpAssign,
        value: &'a Expr,
        ids: (u32, u32),
    ) -> Reg {
        let (reader_id, op_id) = ids;
        // Read.
        enum Place {
            Local(Option<VarRef>),
            IVar(u32),
            Attr(Reg, String),
            Index(Reg, Vec<Reg>, bool),
        }
        // `o&.w += 1`: nil, and nothing else done, when `o` is nil (the
        // result register and the block both paths join in).
        let mut safe: Option<(Reg, BlockId)> = None;
        let (current, place) = match target {
            LValue::Local { span, .. } => {
                let r = self.var_ref(*span);
                let cur = match r {
                    Some(r) => {
                        let plain = self.plain_read(reader_id);
                        self.load_var_read(r, plain)
                    }
                    None => self.nil(),
                };
                (cur, Place::Local(r))
            }
            LValue::IVar(name) => {
                let index = self.ivar_index(e.id, name);
                let obj = self.self_reg();
                let class = self.class_id.unwrap_or(u32::MAX);
                let plain = self.plain_read(reader_id);
                let dst = self.field_get_read(obj, class, index, plain);
                (dst, Place::IVar(index))
            }
            LValue::Attr {
                recv,
                name,
                safe_nav,
            } => {
                let r = self.expr(recv);
                if *safe_nav {
                    let out = self.reg();
                    let is_nil = self.reg();
                    self.emit(Inst::IsNil {
                        dst: is_nil,
                        src: r,
                    });
                    let nil_b = self.new_block();
                    let go = self.new_block();
                    let done = self.new_block();
                    self.term(Term::Branch {
                        cond: is_nil,
                        then: nil_b,
                        els: go,
                    });
                    self.switch(nil_b);
                    let n = self.nil();
                    self.emit(Inst::Move { dst: out, src: n });
                    self.term(Term::Jump(done));
                    self.switch(go);
                    safe = Some((out, done));
                }
                let cur = self.op_read(reader_id, r, name, Vec::new(), false);
                (cur, Place::Attr(r, name.clone()))
            }
            LValue::Index { recv, args } => {
                let r = self.expr(recv);
                let a = self.args(args);
                let dst = self.op_read(reader_id, r, "[]", a.pos.clone(), a.splat);
                (dst, Place::Index(r, a.pos, a.splat))
            }
            LValue::Const(_) => return self.nil(),
        };
        // Combine.
        let res = self.reg();
        let join = self.new_block();
        let logical = self.out.logical_calls.get(&e.id);
        match op {
            OpAssign::OrOr | OpAssign::AndAnd if logical.is_some() => {
                let v = self.logical_call(e, current, logical.unwrap());
                self.emit(Inst::Move { dst: res, src: v });
            }
            OpAssign::OrOr | OpAssign::AndAnd => {
                self.emit(Inst::Move {
                    dst: res,
                    src: current,
                });
                let compute = self.new_block();
                if op == OpAssign::OrOr {
                    self.term(Term::Branch {
                        cond: current,
                        then: join,
                        els: compute,
                    });
                } else {
                    self.term(Term::Branch {
                        cond: current,
                        then: compute,
                        els: join,
                    });
                }
                self.switch(compute);
                let v = self.expr(value);
                self.emit(Inst::Move { dst: res, src: v });
            }
            _ => {
                let rhs = self.expr(value);
                let name = op.as_str().trim_end_matches('=').to_string();
                // The operator, a call of its own on its node (`op_id`,
                // #1517), as the checker recorded it: an `Int` or `Float`
                // native that every check found is the typed `BinOp`; anything else a
                // call, by the receiver's class where a block's checks saw
                // different types (`k.v += 1` with `Int` and `Float`
                // readers).
                let kind = self.resolved_kind(op_id, &name);
                // (A table whose entries are all that method, a block's
                // checks agreeing on the method and on the result's type,
                // is no dispatch.)
                let fast = match &kind {
                    CallKind::Method(m)
                        if !self.varies(op_id)
                            && self
                                .table_of(op_id)
                                .is_none_or(|t| t.iter().all(|(_, x)| x == m)) =>
                    {
                        let m = self.world.method(*m);
                        m.is_native
                            && (m.owner == self.world.builtin.int
                                || m.owner == self.world.builtin.float)
                    }
                    _ => false,
                };
                let v = match (FastOp::from_name(&name), &kind) {
                    (Some(fop), CallKind::Method(method)) if fast => {
                        let dst = self.reg();
                        self.emit(Inst::BinOp {
                            dst,
                            op: fop,
                            lhs: current,
                            rhs,
                            method: *method,
                        });
                        dst
                    }
                    _ => {
                        let dst = self.reg();
                        self.emit_call(
                            op_id,
                            Inst::Call {
                                dst,
                                kind,
                                recv: Some(current),
                                args: vec![rhs],
                                splat: false,
                                kw: Vec::new(),
                                kw_splat: None,
                                block: None,
                                own_block: false,
                                moved: 0,
                                kw_moved: 0,
                                recv_classes: None,
                                recv_class_objects: None,
                                on_self: false,
                            },
                        );
                        dst
                    }
                };
                self.emit(Inst::Move { dst: res, src: v });
            }
        }
        // Write.
        match place {
            Place::Local(r) => {
                if let Some(r) = r {
                    self.store_var(r, res);
                }
            }
            Place::IVar(index) => {
                let obj = self.self_reg();
                let class = self.class_id.unwrap_or(u32::MAX);
                self.field_set(obj, class, index, res);
            }
            Place::Attr(recv, name) => {
                self.send_resolved(e.id, recv, &format!("{name}="), vec![res]);
            }
            Place::Index(recv, pos, splat) => {
                self.index_set(
                    e.id,
                    recv,
                    Args {
                        pos,
                        splat,
                        kw: Vec::new(),
                        kw_splat: None,
                        block: None,
                        own_block: false,
                    },
                    res,
                );
            }
        }
        self.term(Term::Jump(join));
        self.switch(join);
        match safe {
            Some((out, done)) => {
                self.emit(Inst::Move { dst: out, src: res });
                self.term(Term::Jump(done));
                self.switch(done);
                out
            }
            None => res,
        }
    }

    /// A block or lambda made where a shareable procedure is expected
    /// (`Output::shareable_procs`, by the id the checker recorded): a copy
    /// with what it captures copied, as `spawn` makes, which reads no
    /// frame of the creator's and so may run on any task.
    fn share_proc(&mut self, id: ast::NodeId, block: Reg) -> Reg {
        if !self.out.shareable_procs.contains(&id) {
            return block;
        }
        self.call_proc_native(block, "__copy_captures")
    }

    /// `a && b` (or `x ||= b`) as the call of the type's own operator the
    /// checker made of it, `a.&&() { b }`, on `recv`, `a`'s value.
    fn logical_call(&mut self, e: &'a Expr, recv: Reg, c: &'a Expr) -> Reg {
        let ExprKind::Call(call) = &c.kind else {
            unreachable!("a logical call is a call")
        };
        // A compound assignment's (`x ||= v`): its own record, the node's
        // being the writer's.
        if let Some(rec) = self.out.op_logical_calls.get(&e.id) {
            let saved = self.record_for.replace((e.id, rec));
            let v = self.call_value(e, call, rec.target.as_ref(), Some(recv));
            self.record_for = saved;
            return v;
        }
        let target = self.out.calls.get(&e.id);
        self.call_value(e, call, target, Some(recv))
    }

    fn assign_multi(&mut self, targets: &'a [ast::MultiTarget], v: Reg) {
        let items = self.reg();
        self.emit(Inst::ToArray { dst: items, src: v });
        let splat = targets
            .iter()
            .position(|t| matches!(t, ast::MultiTarget::Splat(_)));
        let n = targets.len();
        for (i, t) in targets.iter().enumerate() {
            let value = match splat {
                Some(si) if i == si => {
                    let after = (n - si - 1) as u32;
                    let dst = self.reg();
                    self.emit(Inst::ArraySlice {
                        dst,
                        arr: items,
                        from: si as u32,
                        drop_last: after,
                    });
                    dst
                }
                Some(si) if i > si => {
                    let from_end = (n - i) as i32;
                    let dst = self.reg();
                    self.emit(Inst::ArrayGet {
                        dst,
                        arr: items,
                        index: -from_end,
                    });
                    dst
                }
                _ => {
                    let dst = self.reg();
                    self.emit(Inst::ArrayGet {
                        dst,
                        arr: items,
                        index: i as i32,
                    });
                    dst
                }
            };
            match t {
                ast::MultiTarget::Single(lv) | ast::MultiTarget::Splat(Some(lv)) => {
                    self.assign_lvalue(lv, value)
                }
                ast::MultiTarget::Splat(None) => {}
                ast::MultiTarget::Nested(ts) => self.assign_multi(ts, value),
            }
        }
    }

    fn assign_lvalue(&mut self, lv: &'a LValue, v: Reg) {
        match lv {
            LValue::Local { span, .. } => self.store_site(*span, v),
            LValue::IVar(name) => {
                let index = self
                    .class_id
                    .and_then(|c| self.world.field_index(c, name))
                    .unwrap_or(0) as u32;
                let obj = self.self_reg();
                let class = self.class_id.unwrap_or(u32::MAX);
                self.field_set(obj, class, index, v);
            }
            // (An attribute or index target the checker refuses in a
            // multiple assignment, "unsupported target": lowered only for a
            // `static` statement of the refused program, `Refused`.)
            LValue::Attr { recv, name, .. } => {
                let r = self.expr(recv);
                let writer = format!("{name}=");
                self.note_by_name(u32::MAX, &writer, crate::by_name::ByName::MultiAssignWriter);
                self.missing(r, &writer, vec![v]);
            }
            LValue::Index { recv, args } => {
                let r = self.expr(recv);
                let a = self.args(args);
                self.index_set(u32::MAX, r, a, v);
            }
            LValue::Const(_) => {}
        }
    }

    // ----- begin / rescue / ensure ----------------------------------------------------------

    fn begin(&mut self, block: &'a ast::BeginBlock) -> Reg {
        let res = self.reg();
        let join = self.new_block();
        if let Some(ensure) = &block.ensure {
            self.declare_ensure_vars(ensure);
            // The handler block belongs to the outer region.
            let ens_handler = self.new_block();
            self.handlers.push(Region {
                handler: Some(Handler {
                    block: ens_handler,
                    kind: HandlerKind::Ensure,
                }),
                ensure: Some(ensure),
                rescuing: None,
                regs_from: self.func.nregs,
            });
            let entry = self.new_block();
            self.term(Term::Jump(entry));
            self.switch(entry);
            let v = self.rescue_region(block);
            self.emit(Inst::Move { dst: res, src: v });
            self.handlers.pop().expect("the region");
            // Normal completion: run `ensure` in the outer region.
            let after = self.new_block();
            self.term(Term::Jump(after));
            self.switch(after);
            self.body(ensure);
            self.term(Term::Jump(join));
            // Abrupt completion: run `ensure`, then continue the flow. An
            // exception passing through is `$!` meanwhile, as in Ruby.
            self.switch(ens_handler);
            let flow = self.reg();
            self.emit(Inst::CatchAny { dst: flow });
            self.handling(flow, |s| s.body(ensure));
            self.term(Term::Resume(flow));
        } else {
            let v = self.rescue_region(block);
            self.emit(Inst::Move { dst: res, src: v });
            self.term(Term::Jump(join));
        }
        self.switch(join);
        res
    }

    /// `begin ... rescue ... else ... end` without `ensure`.
    fn rescue_region(&mut self, block: &'a ast::BeginBlock) -> Reg {
        if block.rescues.is_empty() {
            let v = self.body(&block.body);
            return match &block.else_body {
                Some(e) => self.body(e),
                None => v,
            };
        }
        let res = self.reg();
        let join = self.new_block();
        let handler = self.new_block();
        self.handlers.push(Region {
            handler: Some(Handler {
                block: handler,
                kind: HandlerKind::Rescue,
            }),
            ensure: None,
            rescuing: None,
            regs_from: self.func.nregs,
        });
        let entry = self.new_block();
        self.term(Term::Jump(entry));
        self.switch(entry);
        let v = self.body(&block.body);
        self.handlers.pop().expect("the region");
        // `else` runs outside the protected region.
        let after = self.new_block();
        self.term(Term::Jump(after));
        self.switch(after);
        let v = match &block.else_body {
            Some(e) => self.body(e),
            None => v,
        };
        self.emit(Inst::Move { dst: res, src: v });
        self.term(Term::Jump(join));
        // Handler: find the matching clause.
        self.switch(handler);
        let exc = self.reg();
        self.emit(Inst::CatchException { dst: exc });
        for rescue in &block.rescues {
            let classes: Vec<ClassId> = match self.out.rescue_classes.get(&rescue.span) {
                Some(ids) => ids.clone(),
                None => vec![self.world.builtin.standard_error],
            };
            let body_b = self.new_block();
            for cid in classes {
                let t = self.reg();
                self.emit(Inst::ClassIsA {
                    dst: t,
                    src: exc,
                    class: cid,
                });
                let next = self.new_block();
                self.term(Term::Branch {
                    cond: t,
                    then: body_b,
                    els: next,
                });
                self.switch(next);
            }
            let after = self.cur;
            self.switch(body_b);
            if rescue.var.is_some() {
                self.store_site(rescue.span, exc);
            }
            // The clause's body handles `exc`: it is `$!`, the cause of the
            // exceptions raised meanwhile, here or in what it calls.
            let v = self.handling(exc, |s| {
                let depth = s.handlers.len();
                s.retry_targets.push((entry, depth));
                s.rescuing.push(exc);
                let v = s.body(&rescue.body);
                s.rescuing.pop();
                s.retry_targets.pop();
                v
            });
            self.emit(Inst::Move { dst: res, src: v });
            self.term(Term::Jump(join));
            self.switch(after);
        }
        self.term(Term::Raise(exc));
        self.switch(join);
        res
    }

    // ----- patterns ---------------------------------------------------------------------------

    /// Emit the checks of `pat` against the value in `v`; control falls
    /// through on a match and jumps to `fail` otherwise.
    fn pattern(&mut self, pat: &'a ast::Pattern, v: Reg, fail: BlockId) {
        use ast::PatternKind;
        match &pat.kind {
            PatternKind::Bind(_) => self.store_site(pat.span, v),
            PatternKind::Capture(inner, _) => {
                self.pattern(inner, v, fail);
                self.store_site(pat.span, v);
            }
            PatternKind::Alt(alts) => {
                let ok = self.new_block();
                let n = alts.len();
                for (i, a) in alts.iter().enumerate() {
                    let next = if i + 1 == n { fail } else { self.new_block() };
                    self.pattern(a, v, next);
                    self.term(Term::Jump(ok));
                    if i + 1 != n {
                        self.switch(next);
                    }
                }
                self.switch(ok);
            }
            // A pin tests `===` as a value pattern does (#1612).
            PatternKind::Pin(e) | PatternKind::Value(e) => {
                let p = self.expr(e);
                let t = self.case_eq(e.id, p, v);
                self.check(t, fail);
            }
            PatternKind::Range { lo, hi, exclusive } => {
                let lo = lo.as_ref().map(|x| self.expr(x));
                let hi = hi.as_ref().map(|x| self.expr(x));
                let range = self.reg();
                self.emit(Inst::MakeRange {
                    dst: range,
                    lo,
                    hi,
                    exclusive: *exclusive,
                });
                let t = self.reg();
                self.emit(Inst::CaseEq {
                    dst: t,
                    pattern: range,
                    value: v,
                });
                self.check(t, fail);
            }
            PatternKind::Const(_) => {
                let Some(cid) = self.out.pattern_classes.get(&pat.span).copied() else {
                    self.term(Term::Jump(fail));
                    return;
                };
                let t = self.reg();
                self.emit(Inst::ClassIsA {
                    dst: t,
                    src: v,
                    class: cid,
                });
                self.check(t, fail);
            }
            PatternKind::ConstArray(_, ap) => {
                let Some(cid) = self.out.pattern_classes.get(&pat.span).copied() else {
                    self.term(Term::Jump(fail));
                    return;
                };
                let t = self.reg();
                self.emit(Inst::ClassIsA {
                    dst: t,
                    src: v,
                    class: cid,
                });
                self.check(t, fail);
                let t = self.reg();
                self.emit(Inst::IsObject { dst: t, src: v });
                self.check(t, fail);
                let fields = self.reg();
                self.emit(Inst::ObjectFields {
                    dst: fields,
                    src: v,
                });
                self.array_pattern(ap, fields, pat.span, fail);
            }
            PatternKind::ConstHash(_, hp) => {
                let Some(cid) = self.out.pattern_classes.get(&pat.span).copied() else {
                    self.term(Term::Jump(fail));
                    return;
                };
                let t = self.reg();
                self.emit(Inst::ClassIsA {
                    dst: t,
                    src: v,
                    class: cid,
                });
                self.check(t, fail);
                let t = self.reg();
                self.emit(Inst::IsObject { dst: t, src: v });
                self.check(t, fail);
                self.object_hash_pattern(hp, v, fail);
            }
            PatternKind::Array(ap) => {
                let t = self.reg();
                self.emit(Inst::IsArray { dst: t, src: v });
                self.check(t, fail);
                self.array_pattern(ap, v, pat.span, fail);
            }
            PatternKind::Find {
                pre_rest,
                middle,
                post_rest,
            } => {
                let t = self.reg();
                self.emit(Inst::IsArray { dst: t, src: v });
                self.check(t, fail);
                let len = self.reg();
                self.emit(Inst::Len { dst: len, src: v });
                let m = self.load_const(Constant::Int(middle.len() as i64));
                let limit = self.reg();
                self.emit(Inst::BinOp {
                    dst: limit,
                    op: FastOp::Sub,
                    lhs: len,
                    rhs: m,
                    method: self.int_op(FastOp::Sub),
                });
                // for i in 0..=limit
                let i = self.load_const(Constant::Int(0));
                let head = self.new_block();
                let try_b = self.new_block();
                let next_i = self.new_block();
                let ok = self.new_block();
                self.term(Term::Jump(head));
                self.switch(head);
                let c = self.reg();
                self.emit(Inst::BinOp {
                    dst: c,
                    op: FastOp::Le,
                    lhs: i,
                    rhs: limit,
                    method: self.int_op(FastOp::Le),
                });
                self.term(Term::Branch {
                    cond: c,
                    then: try_b,
                    els: fail,
                });
                self.switch(try_b);
                for (j, p) in middle.iter().enumerate() {
                    let jr = self.load_const(Constant::Int(j as i64));
                    let idx = self.reg();
                    self.emit(Inst::BinOp {
                        dst: idx,
                        op: FastOp::Add,
                        lhs: i,
                        rhs: jr,
                        method: self.int_op(FastOp::Add),
                    });
                    let elem = self.reg();
                    self.emit(Inst::ArrayGetReg {
                        dst: elem,
                        arr: v,
                        index: idx,
                        borrow: false,
                        objects: false,
                        plain: false,
                    });
                    self.pattern(p, elem, next_i);
                }
                if pre_rest.is_some() {
                    let zero = self.load_const(Constant::Int(0));
                    let dst = self.reg();
                    self.emit(Inst::ArraySliceReg {
                        dst,
                        arr: v,
                        from: zero,
                        to: i,
                    });
                    self.store_site(pat.span, dst);
                }
                if post_rest.is_some() {
                    let from = self.reg();
                    self.emit(Inst::BinOp {
                        dst: from,
                        op: FastOp::Add,
                        lhs: i,
                        rhs: m,
                        method: self.int_op(FastOp::Add),
                    });
                    let dst = self.reg();
                    self.emit(Inst::ArraySliceReg {
                        dst,
                        arr: v,
                        from,
                        to: len,
                    });
                    self.store_site(Span::empty(pat.span.end as usize), dst);
                }
                self.term(Term::Jump(ok));
                self.switch(next_i);
                let one = self.load_const(Constant::Int(1));
                let inc = self.reg();
                self.emit(Inst::BinOp {
                    dst: inc,
                    op: FastOp::Add,
                    lhs: i,
                    rhs: one,
                    method: self.int_op(FastOp::Add),
                });
                self.emit(Inst::Move { dst: i, src: inc });
                self.term(Term::Jump(head));
                self.switch(ok);
            }
            PatternKind::Hash(hp) => {
                let is_hash = self.reg();
                self.emit(Inst::IsHash {
                    dst: is_hash,
                    src: v,
                });
                let hash_b = self.new_block();
                let not_hash = self.new_block();
                let ok = self.new_block();
                self.term(Term::Branch {
                    cond: is_hash,
                    then: hash_b,
                    els: not_hash,
                });
                self.switch(hash_b);
                for pair in &hp.pairs {
                    let key = self.sym_const(&pair.key);
                    let fv = self.reg();
                    let found = self.reg();
                    self.emit(Inst::HashGetSym {
                        dst: fv,
                        found,
                        hash: v,
                        key,
                    });
                    self.check(found, fail);
                    match &pair.pattern {
                        Some(p) => self.pattern(p, fv, fail),
                        None => self.store_site(pair.span, fv),
                    }
                }
                match &hp.rest {
                    Some(ast::HashPatternRest::Bind(_)) => {
                        let keys: Vec<u32> =
                            hp.pairs.iter().map(|p| self.sym_const(&p.key)).collect();
                        let dst = self.reg();
                        self.emit(Inst::HashRest { dst, hash: v, keys });
                        self.store_site(pat.span, dst);
                    }
                    Some(ast::HashPatternRest::Nil) => {
                        // (`**nil`: no keys beyond the pattern's. The
                        // hash's size by `Hash#size`, the native: `Len` is
                        // an array's, which compiled code reads as one,
                        // #926.)
                        let size = self
                            .world
                            .class(self.world.builtin.hash)
                            .methods
                            .get("size")
                            .and_then(|ids| ids.first().copied())
                            .expect("the prelude's Hash#size");
                        let len = self.reg();
                        self.emit(Inst::Call {
                            dst: len,
                            kind: CallKind::Method(size),
                            recv: Some(v),
                            args: Vec::new(),
                            splat: false,
                            kw: Vec::new(),
                            kw_splat: None,
                            block: None,
                            own_block: false,
                            moved: 0,
                            kw_moved: 0,
                            recv_classes: None,
                            recv_class_objects: None,
                            on_self: false,
                        });
                        let n = self.load_const(Constant::Int(hp.pairs.len() as i64));
                        let t = self.reg();
                        self.emit(Inst::BinOp {
                            dst: t,
                            op: FastOp::Eq,
                            lhs: len,
                            rhs: n,
                            method: self.int_op(FastOp::Eq),
                        });
                        self.check(t, fail);
                    }
                    None => {}
                }
                self.term(Term::Jump(ok));
                self.switch(not_hash);
                let is_obj = self.reg();
                self.emit(Inst::IsObject {
                    dst: is_obj,
                    src: v,
                });
                self.check(is_obj, fail);
                self.object_hash_pattern(hp, v, fail);
                self.term(Term::Jump(ok));
                self.switch(ok);
            }
        }
    }

    /// Branch to `fail` unless `cond` is truthy.
    fn check(&mut self, cond: Reg, fail: BlockId) {
        let ok = self.new_block();
        self.term(Term::Branch {
            cond,
            then: ok,
            els: fail,
        });
        self.switch(ok);
    }

    fn array_pattern(&mut self, ap: &'a ast::ArrayPattern, items: Reg, span: Span, fail: BlockId) {
        let fixed = (ap.pre.len() + ap.post.len()) as i64;
        let len = self.reg();
        self.emit(Inst::Len {
            dst: len,
            src: items,
        });
        let n = self.load_const(Constant::Int(fixed));
        let t = self.reg();
        let op = if ap.rest.is_none() {
            FastOp::Eq
        } else {
            FastOp::Ge
        };
        self.emit(Inst::BinOp {
            dst: t,
            op,
            lhs: len,
            rhs: n,
            method: self.int_op(op),
        });
        self.check(t, fail);
        for (i, p) in ap.pre.iter().enumerate() {
            let x = self.reg();
            self.emit(Inst::ArrayGet {
                dst: x,
                arr: items,
                index: i as i32,
            });
            self.pattern(p, x, fail);
        }
        let post_len = ap.post.len();
        for (k, p) in ap.post.iter().enumerate() {
            let x = self.reg();
            self.emit(Inst::ArrayGet {
                dst: x,
                arr: items,
                index: -((post_len - k) as i32),
            });
            self.pattern(p, x, fail);
        }
        if let Some(Some(_)) = &ap.rest {
            let dst = self.reg();
            self.emit(Inst::ArraySlice {
                dst,
                arr: items,
                from: ap.pre.len() as u32,
                drop_last: post_len as u32,
            });
            self.store_site(span, dst);
        }
    }

    fn object_hash_pattern(&mut self, hp: &'a ast::HashPattern, obj: Reg, fail: BlockId) {
        for pair in &hp.pairs {
            let name = self.str_const(&pair.key);
            let fv = self.reg();
            let found = self.reg();
            self.emit(Inst::FieldGetByName {
                dst: fv,
                found,
                obj,
                name,
            });
            self.check(found, fail);
            match &pair.pattern {
                Some(p) => self.pattern(p, fv, fail),
                None => self.store_site(pair.span, fv),
            }
        }
    }
}

/// The most elements (an array's, a hash's entries, nested ones counted
/// too) a default may hold and be evaluated at the call
/// (`default_at_call`): each call site builds it, so a large literal
/// would repeat its code at every construction that leaves it out.
const AT_CALL_ELEMENTS: usize = 8;

/// Whether a `data` field's default may be evaluated at a construction
/// that leaves it out, instead of by the constructor (#940): what runs no
/// code of the program and refers to nothing, so that its value is the
/// one the constructor would make.
/// - A literal `rtworld::literal_constant` takes (`nil`, a boolean, a
///   number, a symbol): a constant.
/// - A string literal without interpolation: a new string, as the
///   constructor would make (an interpolation calls `to_s`).
/// - An array literal (no splat) or a hash literal (no `**`) of such
///   values, nested, with `AT_CALL_ELEMENTS` elements at most in all
///   (`[]` and `{}` the empty case): a new collection, built by the
///   runtime from those values. A hash literal's keys are hashed and
///   compared by the runtime's own `hash` and `==`, which run no code of
///   the program for these built-in values (`keys::is_custom` is false
///   for them), as its values are only stored.
///
/// Not a constant (its initializer may run code, once, before), a call,
/// a range, a regexp, a lambda or anything naming a variable or `self`.
pub(crate) fn default_at_call(e: &Expr) -> bool {
    fn walk(e: &Expr, budget: &mut usize) -> bool {
        if crate::rtworld::literal_constant(e).is_some() {
            return true;
        }
        fn take(budget: &mut usize, n: usize) -> bool {
            if n > *budget {
                return false;
            }
            *budget -= n;
            true
        }
        match &e.kind {
            ExprKind::Str(parts) => parts.iter().all(|p| matches!(p, StrPart::Lit(_))),
            ExprKind::Array(items) => {
                take(budget, items.len())
                    && items.iter().all(|a| match a {
                        ast::Arg::Positional(x) => walk(x, budget),
                        _ => false,
                    })
            }
            ExprKind::Hash(entries) => {
                take(budget, entries.len())
                    && entries.iter().all(|h| match h {
                        ast::HashEntry::Pair { key, value } => {
                            walk(key, budget) && walk(value, budget)
                        }
                        ast::HashEntry::DoubleSplat(_) => false,
                    })
            }
            _ => false,
        }
    }
    let mut budget = AT_CALL_ELEMENTS;
    walk(e, &mut budget)
}

/// The blocks of `func` whose terminator leaves the function in a way
/// before which the variables living to its end are released (the
/// lexical ones, `FuncLowerer::finish`; a demoted frame's, `demote`),
/// with the register that way out passes on (not released there):
/// - `Return`;
/// - `break` or `return` out of the function (`BreakOut`, `ReturnOut`)
///   from a block no `ensure` covers: from one an `ensure` covers, the
///   ensure bodies still run and may read them, and they are released
///   where the last of those continues the flow out;
/// - `Resume` with no handler (a flow continued under a handler may be
///   an exception it catches: the function goes on).
pub(crate) fn releasing_exits(func: &Function) -> Vec<(usize, Reg)> {
    let ensured: Vec<bool> = (0..func.blocks.len())
        .map(|b| {
            let mut h = func.blocks[b].handler;
            let mut steps = 0;
            while let Some(hd) = h {
                if hd.kind == HandlerKind::Ensure {
                    return true;
                }
                steps += 1;
                if steps > func.blocks.len() {
                    break;
                }
                h = func.blocks[hd.block as usize].handler;
            }
            false
        })
        .collect();
    func.blocks
        .iter()
        .enumerate()
        .filter_map(|(bi, blk)| match blk.term {
            Term::Return(v) => Some((bi, v)),
            Term::BreakOut(_) | Term::ReturnOut(_) if ensured[bi] => None,
            Term::BreakOut(v) | Term::ReturnOut(v) => Some((bi, v)),
            Term::Resume(v) if blk.handler.is_none() => Some((bi, v)),
            _ => None,
        })
        .collect()
}
