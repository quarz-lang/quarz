//! Lowering of a checked program to QIR.
//!
//! The lowerer is incremental: the REPL calls it once per input, and only
//! the methods, constants and field defaults that have not been lowered
//! yet get functions. Function ids are stable and append-only.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use quarz_ir::*;
use quarz_syntax::ast::Expr;
use quarz_syntax::SourceFile;
use quarz_types::{Checked, Output, World};

mod borrow;
pub mod by_name;
mod capture;
pub use capture::call_sites;
mod cha;
mod copyprop;
pub use copyprop::copyprop_rounds;
mod demote;
mod devirt;
mod func;
mod handler_clear;
mod inline;
mod iter;
mod kept;
pub mod layout;
pub mod lift;
mod observable;
pub mod prelude;
mod regshare;
mod release;
mod scope;

mod rtworld;
pub mod seed;
pub use rtworld::erase;
mod sroa;
pub mod verify;

use func::FnBuilder;

/// A unit body to lower: a file's top-level statements, or one REPL
/// input.
pub struct UnitInput<'a> {
    pub file: u32,
    pub name: String,
    pub main_class: ClassId,
    pub body: &'a [Expr],
    /// Runs in the persistent REPL frame (every variable lives in it).
    pub repl: bool,
}

/// The result of one lowering round: the complete metadata plus the
/// functions added in this round (ids starting at `base`).
pub struct Delta {
    /// Shared: a static round hands out the world it keeps for the next
    /// round (`Lowerer`'s `static_world`), which no one else writes.
    pub world: std::sync::Arc<RtWorld>,
    pub base: FuncId,
    pub functions: Vec<Function>,
    pub units: Vec<Unit>,
}

/// One round of `Lowerer::lower_static`: the functions it added, the
/// statement's own function, and the methods and constants it reached
/// whose checks are not done yet (the caller checks them and asks for
/// another round, which continues where this one stopped).
pub struct StaticRound {
    pub delta: Delta,
    pub stmt_func: FuncId,
    pub unchecked: Vec<MethodId>,
    pub unchecked_consts: Vec<ConstId>,
}

/// Where a block function was written (`Lowerer::block_calls`): the call
/// it was given to, the block's span, and the method whose body holds it.
pub type BlockCall = (
    quarz_syntax::ast::NodeId,
    quarz_syntax::Span,
    Option<MethodId>,
);

/// Field handles' `get`/`set` on captured variables: the frame depth and
/// slot read, and the variable's type there (`None`: not known), #918.
pub type HandleUses = Vec<(u32, u32, Option<quarz_types::Type>)>;

#[derive(Default)]
pub struct Lowerer {
    /// The tables the declarations decide, kept across the rounds and
    /// rebuilt for what the `static` statements changed (`kept`, #717):
    /// completed by each round (`rtworld::fill`). Built again when the
    /// class graph changes.
    kept: Option<kept::Kept>,
    /// The last epoch any kept tables reached: tables built again go on
    /// from it, so that an epoch a reader holds from the tables before
    /// never names a sync of the new ones (`kept::Kept::changed_since`).
    epochs: u64,
    /// The kept tables' epoch the safety net ran over every row at
    /// (`declare`): the next `lower` ships those rows, which must not have
    /// changed since; without it, `lower` reports them
    /// (`QUARZ_WITNESS_NET`).
    netted: Option<u64>,
    /// The classes some field default of which was left for a later
    /// static round (its expression not checked yet, or its function
    /// dropped), and the kept tables' epoch the last round's defaults were
    /// lowered at (`lower_static`).
    defaults_waiting: HashSet<ClassId>,
    defaults_epoch: u64,
    /// Lowering for a compile-time run (docs/14): every method is lazy,
    /// reached from the statement, and one whose body is not checked yet
    /// is reported instead of lowered.
    static_mode: bool,
    unchecked: Vec<MethodId>,
    unchecked_consts: Vec<ConstId>,
    /// Functions a static round lowered but its statement did not reach
    /// (a field default, a constant, what an invalidated layout made
    /// lowered again): their references are followed by the next round
    /// that reaches them, or else by the final lowering (`lower`), which
    /// must lower what they call.
    unwalked: HashSet<FuncId>,
    /// The number of methods the last `lower` (not a static round) saw:
    /// the next one reaches those added since whose name it reached.
    final_known: usize,
    /// The symbols of the program so far (`rtworld::declared_symbols`),
    /// in the order they were found, each once: extend-only, as the
    /// world's lists are, so that a round adds only what is new.
    pub(crate) symbols: Vec<String>,
    pub(crate) symbol_set: rustc_hash::FxHashSet<String>,
    /// How much of the world `declared_symbols` has taken: its symbol
    /// literals, its methods, and each class's fields.
    pub(crate) symbol_marks: (usize, usize, Vec<usize>),
    /// What each function refers to, for the static rounds' walks
    /// (`walk_refs`), by function id.
    walk_refs: Vec<Option<std::rc::Rc<WalkRefs>>>,
    /// The methods by name the static rounds walk with
    /// (`methods_by_name`), for the world of this number of methods,
    /// extended with those added since: a method is appended, never
    /// renamed or removed, within a check; `forget` (the REPL's rollback,
    /// which gives ids again) drops it (#1070).
    names_kept: (usize, MethodsByName),
    /// The walk of the last static round, by its statement, callee and
    /// world (numbers of methods and classes), and the `static_skip` it
    /// left methods out by: continued by the next round of the same
    /// statement (`lower_static`), not by a class-end hook's after the
    /// class's statements ran.
    #[allow(clippy::type_complexity)]
    last_walk: Option<(
        (quarz_syntax::ast::NodeId, MethodId, usize, usize),
        HashSet<ClassId>,
        StaticWalk,
    )>,
    /// `overrides_of`, for the world of this number of classes: each with
    /// the number of methods it was found among.
    #[allow(clippy::type_complexity)]
    overrides_cache: (
        usize,
        HashMap<MethodId, (usize, std::rc::Rc<Vec<MethodId>>)>,
    ),
    /// `bounded_overrides`, for the world of this number of classes and
    /// extensions: each with the number of `overrides_of` it filtered.
    #[allow(clippy::type_complexity)]
    bounded_cache: (
        (usize, usize),
        HashMap<(MethodId, Box<[ClassId]>), (usize, std::rc::Rc<Vec<MethodId>>)>,
    ),
    /// In a static round: the classes whose `static` statements have not
    /// all run (and their descendants). A reach by one of the names the
    /// runtime calls by (`shake::RUNTIME_NAMES`: `to_s`, `initialize`,
    /// `hash`...) leaves their methods out: their bodies
    /// may use members not generated yet. A call that resolves to one,
    /// or a reach by another name, still gets it.
    pub static_skip: HashSet<ClassId>,
    /// The statement function of the previous static round, reused when
    /// the next round is for the same statement.
    static_stmt_func: Option<(quarz_syntax::ast::NodeId, FuncId)>,
    /// The functions of the rounds before this one, by id (the runner
    /// of `static` statements hands each round's back): what a lifted
    /// block's function is copied from.
    pub done: Vec<Function>,
    /// The call each block function was written at, the block's span, and
    /// the method whose body holds it (`None`: a file's top level), for
    /// the generation of methods from blocks (docs/14 §5).
    pub block_calls: HashMap<FuncId, BlockCall>,
    /// Of those, the blocks given to `def_method`, `def_class_method` or
    /// `def_initialize`: generated methods' bodies, which a static
    /// statement does not run (`lifted_block`).
    pub lifted_funcs: HashSet<FuncId>,
    /// The types of the `JSON.decode[T]` calls whose `T` mentions a type
    /// parameter (in a block a generated method carries it into), by
    /// their markers' numbers (`quarz_types::json_decode::deferred`).
    pub decode_deferred: Vec<quarz_types::Type>,
    /// The constants of block functions holding such a marker: by
    /// function, each constant's index and the marker's number.
    pub decode_markers: HashMap<FuncId, Vec<(u32, usize)>>,
    /// By block function: the field handles' `get`/`set` on a captured
    /// variable, its frame depth and slot as the function reads it, and the
    /// variable's type there (`None`: not known), which a handle is
    /// checked against at its use (`lift::handle_uses`, #918).
    pub handle_uses: HashMap<FuncId, HandleUses>,
    /// A generating call (`def_method`, `def_class_method`,
    /// `def_initialize`, `def_field`) or a `field_ref` written in the body
    /// of a generic method: the
    /// type parameters the values it is passed under
    /// `quarz_ir::TYPE_ARG_VALUES` stand for, in order, with their
    /// bounds (docs/14 §5).
    pub carried_type_params:
        HashMap<quarz_syntax::ast::NodeId, Vec<(quarz_types::TypeParamId, Vec<quarz_types::Type>)>>,
    pub(crate) method_funcs: Vec<Option<FuncId>>,
    pub(crate) const_funcs: Vec<Option<FuncId>>,
    /// Whether a quoted block's tree is built once, by a constant of its
    /// own (docs/14 §6): in the final lowering, whose world no longer
    /// grows, so that the constants can follow the checker's. The REPL
    /// and compile-time runs build it at each call.
    pub(crate) quoted_once: bool,
    /// Tests only: the inliner's table with no observable class, so that
    /// copies are made where it releases (`inline_return_tests`).
    #[cfg(test)]
    pub(crate) table_releasing_nothing_observable: bool,
    /// Those constants, after the world's: each builds a tree.
    pub(crate) quoted_consts: Vec<RtConst>,
    /// The number the next quoted call site lowered gets (`Quoted#site`):
    /// kept across REPL inputs, and from the compile-time runs into the
    /// final lowering, so that no two sites of a process share one.
    pub(crate) next_quoted_site: i64,
    /// The site and the tree's constant (when built once) of each quoted
    /// call lowered in this round, by file and node: a body lowered more
    /// than once (an `ensure`'s, on each way out) is one site. A new round
    /// (its world grown) numbers its sites anew.
    pub(crate) quoted_sites: HashMap<(u32, quarz_syntax::ast::NodeId), (i64, Option<ConstId>)>,
    /// #1576's warnings found so far: (file, span start, span end) of a
    /// conversion that reads its local for the last time.
    pub(crate) drain_warnings: Vec<(u32, u32, u32)>,
    /// The constant each `static(...)` site's value was made into, in
    /// the final lowering (`FnBuilder::static_constant`).
    pub(crate) static_consts: HashMap<quarz_syntax::ast::NodeId, ConstId>,
    /// Set by the function being built when a `static(...)` in it had no
    /// value yet (a compile-time run reached it before the expressions
    /// were evaluated) and was lowered as its call (docs/14 §8).
    pub(crate) static_fallback: bool,
    /// The methods, constants and field defaults lowered so, lowered
    /// again once the values are known (`relower_static_fallbacks`).
    static_fallbacks: Vec<FallbackOwner>,
    pub(crate) field_default_funcs: HashMap<(ClassId, usize), FuncId>,
    /// Whether an instance of the class (one of a subclass included) may
    /// have a `deinitialize`: its `initialize` marks where the object
    /// becomes usable (`Inst::MarkUsable`).
    pub(crate) may_deinitialize: HashMap<ClassId, bool>,
    next_func: FuncId,
    /// Functions of the current round, by id minus `round_base`.
    pending: Vec<Option<Function>>,
    round_base: FuncId,
    /// Source files by index, for line numbers: shared with the static
    /// runner, which hands them to each compile-time round (#1070: not
    /// copied, texts and all, per round).
    pub(crate) files: std::rc::Rc<Vec<SourceFile>>,
    /// The methods something takes the place of at run time
    /// (`World::overridden_methods` over the override table): a call of
    /// one may dispatch elsewhere (`RtMethod::overridden`, #715).
    pub(crate) overridden: HashSet<MethodId>,
    /// The calls made by name, in `QUARZ_BY_NAME=strict` mode
    /// (`quarz_ir::by_name`): the command reports each as an error.
    pub by_name_sites: Vec<by_name::Site>,
    /// How many calls on a dead path enclose what is being lowered (their
    /// arguments and blocks, nested functions included): every call by
    /// name there is a dead context (#1333's count).
    pub(crate) dead_depth: u32,
    /// The receivers of the dead calls `dead_depth` counts, innermost
    /// last: a receiver is evaluated before its call, so it is lowered
    /// outside that call's depth (`FnBuilder::expr`).
    pub(crate) dead_recvs: Vec<u32>,
    /// Where each class's declared fields live (see `layout`).
    pub(crate) layouts: Vec<layout::Layout>,
    /// The prelude's methods are lowered only once something lowered may
    /// call them (most programs use a small part of it): the methods and
    /// names reached so far, kept across REPL inputs. Reachability is
    /// `quarz_ir::shake`'s, by name.
    reached: Vec<bool>,
    reached_names: HashSet<String>,
    /// Lowered functions of this round whose references were followed.
    scanned: usize,
    /// The static rounds' world (#1057 PR 4), kept and updated in place
    /// from one round to the next; never the final lowering's, which fills
    /// a copy of the declared tables from scratch (`lower` drops it).
    static_world: Option<StaticWorld>,
}

/// `Lowerer`'s `static_world`: the world, the kept tables' epoch it was
/// last updated at, and the field default functions as they were then.
struct StaticWorld {
    world: std::sync::Arc<RtWorld>,
    epoch: u64,
    defaults: HashMap<(ClassId, usize), FuncId>,
}

/// What a static round's statement reaches (`Lowerer::walk_all`), walked
/// afresh each round.
#[derive(Default)]
struct StaticWalk {
    /// Methods reached, by id.
    methods: Vec<bool>,
    /// Calls resolved to these, with the classes bounding their
    /// receivers (`None`: any), whose overrides were reached.
    targets: HashSet<(MethodId, Option<Box<[ClassId]>>)>,
    names: HashSet<String>,
    /// The names the runtime calls by for what was walked (`walk_runtime`),
    /// and those to walk: the natives reached call them.
    runtime: HashSet<&'static str>,
    runtime_todo: Vec<&'static str>,
    /// Walking the methods of a name the runtime calls by
    /// (`walk_runtime`): a native among them calls what that name's
    /// calls do (`shake::calls_for`), not all its own kind calls.
    via_runtime: bool,
    /// The natives reached otherwise, whose own kind's calls
    /// (`shake::native_calls`) were walked.
    natives: HashSet<MethodId>,
    /// Functions walked or to walk, by id.
    funcs: Vec<bool>,
    todo: Vec<FuncId>,
    /// Methods reached with no function yet: lowered next.
    lower: Vec<MethodId>,
    /// Methods and constants reached but not lowered, their checks not
    /// done yet: lowered in the statement's next round.
    retry: Vec<MethodId>,
    retry_consts: Vec<ConstId>,
    /// `Lowerer::builds_of`, by class and `recv`, for this round.
    #[allow(clippy::type_complexity)]
    builds: HashMap<(ClassId, bool), std::rc::Rc<(Vec<MethodId>, Vec<FuncId>)>>,
}

/// What a lowered function refers to, for a static round's walk.
#[derive(Default)]
struct WalkRefs {
    /// Calls resolved to these (their overrides may run), with the
    /// classes bounding their receivers (`Ref::Bounded`; `None`: any).
    targets: Vec<(MethodId, Option<Box<[ClassId]>>)>,
    /// Methods run as they are (`super`, a function, an `initialize`).
    methods: Vec<MethodId>,
    /// Names called by name (sorted, once each).
    names: Vec<String>,
    /// Names the runtime calls by for an instruction (sorted, once each).
    runtime: Vec<&'static str>,
    consts: Vec<ConstId>,
    /// Blocks' functions, and inlined ones.
    funcs: Vec<FuncId>,
    /// Constructions: the class, and whether on a receiver.
    builds: Vec<(ClassId, bool)>,
}

/// What a function lowered with a `static(...)` as its call belongs to.
#[derive(Clone, Copy, Debug, PartialEq)]
enum FallbackOwner {
    Method(MethodId),
    Const(ConstId),
    FieldDefault(ClassId, usize),
}

impl Lowerer {
    /// Lower again what was lowered while a `static(...)` in it had no
    /// value (`static_fallback`): the program must bake the value, not
    /// call (docs/14 §8). Its old functions stay, unreferenced.
    pub fn relower_static_fallbacks(&mut self) {
        self.last_walk = None;
        for owner in std::mem::take(&mut self.static_fallbacks) {
            match owner {
                // As `invalidate_layout` does: lowered again where they are
                // next lowered (still `reached`, for the lazy ones).
                FallbackOwner::Method(m) => {
                    if let Some(f) = self.method_funcs.get_mut(m as usize) {
                        *f = None;
                    }
                }
                FallbackOwner::Const(c) => {
                    if let Some(f) = self.const_funcs.get_mut(c as usize) {
                        *f = None;
                    }
                }
                FallbackOwner::FieldDefault(c, i) => {
                    self.field_default_funcs.remove(&(c, i));
                    self.defaults_waiting.insert(c);
                }
            }
        }
    }

    /// Build with `f`, noting `owner` when what it builds lowered a
    /// `static(...)` as its call.
    fn noting_fallback<R>(&mut self, owner: FallbackOwner, f: impl FnOnce(&mut Self) -> R) -> R {
        let outer = std::mem::take(&mut self.static_fallback);
        let r = f(self);
        if self.static_fallback && !self.static_fallbacks.contains(&owner) {
            self.static_fallbacks.push(owner);
        }
        self.static_fallback = outer;
        r
    }

    /// The id the next function lowered gets: the functions from it on
    /// are an input's (`forget`).
    pub fn next_func_id(&self) -> FuncId {
        self.next_func
    }

    /// Forget what was lowered for the methods, constants and classes
    /// from `methods`, `consts` and `classes` on, and the functions from
    /// `funcs` on (`next_func_id`): the REPL rolled back a failed input
    /// (docs/05 §7), whose ids the next input reuses. The functions stay
    /// (their ids are not reused); nothing refers to them.
    pub fn forget(&mut self, methods: usize, consts: usize, classes: usize, funcs: FuncId) {
        self.last_walk = None;
        self.names_kept = Default::default();
        // (The ids from `methods` on are given to other methods next.)
        self.overrides_cache.1.clear();
        self.bounded_cache.1.clear();
        // (The kept tables may be for a world of the sizes a later input
        // reaches with other declarations.)
        self.kept = None;
        self.netted = None;
        self.defaults_waiting.clear();
        // (The failed input's, which may refer to the methods forgotten;
        // an earlier input's still wait for a final lowering when it
        // had nothing to run, declarations only.)
        self.unwalked.retain(|&id| id < funcs);
        self.method_funcs.truncate(methods);
        self.reached.truncate(methods);
        self.final_known = self.final_known.min(methods);
        self.const_funcs.truncate(consts);
        let class_ok = |c: &ClassId| (*c as usize) < classes;
        self.field_default_funcs.retain(|(c, _), _| class_ok(c));
        self.may_deinitialize.retain(|c, _| class_ok(c));
        self.overridden.retain(|m| (*m as usize) < methods);
        self.static_skip.retain(class_ok);
        self.unchecked.retain(|m| (*m as usize) < methods);
        self.unchecked_consts.retain(|c| (*c as usize) < consts);
        self.static_fallbacks.retain(|o| match *o {
            FallbackOwner::Method(m) => (m as usize) < methods,
            FallbackOwner::Const(c) => (c as usize) < consts,
            FallbackOwner::FieldDefault(c, _) => class_ok(&c),
        });
    }

    /// A constant whose initializer `init` builds a quoted block's tree
    /// (docs/14 §6), after the world's constants: its id.
    pub(crate) fn add_quoted_const(
        &mut self,
        world: &World,
        file: u32,
        line: u32,
        init: FuncId,
    ) -> ConstId {
        let id = (world.consts.len() + self.quoted_consts.len()) as ConstId;
        self.quoted_consts.push(RtConst {
            name: format!("<value at line {line}>"),
            owner: None,
            init: Some(init),
            file,
        });
        id
    }

    pub fn new() -> Lowerer {
        Lowerer::default()
    }

    /// #1576's warnings for `quarz check`, which does not lower the
    /// program: only the functions holding a site in the program's own
    /// files (`Output::drain_sites`, `own`) are lowered, a method's body
    /// through `lower_method`, top-level code through its unit's, a
    /// constant's or a field's initializer through `FnBuilder::init`, each
    /// decided as `finish` decides it (`quarz_ir::live` on the function as
    /// lowered). The tables `declare` built are their context. Returns
    /// (file, span start, span end).
    pub fn drain_warnings_of(
        &mut self,
        world: &World,
        out: &Output,
        units: &[UnitInput],
        files: Vec<SourceFile>,
        own: &dyn Fn(u32) -> bool,
    ) -> Vec<(u32, u32, u32)> {
        use quarz_types::check::SelfOwner;
        // (Only what is decided here: the static rounds lowered before the
        // sites were known.)
        self.drain_warnings.clear();
        self.static_mode = false;
        self.static_world = None;
        // (A round of its own, as `lower` starts one: the functions made
        // here are numbered from `next_func`.)
        self.round_base = self.next_func;
        self.quoted_sites.clear();
        self.pending.clear();
        self.files = std::rc::Rc::new(files);
        self.sync_tables(world, out);
        if self.method_funcs.len() < world.methods.len() {
            self.method_funcs.resize(world.methods.len(), None);
        }
        if self.reached.len() < world.methods.len() {
            self.reached.resize(world.methods.len(), false);
        }
        let mut methods: Vec<MethodId> = Vec::new();
        let mut unit_files: Vec<u32> = Vec::new();
        let mut inits: HashSet<u32> = HashSet::default();
        for site in out.drain_sites.values().filter(|s| own(s.file)) {
            match site.owner {
                SelfOwner::Method(m) => methods.push(m),
                SelfOwner::Unit(f) => unit_files.push(f),
                SelfOwner::InitExpr(e) => {
                    inits.insert(e);
                }
                // (No site's: the owner is the root frame's, by
                // `Checker::self_owner`.)
                SelfOwner::Block(_) | SelfOwner::Init => {}
            }
        }
        methods.sort_unstable();
        methods.dedup();
        unit_files.sort_unstable();
        unit_files.dedup();
        // (A method a static round lowered already was lowered before the
        // sites were known: lowered again here, its function then
        // dropped with the lowerer, which `check` does not keep.)
        for mid in methods {
            self.method_funcs[mid as usize] = None;
            self.lower_method(world, out, mid);
        }
        for u in units.iter().filter(|u| unit_files.contains(&u.file)) {
            let id = self.alloc_func();
            let f = FnBuilder::top_level(self, world, out, u);
            self.set_func(id, f);
        }
        // (The initializers holding one. A `static` statement's is not
        // found here, nor told by `run`: it has run already.)
        let consts =
            (world.consts.iter()).filter_map(|c| Some((c.file, c.owner, c.value.as_ref()?)));
        let defaults = world.classes.iter().flat_map(|class| {
            (class.fields.iter())
                .filter_map(|f| Some((class.file, Some(class.id), f.default.as_ref()?)))
        });
        for (file, class, value) in consts.chain(defaults) {
            if inits.contains(&value.id) {
                let id = self.alloc_func();
                let name = "initializer".to_string();
                let f = FnBuilder::init(self, world, out, name, file, class, value);
                self.set_func(id, f);
            }
        }
        let mut warnings = std::mem::take(&mut self.drain_warnings);
        warnings.sort_unstable();
        warnings.dedup();
        warnings
    }

    /// Build the tables the declarations of a checked program decide, with
    /// their witness rows (`rtworld::declared`), and run the safety net
    /// over the rows: its errors (`net_errors`), which refuse the program.
    /// Called by the `quarz` command's front ends after a check without
    /// errors (`quarz check`, `run`, `build`, `test`), so the net sees
    /// every program the command accepts; the next `lower` takes the
    /// tables of a program without errors instead of building them again
    /// (it builds them itself, the same way but with no net, when nothing
    /// called this: a caller of `lower_checked`, a test's harness).
    pub fn declare(
        &mut self,
        world: &World,
        out: &Output,
        own: &dyn Fn(quarz_types::witness_net::Decl) -> bool,
    ) -> Vec<quarz_types::FileDiagnostic> {
        self.sync_tables(world, out);
        let kept = self.kept.as_ref().expect("synced above");
        let errors = rows_errors(world, &kept.rt, own, false);
        self.netted = errors.is_empty().then(|| kept.epoch());
        errors
    }

    pub(crate) fn alloc_func(&mut self) -> FuncId {
        let id = self.next_func;
        self.next_func += 1;
        self.pending.push(None);
        id
    }

    pub(crate) fn set_func(&mut self, id: FuncId, f: Function) {
        self.pending[(id - self.round_base) as usize] = Some(f);
    }

    /// Lower everything new in `world` plus the given unit bodies.
    pub fn lower(
        &mut self,
        world: &World,
        out: &Output,
        units: &[UnitInput],
        files: Vec<SourceFile>,
    ) -> Delta {
        self.static_mode = false;
        // (What a program is run or built with is filled from scratch,
        // never from the static rounds' world, #1057 PR 4.)
        self.static_world = None;
        self.round_base = self.next_func;
        self.quoted_sites.clear();
        self.pending.clear();
        self.files = std::rc::Rc::new(files);
        // (#1333's count: which files this lowering saw, so that a part
        // of the corpus that lowered nothing does not read as zero.)
        if quarz_ir::by_name::reporting() {
            let names: Vec<&str> = (self.files.iter())
                .map(|f| f.name.as_str())
                .filter(|n| !n.is_empty() && *n != "<prelude>")
                .collect();
            quarz_ir::by_name::report(&[
                ("kind", "lowered"),
                ("files", &names.len().to_string()),
                ("main", names.last().copied().unwrap_or("")),
            ]);
        }
        self.sync_tables(world, out);

        // Methods.
        if self.method_funcs.len() < world.methods.len() {
            self.method_funcs.resize(world.methods.len(), None);
        }
        // (The methods new since the last of these: the static rounds
        // between them grow `reached` without lowering every method.)
        let known = self.final_known.min(world.methods.len());
        self.final_known = world.methods.len();
        if self.reached.len() < world.methods.len() {
            self.reached.resize(world.methods.len(), false);
        }
        for mid in 0..world.methods.len() {
            if !self.lazy(world, world.methods[mid].file) || self.reached[mid] {
                self.lower_method(world, out, mid as MethodId);
            }
        }
        // Constants.
        if self.const_funcs.len() < world.consts.len() {
            self.const_funcs.resize(world.consts.len(), None);
        }
        for cid in 0..world.consts.len() {
            if self.const_funcs[cid].is_some() {
                continue;
            }
            let c = &world.consts[cid];
            let Some(value) = &c.value else { continue };
            let id = self.alloc_func();
            self.const_funcs[cid] = Some(id);
            let name = format!("const {}", c.name);
            let f = FnBuilder::init(self, world, out, name, c.file, c.owner, value);
            self.set_func(id, f);
        }
        // Field defaults: each by the class that declares it, which its
        // subclasses (in later units too) share.
        for class in &world.classes {
            let fields = world.all_fields(class.id);
            let own = fields.len().saturating_sub(class.fields.len());
            for (i, (field, _)) in fields.iter().enumerate().skip(own) {
                if self.field_default_funcs.contains_key(&(class.id, i)) {
                    continue;
                }
                let name = format!("default of {}#@{}", class.name, field.name);
                let f = if let Some(default) = &field.default {
                    let id = self.alloc_func();
                    self.field_default_funcs.insert((class.id, i), id);
                    let f = FnBuilder::init(
                        self,
                        world,
                        out,
                        name,
                        class.file,
                        Some(class.id),
                        default,
                    );
                    (id, f)
                } else if let Some(baked) = &field.baked_default {
                    let id = self.alloc_func();
                    self.field_default_funcs.insert((class.id, i), id);
                    (id, self.baked_init(name, class.file, baked))
                } else {
                    continue;
                };
                self.set_func(f.0, f.1);
            }
        }
        // Unit bodies.
        let mut lowered_units = Vec::new();
        for u in units {
            let id = self.alloc_func();
            let f = FnBuilder::top_level(self, world, out, u);
            self.set_func(id, f);
            lowered_units.push(Unit {
                file: u.file,
                name: u.name.clone(),
                main_class: u.main_class,
                body: id,
            });
        }
        // The prelude methods what was lowered may call, and theirs.
        self.scanned = 0;
        let by_name = methods_by_name(world);
        let mut work: Vec<MethodId> = Vec::new();
        for n in quarz_ir::shake::RUNTIME_NAMES {
            self.reach_name(world, n, &by_name, &mut work);
        }
        // What static rounds lowered without following (no statement
        // reached it): its references, as this round's.
        let mut unwalked: Vec<FuncId> = std::mem::take(&mut self.unwalked).into_iter().collect();
        unwalked.sort_unstable();
        for fid in unwalked {
            let Some(f) = self.done.get(fid as usize) else {
                continue;
            };
            let mut methods = Vec::new();
            let mut names = Vec::new();
            quarz_ir::shake::refs(f, &mut |r| match r {
                quarz_ir::shake::Ref::Method(m) => methods.push(m),
                quarz_ir::shake::Ref::Name(n) => names.push(n.to_string()),
                _ => {}
            });
            // (A method a static walk reached already, `super`'s or an
            // `initialize`, may not have had its name reached: what the
            // final lowering reaches a call by.)
            for m in methods {
                let Some(method) = world.methods.get(m as usize) else {
                    continue;
                };
                let name = method.name.clone();
                self.reach_method(world, m, &by_name, &mut work);
                self.reach_name(world, &name, &by_name, &mut work);
            }
            for n in names {
                self.reach_name(world, &n, &by_name, &mut work);
            }
        }
        // Methods new this round (a REPL input requiring a library) whose
        // name an earlier round reached: callable already.
        for mid in known..world.methods.len() {
            if self
                .reached_names
                .contains(world.methods[mid].name.as_str())
            {
                self.reach_method(world, mid as MethodId, &by_name, &mut work);
            }
        }
        self.reach_all(world, out, &by_name, &mut work);
        let functions: Vec<Function> = self
            .pending
            .drain(..)
            .map(|f| f.expect("function lowered"))
            .collect();
        let file_names = self.files.iter().map(|f| f.name.clone()).collect();
        let kept = self.kept.as_ref().expect("synced above");
        match self.netted.take() {
            // (The net ran over every row in `declare`: nothing may have
            // been built again since, or rows would reach the runtime
            // unchecked. Nothing declares or generates between the check
            // and the lowering.)
            Some(epoch) => assert!(
                kept.changed_since(epoch).is_some_and(|cs| cs.is_empty()),
                "internal error: the tables changed between the safety net and the lowering"
            ),
            // (The safety net's report, when `declare` did not run it.)
            None => witness_net(world, &kept.rt),
        }
        assert!(
            self.static_world.is_none(),
            "internal error: the final lowering found the static rounds' world (#1057)"
        );
        let mut rt = kept.rt.clone();
        rtworld::declared_symbols(self, world);
        rtworld::fill(&mut rt, world, self, file_names);
        self.strict_stop();
        Delta {
            world: std::sync::Arc::new(rt),
            base: self.round_base,
            functions,
            units: lowered_units,
        }
    }
}

impl Lowerer {
    /// `QUARZ_BY_NAME=strict` (#1333's count, for the generator): each
    /// call a lowering made by name is an error, and the command stops, in
    /// every lowering (a program's, the REPL's, a `static` statement's).
    /// A switch of the measurement only; without it nothing changes.
    fn strict_stop(&mut self) {
        if !quarz_ir::by_name::strict() || self.by_name_sites.is_empty() {
            return;
        }
        for site in &self.by_name_sites {
            eprintln!(
                "{}:{}:{}: error: the call of `{}` would be made by name (#1333): {} (QUARZ_BY_NAME=strict counts what a command lowers: `run`, `build`, `ir`, `test`, and the `static` statements `check` runs)",
                site.file,
                site.line,
                site.col,
                site.name,
                site.why.as_str()
            );
        }
        std::process::exit(1);
    }

    /// An initializer (a field default) that is a baked value (docs/14
    /// §5): the instructions that make it, returned.
    fn baked_init(&mut self, name: String, file: u32, baked: &quarz_types::Baked) -> Function {
        let mut baker = lift::Baker::new(&self.layouts, 1);
        let mut insts = Vec::new();
        baker.bake(&mut insts, 0, baked);
        let (nregs, consts) = baker.finish();
        let lines = vec![0; insts.len()];
        Function {
            name,
            kind: FuncKind::Init,
            file,
            nregs,
            frame_size: 0,
            param_kinds: Vec::new(),
            kw_names: Vec::new(),
            arity: 0,
            consts,
            blocks: vec![Block {
                insts,
                lines,
                term: Term::Return(0),
                term_line: 0,
                handler: None,
            }],
            inlined: Vec::new(),
            takes: Vec::new(),
            unused: Default::default(),
            self_given: false,
            scopes: Vec::new(),
            ensure_entries: Vec::new(),
        }
    }

    /// A field was added to `classes` (a class and its descendants, by
    /// `def_field` at compile time): what was lowered before assumed
    /// their layouts without it. Those functions are lowered again when
    /// next reached: the methods whose functions read or write a field
    /// of one of them or construct one (and those making a block that
    /// does), the constant initializers likewise, and the field defaults
    /// of the classes themselves (kept by field index).
    pub fn invalidate_layout(&mut self, classes: &[ClassId]) {
        self.last_walk = None;
        let touches = |f: &Function| {
            f.blocks.iter().flat_map(|b| &b.insts).any(|i| match i {
                Inst::FieldGet { class, .. } | Inst::FieldSet { class, .. } => {
                    classes.contains(class)
                }
                Inst::Call {
                    kind: CallKind::Construct { class, .. } | CallKind::ConstructRecv { class, .. },
                    ..
                } => classes.contains(class),
                _ => false,
            })
        };
        let mut stale: Vec<bool> = self.done.iter().map(touches).collect();
        // A block's function is lowered with its method's.
        loop {
            let mut changed = false;
            for (i, f) in self.done.iter().enumerate() {
                if stale[i] {
                    continue;
                }
                let makes_stale = f.blocks.iter().flat_map(|b| &b.insts).any(|inst| {
                    matches!(inst, Inst::MakeBlock { func, .. }
                        if stale.get(*func as usize).copied().unwrap_or(false))
                });
                if makes_stale {
                    stale[i] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let is_stale = |id: FuncId| stale.get(id as usize).copied().unwrap_or(false);
        // Lowered again where they are next reached: by a static round's
        // walk, or by the final lowering (still `reached`, for the lazy
        // ones).
        for m in self.method_funcs.iter_mut() {
            if m.is_some_and(is_stale) {
                *m = None;
            }
        }
        for c in self.const_funcs.iter_mut() {
            if c.is_some_and(is_stale) {
                *c = None;
            }
        }
        // A field default is kept by (class, index): the indices of the
        // classes' own fields may have moved. The next static round lowers
        // those it drops again (`defaults_waiting`).
        let waiting = &mut self.defaults_waiting;
        self.field_default_funcs.retain(|(class, _), id| {
            let keep = !is_stale(*id) && !classes.contains(class);
            if !keep {
                waiting.insert(*class);
            }
            keep
        });
    }

    /// The function of the default of field `index` of class `cid`
    /// (counting inherited fields first): the declaring class's.
    pub(crate) fn field_default(
        &self,
        world: &World,
        cid: ClassId,
        index: usize,
    ) -> Option<FuncId> {
        let mut c = Some(cid);
        while let Some(k) = c {
            if let Some(f) = self.field_default_funcs.get(&(k, index)) {
                return Some(*f);
            }
            c = match &world.class(k).superclass {
                Some(quarz_types::Type::Class(s, _)) => Some(*s),
                _ => None,
            };
        }
        None
    }
}

/// The file index of the prelude.
const PRELUDE_FILE: u32 = 0;

/// The methods of each name, in id order.
type MethodsByName = HashMap<String, Vec<MethodId>>;

fn methods_by_name(world: &World) -> MethodsByName {
    let mut by_name = MethodsByName::default();
    add_by_name(&mut by_name, world, 0);
    by_name
}

/// `by_name` extended with the methods of `world` from id `from` on.
fn add_by_name(by_name: &mut MethodsByName, world: &World, from: usize) {
    for (i, m) in world.methods.iter().enumerate().skip(from) {
        match by_name.get_mut(m.name.as_str()) {
            Some(v) => v.push(i as MethodId),
            None => {
                by_name.insert(m.name.clone(), vec![i as MethodId]);
            }
        }
    }
}

impl Lowerer {
    /// The kept methods by name (`names_kept`), brought up to `world`'s
    /// methods and taken out for a walk: put back after it with the
    /// number of methods it covers, so that a walk that does not finish
    /// leaves none kept, and the next is made afresh.
    fn names_synced(&mut self, world: &World) -> MethodsByName {
        let (seen, mut by_name) = std::mem::take(&mut self.names_kept);
        let now = world.methods.len();
        if now < seen {
            by_name = methods_by_name(world);
        } else {
            add_by_name(&mut by_name, world, seen);
        }
        if cfg!(debug_assertions) || verify_static_tables() {
            assert!(
                by_name == methods_by_name(world),
                "internal error: the lowerer's kept methods by name differ from the world's (#1070)"
            );
        }
        by_name
    }

    /// Whether the methods of `file` are lowered only once something may
    /// call them: the prelude's and the standard library's.
    fn lazy(&self, world: &World, file: u32) -> bool {
        self.static_mode || file == PRELUDE_FILE || world.std_files.contains(&file)
    }

    /// Lower method `mid` if it has a body and has not been lowered.
    fn lower_method(&mut self, world: &World, out: &Output, mid: MethodId) {
        let m = &world.methods[mid as usize];
        if self.method_funcs[mid as usize].is_some() {
            return;
        }
        if let Some(g) = &m.generated {
            // A block lifted to a method (docs/14 §5).
            let name = format!(
                "{}{}{}",
                world.class(m.owner).name,
                if m.singleton { "." } else { "#" },
                m.name
            );
            let id = self.lift(world, mid, name, g);
            self.method_funcs[mid as usize] = Some(id);
            return;
        }
        let Some(def) = &m.body else { return };
        let Some(body) = &def.body else { return };
        if self.static_mode && !m.checked {
            // Not lowerable yet: the caller checks it and comes back.
            self.unchecked.push(mid);
            self.reached[mid as usize] = false;
            return;
        }
        let id = self.alloc_func();
        self.method_funcs[mid as usize] = Some(id);
        let f = self.noting_fallback(FallbackOwner::Method(mid), |lw| {
            FnBuilder::method(lw, world, out, mid, body)
        });
        self.set_func(id, f);
    }

    /// Lower what the functions lowered so far reach, until nothing new
    /// is reached: methods by id and by name (a static round walks its
    /// statement's reach instead: `walk_all`).
    fn reach_all(
        &mut self,
        world: &World,
        out: &Output,
        by_name: &MethodsByName,
        work: &mut Vec<MethodId>,
    ) {
        loop {
            while self.scanned < self.pending.len() {
                let i = self.scanned;
                self.scanned += 1;
                let Some(f) = self.pending[i].as_ref() else {
                    continue;
                };
                let mut methods = Vec::new();
                let mut names = Vec::new();
                quarz_ir::shake::refs(f, &mut |r| match r {
                    quarz_ir::shake::Ref::Method(m) => methods.push(m),
                    quarz_ir::shake::Ref::Name(n) => names.push(n.to_string()),
                    _ => {}
                });
                for m in methods {
                    self.reach_method(world, m, by_name, work);
                }
                for n in names {
                    self.reach_name(world, &n, by_name, work);
                }
            }
            let Some(mid) = work.pop() else {
                break;
            };
            self.lower_method(world, out, mid);
        }
    }

    /// In a static round, constant `c` may be read: its initializer is
    /// lowered (once its type is checked) and walked.
    fn walk_const(&mut self, world: &World, out: &Output, c: ConstId, walk: &mut StaticWalk) {
        self.lower_const_static(world, out, c);
        match self.const_funcs.get(c as usize).copied().flatten() {
            Some(g) => self.walk_func(g, walk),
            None => {
                if world.consts[c as usize].value.is_some() && !walk.retry_consts.contains(&c) {
                    walk.retry_consts.push(c);
                }
            }
        }
    }

    /// What function `fid` refers to, for `walk_all` (`shake::reach_refs`;
    /// a construction's class apart): kept by function, as a lowered
    /// function does not change (one lowered again gets a new id).
    fn walk_refs(&mut self, fid: FuncId) -> Option<std::rc::Rc<WalkRefs>> {
        if let Some(Some(r)) = self.walk_refs.get(fid as usize) {
            return Some(r.clone());
        }
        let f = self.function(fid)?;
        let mut r = WalkRefs::default();
        quarz_ir::shake::reach_refs(f, &mut |x| match x {
            quarz_ir::shake::Ref::Method(m) => r.targets.push((m, None)),
            // (A call on `self` is reached as any: the lowering's reach
            // may be wider than a run's.)
            quarz_ir::shake::Ref::Bounded {
                method, classes, ..
            } => r.targets.push((method, classes.map(Into::into))),
            // (A call on a class value: lowered as an unbounded call, every
            // override of the method, wider than the runner's reach, which
            // reads the class side's rows, `static_run::reached`; the
            // runner's must be within what is lowered.)
            quarz_ir::shake::Ref::ClassSide { method, .. } => r.targets.push((method, None)),
            quarz_ir::shake::Ref::Exact { method, .. } => r.methods.push(method),
            quarz_ir::shake::Ref::Name(n) => r.names.push(n.to_string()),
            quarz_ir::shake::Ref::Runtime(n) => r.runtime.push(n),
            // (The `initialize`s and `deinitialize`s of the classes it
            // may build: `builds_of`.)
            quarz_ir::shake::Ref::Construct { class, init, recv } => {
                if let Some(m) = init {
                    r.methods.push(m);
                }
                r.builds.push((class, recv));
            }
            quarz_ir::shake::Ref::Const(c) => r.consts.push(c),
            quarz_ir::shake::Ref::Func(g) => r.funcs.push(g),
            _ => {}
        });
        r.names.sort_unstable();
        r.names.dedup();
        r.runtime.sort_unstable();
        r.runtime.dedup();
        let r = std::rc::Rc::new(r);
        if self.walk_refs.len() <= fid as usize {
            self.walk_refs.resize(fid as usize + 1, None);
        }
        self.walk_refs[fid as usize] = Some(r.clone());
        Some(r)
    }

    /// For a construction of `class` (`recv`: on a class method's
    /// receiver, so of a subclass too), in this round: the `initialize`
    /// methods it may run by id (a receiver's class decides; by name they
    /// are left out for the classes whose statements are still to run),
    /// the `deinitialize`s of the classes it may make and their
    /// ancestors (run when the object is released), and the field
    /// defaults of the classes it may make.
    #[allow(clippy::type_complexity)]
    fn builds_of(
        &self,
        world: &World,
        class: ClassId,
        recv: bool,
        walk: &mut StaticWalk,
    ) -> std::rc::Rc<(Vec<MethodId>, Vec<FuncId>)> {
        if let Some(b) = walk.builds.get(&(class, recv)) {
            return b.clone();
        }
        let mut inits = Vec::new();
        let mut defaults = Vec::new();
        for c in &world.classes {
            if c.id != class && !(recv && world.class_is_a_at_run_time(c.id, class)) {
                continue;
            }
            if recv {
                if let Some(ids) = c.methods.get("initialize") {
                    inits.extend(ids.iter().copied());
                }
            }
            for a in world.ancestor_ids_at_run_time(c.id) {
                if let Some(ids) = world.class(a).methods.get("deinitialize") {
                    inits.extend(ids.iter().copied());
                }
            }
            for i in 0..world.all_fields(c.id).len() {
                if let Some(d) = self.field_default(world, c.id, i) {
                    defaults.push(d);
                }
            }
        }
        let b = std::rc::Rc::new((inits, defaults));
        walk.builds.insert((class, recv), b.clone());
        b
    }

    /// In static mode, a constant's initializer when it is reached: only
    /// once its type is checked (`const_type`), else reported.
    fn lower_const_static(&mut self, world: &World, out: &Output, cid: ConstId) {
        if self.const_funcs.len() < world.consts.len() {
            self.const_funcs.resize(world.consts.len(), None);
        }
        if self.const_funcs[cid as usize].is_some() {
            return;
        }
        let c = &world.consts[cid as usize];
        let Some(value) = &c.value else { return };
        if c.ty.is_none() {
            if !self.unchecked_consts.contains(&cid) {
                self.unchecked_consts.push(cid);
            }
            return;
        }
        let id = self.alloc_func();
        self.const_funcs[cid as usize] = Some(id);
        let name = format!("const {}", c.name);
        let f = self.noting_fallback(FallbackOwner::Const(cid), |lw| {
            FnBuilder::init(lw, world, out, name, c.file, c.owner, value)
        });
        self.set_func(id, f);
    }

    /// The functions of class `cid`'s own field defaults whose
    /// expressions are checked and not lowered yet (`field_default_funcs`):
    /// a static round's step for one class. Whether one was left because
    /// its expression is not checked yet.
    fn lower_field_defaults_of(&mut self, world: &World, out: &Output, cid: ClassId) -> bool {
        let mut left = false;
        let class_info = world.class(cid);
        let fields = world.all_fields(class_info.id);
        let own = fields.len().saturating_sub(class_info.fields.len());
        for (i, (field, _)) in fields.iter().enumerate().skip(own) {
            if self.field_default_funcs.contains_key(&(class_info.id, i)) {
                continue;
            }
            let name = format!("default of {}#@{}", class_info.name, field.name);
            if let Some(baked) = &field.baked_default {
                let id = self.alloc_func();
                self.field_default_funcs.insert((class_info.id, i), id);
                let f = self.baked_init(name, class_info.file, baked);
                self.set_func(id, f);
                continue;
            }
            let Some(default) = &field.default else {
                continue;
            };
            if !out.node_types.contains_key(&default.id) {
                left = true;
                continue;
            }
            let id = self.alloc_func();
            self.field_default_funcs.insert((class_info.id, i), id);
            let f = self.noting_fallback(FallbackOwner::FieldDefault(class_info.id, i), |lw| {
                FnBuilder::init(
                    lw,
                    world,
                    out,
                    name,
                    class_info.file,
                    Some(class_info.id),
                    default,
                )
            });
            self.set_func(id, f);
        }
        left
    }

    /// The oracle's check (`QUARZ_VERIFY_STATIC_TABLES`, #717) that a
    /// static round left no default of class `cid` unlowered that
    /// `lower_field_defaults_of` would lower: every class's, as the
    /// rounds lowered them before the kept tables.
    fn assert_defaults_lowered(&self, world: &World, out: &Output, cid: ClassId) {
        let class_info = world.class(cid);
        let fields = world.all_fields(cid);
        let own = fields.len().saturating_sub(class_info.fields.len());
        for (i, (field, _)) in fields.iter().enumerate().skip(own) {
            let due = field.baked_default.is_some()
                || field
                    .default
                    .as_ref()
                    .is_some_and(|d| out.node_types.contains_key(&d.id));
            assert!(
                !due || self.field_default_funcs.contains_key(&(cid, i)),
                "internal error (QUARZ_VERIFY_STATIC_TABLES): the default of `{}#@{}` is not lowered (#717)",
                class_info.name,
                field.name
            );
        }
    }

    /// The kept tables brought up to `world` (`kept::Kept::sync`, or built
    /// from nothing for another class graph), with the overridden set and
    /// the layouts; compared with the tables built from nothing when the
    /// oracle asks (`QUARZ_VERIFY_STATIC_TABLES`).
    fn sync_tables(&mut self, world: &World, out: &Output) {
        let stats = match &mut self.kept {
            Some(k) if k.fits(world) => k.sync(world, out, &mut self.layouts),
            _ => {
                self.kept = Some(kept::Kept::build(
                    world,
                    out,
                    &mut self.layouts,
                    self.epochs + 1,
                ));
                kept::SyncStats {
                    full: true,
                    classes: world.classes.len(),
                    methods: world.methods.len(),
                    ..Default::default()
                }
            }
        };
        let k = self.kept.as_ref().expect("synced above");
        self.epochs = k.epoch();
        self.overridden = k.overridden.clone();
        kept::record_stats(&stats);
        if kept::verify_enabled() {
            kept::verify(world, out, k, &self.layouts);
        }
    }

    /// The kept tables' epoch (`kept::Kept::changed_since`): what the
    /// readers keeping rows of their own (the static runner's reflection
    /// and safety net) compare with.
    pub fn tables_epoch(&self) -> u64 {
        self.kept.as_ref().map_or(0, |k| k.epoch())
    }

    /// The world of a static round (#1057 PR 4): the kept one, updated in
    /// place, or, the first time and after the kept tables were built
    /// again (a REPL input, a later unit), a copy of the declared tables
    /// filled from scratch. The update copies from the declared tables
    /// (`Kept::rebuild`'s) the rows of the classes rebuilt since the last
    /// round, their methods' and the new methods' rows, and the tables
    /// `rebuild` assembles; then fills the dirty classes (`static_dirty`)
    /// and the rest (`rtworld::fill_rest`, every method and constant, made
    /// for everything every round). A debug build, or
    /// `QUARZ_VERIFY_STATIC_TABLES`, compares it with a fresh fill.
    fn update_static_world(
        &mut self,
        world: &World,
        file_names: Vec<String>,
    ) -> std::sync::Arc<RtWorld> {
        rtworld::declared_symbols(self, world);
        let epoch = self.tables_epoch();
        let kept = self.kept.as_ref().expect("synced above");
        let changed = match &self.static_world {
            Some(sw) if sw.world.classes.len() == kept.rt.classes.len() => {
                kept.changed_since(sw.epoch)
            }
            _ => None,
        };
        let Some(changed) = changed else {
            let mut rt = kept.rt.clone();
            rtworld::fill(&mut rt, world, self, file_names);
            let rt = std::sync::Arc::new(rt);
            self.static_world = Some(StaticWorld {
                world: rt.clone(),
                epoch,
                defaults: self.field_default_funcs.clone(),
            });
            return rt;
        };
        let dirty = self.static_dirty(world, &changed);
        let mut sw = self.static_world.take().expect("matched above");
        {
            let kept = self.kept.as_ref().expect("synced above");
            // (Another holder makes `make_mut` copy: today's cost, counted
            // with `QUARZ_COUNT_STATIC_COPIES`.)
            let holders = std::sync::Arc::strong_count(&sw.world);
            if holders > 1 && std::env::var_os("QUARZ_COUNT_STATIC_COPIES").is_some() {
                eprintln!("quarz: the static rounds' world copied ({holders} holders)");
            }
            let w = std::sync::Arc::make_mut(&mut sw.world);
            for &c in &changed {
                w.classes[c as usize] = kept.rt.classes[c as usize].clone();
                for &m in kept.owned_methods(c) {
                    if let Some(row) = w.methods.get_mut(m as usize) {
                        *row = kept.rt.methods[m as usize].clone();
                    }
                }
            }
            let n = w.methods.len();
            w.methods.extend(kept.rt.methods[n..].iter().cloned());
            w.include_overrides = kept.rt.include_overrides.clone();
            w.witness_record = kept.rt.witness_record.clone();
            w.override_rows = kept.rt.override_rows.clone();
            w.witness_rows = kept.rt.witness_rows.clone();
            w.class_override_rows = kept.rt.class_override_rows.clone();
            w.json_serializable = kept.rt.json_serializable.clone();
            w.compares_with = kept.rt.compares_with.clone();
            rtworld::fill_classes(w, world, self, Some(&dirty));
            rtworld::fill_rest(w, world, self, file_names.clone());
        }
        if cfg!(debug_assertions) || verify_static_tables() {
            let mut fresh = self.kept.as_ref().expect("synced above").rt.clone();
            rtworld::fill(&mut fresh, world, self, file_names);
            // (The whole struct is compared: a field `first_difference`
            // does not name is still a difference.)
            if fresh != *sw.world {
                let diff = first_difference(&fresh, &sw.world)
                    .unwrap_or_else(|| "a field `first_difference` does not name".to_string());
                panic!(
                    "internal error: the static rounds' world differs from a fresh fill: {diff} (#1057)"
                );
            }
        }
        sw.epoch = epoch;
        sw.defaults = self.field_default_funcs.clone();
        let rt = sw.world.clone();
        self.static_world = Some(sw);
        rt
    }

    /// The classes whose fields `rtworld::fill_classes` must make again
    /// for the static rounds' world, defined here alone: those whose kept
    /// rows `Kept::rebuild` made again since the last round (`changed`:
    /// a generated method, field or `initialize`, a hook's generation,
    /// with their descendants, #717's D(X)); those whose layout changed,
    /// which only `rebuild` changes, for the same classes; and those
    /// whose field default functions changed since (a default lowered
    /// later, or dropped by `invalidate_layout`), with their descendants,
    /// whose fields take an inherited default (`field_default`).
    fn static_dirty(&self, world: &World, changed: &[ClassId]) -> HashSet<ClassId> {
        let mut dirty: HashSet<ClassId> = changed.iter().copied().collect();
        let old = &self.static_world.as_ref().expect("kept").defaults;
        let mut moved: HashSet<ClassId> = HashSet::default();
        for (key, f) in &self.field_default_funcs {
            if old.get(key) != Some(f) {
                moved.insert(key.0);
            }
        }
        for key in old.keys() {
            if !self.field_default_funcs.contains_key(key) {
                moved.insert(key.0);
            }
        }
        if !moved.is_empty() {
            for c in 0..world.classes.len() as ClassId {
                if world
                    .superclass_chain(c)
                    .iter()
                    .chain([&c])
                    .any(|k| moved.contains(k))
                {
                    dirty.insert(c);
                }
            }
        }
        dirty
    }

    /// The function a field's default was lowered to: the field `name`
    /// that `class` declares, by the index this lowering keys it with.
    pub fn field_default_func(&self, world: &World, class: ClassId, name: &str) -> Option<FuncId> {
        let i = world
            .all_fields(class)
            .iter()
            .position(|(f, _)| f.name == name)?;
        self.field_default_funcs.get(&(class, i)).copied()
    }

    /// The classes whose kept rows were rebuilt after `epoch`, or `None`
    /// when everything was (or no tables are kept, or they have not read
    /// every event of `world`).
    pub fn tables_changed_since(&self, world: &World, epoch: u64) -> Option<Vec<ClassId>> {
        let k = self.kept.as_ref()?;
        if !k.fits(world) || !k.synced(world) {
            return None;
        }
        k.changed_since(epoch)
    }

    /// Lower a class body's `static` statement (docs/14) with what it
    /// reaches, for a compile-time run: the statement as an init function
    /// (its `self` the class), the `static def` it calls, and every method
    /// and constant those reach. A method whose body is not checked yet is
    /// returned in `unchecked` rather than lowered: the caller checks it
    /// and calls again, which continues from the functions already made.
    #[allow(clippy::too_many_arguments)]
    pub fn lower_static(
        &mut self,
        world: &World,
        out: &Output,
        stmt: &Expr,
        class: ClassId,
        file: u32,
        callee: MethodId,
        files: std::rc::Rc<Vec<SourceFile>>,
    ) -> StaticRound {
        self.static_mode = true;
        self.unchecked.clear();
        self.unchecked_consts.clear();
        self.round_base = self.next_func;
        self.quoted_sites.clear();
        self.pending.clear();
        self.files = files;
        self.sync_tables(world, out);
        if self.method_funcs.len() < world.methods.len() {
            self.method_funcs.resize(world.methods.len(), None);
        }
        if self.reached.len() < world.methods.len() {
            self.reached.resize(world.methods.len(), false);
        }
        // Field defaults whose expressions are checked (a construction
        // at compile time needs them): of the classes the kept tables
        // rebuilt since the last round (a field generated into them), and
        // of those with a default left for later.
        let kept = self.kept.as_ref().expect("synced above");
        let classes: Vec<ClassId> = match kept.changed_since(self.defaults_epoch) {
            Some(mut cs) => {
                cs.extend(self.defaults_waiting.drain());
                cs.sort_unstable();
                cs.dedup();
                cs
            }
            None => {
                self.defaults_waiting.clear();
                (0..world.classes.len() as ClassId).collect()
            }
        };
        self.defaults_epoch = kept.epoch();
        for c in classes {
            if self.lower_field_defaults_of(world, out, c) {
                self.defaults_waiting.insert(c);
            }
        }
        if kept::verify_enabled() {
            for c in 0..world.classes.len() as ClassId {
                self.assert_defaults_lowered(world, out, c);
            }
        }
        let stmt_func = match self.static_stmt_func {
            Some((id, f)) if id == stmt.id => f,
            _ => {
                let fid = self.alloc_func();
                let f = FnBuilder::init(
                    self,
                    world,
                    out,
                    "static statement".to_string(),
                    file,
                    Some(class),
                    stmt,
                );
                self.set_func(fid, f);
                self.static_stmt_func = Some((stmt.id, fid));
                fid
            }
        };
        // What the statement reaches, walked afresh each round from its
        // function, through the functions lowered before as well as this
        // round's: a method is lowered (and so checked) only once the
        // statement may run it, not because an earlier statement's reach
        // or a function lowered for another reason calls it (docs/14 §7).
        // The next round of the same statement (once what this one
        // returned unchecked is checked) continues this one's walk: the
        // world has the same methods, and only what was left unlowered,
        // and the field defaults lowered since, are new to it.
        let by_name = self.names_synced(world);
        let key = (stmt.id, callee, world.methods.len(), world.classes.len());
        let mut walk = match self.last_walk.take() {
            Some((k, skip, mut w)) if k == key && skip == self.static_skip => {
                for m in std::mem::take(&mut w.retry) {
                    w.lower.push(m);
                }
                for c in std::mem::take(&mut w.retry_consts) {
                    self.walk_const(world, out, c, &mut w);
                }
                let builds: Vec<(ClassId, bool)> = w.builds.keys().copied().collect();
                w.builds.clear();
                for (class, recv) in builds {
                    let b = self.builds_of(world, class, recv, &mut w);
                    for &g in b.1.iter() {
                        self.walk_func(g, &mut w);
                    }
                }
                w
            }
            _ => {
                // No seed of the names the runtime calls by
                // (`shake::RUNTIME_NAMES`, which compiled programs keep):
                // the walk reaches those it calls for what it walks, as
                // the runner's `bad_reach` counts them (docs/14 §7; #387).
                // Every by-name call the runtime makes has such a source
                // (the audit on #387, of quarz-vm and quarz-aot):
                //
                //   name               from
                //   to_s, inspect      Interpolate, NoMatch; natives
                //                      (printing, `format`, `join`...)
                //   ==, hash           Equal, CaseEq, MakeHash; natives
                //   <=>                CaseEq; natives (sorts, `clamp`...)
                //   !=, + - * / % < <= > >=
                //                      a `BinOp` without a method (by name)
                //   <<                 Interpolate into a non-builder
                //   each, next, rewind, status, to_json, succ,
                //   each_slice, each_cons, each_char,
                //   each_with_index_pairs, times, upto, downto, step
                //                      natives (`shake::NATIVE_NAMES`)
                //   initialize         a construction (`builds_of`), a
                //                      data type's `with` (`walk_method`)
                //   deinitialize       a construction (`builds_of`)
                //   ===, eql?, message, call
                //                      nothing calls them by name
                let mut w = StaticWalk::default();
                self.walk_target(world, callee, None, &by_name, &mut w);
                self.walk_func(stmt_func, &mut w);
                w
            }
        };
        self.walk_all(world, out, &by_name, &mut walk);
        self.names_kept = (world.methods.len(), by_name);
        // This round's functions the statement does not reach: followed
        // later (`unwalked`).
        let walked = |id: FuncId| walk.funcs.get(id as usize).copied().unwrap_or(false);
        for i in 0..self.pending.len() {
            let id = self.round_base + i as FuncId;
            if !walked(id) {
                self.unwalked.insert(id);
            }
        }
        self.unwalked.retain(|&id| !walked(id));
        self.last_walk = Some((key, self.static_skip.clone(), walk));
        let functions: Vec<Function> = self
            .pending
            .drain(..)
            .map(|f| f.expect("function lowered"))
            .collect();
        let file_names = self.files.iter().map(|f| f.name.clone()).collect();
        let rt = self.update_static_world(world, file_names);
        self.static_mode = false;
        if quarz_ir::by_name::reporting() {
            quarz_ir::by_name::report(&[("kind", "lowered"), ("files", "0"), ("main", "<static>")]);
        }
        self.strict_stop();
        StaticRound {
            delta: Delta {
                world: rt,
                base: self.round_base,
                functions,
                units: Vec::new(),
            },
            stmt_func,
            unchecked: std::mem::take(&mut self.unchecked),
            unchecked_consts: std::mem::take(&mut self.unchecked_consts),
        }
    }

    /// Method `mid` may be called: so may every method of its name (and
    /// the one it is an alias of); a prelude one goes to `work`. (A
    /// static round walks its statement's reach instead: `walk_method`.)
    fn reach_method(
        &mut self,
        world: &World,
        mid: MethodId,
        by_name: &MethodsByName,
        work: &mut Vec<MethodId>,
    ) {
        let Some(seen) = self.reached.get_mut(mid as usize) else {
            return;
        };
        if *seen {
            return;
        }
        *seen = true;
        let m = &world.methods[mid as usize];
        if self.lazy(world, m.file) && self.method_funcs[mid as usize].is_none() {
            work.push(mid);
        }
        if let Some(orig) = m.alias_of {
            self.reach_method(world, orig, by_name, work);
        }
        // A field reader nothing overrides is a field read once linked
        // (`cha::rewrite`): it calls no method of its name.
        let plain_reader =
            matches!(m.synth, quarz_types::Synth::FieldGet(_)) && !self.overridden.contains(&m.id);
        if !plain_reader {
            self.reach_name(world, &m.name, by_name, work);
        }
    }

    /// In a static round, method `mid` may run: it is lowered (once
    /// checked) and its function walked; noted `reached` for the final
    /// lowering, which lowers the lazy methods so noted.
    fn walk_method(&mut self, world: &World, mid: MethodId, walk: &mut StaticWalk) {
        let i = mid as usize;
        if i >= self.reached.len() {
            return;
        }
        // What the runtime runs for a native: its calls by name on the
        // values it is given (`shake::native_calls`), as the runner's
        // `reached` counts them; for one the runtime calls by name,
        // those of the name only (`walk_runtime`). (Before the check
        // below: a native reached by a runtime name first may be reached
        // by a call later.)
        let m = &world.methods[i];
        if is_native_code(m) && !walk.via_runtime && walk.natives.insert(mid) {
            let calls = quarz_ir::shake::native_calls(&m.native_key(world));
            walk.runtime_todo.extend_from_slice(calls);
        }
        if walk.methods.len() <= i {
            walk.methods.resize(self.reached.len(), false);
        }
        if walk.methods[i] {
            return;
        }
        walk.methods[i] = true;
        self.reached[mid as usize] = true;
        let m = &world.methods[mid as usize];
        if let Some(orig) = m.alias_of {
            self.walk_method(world, orig, walk);
        }
        // (A data type's `with` runs the type's `initialize`s:
        // `Interp`'s `DataWith`.)
        if m.synth == quarz_types::Synth::DataWith {
            let owner = m.owner;
            if let Some(ids) = world.class(owner).methods.get("initialize") {
                for &init in ids.clone().iter() {
                    self.walk_method(world, init, walk);
                }
            }
        }
        match self.method_funcs[mid as usize] {
            Some(f) => self.walk_func(f, walk),
            None => walk.lower.push(mid),
        }
    }

    /// In a static round, a call resolved to `mid`: it and the methods a
    /// receiver's lookup may find for it instead
    /// (`quarz_ir::may_dispatch_to`), not theirs in turn (dispatch is one step; docs/14 §7). With `bound`,
    /// the receiver is an instance of one of those classes or of a
    /// subclass: only the overrides its lookup may find (`may_receive`).
    fn walk_target(
        &mut self,
        world: &World,
        mid: MethodId,
        bound: Option<&[ClassId]>,
        by_name: &MethodsByName,
        walk: &mut StaticWalk,
    ) {
        self.walk_method(world, mid, walk);
        // (Any receiver's reach covers a bounded one's.)
        if walk.targets.contains(&(mid, None)) || !walk.targets.insert((mid, bound.map(Into::into)))
        {
            return;
        }
        let m = &world.methods[mid as usize];
        // (Not those of the classes whose statements are still to
        // run for a name the runtime calls, as `walk_name` leaves
        // them out: their bodies may use what is still to be
        // generated, and a dispatch to one before then finds no
        // body.)
        let runtime_name = quarz_ir::shake::RUNTIME_NAMES.contains(&m.name.as_str());
        let overrides = match bound {
            None => self.overrides_of(world, mid, by_name),
            Some(b) => self.bounded_overrides(world, mid, b, by_name),
        };
        for o in overrides.iter() {
            if !(runtime_name && self.static_skip.contains(&world.methods[*o as usize].owner)) {
                self.walk_method(world, *o, walk);
            }
        }
    }

    /// `overrides_of(mid)` that a receiver bounded by `bound` may find
    /// (`may_receive`), kept as `overrides_of` is (`may_receive` looks
    /// through every class): a static round's walk asks again for what
    /// the previous rounds' did.
    fn bounded_overrides(
        &mut self,
        world: &World,
        mid: MethodId,
        bound: &[ClassId],
        by_name: &MethodsByName,
    ) -> std::rc::Rc<Vec<MethodId>> {
        let all = self.overrides_of(world, mid, by_name);
        let shape = (world.classes.len(), world.extensions.len());
        if self.bounded_cache.0 != shape {
            self.bounded_cache = (shape, HashMap::default());
        }
        let key = (mid, Box::<[ClassId]>::from(bound));
        let (from, mut o) = match self.bounded_cache.1.get(&key) {
            Some((n, o)) if *n == all.len() => return o.clone(),
            Some((n, o)) => (*n, (**o).clone()),
            None => (0, Vec::new()),
        };
        o.extend(
            all[from..]
                .iter()
                .copied()
                .filter(|&x| may_receive(world, x, bound)),
        );
        let o = std::rc::Rc::new(o);
        self.bounded_cache.1.insert(key, (all.len(), o.clone()));
        o
    }

    /// The methods that may run for a call resolved to `mid`
    /// (`quarz_ir::may_dispatch_to`), kept while the world has the same
    /// classes: the static rounds' walks ask for the same ones again.
    /// Methods added since (generated by a statement) are tested when next
    /// asked.
    fn overrides_of(
        &mut self,
        world: &World,
        mid: MethodId,
        by_name: &MethodsByName,
    ) -> std::rc::Rc<Vec<MethodId>> {
        if self.overrides_cache.0 != world.classes.len() {
            self.overrides_cache = (world.classes.len(), HashMap::default());
        }
        let name = world.methods[mid as usize].name.as_str();
        let methods = world.methods.len();
        let (from, mut o) = match self.overrides_cache.1.get(&mid) {
            Some((n, o)) if *n == methods => return o.clone(),
            Some((n, o)) => (*n, (**o).clone()),
            None => (0, Vec::new()),
        };
        // (`by_name` lists a name's methods in id order.)
        if let Some(ms) = by_name.get(name) {
            let start = ms.partition_point(|&m| (m as usize) < from);
            o.extend(
                ms[start..]
                    .iter()
                    .copied()
                    .filter(|&x| x != mid && quarz_ir::may_dispatch_to(world, x, mid)),
            );
        }
        let o = std::rc::Rc::new(o);
        self.overrides_cache.1.insert(mid, (methods, o.clone()));
        o
    }

    /// In a static round, a method called `name` may run (but those of
    /// the classes whose statements are still to run, for a name the
    /// runtime calls: `static_skip`).
    fn walk_name(
        &mut self,
        world: &World,
        name: &str,
        by_name: &MethodsByName,
        walk: &mut StaticWalk,
    ) {
        // (Once by a call and once by the runtime, `walk_runtime`, which
        // keeps its own set: a native differs by which.)
        if !walk.via_runtime {
            if walk.names.contains(name) {
                return;
            }
            walk.names.insert(name.to_string());
        }
        let runtime_name =
            !self.static_skip.is_empty() && quarz_ir::shake::RUNTIME_NAMES.contains(&name);
        let mut skipped = false;
        for &m in by_name.get(name).map(|v| v.as_slice()).unwrap_or(&[]) {
            if runtime_name && self.static_skip.contains(&world.methods[m as usize].owner) {
                skipped = true;
                continue;
            }
            self.walk_method(world, m, walk);
        }
        // (For the final lowering: methods of the name added later are
        // callable already.)
        if !skipped {
            self.reached_names.insert(name.to_string());
        }
    }

    /// In a static round, the runtime calls a method named `name` on a
    /// value it was given (for an instruction or a native reached): the
    /// methods of the name (`walk_name`), and what a native among them
    /// calls by name in turn (`shake::calls_for`), as the runner's
    /// `bad_reach` counts them.
    fn walk_runtime(
        &mut self,
        world: &World,
        name: &'static str,
        by_name: &MethodsByName,
        walk: &mut StaticWalk,
    ) {
        if !walk.runtime.insert(name) {
            return;
        }
        let before = std::mem::replace(&mut walk.via_runtime, true);
        self.walk_name(world, name, by_name, walk);
        walk.via_runtime = before;
        // (Each native of the name: what it calls when called by it,
        // `shake::calls_as`, #394.)
        for &m in by_name.get(name).map(|v| v.as_slice()).unwrap_or(&[]) {
            let method = &world.methods[m as usize];
            if is_native_code(method) {
                walk.runtime_todo
                    .extend(quarz_ir::shake::calls_as(&method.native_key(world), name));
            }
        }
    }

    /// In a static round, function `fid` (lowered in this round or an
    /// earlier one) may run: its references are followed.
    fn walk_func(&mut self, fid: FuncId, walk: &mut StaticWalk) {
        let i = fid as usize;
        if walk.funcs.len() <= i {
            walk.funcs
                .resize((self.next_func as usize).max(i + 1), false);
        }
        if !walk.funcs[i] {
            walk.funcs[i] = true;
            walk.todo.push(fid);
        }
    }

    /// Whether function `g` is a block given to `def_method`,
    /// `def_class_method` or `def_initialize` (`lifted_funcs`): a
    /// generated method's body, which a static statement does not run.
    pub fn lifted_block(&self, g: FuncId) -> bool {
        self.lifted_funcs.contains(&g)
    }

    /// Function `fid`, lowered in this round or an earlier one.
    fn function(&self, fid: FuncId) -> Option<&Function> {
        if fid >= self.round_base {
            self.pending
                .get((fid - self.round_base) as usize)
                .and_then(|f| f.as_ref())
        } else {
            self.done.get(fid as usize)
        }
    }

    /// Follow what the functions walked so far refer to, lowering the
    /// methods reached, until nothing new is: what a run may reach
    /// (`shake::reach_refs`, as the runner's `bad_reach` walks): a
    /// symbol value names no method, a construction reaches its
    /// `initialize` (its class's, or by name outside the classes whose
    /// statements are still to run) and its class's field defaults, a
    /// `super` or a function call its method, a block its function.
    fn walk_all(
        &mut self,
        world: &World,
        out: &Output,
        by_name: &MethodsByName,
        walk: &mut StaticWalk,
    ) {
        loop {
            if let Some(fid) = walk.todo.pop() {
                let Some(refs) = self.walk_refs(fid) else {
                    continue;
                };
                for &(class, recv) in refs.builds.iter() {
                    let b = self.builds_of(world, class, recv, walk);
                    for &g in b.1.iter() {
                        self.walk_func(g, walk);
                    }
                    for &m in b.0.iter() {
                        self.walk_method(world, m, walk);
                    }
                }
                for &g in refs.funcs.iter() {
                    // (Not a block given to `def_method` and its kin: it
                    // becomes a method's body, which the statement does
                    // not run; docs/14 §5. It is lowered, and checked,
                    // where the generated method is reached.)
                    if !self.lifted_block(g) {
                        self.walk_func(g, walk);
                    }
                }
                for &m in refs.methods.iter() {
                    self.walk_method(world, m, walk);
                }
                for (m, bound) in refs.targets.iter() {
                    self.walk_target(world, *m, bound.as_deref(), by_name, walk);
                }
                for n in refs.names.iter() {
                    self.walk_name(world, n, by_name, walk);
                }
                for &n in refs.runtime.iter() {
                    self.walk_runtime(world, n, by_name, walk);
                }
                for &c in refs.consts.iter() {
                    self.walk_const(world, out, c, walk);
                }
                continue;
            }
            if let Some(n) = walk.runtime_todo.pop() {
                self.walk_runtime(world, n, by_name, walk);
                continue;
            }
            let Some(mid) = walk.lower.pop() else {
                break;
            };
            self.lower_method(world, out, mid);
            match self.method_funcs[mid as usize] {
                Some(g) => self.walk_func(g, walk),
                // (Not checked yet: the next round, once it is.)
                None => walk.retry.push(mid),
            }
        }
    }

    /// A method called `name` may be called.
    fn reach_name(
        &mut self,
        world: &World,
        name: &str,
        by_name: &MethodsByName,
        work: &mut Vec<MethodId>,
    ) {
        if self.reached_names.contains(name) {
            return;
        }
        for &m in by_name.get(name).map(|v| v.as_slice()).unwrap_or(&[]) {
            self.reach_method(world, m, by_name, work);
        }
        self.reached_names.insert(name.to_string());
    }
}

/// Whether method `m` is a native the runtime runs (`RtMethod::native_key`
/// is set): not a synthesized one (an `attr_reader`, a data type's
/// methods), which the runtime runs by its `Synth`.
fn is_native_code(m: &quarz_types::MethodInfo) -> bool {
    m.is_native && m.synth == quarz_types::Synth::None
}

/// Whether a receiver that is an instance of one of `classes` or of a
/// subclass may find `o` by its lookup (`static_run::may_receive`
/// alike): `o` belongs to an ancestor of such a class, or to a module
/// an extension makes some class conform to (which the ancestors do not
/// show). A receiver's static type that is a class gives `classes`
/// (`Inst::Call::recv_classes`; docs/14 §7).
fn may_receive(world: &World, o: MethodId, classes: &[ClassId]) -> bool {
    let owner = world.methods[o as usize].owner;
    if world.class(owner).kind == quarz_types::ClassKind::Module
        && world.extensions.iter().any(|e| {
            e.includes
                .iter()
                .any(|t| matches!(t, quarz_types::Type::Class(m, _) if world.class_is_a_at_run_time(*m, owner)))
        })
    {
        return true;
    }
    classes.iter().any(|&c| {
        world.class_is_a_at_run_time(c, owner)
            || world.classes.iter().any(|d| {
                world.class_is_a_at_run_time(d.id, c) && world.class_is_a_at_run_time(d.id, owner)
            })
    })
}

/// Lower a whole checked program into a module. `files` are the source
/// files by index (0 = the prelude), used for line numbers.
pub fn lower_checked(checked: &Checked, files: &[SourceFile]) -> Module {
    lower_checked_with(Lowerer::new(), checked, files)
}

/// `lower_checked` continuing `lw`, the lowerer the `static` statements
/// ran with (docs/14 §5): its functions so far (`Lowerer::done`) are the
/// program's first, and the bodies of the methods they generated are
/// copied from them.
/// #1576's warnings under `quarz check`: `Lowerer::drain_warnings_of`
/// over the program's units and files, for the sites in files `own`
/// keeps.
pub fn drain_warnings_checked(
    mut lw: Lowerer,
    checked: &Checked,
    files: &[SourceFile],
    own: &dyn Fn(u32) -> bool,
) -> Vec<(u32, u32, u32)> {
    let max_file = checked.units.iter().map(|u| u.file).max().unwrap_or(0);
    let mut all: Vec<SourceFile> = files.to_vec();
    while all.len() <= max_file as usize {
        let name = checked
            .units
            .iter()
            .find(|u| u.file as usize == all.len())
            .map(|u| u.name.clone())
            .unwrap_or_default();
        all.push(SourceFile::new(name, ""));
    }
    let inputs: Vec<UnitInput> = checked
        .units
        .iter()
        .map(|u| UnitInput {
            file: u.file,
            name: u.name.clone(),
            main_class: u.main_class,
            body: &u.body,
            repl: false,
        })
        .collect();
    lw.drain_warnings_of(&checked.world, &checked.output, &inputs, all, own)
}

pub fn lower_checked_with(mut lw: Lowerer, checked: &Checked, files: &[SourceFile]) -> Module {
    let max_file = checked.units.iter().map(|u| u.file).max().unwrap_or(0);
    let mut all: Vec<SourceFile> = files.to_vec();
    while all.len() <= max_file as usize {
        let name = checked
            .units
            .iter()
            .find(|u| u.file as usize == all.len())
            .map(|u| u.name.clone())
            .unwrap_or_default();
        all.push(SourceFile::new(name, ""));
    }
    let inputs: Vec<UnitInput> = checked
        .units
        .iter()
        .map(|u| UnitInput {
            file: u.file,
            name: u.name.clone(),
            main_class: u.main_class,
            body: &u.body,
            repl: false,
        })
        .collect();
    lw.quoted_once = true;
    lw.relower_static_fallbacks();
    // (#1576's warnings of the functions the static rounds lowered are
    // kept: they are not lowered again.)
    let delta = lw.lower(&checked.world, &checked.output, &inputs, all);
    // (#1576's, decided on each function as lowered, before any pass.)
    let mut warnings = std::mem::take(&mut lw.drain_warnings);
    warnings.sort_unstable();
    warnings.dedup();
    let mut functions = std::mem::take(&mut lw.done);
    assert_eq!(functions.len(), delta.base as usize);
    functions.extend(delta.functions);
    // After each pass, what it must leave (`verify`).
    let check = |functions: &[Function], stage| verify::check(functions, &delta.world, stage);
    check(&functions, verify::Stage::Lowered);
    // (Checked: the passes do not keep them up.)
    for f in &mut functions {
        f.ensure_entries = Vec::new();
    }
    cha::rewrite(&mut functions, &delta.world);
    check(&functions, verify::Stage::Cha);
    devirt::devirtualize(&mut functions, &delta.world);
    devirt::negate_eq(&mut functions, &delta.world);
    check(&functions, verify::Stage::Devirt);
    let observable = observable::observable_classes(&checked.world, &delta.world);
    #[cfg(test)]
    let observable = if lw.table_releasing_nothing_observable {
        observable::Observable {
            classes: vec![false; delta.world.classes.len()],
        }
    } else {
        observable
    };
    inline::inline_calls(
        &mut functions,
        &delta.world.methods,
        &delta.world.classes,
        &observable,
        2,
    );
    check(&functions, verify::Stage::Inline);
    // (A function no block needs a frame for any more keeps its captured
    // variables in registers, #1285.)
    demote::demote_frames(&mut functions);
    check(&functions, verify::Stage::Demote);
    sroa::scalar_replace(&mut functions, &delta.world.methods, &delta.world.classes);
    check(&functions, verify::Stage::Sroa);
    // (Each round checked against its input, `verify::copyprop_round`.)
    copyprop::propagate_copies(&mut functions);
    check(&functions, verify::Stage::Copyprop);
    // (Here: `drop_unobserved` moves the releases nothing can tell from
    // an earlier one up to a last use.)
    verify::check_released_at_exits(
        &functions,
        &inline::Tables {
            methods: &delta.world.methods,
            classes: &delta.world.classes,
            observable: &observable.classes,
        },
    );
    release::drop_unobserved(&mut functions, &delta.world.methods, &delta.world.builtin);
    check(&functions, verify::Stage::Release);
    borrow::mark_borrows(&mut functions);
    check(&functions, verify::Stage::Borrow);
    // What `Task.blocking` may move out of its caller's frame (#478).
    let blocking: Vec<bool> = delta
        .world
        .methods
        .iter()
        .map(|m| m.native_key.as_deref() == Some("Task.blocking"))
        .collect();
    quarz_ir::live::blocking_takes(&mut functions, &blocking);
    let tables = inline::Tables {
        methods: &delta.world.methods,
        classes: &delta.world.classes,
        observable: &observable.classes,
    };
    // (While the scopes stand: `regshare` ends them.)
    handler_clear::clear_at_handlers(&mut functions, &tables);
    verify::check_handler_entries(&functions, &tables);
    let before = verify::enabled().then(|| functions.clone());
    let maps = regshare::share_registers(&mut functions, &tables);
    if let Some(before) = before {
        verify::check_regshare(&before, &functions, &maps, &delta.world, &tables);
    }
    check(&functions, verify::Stage::Regshare);
    // Last: where values move rather than copy, for every way the
    // functions run.
    mark_moves(&mut functions, &delta.world);
    check(&functions, verify::Stage::Moves);
    Module {
        // (The final lowering's own world, held by no one else.)
        world: std::sync::Arc::try_unwrap(delta.world).unwrap_or_else(|w| (*w).clone()),
        functions,
        units: delta.units,
        warnings,
    }
}

/// Where values move rather than copy in `functions`, each on its own: the
/// last step of `lower_checked_with`, for functions that run with no other
/// pass (a REPL input's, #1995). Without it a value also stays in the
/// temporary it was made in, and is released when that register is
/// written again or the function ends, not where its variable is.
pub fn mark_moves(functions: &mut [Function], world: &RtWorld) {
    let in_place: Vec<bool> = (world.methods.iter())
        .map(|m| {
            m.native_key
                .as_deref()
                .is_some_and(|k| quarz_ir::live::IN_PLACE_NATIVES.contains(&k))
        })
        .collect();
    for f in functions.iter_mut() {
        let heap = quarz_ir::live::heap_possible(f, &world.methods);
        quarz_ir::live::mark_moves(f, &heap);
        quarz_ir::live::own_dying_receivers(f, &in_place);
        quarz_ir::live::take_dying_fields(f, &world.classes, &world.builtin);
    }
}

/// The safety net's errors over the rows of `world` (`rtworld::declared`,
/// `quarz_types::witness_net::errors`), without keeping the tables: for a
/// REPL input, whose lowering builds them again over the session's world.
pub fn net_errors(
    world: &World,
    out: &Output,
    own: &dyn Fn(quarz_types::witness_net::Decl) -> bool,
) -> Vec<quarz_types::FileDiagnostic> {
    rows_errors(world, &rtworld::declared(world, out), own, false)
}

/// The safety net over the rows of tables already built (a compile-time
/// round's, `Lowerer::lower_static`, #645): the rows of `classes` (all
/// when `None`) checked, and the errors among them. The runner keeps the
/// others' verdicts across rounds: a verdict reads only its row and what
/// a static phase does not change (#717).
#[allow(clippy::type_complexity)]
pub fn rows_net_of(
    world: &World,
    rt: &quarz_ir::RtWorld,
    own: &dyn Fn(quarz_types::witness_net::Decl) -> bool,
    classes: Option<&[ClassId]>,
) -> (
    Vec<quarz_types::witness_net::Checked>,
    Vec<quarz_types::FileDiagnostic>,
) {
    witness_net(world, rt);
    let checked = quarz_types::witness_net::check_where(
        world,
        &rt.override_rows,
        &rt.witness_rows,
        &rt.class_override_rows,
        &|c| classes.is_none_or(|cs| cs.binary_search(&c).is_ok()),
    );
    let errors = quarz_types::witness_net::errors(world, &checked, own, true);
    (checked, errors)
}

/// Whether the oracle over the tables kept across a static phase's rounds
/// runs (`QUARZ_VERIFY_STATIC_TABLES`, #717).
pub fn verify_static_tables() -> bool {
    kept::verify_enabled()
}

/// The net over `rt`'s rows: the report `QUARZ_WITNESS_NET` asks for, and
/// the errors (`round`: a compile-time round's net,
/// `quarz_types::witness_net::errors`).
fn rows_errors(
    world: &World,
    rt: &quarz_ir::RtWorld,
    own: &dyn Fn(quarz_types::witness_net::Decl) -> bool,
    round: bool,
) -> Vec<quarz_types::FileDiagnostic> {
    witness_net(world, rt);
    let checked = quarz_types::witness_net::check(
        world,
        &rt.override_rows,
        &rt.witness_rows,
        &rt.class_override_rows,
    );
    quarz_types::witness_net::errors(world, &checked, own, round)
}

/// The safety net's report over the rows just built, on stderr, when
/// `QUARZ_WITNESS_NET` asks for it (report-only):
/// `report` checks every row (`quarz_types::witness_net`), `rows` prints
/// the rows themselves (`RtWorld::witness_row_lines`), to compare with the
/// rows a compiled program keeps after `shake`.
fn witness_net(world: &World, rt: &quarz_ir::RtWorld) {
    let Ok(mode) = std::env::var("QUARZ_WITNESS_NET") else {
        return;
    };
    match mode.as_str() {
        "report" => {
            // (The rows name classes and methods by the World's ids:
            // `rtworld::build` maps them one to one.)
            assert!(
                rt.classes.len() == world.classes.len() && rt.methods.len() == world.methods.len(),
                "internal error: the runtime's ids are not the World's"
            );
            let checked = quarz_types::witness_net::check(
                world,
                &rt.override_rows,
                &rt.witness_rows,
                &rt.class_override_rows,
            );
            for line in quarz_types::witness_net::report(world, &checked) {
                eprintln!("{line}");
            }
        }
        "rows" => {
            for line in rt.witness_row_lines("lowered") {
                eprintln!("{line}");
            }
        }
        _ => {}
    }
}

/// Where two run-time worlds first differ, field by field, naming the
/// class, method or table (the static rounds' world's check, #1057 PR 4).
fn first_difference(fresh: &RtWorld, kept: &RtWorld) -> Option<String> {
    if fresh.classes.len() != kept.classes.len() {
        return Some(format!(
            "the number of classes ({} fresh, {} kept)",
            fresh.classes.len(),
            kept.classes.len()
        ));
    }
    for (i, (a, b)) in fresh.classes.iter().zip(&kept.classes).enumerate() {
        if a != b {
            let what = if a.ivars != b.ivars {
                "ivars"
            } else if a.fields != b.fields {
                "fields"
            } else {
                "row"
            };
            return Some(format!("class `{}` (#{i}), its {what}", a.name));
        }
    }
    if fresh.methods.len() != kept.methods.len() {
        return Some(format!(
            "the number of methods ({} fresh, {} kept)",
            fresh.methods.len(),
            kept.methods.len()
        ));
    }
    for (i, (a, b)) in fresh.methods.iter().zip(&kept.methods).enumerate() {
        if a != b {
            let what = if a.func != b.func {
                "func"
            } else if a.overridden != b.overridden {
                "overridden"
            } else {
                "row"
            };
            return Some(format!(
                "method `{}` of class #{} (#{i}), its {what}",
                a.name, a.owner
            ));
        }
    }
    let tables: [(&str, bool); 15] = [
        ("consts", fresh.consts == kept.consts),
        ("extensions", fresh.extensions == kept.extensions),
        (
            "witness_record",
            fresh.witness_record == kept.witness_record,
        ),
        (
            "deferred_conformance",
            fresh.deferred_conformance == kept.deferred_conformance,
        ),
        ("override_rows", fresh.override_rows == kept.override_rows),
        ("witness_rows", fresh.witness_rows == kept.witness_rows),
        (
            "class_override_rows",
            fresh.class_override_rows == kept.class_override_rows,
        ),
        (
            "include_overrides",
            fresh.include_overrides == kept.include_overrides,
        ),
        (
            "std_method_ids",
            fresh.std_method_ids == kept.std_method_ids,
        ),
        (
            "json_native_classes",
            fresh.json_native_classes == kept.json_native_classes,
        ),
        (
            "json_serializable",
            fresh.json_serializable == kept.json_serializable,
        ),
        ("compares_with", fresh.compares_with == kept.compares_with),
        ("top", fresh.top == kept.top),
        ("builtin", fresh.builtin == kept.builtin),
        (
            "file_names and file_mains",
            fresh.file_names == kept.file_names && fresh.file_mains == kept.file_mains,
        ),
    ];
    tables
        .iter()
        .find(|(_, same)| !same)
        .map(|(name, _)| format!("the table `{name}`"))
}

#[cfg(test)]
mod exit_tests;

#[cfg(test)]
mod json_decode_tests {
    /// The descriptor prefix the tree shake and the native read is the one
    /// quarz-types writes (neither crate sees the other).
    #[test]
    fn the_prefixes_agree() {
        assert_eq!(quarz_ir::JSON_TYPE_PREFIX, quarz_types::json_decode::PREFIX);
    }
}

#[cfg(test)]
mod inline_return_tests {
    //! #1944: a block's `return` copied into its method releases the
    //! block's registers, then the callee's, before the method's own go at
    //! its exit. Programs reach it since #2060's item D (the rows of
    //! `inline_narrow_1946` with a block that returns out); here the
    //! inliner is run on the shapes by themselves, with a table that says
    //! nothing is observable.
    use super::*;
    use quarz_syntax::{parse, parse_with_bases};
    use quarz_types::load::unit_base;
    use quarz_types::{check, PRELUDE_SOURCE};

    const SRC: &str = "class Y
  def with(&blk: (Int) -> Int) -> Int
    r = yield 1
    r
  end
end
class Z
  def nonlocal(y: Y) -> Int
    y.with do |i|
      return 5 if i == 1
      i
    end
  end
end
p Z.new.nonlocal(Y.new)
";

    fn checked() -> Checked {
        let prelude = parse(PRELUDE_SOURCE);
        let base = unit_base(0);
        let parsed = parse_with_bases(SRC, base, base);
        let (checked, diags) = check(&prelude.program, &parsed.program);
        assert!(diags.iter().all(|(_, d)| !d.is_error()), "{diags:?}");
        checked.expect("checked")
    }

    fn files(checked: &Checked) -> Vec<SourceFile> {
        let max_file = checked.units.iter().map(|u| u.file).max().unwrap_or(0);
        (0..=max_file)
            .map(|_| SourceFile::new(String::new(), ""))
            .collect()
    }

    /// `Z#nonlocal` after inlining, with a table of no observable class.
    fn nonlocal() -> Function {
        let checked = checked();
        let files = files(&checked);
        let inputs: Vec<UnitInput> = checked
            .units
            .iter()
            .map(|u| UnitInput {
                file: u.file,
                name: u.name.clone(),
                main_class: u.main_class,
                body: &u.body,
                repl: false,
            })
            .collect();
        let mut lw = Lowerer::new();
        lw.quoted_once = true;
        let delta = lw.lower(&checked.world, &checked.output, &inputs, files);
        let mut functions = std::mem::take(&mut lw.done);
        functions.extend(delta.functions);
        cha::rewrite(&mut functions, &delta.world);
        devirt::devirtualize(&mut functions, &delta.world);
        let observable = observable::Observable {
            classes: vec![false; delta.world.classes.len()],
        };
        inline::inline_calls(
            &mut functions,
            &delta.world.methods,
            &delta.world.classes,
            &observable,
            2,
        );
        functions
            .into_iter()
            .find(|f| f.name == "Z#nonlocal")
            .expect("Z#nonlocal")
    }

    /// The block's `return` as copied: the block of `f` ending in a
    /// `Return`, which is not the method's own end (`i` falls through to
    /// the yield's continuation).
    fn returns(f: &Function) -> Vec<&Block> {
        f.blocks
            .iter()
            .filter(|b| matches!(b.term, Term::Return(_)))
            .collect()
    }

    #[test]
    fn a_copied_return_ends_the_block_then_the_callee() {
        // (With no observable class: the jump's releases are every
        // program's, whatever the table says, #2128.)
        copied_return_in_order(&nonlocal());
    }

    fn copied_return_in_order(f: &Function) {
        assert!(!calls_with_a_block(f), "`with` copied:\n{f:?}");
        // The copied `return 5`: its value moved out, the block's range
        // cleared, what the callee releases released (#2117: nothing
        // here, where `with` holds an `Int`; the fixture
        // `return_always_2117` has the callees that do), the callee's
        // range cleared, the moved value returned.
        let found = returns(f).into_iter().any(|b| {
            let Term::Return(v) = b.term else {
                return false;
            };
            let Some((Inst::ClearRegs { from: cf, to: ct }, before)) = b.insts.split_last() else {
                return false;
            };
            // (The callee's own variables, inside its range.)
            let released = (before.iter().rev())
                .take_while(|i| matches!(i, Inst::Release { src } if (*cf..*ct).contains(src)))
                .count();
            let before = &before[..before.len() - released];
            match before {
                [.., Inst::Move { dst, .. }, Inst::ClearRegs { from: bf, to: bt }] => {
                    // The callee's range starts past the caller's own
                    // registers, where the value waits; the block's lies
                    // past the callee's.
                    *dst == v && v < *cf && cf < ct && ct <= bf && bf < bt
                }
                _ => false,
            }
        });
        assert!(found, "no copied return releasing in order:\n{f:?}");
    }

    /// Whether `f` still calls a method with a block (`with` not copied).
    fn calls_with_a_block(f: &Function) -> bool {
        f.blocks
            .iter()
            .flat_map(|b| &b.insts)
            .any(|i| matches!(i, Inst::Call { block: Some(_), .. }))
    }

    /// The copy goes through every pass after the inliner, and the QIR
    /// verifier after each accepts it (a debug build runs the verifier),
    /// as `quarz run` lowers.
    #[test]
    fn a_copied_return_passes_every_later_pass() {
        let checked = checked();
        let files = files(&checked);
        let mut lw = Lowerer::new();
        lw.table_releasing_nothing_observable = true;
        let module = lower_checked_with(lw, &checked, &files);
        let f = module
            .functions
            .iter()
            .find(|f| f.name == "Z#nonlocal")
            .expect("Z#nonlocal");
        // (Its shape is the first test's, at the inliner's output: the
        // later passes drop the clears of registers that never hold a
        // counted value, as every value here is.)
        assert!(!calls_with_a_block(f), "`with` copied:\n{f:?}");
    }
}
