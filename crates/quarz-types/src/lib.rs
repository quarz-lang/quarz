//! Name resolution and type checking for Quarz.
//!
//! [`check_units`] takes the parsed prelude and the user's compilation
//! units (files, dependencies first) and produces a [`Checked`] program:
//! the world of classes and methods, plus side tables keyed by AST node
//! that the evaluator uses (types, call targets, variable slots).

use std::path::{Path, PathBuf};

pub mod cache;
pub mod check;
pub mod declare;
pub mod dispatch;
pub mod init;
pub mod json_decode;
pub mod load;
pub mod override_word;
pub mod patterns;
mod reloc;
mod selection_dump;
pub mod testable;
pub mod types;
mod unit;
pub mod witness_net;
pub mod world;

use quarz_syntax::ast::{Expr, ExprKind, Program};
use quarz_syntax::{parse_with_bases, Diagnostic, SourceFile};

pub use check::{
    BlockPass, CallRecord, CallTarget, ConstTarget, ErrorMark, Forward, Forwarded, Output, RefSelf,
    SelfOwner, VarRef, OUTER_SELF_SLOT,
};
pub use declare::CogDecl;
pub use load::{
    load, load_library, load_movement, load_movement_tests, CogSpec, LoadedUnit, STD_MODULES,
};
pub use types::*;
pub use world::*;

thread_local! {
    /// This thread's choice of `bounded_include_allowed`, when made
    /// (`with_bounded_include`).
    static BOUNDED_INCLUDE: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

/// Whether the unsupported form of #1899 (an `include` in an extension
/// whose type parameters have bounds, outside the prelude) is accepted:
/// this thread's choice (`with_bounded_include`), else
/// `QUARZ_UNSUPPORTED_BOUNDED_INCLUDE` set to exactly `1`, read once per
/// process. For the tests, which keep the machinery working
/// (`.cargo/config.toml`); not a feature, and not documented.
pub fn bounded_include_allowed() -> bool {
    static FROM_ENV: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    BOUNDED_INCLUDE.with(|c| c.get()).unwrap_or_else(|| {
        *FROM_ENV.get_or_init(|| {
            std::env::var_os("QUARZ_UNSUPPORTED_BOUNDED_INCLUDE").is_some_and(|v| v == "1")
        })
    })
}

/// Run `f` with `bounded_include_allowed` answering `on` on this thread:
/// for an in-process test, which shares its process (and its
/// environment) with tests running in parallel.
pub fn with_bounded_include<R>(on: bool, f: impl FnOnce() -> R) -> R {
    let before = BOUNDED_INCLUDE.with(|c| c.replace(Some(on)));
    let out = f();
    BOUNDED_INCLUDE.with(|c| c.set(before));
    out
}

/// The source of the standard prelude, embedded at build time.
pub const PRELUDE_SOURCE: &str = include_str!("../../../std/prelude.qz");

/// A compilation unit to check: a parsed file and the name used for
/// `__FILE__`.
pub struct Unit {
    pub name: String,
    pub program: Program,
    /// The cog the file belongs to (an index into the cogs given to
    /// `check_movement`); `None` for a script or the standard library.
    pub cog: Option<u32>,
    /// Whether the file may hold statements (only the application's main
    /// file, in a movement).
    pub statements: bool,
    /// Whether its statements are left out, unchecked and not run (an
    /// application's main file under `quarz test`).
    pub declarations_only: bool,
    /// The units (by index) it `require_relative`s: a script sees their
    /// top-level `def`s (docs/01 §1).
    pub requires: Vec<usize>,
    /// For a test file of a cog, the cog it tests (`LoadedUnit::tests`).
    pub tests: Option<u32>,
    /// The standard library modules its text names and declares a name of
    /// (`load::std_mentions`, #936): empty for a program given without
    /// its text (`Unit::script`).
    pub std_mentions: (Vec<&'static str>, Vec<&'static str>),
    /// Whether it is a standard library module's (`LoadedUnit::std`, #1813):
    /// what gives a unit the library's rights, never its name.
    pub std: bool,
}

impl Unit {
    /// A file outside any cog: a script, or a file it requires.
    pub fn script(name: String, program: Program) -> Unit {
        Unit {
            name,
            program,
            cog: None,
            statements: true,
            declarations_only: false,
            requires: Vec::new(),
            tests: None,
            std_mentions: Default::default(),
            std: false,
        }
    }
}

impl From<LoadedUnit> for Unit {
    fn from(u: LoadedUnit) -> Unit {
        let std_mentions = u.std_mentions;
        Unit {
            name: u.name,
            program: u.program,
            cog: u.cog,
            statements: u.statements,
            declarations_only: u.declarations_only,
            requires: u.requires,
            tests: u.tests,
            std_mentions,
            std: u.std,
        }
    }
}

/// A checked compilation unit: its top-level statements and the
/// pseudo-class holding its top-level methods.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct CheckedUnit {
    pub file: u32,
    pub name: String,
    pub main_class: ClassId,
    pub body: Vec<Expr>,
}

/// A fully checked program.
pub struct Checked {
    pub world: World,
    pub output: Output,
    /// Units in execution order (dependencies first, the main file last).
    pub units: Vec<CheckedUnit>,
    /// The checker's record of `self.new` sites, and how many `static`
    /// statements ran: what a standard-library set made at first use
    /// keeps of the check beside the world (`PreludeState`, #1097).
    pub self_news: Vec<check::SelfNew>,
    pub statements_run: usize,
}

/// Diagnostics tagged with the index of the file they refer to (0 = prelude,
/// 1.. = units in order).
pub type FileDiagnostic = (u32, Diagnostic);

/// Keep the first of diagnostics alike in file, severity, span and
/// message, in their order (#814): one said twice is never informative.
/// A class's checks run at its declaration and again when a `static`
/// statement generates into it (`recheck_classes`), and a file read back
/// from the cache brings its warnings beside those a recheck finds again.
pub fn dedup_diagnostics(list: &mut Vec<FileDiagnostic>) {
    let mut seen: rustc_hash::FxHashSet<(u32, bool, quarz_syntax::Span, String)> =
        Default::default();
    list.retain(|(f, d)| seen.insert((*f, d.is_error(), d.span, d.message.clone())));
}

/// A session's state to roll back to (`Session::checkpoint`).
pub struct Checkpoint {
    checker: check::ReplSnapshot,
    loaded: Vec<(u32, String, ClassId)>,
    loaded_keys: rustc_hash::FxHashMap<String, u32>,
    sources: Vec<(u32, SourceFile)>,
    next_file: u32,
    /// The world's sizes then.
    pub classes: usize,
    pub methods: usize,
    pub consts: usize,
}

/// An interactive session: declarations and variables accumulate across
/// inputs, which are all part of unit 1. Libraries and files loaded with
/// `require` become units 2, 3, ...
pub struct Session {
    checker: check::Checker,
    main: ClassId,
    inputs: u32,
    /// Units loaded by `require`: file index, name and pseudo-class.
    loaded: Vec<(u32, String, ClassId)>,
    loaded_keys: rustc_hash::FxHashMap<String, u32>,
    /// The file index the next required file takes (a file's own
    /// requires are loaded after it took one: `loaded` is pushed to only
    /// once they are).
    next_file: u32,
    sources: Vec<(u32, SourceFile)>,
}

impl Session {
    pub fn new(prelude: &Program) -> Result<Session, Vec<FileDiagnostic>> {
        let empty = Program {
            body: Vec::new(),
            span: quarz_syntax::Span::empty(0),
            docs: Vec::new(),
            it_hints: Vec::new(),
            symbols: Vec::new(),
        };
        let cached = PRELUDE_CACHE.get().map(|bytes| PreludeState::decode(bytes));
        let mut prelude_output = None;
        let mut declarer = match cached {
            Some(state) => {
                verify_state_symbols(&state, &[]);
                prelude_output = Some((state.output, state.self_news));
                declare::Declarer::with_world(state.world)
            }
            None => {
                let mut d = declare::Declarer::new();
                d.collect_prelude(prelude);
                d
            }
        };
        declarer.collect_unit(&empty, 1);
        declarer.resolve_headers();
        let diagnostics = std::mem::take(&mut declarer.diagnostics);
        if diagnostics.iter().any(|(_, d)| d.is_error()) {
            return Err(diagnostics);
        }
        let main = declarer.units[0].main;
        let mut checker = check::Checker::new(declarer.world, vec![None, Some(main)]);
        if let Some((out, sites)) = prelude_output {
            checker.set_output(out);
            checker.set_self_news(sites);
        }
        checker.check_all(&[(1, Vec::new())]);
        let diagnostics = checker.take_diagnostics();
        if diagnostics.iter().any(|(_, d)| d.is_error()) {
            return Err(diagnostics);
        }
        Ok(Session {
            checker,
            main,
            inputs: 0,
            loaded: Vec::new(),
            loaded_keys: rustc_hash::FxHashMap::default(),
            next_file: 2,
            sources: Vec::new(),
        })
    }

    /// Whether standard library module `module` is loaded, or one of its
    /// names is taken (so that loading it implicitly would clash).
    pub fn std_loaded(&self, module: &str) -> bool {
        self.loaded_keys.contains_key(&format!("<std:{module}>"))
            || load::std_exports()
                .iter()
                .filter(|(m, _)| *m == module)
                .any(|(_, names)| names.iter().any(|n| self.checker.world.top.contains_key(n)))
    }

    /// The source of a unit loaded by `require`, for rendering diagnostics.
    pub fn source(&self, file: u32) -> Option<&SourceFile> {
        self.sources
            .iter()
            .find(|(f, _)| *f == file)
            .map(|(_, s)| s)
    }

    /// Load a library (`require "name"`) or a file (`require_relative`,
    /// resolved against `dir`) requested at `span` in unit `from`. Returns
    /// the newly loaded units in execution order (dependencies first),
    /// The session as it is, to go back to if what comes next fails
    /// (docs/05 §7: a failed input is discarded): the checker's state and
    /// the files loaded, and how many classes, methods and constants
    /// there are (what the lowering and the interpreter keep by those ids
    /// is cut back to them, `Lowerer::forget`, `SharedState::forget`).
    pub fn checkpoint(&self) -> Checkpoint {
        Checkpoint {
            checker: self.checker.repl_snapshot(),
            loaded: self.loaded.clone(),
            loaded_keys: self.loaded_keys.clone(),
            sources: self.sources.clone(),
            next_file: self.next_file,
            classes: self.checker.world.classes.len(),
            methods: self.checker.world.methods.len(),
            consts: self.checker.world.consts.len(),
        }
    }

    /// Back to `c`.
    pub fn rollback(&mut self, c: Checkpoint) {
        self.checker.repl_restore(c.checker);
        self.loaded = c.loaded;
        self.loaded_keys = c.loaded_keys;
        self.sources = c.sources;
        self.next_file = c.next_file;
    }

    /// Load a library (`require "name"`) or a file (`require_relative`,
    /// resolved against `dir`) requested at `span` in unit `from`. Returns
    /// the newly loaded units in execution order (dependencies first),
    /// whose top-level statements the caller runs once; an empty list when
    /// everything was already loaded. If it fails, the caller rolls back
    /// (`checkpoint`), so that it can be required again. Its diagnostics
    /// once each (`dedup_diagnostics`).
    pub fn require(
        &mut self,
        path: &str,
        relative: bool,
        dir: &Path,
        from: u32,
        span: quarz_syntax::Span,
        runner: Option<&mut (dyn StaticRunner + '_)>,
    ) -> Result<Vec<CheckedUnit>, Vec<FileDiagnostic>> {
        self.require_unit(path, relative, dir, from, span, runner)
            .map_err(|mut d| {
                dedup_diagnostics(&mut d);
                d
            })
    }

    fn require_unit(
        &mut self,
        path: &str,
        relative: bool,
        dir: &Path,
        from: u32,
        span: quarz_syntax::Span,
        mut runner: Option<&mut (dyn StaticRunner + '_)>,
    ) -> Result<Vec<CheckedUnit>, Vec<FileDiagnostic>> {
        // (A standard module required, by a `require` or by being named in
        // the REPL's input: its top-level extensions are active in the
        // requiring file's group, #936.)
        if !relative {
            self.checker.world.std_use_version += 1;
            self.checker
                .world
                .file_std
                .entry(from)
                .or_default()
                .required
                .push(path.to_string());
        }
        let (key, name, text, module_dir) = if relative {
            let mut target = dir.join(path);
            if target.extension().is_none() {
                target.set_extension("qz");
            }
            let text = std::fs::read_to_string(&target).map_err(|e| {
                let message = format!("cannot read `{}`: {e}", target.display());
                vec![(from, Diagnostic::error(message, span))]
            })?;
            let module_dir = target
                .parent()
                .map(Path::to_path_buf)
                .unwrap_or_else(|| PathBuf::from("."));
            (
                load::canonical(&target),
                target.display().to_string(),
                text,
                module_dir,
            )
        } else {
            let key = format!("<std:{path}>");
            let Some((_, text)) = STD_MODULES.iter().find(|(n, _)| *n == path) else {
                let message = format!("unknown library `{path}`");
                return Err(vec![(from, Diagnostic::error(message, span))]);
            };
            (key.clone(), key, text.to_string(), PathBuf::from("."))
        };
        if let Some(to) = self.loaded_keys.get(&key).copied() {
            // (Its top-level `def`s become visible in `from` all the same.)
            if relative {
                self.see_functions_of(from, to);
                let dups = self.function_duplicates(from);
                if !dups.is_empty() {
                    return Err(dups);
                }
            }
            return Ok(Vec::new());
        }
        let file = self.next_file;
        self.next_file += 1;
        self.loaded_keys.insert(key, file);
        self.checker.world.function_scopes.insert(file, vec![file]);
        let base = self.next_base();
        self.inputs += 1;
        let source = SourceFile::with_base(name.clone(), text, base);
        let parsed = parse_with_bases(&source.text, base, base);
        let text_of_unit = source.text.clone();
        if let Some(r) = runner.as_deref_mut() {
            r.add_file(file, source.clone());
        }
        self.sources.push((file, source));
        let mut diagnostics: Vec<FileDiagnostic> = parsed
            .diagnostics
            .iter()
            .map(|d| (file, d.clone()))
            .collect();
        if diagnostics.iter().any(|(_, d)| d.is_error()) {
            return Err(diagnostics);
        }
        // Dependencies first.
        let mut units = Vec::new();
        for expr in &parsed.program.body {
            if let ExprKind::Require { path, relative } = &expr.kind {
                units.extend(self.require(
                    path,
                    *relative,
                    &module_dir,
                    file,
                    expr.span,
                    runner.as_deref_mut(),
                )?);
            }
        }
        // A later unit cannot change a layout code was lowered with (#809).
        let first_extension = self.checker.world.extensions.len();
        if let Some(r) = runner.as_deref_mut() {
            r.later_unit(&self.checker.world, false);
        }
        let mut world = std::mem::take(&mut self.checker.world);
        // (Until this input's statements ran, #1257.)
        world.override_word_errors.clear();
        world.defer_override_words = true;
        let mut declarer = declare::Declarer::with_world(world);
        // (A `require`, not a `require_relative`: `STD_MODULES`'s text,
        // #1813.)
        if !relative {
            declarer.world.std_files.insert(file);
        }
        declarer.note_std_use(
            file,
            &name,
            !relative,
            &parsed.program,
            load::std_mentions(&text_of_unit),
        );
        declarer.collect_unit(&parsed.program, file);
        declarer.resolve_headers();
        diagnostics.append(&mut declarer.diagnostics);
        let main = declarer.units[0].main;
        let body: Vec<Expr> = declarer.units[0]
            .body
            .iter()
            .map(|e| (*e).clone())
            .collect();
        self.checker.world = std::mem::take(&mut declarer.world);
        self.checker.world.freeze_ancestors(true);
        if let Some(change) = runner
            .as_deref_mut()
            .and_then(|r| r.later_unit(&self.checker.world, true))
        {
            diagnostics.push(layout_change_error(
                &self.checker.world,
                &change,
                first_extension,
                false,
            ));
        }
        self.checker.add_file_main(file, main);
        self.loaded.push((file, name.clone(), main));
        // (Before its `static` statements run, as in `feed`.)
        diagnostics.extend(self.function_duplicates(file));
        if diagnostics.iter().any(|(_, d)| d.is_error()) {
            self.checker.drop_static_stmts(file, base);
            diagnostics.append(&mut self.checker.take_diagnostics());
            flush_override_word_errors(&mut self.checker.world, &mut diagnostics);
            return Err(diagnostics);
        }
        self.run_static_stmts(file, base, runner.as_deref_mut());
        diagnostics.append(&mut self.checker.take_diagnostics());
        flush_override_word_errors(&mut self.checker.world, &mut diagnostics);
        if diagnostics.iter().any(|(_, d)| d.is_error()) {
            return Err(diagnostics);
        }
        let refs: Vec<&Expr> = body.iter().collect();
        // Its `static(...)` expressions under its unit's staging rule
        // (docs/14 §8), evaluated with it.
        self.checker.repl_unit = Some((file, base));
        self.checker.check_all(&[(file, refs)]);
        if self.checker.error_mark().errors() == 0 {
            self.checker.eval_static_exprs(runner, &|f| f == file);
        }
        self.checker.repl_unit = None;
        diagnostics.append(&mut self.checker.take_diagnostics());
        if diagnostics.iter().any(|(_, d)| d.is_error()) {
            return Err(diagnostics);
        }
        if relative {
            self.see_functions_of(from, file);
        }
        for d in self.function_duplicates(from) {
            if !diagnostics.contains(&d) {
                diagnostics.push(d);
            }
        }
        if diagnostics.iter().any(|(_, d)| d.is_error()) {
            return Err(diagnostics);
        }
        units.push(CheckedUnit {
            file,
            name,
            main_class: main,
            body,
        });
        Ok(units)
    }

    /// File `from` required `to` (`require_relative`): it sees the
    /// top-level `def`s `to` sees (docs/01 §1).
    fn see_functions_of(&mut self, from: u32, to: u32) {
        let scopes = &mut self.checker.world.function_scopes;
        let theirs = scopes.get(&to).cloned().unwrap_or_else(|| vec![to]);
        let mine = scopes.entry(from).or_insert_with(|| vec![from]);
        for f in theirs {
            if !mine.contains(&f) {
                mine.push(f);
            }
        }
    }

    /// Two top-level `def`s of one name and the same signature in the
    /// files `file` sees: an error, as in a program's files
    /// (`Declarer::check_function_duplicates`).
    fn function_duplicates(&self, file: u32) -> Vec<FileDiagnostic> {
        let world = &self.checker.world;
        let main_of = |f: u32| -> Option<(ClassId, String)> {
            if f == 1 {
                return Some((self.main, "<repl>".to_string()));
            }
            self.loaded
                .iter()
                .find(|(g, _, _)| *g == f)
                .map(|(_, n, m)| (*m, n.clone()))
        };
        let scope = world
            .function_scopes
            .get(&file)
            .cloned()
            .unwrap_or_default();
        let mains: Vec<(ClassId, String)> = scope.iter().filter_map(|f| main_of(*f)).collect();
        let mut out = Vec::new();
        for (k, (a, _)) in mains.iter().enumerate() {
            for (b, _) in &mains[k + 1..] {
                for (name, xs) in &world.class(*a).methods {
                    let Some(ys) = world.class(*b).methods.get(name) else {
                        continue;
                    };
                    for x in xs {
                        for y in ys {
                            let (old, new) = if x < y { (*x, *y) } else { (*y, *x) };
                            let (mo, mn) = (world.method(old), world.method(new));
                            if world.same_signature(mo, mn) {
                                let other = mains
                                    .iter()
                                    .find(|(c, _)| *c == mo.owner)
                                    .map(|(_, n)| n.clone())
                                    .unwrap_or_default();
                                out.push((
                                    mn.file,
                                    Diagnostic::error(
                                        format!("`{name}` is already defined with the same parameters in {other}: the top-level `def`s a file sees are one set"),
                                        mn.span,
                                    ),
                                ));
                            }
                        }
                    }
                }
            }
        }
        out
    }

    pub fn world(&self) -> &World {
        &self.checker.world
    }

    pub fn output(&self) -> &check::Output {
        &self.checker.out
    }

    /// The span/node-id base to parse the next input with.
    pub fn next_base(&self) -> u32 {
        load::unit_base(self.inputs + 1)
    }

    /// Take the base `next_base` gave for an input that parsed, before
    /// what it requires is loaded: each unit has its own spans and node
    /// ids (a compile-time run reuses a statement's function by node id).
    pub fn reserve_input(&mut self) {
        self.inputs += 1;
    }

    pub fn main_class(&self) -> ClassId {
        self.main
    }

    /// Variables declared so far (the parser needs them to tell variables
    /// from method calls).
    pub fn locals(&self) -> Vec<String> {
        self.checker.repl_locals()
    }

    /// The number of the REPL's variable slots (`Checker::repl_slots`).
    pub fn repl_slots(&self) -> usize {
        self.checker.repl_slots()
    }

    /// The last input raised: it declares nothing
    /// (`Checker::repl_input_raised`, #1599).
    pub fn input_raised(&mut self, slots_before: usize) {
        self.checker.repl_input_raised(slots_before);
    }

    /// The REPL's local variables with their types.
    pub fn local_types(&self) -> Vec<(String, Type)> {
        self.checker.repl_local_types()
    }

    /// Declare and check one input, parsed at `base`; its class bodies'
    /// `static` statements run with `runner` (docs/14 §2). On success,
    /// returns the statements to run; the world and output are available
    /// through `snapshot`. Its diagnostics once each
    /// (`dedup_diagnostics`).
    pub fn feed(
        &mut self,
        program: &Program,
        base: u32,
        runner: Option<&mut (dyn StaticRunner + '_)>,
    ) -> Result<Vec<Expr>, Vec<FileDiagnostic>> {
        self.feed_unit(program, base, runner).map_err(|mut d| {
            dedup_diagnostics(&mut d);
            d
        })
    }

    fn feed_unit(
        &mut self,
        program: &Program,
        base: u32,
        mut runner: Option<&mut (dyn StaticRunner + '_)>,
    ) -> Result<Vec<Expr>, Vec<FileDiagnostic>> {
        // A later unit cannot change a layout code was lowered with (#809).
        let first_extension = self.checker.world.extensions.len();
        if let Some(r) = runner.as_deref_mut() {
            r.later_unit(&self.checker.world, false);
        }
        let mut world = std::mem::take(&mut self.checker.world);
        // (Until this input's statements ran, #1257.)
        world.override_word_errors.clear();
        world.defer_override_words = true;
        let mut declarer = declare::Declarer::with_world(world);
        declarer.collect_into_unit(program, 1, self.main);
        declarer.resolve_headers();
        let mut diagnostics = std::mem::take(&mut declarer.diagnostics);
        let body: Vec<Expr> = declarer.units[0]
            .body
            .iter()
            .map(|e| (*e).clone())
            .collect();
        self.checker.world = std::mem::take(&mut declarer.world);
        self.checker.world.freeze_ancestors(true);
        if let Some(change) = runner
            .as_deref_mut()
            .and_then(|r| r.later_unit(&self.checker.world, true))
        {
            diagnostics.push(layout_change_error(
                &self.checker.world,
                &change,
                first_extension,
                false,
            ));
        }
        diagnostics.extend(self.function_duplicates(1));
        if diagnostics.iter().any(|(_, d)| d.is_error()) {
            // Its statements do not run, now or with a later input.
            self.checker.drop_static_stmts(1, base);
            diagnostics.append(&mut self.checker.take_diagnostics());
            flush_override_word_errors(&mut self.checker.world, &mut diagnostics);
            return Err(diagnostics);
        }
        self.run_static_stmts(1, base, runner.as_deref_mut());
        diagnostics.append(&mut self.checker.take_diagnostics());
        flush_override_word_errors(&mut self.checker.world, &mut diagnostics);
        if diagnostics.iter().any(|(_, d)| d.is_error()) {
            return Err(diagnostics);
        }
        let refs: Vec<&Expr> = body.iter().collect();
        // The staging rule of the input's unit, for its `static(...)`
        // expressions too (docs/14 §8).
        self.checker.repl_unit = Some((1, base));
        self.checker.check_repl(1, &refs);
        if self.checker.error_mark().errors() == 0 {
            self.checker.eval_static_exprs(runner, &|f| f == 1);
        }
        self.checker.repl_unit = None;
        diagnostics.append(&mut self.checker.take_diagnostics());
        if diagnostics.iter().any(|(_, d)| d.is_error()) {
            return Err(diagnostics);
        }
        for (_, d) in &diagnostics {
            let _ = d;
        }
        Ok(body)
    }

    /// The `static` statements of the unit just declared (`file`, its
    /// spans from `base`), run with `runner`, before its bodies are
    /// checked, as a program's run before its files' (docs/14 §2).
    /// Without a runner they are an error.
    fn run_static_stmts(
        &mut self,
        file: u32,
        base: u32,
        runner: Option<&mut (dyn StaticRunner + '_)>,
    ) {
        if runner.is_none() {
            let new: Vec<(u32, quarz_syntax::Span)> = self
                .checker
                .world
                .static_stmts
                .iter()
                .filter(|s| s.file == file && s.span.start >= base)
                .map(|s| (s.file, s.span))
                .collect();
            for (f, span) in new {
                self.checker.error_in(
                    f,
                    "`static` statements do not run here: there is no compile-time runner"
                        .to_string(),
                    span,
                );
            }
        }
        self.checker.repl_unit = Some((file, base));
        self.checker.check_static_stmts_of(runner, &|f| f == file);
        self.checker.repl_unit = None;
    }

    /// Warnings of the last input are returned by `feed` only on error; the
    /// checker's current world and output, cloned for an interpreter.
    pub fn snapshot(&self, body: Vec<Expr>, name: &str) -> Checked {
        let mut units: Vec<CheckedUnit> = self
            .loaded
            .iter()
            .map(|(file, name, main)| CheckedUnit {
                file: *file,
                name: name.clone(),
                main_class: *main,
                body: Vec::new(),
            })
            .collect();
        units.push(CheckedUnit {
            file: 1,
            name: name.to_string(),
            main_class: self.main,
            body,
        });
        Checked {
            world: self.checker.world.clone(),
            output: self.checker.out.clone(),
            units,
            self_news: self.checker.self_news().to_vec(),
            statements_run: self.checker.statements_done(),
        }
    }
}

/// Check a single-file program.
/// Check a single program against the prelude. The program must have been
/// parsed with `parse_with_bases(src, load::unit_base(0), load::unit_base(0))`
/// so that its spans and node ids do not collide with the prelude's.
pub fn check(prelude: &Program, program: &Program) -> (Option<Checked>, Vec<FileDiagnostic>) {
    let unit = Unit::script("main".to_string(), program.clone());
    check_units(prelude, &[unit])
}

pub fn check_units(prelude: &Program, units: &[Unit]) -> (Option<Checked>, Vec<FileDiagnostic>) {
    check_movement(prelude, units, &[])
}

/// Report the written `override`s that replace nothing, kept aside until
/// the `static` statements ran (`World::override_word_errors`, #1257).
/// Each is judged again here, against the world as the statements left
/// it, rather than trusting that a recheck replaced it: a method may
/// reach a class's ancestry through any statement (a superclass's, an
/// `inherited` hook, a module's macro, `at_class_end`, another file or
/// cog, the class side), and one that now replaces something is not
/// reported.
///
/// Also, first, the generated methods without `override: true` are judged again
/// (`World::generated_missing_override`, #552): a body may have been
/// generated into an ancestor after the method, by another class's
/// statement, which the order of the statements (docs/14 §2) does not
/// put first. One is reported at its statement unless an error stands
/// there already (its statement's own report, or a refused pair, which
/// says more). One with `override: true` that overrode nothing at its
/// statement is judged again too (`World::override_waits`,
/// `World::generated_override_error`): it may override a body generated
/// since (#1262).
fn flush_override_word_errors(world: &mut World, diagnostics: &mut Vec<FileDiagnostic>) {
    if !std::mem::replace(&mut world.defer_override_words, false) {
        return;
    }
    let waits = std::mem::take(&mut world.override_waits);
    let std = |w: &World, f: u32| f == 0 || w.std_files.contains(&f);
    for m in 0..world.methods.len() as MethodId {
        let mi = world.method(m);
        let Some(g) = &mi.generated else {
            continue;
        };
        if g.initialize {
            continue;
        }
        let (file, span) = g.by;
        if diagnostics
            .iter()
            .any(|(f, d)| *f == file && d.is_error() && d.span.start == span.start)
        {
            continue;
        }
        // With `override: true`, one that overrode nothing at its
        // statement waited for the others (#1262); without it, a missing
        // word (#552).
        let why = if g.override_ {
            if !waits.contains(&m) {
                continue;
            }
            match world.generated_override_error(m) {
                Ok(()) => continue,
                Err((_, why)) => why,
            }
        } else {
            // (The standard library's own words are the std tests' to
            // check, #1253: a missing one there is not reported here. A
            // waiting `override: true` is judged whatever its owner.)
            if std(world, world.class(mi.owner).file) {
                continue;
            }
            let bodies = world.generated_missing_override(m);
            if bodies.is_empty() {
                continue;
            }
            world.generated_missing_override_message(m, &bodies)
        };
        let call = if mi.singleton {
            "def_class_method"
        } else {
            "def_method"
        };
        let message = format!("`{call}(:{})`: {why}", mi.name);
        diagnostics.push((file, Diagnostic::error(message, span)));
    }
    // #1533's (b) errors that waited for the statements: reported where
    // the include pairs still hold the pair (a statement may have given
    // the class its own method meanwhile).
    for (id, by, o, file, error) in std::mem::take(&mut world.module_over_errors) {
        let holds = |pairs: Vec<crate::world::IncludeOverride>| {
            pairs.iter().any(|io| io.by == by && io.overridden == o)
        };
        // (Either view's pairs, as the declaration checks take them, #1873.)
        if holds(world.include_overrides_checked(id, crate::world::Side::Instance))
            || holds(world.include_overrides_checked(id, crate::world::Side::Class))
        {
            diagnostics.push((file, error));
        }
    }
    let kept = std::mem::take(&mut world.override_word_errors);
    for (m, (file, error)) in kept {
        // (Either view replacing nothing, #1873.)
        if world.word_overrides(m).is_empty() || world.declaration_word_overrides(m).is_empty() {
            // (Its message again, as the statements left the world: one
            // may have generated an overload of the name meanwhile.)
            diagnostics.push((file, world.replaces_nothing_error(m, error.span)));
        }
    }
}

/// Check the files of a movement: `cogs` are its cogs (the application
/// first), and each unit names the cog it belongs to.
pub fn check_movement(
    prelude: &Program,
    units: &[Unit],
    cogs: &[CogDecl],
) -> (Option<Checked>, Vec<FileDiagnostic>) {
    check_with_extra(prelude, units, cogs, None, None)
}

/// `check_movement` with a runner for the class bodies' `static`
/// statements (docs/14): without one, they are checked but not run.
pub fn check_movement_with(
    prelude: &Program,
    units: &[Unit],
    cogs: &[CogDecl],
    runner: &mut (dyn StaticRunner + '_),
) -> (Option<Checked>, Vec<FileDiagnostic>) {
    check_with_extra(prelude, units, cogs, None, Some(runner))
}

/// What a `StaticRunner` may ask of the checker while it runs a
/// `static` statement: the world and the results so far, and the check
/// of a method the statement's callee reaches.
///
/// Every hook that changes the world pushes its `StaticEvent`
/// (`World::static_events`): the lowering keeps its tables across a
/// statement's rounds and rebuilds only the rows the events name (#717),
/// so a change without an event leaves a row stale. A new hook adds its
/// event kind, and that kind's rows in `quarz_lower::kept`'s match (the
/// table on #717).
pub trait StaticHost {
    fn world(&self) -> &World;
    fn output(&self) -> &Output;
    fn ensure_method_checked(&mut self, mid: MethodId);
    fn ensure_const_checked(&mut self, cid: ConstId);
    /// Before the first run: what every run may need checked (the field
    /// defaults, for constructions at compile time).
    fn prepare(&mut self);
    /// Where the errors reported so far stand, wherever the checker holds
    /// them (`Checker::error_mark`): a run is skipped when the checks it
    /// asked for added some.
    fn error_mark(&self) -> ErrorMark;
    /// Whether an error was reported since `mark`.
    fn erred_since(&self, mark: &ErrorMark) -> bool;
    /// The errors reported since `mark`, with their files.
    fn new_errors(&self, mark: &ErrorMark) -> Vec<(u32, Diagnostic)>;
    /// The constants whose own check reported an error, whenever it ran:
    /// before this run's round too, by an earlier group (#1480). A run
    /// that reaches one is refused, as one the round checks with errors.
    fn consts_with_errors(&self) -> &[ConstId];
    /// The field defaults whose check reported an error, by the class
    /// that declares the field and its name (`prepare` checks them): a run
    /// that reaches one is refused (#1711).
    fn defaults_with_errors(&self) -> &[(ClassId, String)];
    /// The `static` statements still to run (`World::static_stmts`
    /// indices), the running one included: the lowering reaches the
    /// methods of their classes, and of the classes under them, only
    /// through a call that resolves to one (the runner's `PendingCover`).
    fn pending_statements(&self) -> Vec<usize>;
    /// A member a statement generated (docs/14 §5): declared, or refused
    /// with the reason (a name the class has already).
    fn add_generated(&mut self, info: MethodInfo) -> Result<MethodId, String>;
    /// Generated method `m`'s `override: true` overrides nothing yet: it
    /// waits for the other statements (`World::override_waits`, #1262).
    fn override_waits(&mut self, m: MethodId);
    /// A field a statement generated (`def_field`), likewise.
    fn add_generated_field(&mut self, class: ClassId, field: FieldInfo) -> Result<(), String>;
    /// A generated method's captures, its method handles resolved
    /// (docs/14 §5).
    fn set_generated_captures(&mut self, method: MethodId, captures: Vec<(u32, u32, world::Baked)>);
    /// A generated class method `method` of `class` whose body builds an
    /// instance of its receiver (`new` in a block given to
    /// `def_class_method`, checked for class `from`), with `init`'s
    /// arguments: the `initialize` `class` builds with (its own or
    /// inherited, below `from`)
    /// `initialize` must take them (else why), and its subclasses', which
    /// inherit `method`, are checked as for a written one.
    fn generated_new(
        &mut self,
        class: ClassId,
        from: ClassId,
        method: MethodId,
        init: Option<MethodId>,
        at: (u32, quarz_syntax::Span),
    ) -> Result<(), String>;
    /// After a statement's generations: the declaration-time checks of
    /// the classes they went into, again.
    fn recheck_classes(&mut self, classes: &[ClassId]);
    /// Errors a run found outside the statement, each at its own place:
    /// the safety net's over a compile-time round's rows (#645).
    fn report_errors(&mut self, errors: Vec<FileDiagnostic>);
    /// Before a round is lowered for a compile-time run: record the
    /// constructor every subclass declared so far is built with where a
    /// method it inherits calls `new` (`Output::inherited_inits`), for
    /// the sites of the methods checked so far, which the run may reach
    /// (#536 step 6). Records only: the errors are reported once, by the
    /// check after the statements.
    fn record_inherited_constructors(&mut self);
    /// The pairs of a subclass and the `initialize` a `new` passes for
    /// that the last check refused, with why (#870): a compile-time run
    /// whose `new` meets one stops, and the statement did not run.
    fn refused_constructors(&self) -> &[(ClassId, Option<MethodId>, String)];
}

/// Why a `static` statement could not run: reported at its position; one
/// with an empty message reports nothing (a run stopped at a call the
/// checker refused, already reported, #1333).
pub struct StaticFailure {
    pub message: String,
    pub notes: Vec<String>,
}

/// What a later unit's declarations did to a layout that existed
/// (`StaticRunner::later_unit`): class `holder`'s declared field `field`,
/// which held the `data` type `data` in place before (#809).
pub struct LayoutChange {
    pub holder: ClassId,
    pub field: String,
    pub data: Option<ClassId>,
}

/// Runs a class body's `static` statement at compile time (the
/// interpreter lives above this crate: `quarz-cli` provides one).
pub trait StaticRunner {
    /// The checker starts running statements or `static(...)`
    /// expressions: until the next call, the classes and their headers do
    /// not change (a run generates members only), so what the runner
    /// keeps about the class graph holds until then.
    fn begin(&mut self) {}
    fn run(
        &mut self,
        host: &mut dyn StaticHost,
        stmt: &StaticStmt,
        callee: MethodId,
    ) -> Result<(), StaticFailure>;
    /// Run a `static(...)`'s call (`stmt.expr`, of `callee`) and give its
    /// value, baked (docs/14 §8).
    fn eval(
        &mut self,
        _host: &mut dyn StaticHost,
        _stmt: &world::StaticStmt,
        _callee: MethodId,
    ) -> Result<world::Baked, StaticFailure> {
        Err(StaticFailure {
            message: "`static(...)` cannot be evaluated here: there is no compile-time runner"
                .to_string(),
            notes: Vec::new(),
        })
    }
    /// The class of `last`, its last statement, has run every statement:
    /// run the hooks they registered (`at_class_end`, docs/14 §5). A
    /// hook's failure comes with the statement that registered it (the
    /// first under its key), where it is reported.
    fn class_end(
        &mut self,
        _host: &mut dyn StaticHost,
        _last: &StaticStmt,
    ) -> Result<(), (StaticStmt, StaticFailure)> {
        Ok(())
    }
    /// Forget everything lowered and run so far: the check starts over
    /// (`check_uncached` after a cache mismatch).
    fn reset(&mut self);
    /// A source file loaded while checking (a file the REPL requires),
    /// for the line numbers of what is lowered from it.
    fn add_file(&mut self, _index: u32, _file: SourceFile) {}
    /// A unit declared after others were checked (a REPL input, a file
    /// required at the prompt, `check_with_extra`'s extra units: the doc
    /// examples and the test runner): called with `after` false before its
    /// declarations, and true once its headers are resolved, before any of
    /// its statements runs. Then it gives the first field of a class that
    /// existed whose layout the declarations changed: an error (#809), as
    /// what was lowered or made with the old layout keeps it. A later unit
    /// adds classes, extensions and functions only, so that can only be a
    /// `data` type a late extension's include gives an `==`, `!=` or
    /// `hash` (`World::user_method`).
    fn later_unit(&mut self, _world: &World, _after: bool) -> Option<LayoutChange> {
        None
    }
}

/// The error for a later unit's `change` (`StaticRunner::later_unit`), at
/// the first extension declared since `first_extension` whose include
/// brings the `data` type the method it is now compared or hashed by; in
/// a doc example (`example`), with that example's remedy.
fn layout_change_error(
    world: &World,
    change: &LayoutChange,
    first_extension: usize,
    example: bool,
) -> FileDiagnostic {
    let declarer = world.class(world.field_declarer(change.holder, &change.field));
    let found = change.data.and_then(|d| {
        let (name, m) = match world.compared_by(d, &[])? {
            (n, UserMethod::Declared(m)) => (n, m),
            (_, UserMethod::Added) => return None,
        };
        let owner = world.method(m).owner;
        world.extensions[first_extension.min(world.extensions.len())..]
            .iter()
            .find_map(|e| {
                e.includes.iter().find_map(|t| match t {
                    Type::Class(module, _)
                        if world
                            .ancestors(*module, &[])
                            .iter()
                            .any(|(a, _)| *a == owner) =>
                    {
                        Some((e, *module))
                    }
                    _ => None,
                })
            })
            .map(|(e, module)| (d, name, owner, e, module))
    });
    match found {
        Some((d, name, owner, e, module)) => {
            let d = &world.class(d).name;
            let remedy = if example {
                "an extension that changes how a `data` type is compared must be declared in the program, not in an example".to_string()
            } else {
                format!(
                    "declare the extension in the program's files, so that it is seen before `{}` is laid out",
                    declarer.name
                )
            };
            let message = format!(
                "`include {}` in `extension {}` would make `{d}` compared and hashed by `{}#{name}`, but `{d}` is already stored in place in the field `@{}` of `{}`: {remedy}",
                world.class(module).name,
                world.class(e.target).name,
                world.class(owner).name,
                change.field,
                declarer.name,
            );
            (e.file, Diagnostic::error(message, e.span))
        }
        None => {
            let span = declarer
                .fields
                .iter()
                .find(|f| f.name == change.field)
                .map(|f| f.span)
                .unwrap_or(declarer.span);
            let message = format!(
                "internal error: a later declaration changed how the field `@{}` of `{}` is laid out, by no extension's include; please report",
                change.field, declarer.name
            );
            (declarer.file, Diagnostic::error(message, span))
        }
    }
}

/// Whether an ahead-of-time state's symbol literals are compared with
/// its files parsed again (`verify_state_symbols`): in a debug build
/// unless `QUARZ_VERIFY=0`, in a release build when `QUARZ_VERIFY` names
/// `prelude` (as `quarz_lower::prelude::verify` for its tables).
fn verify_prelude() -> bool {
    let var = std::env::var("QUARZ_VERIFY").unwrap_or_default();
    if cfg!(debug_assertions) {
        var != "0"
    } else {
        var.split(',').any(|v| v.trim() == "prelude")
    }
}

/// The prelude's (and a standard library set's) state is used instead of
/// parsing their sources: the symbol literals it kept
/// (`World::symbol_literals`, #1129) must be the ones their sources give,
/// the prelude's first, then each module's in order. An internal error
/// otherwise; checked when `verify_prelude` says, once per process.
fn verify_state_symbols(state: &PreludeState, modules: &[&str]) {
    static DONE: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(Vec::new());
    if !verify_prelude() {
        return;
    }
    let key = modules.join(",");
    {
        let mut done = DONE.lock().unwrap_or_else(|e| e.into_inner());
        if done.contains(&key) {
            return;
        }
        done.push(key.clone());
    }
    let mut again = quarz_syntax::parse(PRELUDE_SOURCE).program.symbols;
    for m in modules {
        let (_, text) = load::STD_MODULES
            .iter()
            .find(|(n, _)| n == m)
            .unwrap_or_else(|| panic!("internal error: no standard library module `{m}`"));
        again.extend(quarz_syntax::parse(text).program.symbols);
    }
    assert!(
        again == state.world.symbol_literals,
        "internal error: the ahead-of-time state of {} kept other symbol literals than its sources give (#1129)",
        if key.is_empty() { "the prelude".to_string() } else { format!("the prelude with {key}") }
    );
}

/// The prelude declared and checked (every method body, so that a
/// program's checking only adds to it): what `check_with_extra` starts
/// from instead of the prelude's source when a command was built with it
/// (`set_prelude_cache`).
#[derive(serde::Serialize, serde::Deserialize)]
pub struct PreludeState {
    pub world: World,
    pub output: Output,
    pub self_news: Vec<check::SelfNew>,
    /// The standard library's modules checked with it (`std_state`): the
    /// first units of a program that loads exactly these.
    pub units: Vec<CheckedUnit>,
    /// How many of the world's `static` statements ran when the state was
    /// made: a set made at first use runs its modules' (#1097); a program
    /// checked from it does not run them again.
    #[serde(default)]
    pub statements_run: usize,
}

impl PreludeState {
    /// The state, then the world's documentation comments: more than half
    /// of it, which only the commands that show or run them read
    /// (`want_docs`). The state's length comes first.
    pub fn encode(&self) -> Vec<u8> {
        let config = bincode::config::standard();
        let state = bincode::serde::encode_to_vec(self, config).expect("encode the prelude");
        let docs = bincode::serde::encode_to_vec(&self.world.docs, config).expect("encode docs");
        let mut bytes = (state.len() as u64).to_le_bytes().to_vec();
        bytes.extend(state);
        bytes.extend(docs);
        bytes
    }

    /// The state, with the documentation comments when `want_docs` asked
    /// for them.
    pub fn decode(bytes: &[u8]) -> PreludeState {
        let config = bincode::config::standard();
        let (len, rest) = bytes.split_at(8);
        let len = u64::from_le_bytes(len.try_into().unwrap()) as usize;
        let (state, docs) = rest.split_at(len);
        let mut state: PreludeState = bincode::serde::decode_from_slice(state, config)
            .expect("decode the prelude")
            .0;
        if WANT_DOCS.load(std::sync::atomic::Ordering::Relaxed) {
            state.world.docs = bincode::serde::decode_from_slice(docs, config)
                .expect("decode the prelude's docs")
                .0;
        }
        state
    }
}

static WANT_DOCS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Keep the documentation comments of the prelude and the standard
/// library when checking starts from their cached states (for the
/// commands that show or run them).
pub fn want_docs() {
    WANT_DOCS.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// Declare and check the prelude alone (for `PreludeState::encode`).
pub fn prelude_state(prelude: &Program) -> (PreludeState, Vec<FileDiagnostic>) {
    let mut declarer = declare::Declarer::new();
    declarer.collect_prelude(prelude);
    declarer.resolve_headers();
    let mut diagnostics = std::mem::take(&mut declarer.diagnostics);
    let mut checker = check::Checker::new(declarer.world, vec![None]);
    checker.check_all(&[]);
    let self_news = checker.self_news().to_vec();
    let (world, output, mut diags) = checker.into_output();
    diagnostics.append(&mut diags);
    (
        PreludeState {
            world,
            output,
            self_news,
            units: Vec::new(),
            statements_run: 0,
        },
        diagnostics,
    )
}

/// Declare and check the prelude with the standard library's `modules`
/// (each after those it requires, in `STD_MODULES` order), as a program
/// that loads exactly these has them first (`load::std_first`).
pub fn std_state(prelude: &Program, modules: &[&str]) -> (PreludeState, Vec<FileDiagnostic>) {
    let parsed: Vec<(String, Program)> = modules
        .iter()
        .map(|m| {
            let text = load::STD_MODULES.iter().find(|(n, _)| n == m).unwrap().1;
            let base = load::unit_base(load::std_unit(m));
            (
                format!("<std:{m}>"),
                parse_with_bases(text, base, base).program,
            )
        })
        .collect();
    let mut declarer = declare::Declarer::new();
    declarer.collect_prelude(prelude);
    // The prelude resolved alone first, as `prelude_state` has it and as a
    // program checked from it adds its units on top: so that the
    // prelude's ids (its extensions' methods, resolved after classes'
    // members) come before the modules', as in `prelude.bin`, and its
    // runtime snapshot applies to a program started from this state
    // (#1115, `quarz_lower::prelude::usable`).
    declarer.resolve_headers();
    for (i, (name, program)) in parsed.iter().enumerate() {
        let file = i as u32 + 1;
        declarer.world.std_files.insert(file);
        let module = &name[5..name.len() - 1];
        declarer.note_std_use(file, name, true, program, load::std_module_mentions(module));
        declarer.collect_unit(program, file);
    }
    declarer.resolve_headers();
    let mut diagnostics = std::mem::take(&mut declarer.diagnostics);
    let mut file_mains: Vec<Option<ClassId>> = vec![None; parsed.len() + 1];
    let mut bodies: Vec<(u32, ClassId, Vec<&Expr>)> = Vec::new();
    for u in &declarer.units {
        file_mains[u.file as usize] = Some(u.main);
        bodies.push((u.file, u.main, u.body.clone()));
    }
    let mut checker = check::Checker::new(declarer.world, file_mains);
    let refs: Vec<(u32, Vec<&Expr>)> = bodies.iter().map(|(f, _, b)| (*f, b.clone())).collect();
    checker.check_all(&refs);
    let units = bodies
        .into_iter()
        .map(|(file, main, body)| CheckedUnit {
            file,
            name: parsed[file as usize - 1].0.clone(),
            main_class: main,
            body: body.into_iter().cloned().collect(),
        })
        .collect();
    let self_news = checker.self_news().to_vec();
    let (world, output, mut diags) = checker.into_output();
    diagnostics.append(&mut diags);
    (
        PreludeState {
            world,
            output,
            self_news,
            units,
            statements_run: 0,
        },
        diagnostics,
    )
}

static STD_CACHE: std::sync::OnceLock<Vec<(String, &'static [u8])>> = std::sync::OnceLock::new();

/// The states of the sets made at first use in this process (#1097), by
/// key: read from the cache directory or made (`quarz-cli`'s `std_set`).
/// Each is encoded, and decoded already for the first check that takes
/// it (a check made again, `check_uncached`, decodes it again). Per
/// thread: the runner is made and the program checked on one.
type MadeStd = Vec<(String, std::sync::Arc<Vec<u8>>, Option<PreludeState>)>;
thread_local! {
    static MADE_STD: std::cell::RefCell<MadeStd> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Start checking a program whose first units are exactly the standard
/// library modules `key` (comma-separated) from this state, a set made at
/// first use (#1097), as from a precompiled one: `bytes` encode `state`.
pub fn add_made_std_state(key: String, bytes: std::sync::Arc<Vec<u8>>, state: PreludeState) {
    MADE_STD.with_borrow_mut(|made| {
        made.retain(|(k, _, _)| *k != key);
        made.push((key, bytes, Some(state)));
    });
}

thread_local! {
    /// A set is being made on this thread (`check_movement_uncached`): its
    /// modules are checked from source, whatever was registered.
    static MAKING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// The state made for `key` in this process, if any (none while a set is
/// being made).
fn made_std_state(key: &str) -> Option<PreludeState> {
    if MAKING.get() {
        return None;
    }
    MADE_STD.with_borrow_mut(|made| {
        let (_, bytes, decoded) = made.iter_mut().find(|(k, _, _)| k == key)?;
        Some(
            decoded
                .take()
                .unwrap_or_else(|| PreludeState::decode(bytes)),
        )
    })
}

/// Start checking a program whose first units are exactly the standard
/// library modules named (comma-separated) from these encoded states.
pub fn set_std_cache(states: Vec<(String, &'static [u8])>) {
    let _ = STD_CACHE.set(states);
}

static PRELUDE_CACHE: std::sync::OnceLock<&'static [u8]> = std::sync::OnceLock::new();

/// The prelude's syntax tree, for checking: an empty one when checking
/// starts from a cached `PreludeState`, which has it.
pub fn parse_prelude() -> quarz_syntax::Parsed {
    if PRELUDE_CACHE.get().is_some() {
        quarz_syntax::parse("")
    } else {
        quarz_syntax::parse(PRELUDE_SOURCE)
    }
}

/// Start checking from this encoded `PreludeState` rather than the
/// prelude's source, in this process.
pub fn set_prelude_cache(bytes: &'static [u8]) {
    let _ = PRELUDE_CACHE.set(bytes);
}

/// What makes a unit from the checked world: its source (named), or the
/// errors that prevent it.
/// A unit `extra` writes: its source (named) and the cog it belongs to,
/// if any (an example of a library sees the library as its users do).
pub struct ExtraSource {
    pub source: SourceFile,
    pub cog: Option<u32>,
    /// The files whose top-level `def`s it sees besides its own
    /// (`World::function_scopes`): a script's example, those its
    /// documented file sees (#321).
    pub sees: Vec<u32>,
}

/// What makes units from the checked world (the test runner, a cog's
/// examples), or the errors that prevent them.
pub type ExtraUnit<'a> = &'a mut dyn FnMut(&World) -> Result<Vec<ExtraSource>, Vec<FileDiagnostic>>;

thread_local! {
    static NO_CACHE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// `check_movement_with` neither reading files' checks back from the
/// cache nor keeping them, nor starting from a set made at first use, and
/// keeping the documentation comments: how such a set is made (#1097), so that what it makes is a function of the
/// build and the sources alone (a file's checks read back give an equal
/// check, not an equal encoding of the world). The thread's flags are not
/// restored if the check panics: no caller catches a panic and checks
/// again.
pub fn check_movement_uncached(
    prelude: &Program,
    units: &[Unit],
    cogs: &[CogDecl],
    runner: &mut (dyn StaticRunner + '_),
) -> (Option<Checked>, Vec<FileDiagnostic>) {
    let was = NO_CACHE.replace(true);
    let making = MAKING.replace(true);
    // (With the documentation comments, whatever the command: one state
    // for every command that reads it, decided on #1097; a reader that
    // does not want them skips them.)
    let docs = WANT_DOCS.swap(true, std::sync::atomic::Ordering::Relaxed);
    let r = check_with_extra(prelude, units, cogs, None, Some(runner));
    WANT_DOCS.store(docs, std::sync::atomic::Ordering::Relaxed);
    NO_CACHE.set(was);
    MAKING.set(making);
    r
}

/// `check_with_extra` reading nothing back.
fn check_uncached(
    prelude: &Program,
    units: &[Unit],
    cogs: &[CogDecl],
    extra: Option<ExtraUnit>,
    runner: Option<&mut (dyn StaticRunner + '_)>,
) -> (Option<Checked>, Vec<FileDiagnostic>) {
    NO_CACHE.set(true);
    let mut runner = runner;
    if let Some(r) = runner.as_deref_mut() {
        r.reset();
    }
    let r = check_with_extra(prelude, units, cogs, extra, runner);
    NO_CACHE.set(false);
    r
}

/// Check `units`, then the unit `extra` writes from what they declare (the
/// test runner, `quarz test`), checked after them as one more unit, the
/// way `Session::require` adds one. Its file index is `units.len() + 1`,
/// and it must be parsed at `load::unit_base(units.len())`, as `extra`'s
/// `SourceFile` says.
pub fn check_with_extra(
    prelude: &Program,
    units: &[Unit],
    cogs: &[CogDecl],
    extra: Option<ExtraUnit>,
    mut runner: Option<&mut (dyn StaticRunner + '_)>,
) -> (Option<Checked>, Vec<FileDiagnostic>) {
    // The prelude declared and checked ahead of time (`prelude_state`),
    // when the command was built with it.
    // And with the standard library modules the program loads first
    // (`std_state`), when exactly those were.
    let leading = units.iter().take_while(|u| u.std).count();
    let key: Vec<&str> = units[..leading]
        .iter()
        .map(|u| u.name.trim_start_matches("<std:").trim_end_matches('>'))
        .collect();
    let std_cached = (leading > 0)
        .then(|| STD_CACHE.get())
        .flatten()
        .and_then(|states| states.iter().find(|(k, _)| *k == key.join(",")))
        .map(|(_, bytes)| PreludeState::decode(bytes))
        .or_else(|| {
            (leading > 0)
                .then(|| made_std_state(&key.join(",")))
                .flatten()
        });
    let cached =
        std_cached.or_else(|| PRELUDE_CACHE.get().map(|bytes| PreludeState::decode(bytes)));
    if let Some(state) = &cached {
        let modules = if state.units.is_empty() {
            &[][..]
        } else {
            &key[..]
        };
        verify_state_symbols(state, modules);
    }
    let mut prelude_output = None;
    let mut std_units: Vec<CheckedUnit> = Vec::new();
    let mut statements_run = 0;
    let mut declarer = match cached {
        Some(state) => {
            prelude_output = Some((state.output, state.self_news));
            std_units = state.units;
            statements_run = state.statements_run;
            declare::Declarer::with_world(state.world)
        }
        None => {
            let mut d = declare::Declarer::new();
            d.collect_prelude(prelude);
            d
        }
    };
    // (Until the statements ran: every way out below flushes, #1257.)
    declarer.world.defer_override_words = true;
    declarer.declare_cogs(cogs, units.len() as u32);
    for (i, unit) in units.iter().enumerate().skip(std_units.len()) {
        let file = i as u32 + 1;
        if unit.std {
            declarer.world.std_files.insert(file);
        }
        let mentions = match unit
            .name
            .strip_prefix("<std:")
            .and_then(|n| n.strip_suffix('>'))
            .filter(|_| unit.std)
        {
            Some(m) => load::std_module_mentions(m),
            None => unit.std_mentions.clone(),
        };
        declarer.note_std_use(file, &unit.name, unit.std, &unit.program, mentions);
        match unit.cog {
            Some(cog) if !cogs.is_empty() => {
                declarer.collect_cog_unit(&unit.program, file, cog, unit.statements)
            }
            _ => declarer.collect_unit(&unit.program, file),
        }
    }
    // The top-level `def`s each file sees (docs/01 §1): its cog's, or a
    // script's and what it requires (and, for a cog's test file, its
    // cog's).
    for (i, unit) in units.iter().enumerate().skip(std_units.len()) {
        let file = i as u32 + 1;
        let mut scope = vec![file];
        match unit.cog {
            Some(cog) if !cogs.is_empty() && unit.tests.is_none() => {
                for (j, other) in units.iter().enumerate() {
                    if j != i && other.cog == Some(cog) && other.tests.is_none() {
                        scope.push(j as u32 + 1);
                    }
                }
            }
            _ => {
                let mut stack = unit.requires.clone();
                // A cog's test file sees its cog's too (the cog does not
                // see its).
                if let Some(cog) = unit.tests {
                    stack.extend(
                        (0..units.len())
                            .filter(|j| units[*j].cog == Some(cog) && units[*j].tests.is_none()),
                    );
                }
                while let Some(j) = stack.pop() {
                    let f = j as u32 + 1;
                    if !scope.contains(&f) {
                        scope.push(f);
                        stack.extend(units[j].requires.iter().copied());
                    }
                }
            }
        }
        declarer.world.function_scopes.insert(file, scope);
    }
    declarer.resolve_headers();
    let names: Vec<String> = std::iter::once("<prelude>".to_string())
        .chain(units.iter().map(|u| u.name.clone()))
        .collect();
    declarer.check_function_duplicates(&names);
    let mut diagnostics = std::mem::take(&mut declarer.diagnostics);
    let mut file_mains: Vec<Option<ClassId>> = vec![None; units.len() + 1];
    for u in &std_units {
        file_mains[u.file as usize] = Some(u.main_class);
    }
    let mut bodies: Vec<(u32, Vec<&Expr>)> = Vec::new();
    for u in &declarer.units {
        file_mains[u.file as usize] = Some(u.main);
        if units[u.file as usize - 1].declarations_only {
            bodies.push((u.file, Vec::new()));
        } else {
            bodies.push((u.file, u.body.clone()));
        }
    }
    if diagnostics.iter().any(|(_, d)| d.is_error()) {
        // (No statement runs: what waited for them is final.)
        flush_override_word_errors(&mut declarer.world, &mut diagnostics);
        return (None, diagnostics);
    }
    let (out, sites) = prelude_output.unwrap_or_default();
    // The files whose checks were kept (`cache`): their bodies are not
    // checked again.
    let key_of = |f: u32| -> String {
        if f == 0 {
            "<prelude>".to_string()
        } else {
            units
                .get(f as usize - 1)
                .map(|u| u.name.clone())
                .unwrap_or_default()
        }
    };
    let file_of = |k: &str| -> Option<u32> {
        if k == "<prelude>" {
            return Some(0);
        }
        units.iter().position(|u| u.name == k).map(|i| i as u32 + 1)
    };
    let mut keys: Vec<Option<u64>> = vec![None; units.len() + 1];
    let mut reused: Vec<bool> = vec![false; units.len() + 1];
    let mut consts_seen: Vec<u64> = Vec::new();
    // The warnings of the files read back.
    let mut kept: Vec<FileDiagnostic> = Vec::new();
    let mut checker = check::Checker::new(declarer.world, file_mains.clone());
    checker.set_output(out);
    checker.set_self_news(sites);
    // (A set made at first use ran its modules' statements: not again.)
    checker.set_statements_done(statements_run);
    // Cog by cog, in dependency order (a script file by file, in load
    // order): the class bodies' `static` statements run first, before any
    // body is checked (docs/14; what they call is checked on demand) and
    // generate members; then the cog's files are keyed and read back from
    // the cache. Read back after, so that the generated members, which
    // the kept checks refer to and which are part of the files'
    // interfaces, exist (docs/05 §2).
    let use_cache = cache::build().is_some() && cache::dir().is_some() && !NO_CACHE.get();
    let mut groups: Vec<Vec<u32>> = Vec::new();
    let mut last_cog: Option<u32> = None;
    for (i, u) in units.iter().enumerate() {
        let file = i as u32 + 1;
        match (u.cog, groups.last_mut()) {
            (Some(c), Some(last)) if last_cog == Some(c) => last.push(file),
            _ => groups.push(vec![file]),
        }
        last_cog = u.cog;
    }
    let mut interfaces: Vec<(String, u64)> =
        (1..=units.len() as u32).map(|f| (key_of(f), 0)).collect();
    let cogs_hash = cache::cogs(&checker.world);
    for group in groups {
        let in_group = |f: u32| group.contains(&f);
        checker.check_static_stmts_of(runner.as_deref_mut(), &in_group);
        // The constants of these files: a type inferred from what the
        // statements generated is possible, so after them.
        checker.check_consts_of(&in_group);
        if !use_cache {
            continue;
        }
        // The movement's cogs too: their root modules belong to no file.
        // The interfaces of the groups to come are those before their
        // own statements run, the same on every check.
        for f in 1..=units.len() as u32 {
            if interfaces[f as usize - 1].1 == 0 || in_group(f) {
                interfaces[f as usize - 1].1 = cache::interface(&checker.world, f);
            }
        }
        let all = cache::hash(&(&interfaces, cogs_hash));
        for &file in &group {
            let u = &units[file as usize - 1];
            if (file as usize) <= std_units.len() || u.declarations_only {
                continue;
            }
            // (Which files' top-level `def`s it sees: another file's
            // `require_relative`s decide that too.)
            let scope_names: Vec<String> = checker
                .world
                .function_scopes
                .get(&file)
                .map(|fs| {
                    let mut ns: Vec<String> = fs.iter().map(|f| key_of(*f)).collect();
                    ns.sort();
                    ns
                })
                .unwrap_or_default();
            // (And the standard library modules whose top-level extensions
            // are active in its group: another file's `require` or name
            // decides that too, #936.)
            let std_active = checker.world.group_std_modules(file);
            let Some(key) = cache::key(
                &u.program,
                cache::hash(&(all, u.cog, u.statements, &scope_names, &std_active)),
            ) else {
                continue;
            };
            keys[file as usize] = Some(key);
            let Some(checks) = cache::load(key) else {
                continue;
            };
            let seen = checks.consts_seen;
            if let Some(warnings) = checker.apply_cached(checks, file, &file_of) {
                kept.extend(warnings.into_iter().map(|d| (file, d)));
                reused[file as usize] = true;
                consts_seen.push(seen);
                checker.mark_reused(file);
            }
        }
    }
    // A constant's type is inferred: when one differs from what a file
    // read back was checked with, check everything again.
    checker.check_consts();
    let consts_now = cache::const_types(&checker.world, &key_of);
    if consts_seen.iter().any(|s| *s != consts_now) {
        return check_uncached(prelude, units, cogs, extra, runner);
    }
    let to_check: Vec<(u32, Vec<&Expr>)> = bodies
        .iter()
        .filter(|(f, _)| !reused[*f as usize])
        .cloned()
        .collect();
    checker.check_all(&to_check);
    // The `static(...)` expressions, of every file, read back or not
    // (docs/14 §8: their values are not kept by the cache).
    if checker.error_mark().errors() == 0 {
        // Recomputed: a file read back brings the values of its last check.
        checker.out.static_values.clear();
        checker.eval_static_exprs(runner.as_deref_mut(), &|_| true);
    }
    let mut checked_units: Vec<CheckedUnit> = std::mem::take(&mut std_units);
    checked_units.extend(bodies.into_iter().map(|(file, body)| CheckedUnit {
        file,
        name: units[file as usize - 1].name.clone(),
        main_class: file_mains[file as usize].unwrap(),
        body: body.into_iter().cloned().collect(),
    }));
    let checked_diagnostics = checker.take_diagnostics();
    // In the order of the files and of positions in them, which is the
    // same whether a file's warnings were found now or read back (each
    // file's in the order they were found).
    let mut all = kept;
    all.extend(checked_diagnostics.iter().cloned());
    // (The statements have run: a written `override` that still
    // replaces nothing is reported now, once, #1257.)
    flush_override_word_errors(&mut checker.world, &mut all);
    all.sort_by_key(|(f, d)| (*f, d.span.start));
    diagnostics.extend(all);
    // (#1576's sites, decided once every body was checked.)
    checker.flush_drain_sites();
    // Keep what was checked, when it is free of errors (with its warnings,
    // reported again when it is read back).
    if !diagnostics.iter().any(|(_, d)| d.is_error()) {
        for (file, key) in keys.iter().enumerate() {
            let (Some(key), false) = (key, reused[file]) else {
                continue;
            };
            let file = file as u32;
            let base = units[file as usize - 1].program.span.start & !((1 << load::UNIT_BITS) - 1);
            let warnings = checked_diagnostics
                .iter()
                .filter(|(f, _)| *f == file)
                .map(|(_, d)| d.clone())
                .collect();
            let checks = cache::extract(
                &checker.world,
                checker.output(),
                checker.self_news(),
                file,
                base,
                warnings,
                consts_now,
                &key_of,
            );
            cache::store(*key, &checks);
        }
    }
    // The extra units' programs, for the selection dump only.
    let mut extra_programs: Vec<(String, Program)> = Vec::new();
    if let Some(extra) = extra {
        if !diagnostics.iter().any(|(_, d)| d.is_error()) {
            match extra(&checker.world) {
                Err(mut errors) => diagnostics.append(&mut errors),
                Ok(sources) => {
                    let first = units.len() as u32 + 1;
                    let parsed: Vec<_> = sources
                        .iter()
                        .enumerate()
                        .map(|(k, s)| {
                            let base = load::unit_base(units.len() as u32 + k as u32);
                            parse_with_bases(&s.source.text, base, base)
                        })
                        .collect();
                    for (k, p) in parsed.iter().enumerate() {
                        let file = first + k as u32;
                        diagnostics.extend(p.diagnostics.iter().map(|d| (file, d.clone())));
                    }
                    if selection_dump::path().is_some() {
                        extra_programs.extend(
                            sources
                                .iter()
                                .zip(&parsed)
                                .map(|(s, p)| (s.source.name.clone(), p.program.clone())),
                        );
                    }
                    if !diagnostics.iter().any(|(_, d)| d.is_error()) {
                        // Declared together, so that one (the runner) may
                        // name another's classes (an example's). They cannot
                        // change a layout the statements' runs used (#809).
                        let first_extension = checker.world.extensions.len();
                        if let Some(r) = runner.as_deref_mut() {
                            r.later_unit(&checker.world, false);
                        }
                        let world = std::mem::take(&mut checker.world);
                        let mut declarer = declare::Declarer::with_world(world);
                        for (k, (s, p)) in sources.iter().zip(&parsed).enumerate() {
                            let file = first + k as u32;
                            if !s.sees.is_empty() {
                                let mut scope = vec![file];
                                scope.extend(s.sees.iter().copied().filter(|f| *f != file));
                                declarer.world.function_scopes.insert(file, scope);
                            }
                            declarer.note_std_use(
                                file,
                                &s.source.name,
                                false,
                                &p.program,
                                load::std_mentions(&s.source.text),
                            );
                            match s.cog {
                                Some(cog) if !cogs.is_empty() => {
                                    declarer.collect_cog_unit(&p.program, file, cog, true)
                                }
                                _ => declarer.collect_unit(&p.program, file),
                            }
                        }
                        declarer.resolve_headers();
                        diagnostics.append(&mut declarer.diagnostics);
                        let mut bodies: Vec<(u32, ClassId, Vec<Expr>)> = Vec::new();
                        for u in &declarer.units {
                            let body = u.body.iter().map(|e| (*e).clone()).collect();
                            bodies.push((u.file, u.main, body));
                        }
                        checker.world = std::mem::take(&mut declarer.world);
                        checker.world.freeze_ancestors(true);
                        if let Some(change) = runner
                            .as_deref_mut()
                            .and_then(|r| r.later_unit(&checker.world, true))
                        {
                            // (An example's extension, or the runner's.)
                            let example =
                                checker.world.extensions[first_extension..].iter().any(|e| {
                                    let k = e.file.wrapping_sub(first) as usize;
                                    sources
                                        .get(k)
                                        .is_some_and(|s| s.source.name.starts_with("<doc:"))
                                });
                            diagnostics.push(layout_change_error(
                                &checker.world,
                                &change,
                                first_extension,
                                example,
                            ));
                        }
                        for (file, main, _) in &bodies {
                            checker.add_file_main(*file, *main);
                        }
                        if !diagnostics.iter().any(|(_, d)| d.is_error()) {
                            let refs: Vec<(u32, Vec<&Expr>)> = bodies
                                .iter()
                                .map(|(file, _, body)| (*file, body.iter().collect()))
                                .collect();
                            // The extra units' own `static` statements (a test file's,
                            // a doc example's).
                            checker.check_static_stmts(runner.as_deref_mut());
                            checker.check_all(&refs);
                            if checker.error_mark().errors() == 0 {
                                checker.eval_static_exprs(runner, &|_| true);
                            }
                            diagnostics.append(&mut checker.take_diagnostics());
                        }
                        for (file, main, body) in bodies {
                            checked_units.push(CheckedUnit {
                                file,
                                name: sources[(file - first) as usize].source.name.clone(),
                                main_class: main,
                                body,
                            });
                        }
                    }
                }
            }
        }
    }
    let self_news = checker.self_news().to_vec();
    let statements_run = checker.statements_done();
    let (world, output, mut diags) = checker.into_output();
    diagnostics.append(&mut diags);
    dedup_diagnostics(&mut diagnostics);
    // (Not of the check that makes a set at first use: the program's
    // own check, which starts from the set's output, writes it.)
    if let Some(path) = selection_dump::path().filter(|_| !MAKING.get()) {
        let programs: Vec<(&str, &Program)> = std::iter::once(("<prelude>", prelude))
            .chain(units.iter().map(|u| (u.name.as_str(), &u.program)))
            .chain(extra_programs.iter().map(|(n, p)| (n.as_str(), p)))
            .collect();
        selection_dump::write(&path, &world, &output, &programs);
    }
    let failed = diagnostics.iter().any(|(_, d)| d.is_error());
    let checked = Checked {
        world,
        output,
        units: checked_units,
        self_news,
        statements_run,
    };
    if failed {
        (None, diagnostics)
    } else {
        (Some(checked), diagnostics)
    }
}
