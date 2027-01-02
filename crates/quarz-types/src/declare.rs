//! Declaration collection (phase 1) and header resolution (phase 2).
//!
//! Phase 1 walks the programs and registers every class, module, data,
//! enum, extension, constant and type alias by name, so that phase 2 can
//! resolve superclasses, includes, field types and method signatures in any
//! order.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::rc::Rc;

use quarz_syntax::ast::*;
use quarz_syntax::{Diagnostic, Span};

use crate::types::*;
use crate::world::*;

/// An error at a place (`file`, `span`) with an optional note at another
/// declaration (#1354).
type Located = (String, Span, u32, Option<(String, u32, Span)>);

/// Reserved type parameter id standing for the receiver's type in method
/// signatures (`-> Self`).
pub const SELF_PARAM: TypeParamId = u32::MAX;

/// A type-expression resolution scope.
#[derive(Clone, Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct TypeScope {
    /// Namespace for constant lookup.
    pub namespace: Option<ClassId>,
    /// Type parameters in scope, innermost last.
    pub params: Vec<(String, TypeParamId)>,
    /// What `self` resolves to (`None` → the `SELF_PARAM` marker).
    pub self_type: Option<Type>,
}

impl TypeScope {
    pub fn with_params(&self, params: &[TypeParamInfo]) -> TypeScope {
        let mut scope = self.clone();
        for p in params {
            scope.params.push((p.name.clone(), p.id));
        }
        scope
    }
}

/// Work items remembered from phase 1 for phase 2.
struct PendingClass<'ast> {
    id: ClassId,
    body: &'ast [Expr],
    def: PendingDef<'ast>,
}

enum PendingDef<'ast> {
    Class(&'ast ClassDef),
    Module(&'ast ModuleDef),
    Data(&'ast DataDef),
    Enum(&'ast EnumDef),
    Variant(&'ast Variant),
    Main,
    /// A library cog's file, contributing its `def self.` methods to the
    /// cog's root module (the file index, for diagnostics).
    CogRoot(u32),
}

struct PendingExtension<'ast> {
    id: ExtensionId,
    def: &'ast ExtensionDef,
    namespace: Option<ClassId>,
    file: u32,
}

impl Default for Declarer<'_> {
    fn default() -> Self {
        Declarer::new()
    }
}

/// `include Kernel` (docs/01 §1).
const KERNEL_MIXIN: &str =
    "`Kernel` holds functions, not methods: call them as `puts` or `Kernel.puts`";

pub struct Declarer<'ast> {
    pub world: World,
    /// Diagnostics tagged with the file index they refer to.
    pub diagnostics: Vec<(u32, Diagnostic)>,
    file: u32,
    pending: Vec<PendingClass<'ast>>,
    pending_ext: Vec<PendingExtension<'ast>>,
    /// The type aliases declared and not resolved yet: their parameters'
    /// bounds (#1530) and their right sides, for a cycle (#1373), beside the
    /// classes' (`resolve_alias_bounds`); with each declaration's span.
    pending_alias: Vec<(u32, u32, Vec<TypeParam>, Span)>,
    /// The aliases being expanded, outermost first (#1373): one entered
    /// again is a cycle, which `resolve_type` stops at.
    expanding: Vec<u32>,
    /// The aliases found entered again while expanded, each with the
    /// aliases between its two entries (#1373), for `resolve_alias_bounds`
    /// to report at their declarations.
    alias_cycles: Vec<(u32, Vec<u32>)>,
    /// The `@` parameters `declare_param_fields` saw, by span (spans of
    /// different files never collide: each unit's are offset,
    /// `load::unit_base`): each
    /// declared its field or was reported there (#513), so
    /// `declare_method` says nothing more of one. The one record of what
    /// the pass covered, not a second copy of its conditions.
    param_fields_seen: HashSet<Span>,
    /// The (method, overridden method) pairs already checked, so that a
    /// pair of the override table (`World::overrides`, the include tables)
    /// is checked and reported once among the passes that walk it: the
    /// de-duplication of table entries only, never a second source of
    /// pairs (#536).
    override_pairs: HashSet<(MethodId, MethodId)>,
    /// The class being checked's own methods' `World::overrides`, asked
    /// once by `check_override_words` (the requirement of #552) and read
    /// by `check_override_returns`, which asks the same; cleared per
    /// class. `World::overrides` itself keeps no cache.
    own_overrides: HashMap<MethodId, Vec<MethodId>>,
    /// The (class, method, overridden method) pairs checked in a class's
    /// frame (an include pair, an own conformance's implementation): per
    /// class, so that one class's check never stands for another's (#688).
    frame_checked: HashSet<(ClassId, MethodId, MethodId)>,
    /// The extensions' includes whose conformance R0 checked
    /// (`check_extension_conformance`, before the class checks): the
    /// class-side witnesses are recorded for these only, at the end of
    /// the pass (`check_extension_class_side`).
    conformance_checked: Vec<(ExtensionId, ClassId, Vec<Type>)>,
    /// The classes of the pass being declared: a conditional extension's
    /// check of the classes below its target leaves them to their own
    /// check (`check_conditional_extensions_of`), #1838.
    pending_ids: Vec<ClassId>,
    /// The extensions of the pass being declared, the same way (#1838).
    pending_ext_ids: Vec<ExtensionId>,
    /// The (conditional extension, class, module) triples
    /// `report_reinclude` reported: one error per cause, whichever side
    /// of the check finds it, and once where two of the extension's
    /// includes bring the same module.
    reinclude_reported: HashSet<(ExtensionId, ClassId, ClassId)>,
    /// The (extension, requirement) pairs R0 refused ("nothing here
    /// implements"): a class under the target does not report the same
    /// requirement again (`check_conformance_of`). Diagnostic only; a pair
    /// missing from it means a duplicate error, never a lost one.
    r0_refused: HashSet<(ExtensionId, MethodId)>,
    /// The classes of this pass refused for including a module again:
    /// #1838's check (`report_reinclude`, or `conditional_reinclude_faults_of`
    /// asked before the class's conformance, taken back when no error
    /// follows) and an extension's include (`check_not_included_already`).
    /// That error stands for the include, and an abstract declaration
    /// hiding the module's methods says nothing more, for the class or one
    /// below it (#1884). Cleared at each pass and recheck: an entry is
    /// there only beside an error of the same pass.
    reinclude_refused: HashSet<ClassId>,
    /// Of those, the extension's own methods of the requirement's name
    /// that take its calls by shape but not by type in their parameters
    /// (another overload): R0's error names them, and the extensions'
    /// override check does not refuse them again as overrides (#751).
    r0_near: HashSet<(ExtensionId, MethodId, MethodId)>,
    /// The class-side pairs (extension's method, requirement, its owner,
    /// the owner's arguments, `Self`) the extensions' override check left
    /// to `check_extension_class_side`'s named "must implement" (#751),
    /// with their extension; and the (extension, requirement) pairs that
    /// error was given for. A pair left without its error is checked as
    /// main checked it, after both (`check_class_near_misses_said`).
    class_near_left: Vec<(MethodId, MethodId, ClassId, Vec<Type>, Type, ExtensionId)>,
    class_near_said: HashSet<(ExtensionId, MethodId)>,
    /// The pairs a check refused (reported once, at the module or the
    /// first class including it): not reported again in another class's
    /// frame. Only refusals: a pair that passed for one class is still
    /// checked for the next (#688).
    refused_pairs: HashSet<(MethodId, MethodId)>,
    /// `World::replaceable_type_classes` (`Type` first, then
    /// `Meta::ClassDef`; not `Cog`), each with whether it takes the class
    /// as its argument (`check_class_side_overrides`), found once.
    type_classes: Option<Vec<(ClassId, bool)>>,
    /// Where an override error about a prelude method is reported (the
    /// class whose include brings it: `check_include_overrides`).
    override_span: Option<Span>,
    /// Report override errors at `override_span` for any method (a
    /// witness of an extension's conformance: at the extension, #504).
    override_span_always: bool,
    /// While `check_std_overrides_of_extension_modules` checks a std
    /// class's own method: the error names it (`as Int#hash`).
    override_as_std: bool,
    /// While an include pair is reported away from its overriding method
    /// (at the extension that makes it, in another file or cog): the error
    /// names the method with its owner (`Mlib::M#m`), #683.
    override_named: bool,
    /// While `check_override_pair` compares with `Self` opaque: the
    /// overriding class (for the hint to write `Self`).
    self_opaque_class: Option<ClassId>,
    /// The user's compilation units (files), in load order.
    pub units: Vec<UnitDecl<'ast>>,
    class_usings: HashMap<ClassId, Vec<(&'ast ConstPath, u32)>>,
    builtins_resolved: bool,
    /// The modules extensions include, where (extension, module, span,
    /// file), checked once fields are known (`check_shareable_extensions`).
    ext_includes: Vec<(ExtensionId, Type, Span, u32)>,
    /// Each class's own includes, where (module, type, span, file), for
    /// the errors reported at one (`check_partial_includes`, #602).
    class_includes: HashMap<ClassId, Vec<(ClassId, Type, Span, u32)>>,
    /// A library cog's top-level includes (root, module, span, file),
    /// checked once members are known (`check_cog_root_includes`).
    root_includes: Vec<(ClassId, ClassId, Span, u32)>,
    /// While collecting a file of the application of a movement: its
    /// top-level names are hidden from library cogs.
    in_app: bool,
    /// `class A::B` / `module A::B` (at a file's top level): collected once
    /// every other declaration has been (see `collect_deferred`), as
    /// declarations are hoisted: `A` may be declared later, in this file or
    /// another.
    deferred: Vec<Deferred<'ast>>,
    /// The deferred declaration being collected now (not deferred again).
    collecting: Option<*const Expr>,
    /// Collecting the deferred declarations for the last time: an unknown
    /// namespace is now an error.
    final_pass: bool,
}

/// A qualified declaration waiting for its namespace (`Declarer::deferred`).
struct Deferred<'ast> {
    expr: &'ast Expr,
    namespace: Option<ClassId>,
    prelude: bool,
    file: u32,
    in_app: bool,
}

/// The name a deferred declaration declares.
fn deferred_path(expr: &Expr) -> &ConstPath {
    match &expr.kind {
        ExprKind::ClassDef(def) => &def.name,
        ExprKind::ModuleDef(def) => &def.name,
        _ => unreachable!("only classes and modules are deferred"),
    }
}

/// Whether a call could be answered by either of two methods with these
/// parameters: their numbers of positional arguments meet (an override, at
/// run time, is chosen by name and number of arguments).
fn arities_meet(a: &[ParamInfo], b: &[ParamInfo]) -> bool {
    let range = |ps: &[ParamInfo]| {
        let mut min = 0;
        let mut max = 0usize;
        for p in ps {
            match p.kind {
                ParamKind::Positional if p.default.is_none() => {
                    min += 1;
                    max = max.saturating_add(1);
                }
                ParamKind::Positional => max = max.saturating_add(1),
                ParamKind::Rest => max = usize::MAX,
                _ => {}
            }
        }
        (min, max)
    };
    let ((amin, amax), (bmin, bmax)) = (range(a), range(b));
    amin <= bmax && bmin <= amax
}

/// A cog of the movement, as the declarer needs it.
#[derive(Clone, Debug)]
pub struct CogDecl {
    pub name: String,
    /// `[cog] version`: what `Cog#version` gives.
    pub version: String,
    /// The module its declarations live in; `None` for the application.
    pub module: Option<String>,
    /// Dependencies: the key of the manifest and the index of the cog.
    pub imports: Vec<(String, u32)>,
    /// Whether its manifest declares native code (`CogSpec::native`).
    pub native: bool,
}

/// A file's top-level: its pseudo-class for top-level methods, its
/// statements and its `using`s.
pub struct UnitDecl<'ast> {
    pub file: u32,
    pub main: ClassId,
    pub body: Vec<&'ast Expr>,
    /// The `using`s at the file's top level, with their positions.
    pub usings: Vec<(&'ast ConstPath, u32)>,
}

impl<'ast> Declarer<'ast> {
    pub fn new() -> Declarer<'ast> {
        Declarer::with_world(World::new())
    }

    /// A declarer adding to an existing world (REPL inputs). Builtins are
    /// looked up again only when the world is empty.
    pub fn with_world(mut world: World) -> Declarer<'ast> {
        world.freeze_ancestors(false);
        world.unsupported_bounded_include = crate::bounded_include_allowed();
        let builtins_resolved = !world.classes.is_empty();
        Declarer {
            builtins_resolved,
            world,
            diagnostics: Vec::new(),
            file: 0,
            pending: Vec::new(),
            pending_ext: Vec::new(),
            pending_alias: Vec::new(),
            expanding: Vec::new(),
            alias_cycles: Vec::new(),
            override_pairs: HashSet::default(),
            own_overrides: HashMap::default(),
            frame_checked: HashSet::default(),
            conformance_checked: Vec::new(),
            pending_ids: Vec::new(),
            pending_ext_ids: Vec::new(),
            reinclude_reported: HashSet::default(),
            r0_refused: HashSet::default(),
            reinclude_refused: HashSet::default(),
            r0_near: HashSet::default(),
            class_near_left: Vec::new(),
            class_near_said: HashSet::default(),
            refused_pairs: HashSet::default(),
            type_classes: None,
            override_span: None,
            override_span_always: false,
            override_as_std: false,
            override_named: false,
            self_opaque_class: None,
            units: Vec::new(),
            class_usings: HashMap::default(),
            ext_includes: Vec::new(),
            class_includes: HashMap::default(),
            root_includes: Vec::new(),
            in_app: false,
            deferred: Vec::new(),
            collecting: None,
            final_pass: false,
            param_fields_seen: HashSet::default(),
        }
    }

    /// Create the root module of every library cog and bind each cog's
    /// dependency keys: in a library's scope (`CogInfo::imports`), or at
    /// the top level for the application. Called after the prelude, before
    /// the cogs' files.
    /// A key that is also a name of the prelude or the standard library
    /// is an error, reported against `file` (the application's main file).
    pub fn declare_cogs(&mut self, cogs: &[CogDecl], file: u32) {
        let saved = self.file;
        self.file = file;
        for cog in cogs {
            for (key, _) in &cog.imports {
                let std = crate::load::std_exports()
                    .iter()
                    .any(|(_, names)| names.iter().any(|n| n == key));
                if std || self.world.top.contains_key(key) {
                    self.error(
                        format!(
                            "the dependency `{key}` of cog `{}` has the name of a built-in or standard library constant; give it another key in Cog.toml",
                            cog.name
                        ),
                        Span::empty(0),
                    );
                }
            }
        }
        self.file = saved;
        for (i, cog) in cogs.iter().enumerate() {
            let root = cog.module.as_ref().map(|module| {
                let mut info =
                    World::blank_class(module.clone(), ClassKind::Module, None, Span::empty(0));
                info.cog = Some(i as u32);
                info.superclass = None;
                self.world.add_class(info)
            });
            self.world.cogs.push(CogInfo {
                name: cog.name.clone(),
                version: cog.version.clone(),
                root,
                imports: HashMap::default(),
                native: cog.native,
            });
        }
        for (i, cog) in cogs.iter().enumerate() {
            for (key, dep) in &cog.imports {
                let Some(root) = self.world.cogs[*dep as usize].root else {
                    continue;
                };
                if cog.module.is_some() {
                    self.world.cogs[i].imports.insert(key.clone(), root);
                } else {
                    self.world.app_names.insert(key.clone());
                    self.world.top.insert(key.clone(), Member::Class(root));
                }
            }
        }
    }

    /// Register the declarations of a file of cog `cog` (an index into
    /// the cogs given to `declare_cogs`). A library's files are the body of
    /// its root module and hold declarations only; the application's are at
    /// the top level, and only `statements` allows statements in one.
    pub fn collect_cog_unit(
        &mut self,
        program: &'ast Program,
        file: u32,
        cog: u32,
        statements: bool,
    ) {
        // (An application's file goes through `collect_unit`, which
        // takes its docs.)
        let Some(root) = self.world.cogs[cog as usize].root else {
            self.in_app = true;
            self.collect_unit(program, file);
            self.in_app = false;
            if !statements {
                let body = std::mem::take(&mut self.units.last_mut().unwrap().body);
                for expr in body {
                    self.error(
                        "statements of the application go in src/main.qz; its other files hold declarations only",
                        expr.span,
                    );
                }
            }
            return;
        };
        self.world.add_docs(&program.docs);
        self.world.add_symbol_literals(&program.symbols);
        self.world.it_hints.extend(
            program
                .it_hints
                .iter()
                .map(|(span, hint)| ((span.start, span.end), hint.clone())),
        );
        self.file = file;
        self.world.file_groups.insert(file, UnitGroup::Cog(cog));
        let mut main = World::blank_class(
            "main".to_string(),
            ClassKind::Main,
            Some(root),
            program.span,
        );
        main.file = file;
        let id = self.world.add_class(main);
        self.pending.push(PendingClass {
            id,
            body: &program.body,
            def: PendingDef::Main,
        });
        self.pending.push(PendingClass {
            id: root,
            body: &program.body,
            def: PendingDef::CogRoot(file),
        });
        self.units.push(UnitDecl {
            file,
            main: id,
            body: Vec::new(),
            usings: Vec::new(),
        });
        for expr in &program.body {
            match &expr.kind {
                // A file's `using`s and requires are its own.
                ExprKind::Using(path) => self
                    .units
                    .last_mut()
                    .unwrap()
                    .usings
                    .push((path, expr.span.start)),
                ExprKind::Require { .. } => {}
                _ => {
                    if !self.collect_item(expr, Some(root), false) {
                        self.error(
                            "a cog's files hold declarations only (classes, modules, methods, constants); statements belong to the application's src/main.qz",
                            expr.span,
                        );
                    }
                }
            }
        }
    }

    fn error(&mut self, message: impl Into<String>, span: Span) {
        self.diagnostics
            .push((self.file, Diagnostic::error(message, span)));
    }

    /// `error`, with a note at another declaration (#1354): not one of
    /// the prelude, whose place is in no file of the program.
    fn error_noting(&mut self, message: impl Into<String>, span: Span, note: (String, u32, Span)) {
        let (text, file, at) = note;
        let mut d = Diagnostic::error(message, span);
        if file != 0 {
            d = d.with_note(text, file, at);
        }
        self.diagnostics.push((self.file, d));
    }

    /// A note at extension `k`'s declaration.
    fn extension_note(&self, k: ExtensionId) -> (String, u32, Span) {
        let e = &self.world.extensions[k as usize];
        ("the other extension is here".to_string(), e.file, e.span)
    }

    /// A note at class `c`'s declaration, `what` saying why.
    fn class_note(&self, c: ClassId, what: String) -> (String, u32, Span) {
        let info = self.world.class(c);
        (what, info.file, info.span)
    }

    // ----- phase 1 ---------------------------------------------------------

    /// Register the declarations of the prelude.
    pub fn collect_prelude(&mut self, program: &'ast Program) {
        self.file = 0;
        self.world.add_docs(&program.docs);
        self.world.add_symbol_literals(&program.symbols);
        self.world.it_hints.extend(
            program
                .it_hints
                .iter()
                .map(|(span, hint)| ((span.start, span.end), hint.clone())),
        );
        for expr in &program.body {
            self.collect_item(expr, None, true);
        }
    }

    /// Record what file `file` (loaded as `name`, `<std:json>` for a
    /// standard library module, `std`, #1813) uses of the standard library: the modules
    /// its `require`s name, and those its text names and declares a name
    /// of (`mentioned`, `declared`: `load::std_mentions`), from which `World::group_std_modules`
    /// decides whose top-level extensions its group has active (#936).
    pub fn note_std_use(
        &mut self,
        file: u32,
        name: &str,
        std: bool,
        program: &Program,
        (mentioned, declared): (Vec<&'static str>, Vec<&'static str>),
    ) {
        if let Some(m) = name
            .strip_prefix("<std:")
            .and_then(|n| n.strip_suffix('>'))
            .filter(|_| std)
        {
            self.world.std_module_files.insert(m.to_string(), file);
        }
        self.world.std_use_version += 1;
        let entry = self.world.file_std.entry(file).or_default();
        for e in &program.body {
            if let ExprKind::Require {
                path,
                relative: false,
            } = &e.kind
            {
                entry.required.push(path.clone());
            }
        }
        entry
            .mentioned
            .extend(mentioned.into_iter().map(String::from));
        entry
            .declared
            .extend(declared.into_iter().map(String::from));
    }

    /// Register the declarations of a user file (file index `file`, 1 or
    /// more); its other statements become the unit's body.
    pub fn collect_unit(&mut self, program: &'ast Program, file: u32) {
        self.file = file;
        self.world.add_docs(&program.docs);
        self.world.add_symbol_literals(&program.symbols);
        self.world.it_hints.extend(
            program
                .it_hints
                .iter()
                .map(|(span, hint)| ((span.start, span.end), hint.clone())),
        );
        let group = if self.world.std_files.contains(&file) {
            UnitGroup::Std(file)
        } else {
            UnitGroup::App
        };
        self.world.file_groups.insert(file, group);
        let mut main = World::blank_class("main".to_string(), ClassKind::Main, None, program.span);
        main.file = file;
        let id = self.world.add_class(main);
        self.pending.push(PendingClass {
            id,
            body: &program.body,
            def: PendingDef::Main,
        });
        self.units.push(UnitDecl {
            file,
            main: id,
            body: Vec::new(),
            usings: Vec::new(),
        });
        for expr in &program.body {
            if !self.collect_item(expr, None, false) {
                self.units.last_mut().unwrap().body.push(expr);
            }
        }
    }

    /// Register the declarations of further input for an existing unit
    /// (REPL): new methods join its main class, other statements become the
    /// new body.
    pub fn collect_into_unit(&mut self, program: &'ast Program, file: u32, main: ClassId) {
        self.file = file;
        self.world.add_docs(&program.docs);
        self.world.add_symbol_literals(&program.symbols);
        self.world.it_hints.extend(
            program
                .it_hints
                .iter()
                .map(|(span, hint)| ((span.start, span.end), hint.clone())),
        );
        self.world.file_groups.insert(file, UnitGroup::App);
        self.pending.push(PendingClass {
            id: main,
            body: &program.body,
            def: PendingDef::Main,
        });
        self.units.push(UnitDecl {
            file,
            main,
            body: Vec::new(),
            usings: Vec::new(),
        });
        for expr in &program.body {
            if !self.collect_item(expr, None, false) {
                self.units.last_mut().unwrap().body.push(expr);
            }
        }
    }

    /// Returns whether the expression was a declaration.
    fn collect_item(
        &mut self,
        expr: &'ast Expr,
        namespace: Option<ClassId>,
        prelude: bool,
    ) -> bool {
        // A qualified name goes at a file's top level, and waits for the
        // other declarations (hoisting).
        let qualified = match &expr.kind {
            ExprKind::ClassDef(def) => Some(&def.name),
            ExprKind::ModuleDef(def) => Some(&def.name),
            _ => None,
        };
        if let Some(path) = qualified {
            if (path.names.len() > 1 || path.absolute || path.cog)
                && !(namespace.is_none() || self.world.cogs.iter().any(|c| c.root == namespace))
            {
                self.error(
                    format!(
                        "`{path}` is declared inside another declaration: a qualified name is declared at a file's top level"
                    ),
                    expr.span,
                );
                return true;
            }
            if path.names.len() > 1
                && !self.final_pass
                && self.collecting != Some(expr as *const Expr)
            {
                self.deferred.push(Deferred {
                    expr,
                    namespace,
                    prelude,
                    file: self.file,
                    in_app: self.in_app,
                });
                return true;
            }
        }
        match &expr.kind {
            ExprKind::ClassDef(def) => {
                let Some(id) =
                    self.declare_named(&def.name, ClassKind::Class, namespace, expr.span)
                else {
                    return true;
                };
                self.world.class_mut(id).is_abstract = def.is_abstract;
                self.world.class_mut(id).is_native = def.is_native;
                self.collect_body(id, &def.body, prelude);
                self.pending.push(PendingClass {
                    id,
                    body: &def.body,
                    def: PendingDef::Class(def),
                });
            }
            ExprKind::ModuleDef(def) => {
                let Some(id) =
                    self.declare_named(&def.name, ClassKind::Module, namespace, expr.span)
                else {
                    return true;
                };
                if prelude && namespace.is_none() && def.name.last() == "Kernel" {
                    self.refuse_kernel_bodies(&def.body);
                }
                self.collect_body(id, &def.body, prelude);
                self.pending.push(PendingClass {
                    id,
                    body: &def.body,
                    def: PendingDef::Module(def),
                });
            }
            ExprKind::DataDef(def) => {
                let path = ConstPath::simple(def.name.clone());
                let Some(id) = self.declare_named(&path, ClassKind::Data, namespace, expr.span)
                else {
                    return true;
                };
                self.world.class_mut(id).auto_initialize = true;
                self.collect_body(id, &def.body, prelude);
                self.pending.push(PendingClass {
                    id,
                    body: &def.body,
                    def: PendingDef::Data(def),
                });
            }
            ExprKind::EnumDef(def) => {
                let path = ConstPath::simple(def.name.clone());
                let Some(id) = self.declare_named(&path, ClassKind::Enum, namespace, expr.span)
                else {
                    return true;
                };
                self.world.class_mut(id).is_abstract = true;
                // The enum first: its body's methods replace the
                // variants' generated ones (`declare_data_methods`).
                let mut variants = Vec::new();
                for variant in &def.variants {
                    let vpath = ConstPath::simple(variant.name.clone());
                    if let Some(vid) =
                        self.declare_named(&vpath, ClassKind::Variant, Some(id), variant.span)
                    {
                        self.world.class_mut(vid).variant_of = Some(id);
                        self.world.class_mut(vid).auto_initialize = true;
                        self.world.class_mut(id).variants.push(vid);
                        variants.push(PendingClass {
                            id: vid,
                            body: &[],
                            def: PendingDef::Variant(variant),
                        });
                    }
                }
                self.collect_body(id, &def.body, prelude);
                self.pending.push(PendingClass {
                    id,
                    body: &def.body,
                    def: PendingDef::Enum(def),
                });
                self.pending.extend(variants);
            }
            ExprKind::ExtensionDef(def) => {
                let id = self.world.extensions.len() as ExtensionId;
                self.world.extensions.push(ExtensionInfo {
                    id,
                    module: namespace,
                    target: 0,
                    type_params: Vec::new(),
                    target_args: Vec::new(),
                    includes: Vec::new(),
                    methods: HashMap::default(),
                    span: expr.span,
                    always_active: prelude,
                    file: self.file,
                    group: (!prelude
                        && namespace
                            .is_none_or(|ns| self.world.cogs.iter().any(|c| c.root == Some(ns))))
                    .then(|| self.world.file_groups.get(&self.file).copied())
                    .flatten(),
                });
                if let Some(ns) = namespace {
                    self.world.class_mut(ns).extensions.push(id);
                }
                self.pending_ext.push(PendingExtension {
                    id,
                    def,
                    namespace,
                    file: self.file,
                });
            }
            ExprKind::ConstAssign { name, value } => {
                let id = self.world.consts.len() as ConstId;
                self.world.consts.push(ConstInfo {
                    id,
                    name: name.clone(),
                    owner: namespace,
                    ty: None,
                    value: Some(Rc::new((**value).clone())),
                    span: expr.span,
                    checking: false,
                    file: self.file,
                });
                self.register_member(namespace, name, Member::Const(id), expr.span);
            }
            ExprKind::TypeAlias {
                name,
                type_params,
                ty,
            } => {
                let params = self.new_type_params(type_params, None, namespace);
                let id = self.world.aliases.len() as u32;
                self.world.aliases.push(TypeAliasInfo {
                    name: name.clone(),
                    owner: namespace,
                    type_params: params,
                    expr: ty.clone(),
                    resolved: None,
                    file: self.file,
                });
                self.register_member(namespace, name, Member::Alias(id), expr.span);
                self.pending_alias
                    .push((id, self.file, type_params.clone(), expr.span));
            }
            ExprKind::Using(path) => match namespace {
                Some(ns) => self
                    .class_usings
                    .entry(ns)
                    .or_default()
                    .push((path, expr.span.start)),
                None => {
                    if let Some(unit) = self.units.last_mut() {
                        unit.usings.push((path, expr.span.start));
                    }
                }
            },
            ExprKind::Require { .. } => {
                // The standard library is implicit; other files are not
                // supported yet.
            }
            ExprKind::Extern { .. } => {
                self.error(
                    "extern declarations are not supported by the interpreter yet",
                    expr.span,
                );
            }
            ExprKind::MethodDef(_)
            | ExprKind::FieldDecl(_)
            | ExprKind::AttrDecl { .. }
            | ExprKind::Mixin { .. }
            | ExprKind::Visibility { .. }
            | ExprKind::Alias { .. } => {
                // Handled in phase 2 with the enclosing class (top-level
                // methods belong to the main class).
                return namespace.is_some() || matches!(expr.kind, ExprKind::MethodDef(_));
            }
            _ => return false,
        }
        true
    }

    /// The namespace a declaration of `path` goes into (`None` for the
    /// top level), or the first part of its prefix that is not declared.
    /// The first part is looked up as any constant is, outwards from
    /// `namespace` (from the top level for `::A::B`, the cog's root for
    /// `cog::A::B`); the others in the namespace before them only.
    fn resolve_prefix<'p>(
        &self,
        path: &'p ConstPath,
        namespace: Option<ClassId>,
    ) -> Result<Option<ClassId>, PrefixError<'p>> {
        let (mut ns, outwards) = if path.absolute {
            (None, false)
        } else if path.cog {
            (self.world.cog_root(namespace), false)
        } else {
            (namespace, true)
        };
        let prefixes = &path.names[..path.names.len().saturating_sub(1)];
        for (i, prefix) in prefixes.iter().enumerate() {
            let found = if i == 0 && outwards {
                match self.world.resolve_member(ns, prefix) {
                    Lookup::Ambiguous(a) => return Err(PrefixError::Ambiguous(a)),
                    found => found.found(),
                }
            } else {
                self.world.member_in(ns, prefix)
            };
            match found {
                Some(Member::Class(id)) => ns = Some(id),
                _ => return Err(PrefixError::Unknown(prefix)),
            }
        }
        Ok(ns)
    }

    fn namespace_of(
        &self,
        path: &ConstPath,
        namespace: Option<ClassId>,
    ) -> Option<Option<ClassId>> {
        self.resolve_prefix(path, namespace).ok()
    }

    /// Collect the deferred qualified declarations, in passes: each pass
    /// collects, in the order they were met, those whose namespace is
    /// declared when it starts (so a duplicate is reported on the later
    /// one), which may declare the namespace of others. Then those left
    /// are reported as unknown namespaces. All are at a file's top level:
    /// the first part of each is looked up from there, where none of them
    /// declares, so the order they are collected in cannot change where
    /// one goes.
    fn collect_deferred(&mut self) {
        loop {
            let todo = std::mem::take(&mut self.deferred);
            let ready: Vec<bool> = todo
                .iter()
                .map(|d| {
                    self.namespace_of(deferred_path(d.expr), d.namespace)
                        .is_some()
                })
                .collect();
            if !ready.contains(&true) {
                self.deferred = todo;
                break;
            }
            for (d, ready) in todo.into_iter().zip(ready) {
                if ready {
                    self.collect_one(d);
                } else {
                    self.deferred.push(d);
                }
            }
        }
        for d in std::mem::take(&mut self.deferred) {
            self.final_pass = true;
            self.collect_one(d);
            self.final_pass = false;
        }
    }

    fn collect_one(&mut self, d: Deferred<'ast>) {
        self.file = d.file;
        self.in_app = d.in_app;
        self.collecting = Some(d.expr as *const Expr);
        self.collect_item(d.expr, d.namespace, d.prelude);
        self.collecting = None;
        self.in_app = false;
    }

    /// The prelude's `module Kernel` holds only `native def`s (#933): a
    /// built-in function is found among `Kernel`'s natives (bare, `::name`,
    /// `Kernel.name`), so a `def` with a body there would be declared and
    /// never called.
    fn refuse_kernel_bodies(&mut self, body: &'ast [Expr]) {
        for e in body {
            if let ExprKind::MethodDef(d) = &e.kind {
                if !d.is_native && d.body.is_some() {
                    self.error(
                        format!(
                            "`{}` has a body in the prelude's `module Kernel`, which takes only `native def`s: a function written in Quarz goes in an `extension Kernel` as `def self.{}` (as `std/decimal.qz`'s `Decimal(...)`)",
                            d.name, d.name
                        ),
                        e.span,
                    );
                }
            }
        }
    }

    fn collect_body(&mut self, id: ClassId, body: &'ast [Expr], prelude: bool) {
        for expr in body {
            if self.collect_item(expr, Some(id), prelude) {
                continue;
            }
            // A call on the class being declared (`has_many Comment`) is a
            // `static` statement, run at compile time (docs/14), in a
            // class body outside the prelude. A module body takes none
            // (docs/14 §2).
            let kind = self.world.class(id).kind;
            let is_call = matches!(&expr.kind, ExprKind::Call(call) if call.recv.is_none());
            if is_call && !prelude && kind == ClassKind::Module {
                self.error(
                    "a module body takes no `static` statements: only a class body does",
                    expr.span,
                );
                continue;
            }
            if is_call && !prelude && kind == ClassKind::Class {
                self.world.static_stmts.push(StaticStmt {
                    class: id,
                    file: self.file,
                    expr: Rc::new(expr.clone()),
                    span: expr.span,
                    hook: None,
                });
                continue;
            }
            self.error("only declarations are allowed in a class body", expr.span);
        }
        // (Where an ancestor's `inherited` hook runs, if it has one: after
        // the statements written in the body, nested classes' included, in
        // file and text order as they are. `inherited_hooks`, which
        // `resolve_headers` runs, must follow: it keeps the place, with its
        // hook, or drops it, once the superclasses are known (every caller
        // of the collecting functions calls `resolve_headers` next; the
        // checker refuses a place left unfilled, `check_static_stmt`), #421.)
        if !prelude && self.world.class(id).kind == ClassKind::Class {
            let span = self.world.class(id).span;
            self.world.static_stmts.push(StaticStmt {
                class: id,
                file: self.file,
                expr: Rc::new(Expr {
                    id: crate::world::synthesized_stmt_id(id),
                    span,
                    kind: ExprKind::Call(Box::new(Call {
                        recv: None,
                        name: "inherited".to_string(),
                        args: Vec::new(),
                        block: None,
                        safe_nav: false,
                        has_parens: false,
                        type_args: Vec::new(),
                        function: false,
                    })),
                }),
                span,
                hook: None,
            });
        }
    }

    /// The `inherited` hook (docs/14 §5, #421) for the classes `ids` just
    /// declared. A class's own `static def self.inherited` must be the
    /// hook's form (no parameters, `-> Void`); a class method `inherited`
    /// that is not `static` is refused below a class that has the hook
    /// (it would stop it for the classes below). A class below one with
    /// the hook gets one statement more, after the ones written in its
    /// body, that runs the nearest ancestor's hook (lookup from its
    /// superclass: a class's own hook runs for its subclasses, not for
    /// it). The staging rule refuses that statement as any other's
    /// (`Checker::check_static_stmt`): a subclass in the hook's own cog
    /// (file, REPL input) is an error at its `class` line.
    fn inherited_hooks(&mut self, ids: &[ClassId]) {
        // (A program that declares no class method `inherited` has nothing
        // to look up: the lookups below cost a deep chain its depth per
        // class.)
        if !self
            .world
            .methods
            .iter()
            .any(|m| m.singleton && m.name == "inherited")
        {
            self.drop_hook_placeholders();
            return;
        }
        for &id in ids {
            let c = self.world.class(id);
            if c.kind != ClassKind::Class {
                continue;
            }
            let name = c.name.clone();
            let own: Vec<MethodId> = c
                .singleton_methods
                .get("inherited")
                .into_iter()
                .flatten()
                .copied()
                .filter(|&m| self.world.method(m).owner == id)
                .collect();
            let inherited = self.inherited_hook(id);
            for m in own {
                let info = self.world.method(m).clone();
                let saved = std::mem::replace(&mut self.file, info.file);
                if info.is_static {
                    if !info.params.is_empty() || info.ret != Type::Void || info.block.is_some() {
                        self.error(
                            "`inherited` is the hook run for each subclass (docs/14 §5): declare it `static def self.inherited -> Void`, with no parameters",
                            info.span,
                        );
                    }
                } else if let Some(hook) = inherited {
                    let owner = self.world.class(self.world.method(hook).owner).name.clone();
                    self.error(
                        format!(
                            "a class method `inherited` that is not `static` would stop `{owner}`'s hook for the classes below `{name}` (docs/14 §5): declare it `static def self.inherited -> Void`, calling `super` to run `{owner}`'s, or give it another name"
                        ),
                        info.span,
                    );
                }
                self.file = saved;
            }
            let Some(hook) = inherited else {
                continue;
            };
            let synth = crate::world::synthesized_stmt_id(id);
            if let Some(s) = self
                .world
                .static_stmts
                .iter_mut()
                .find(|s| s.class == id && s.expr.id == synth)
            {
                s.hook = Some(hook);
            }
        }
        self.drop_hook_placeholders();
    }

    /// Drop the places `collect_body` kept for an `inherited` hook that
    /// no ancestor has (all of them are this unit's: an earlier unit's
    /// were dropped when it was declared, so the indices of the statements
    /// before stay).
    fn drop_hook_placeholders(&mut self) {
        self.world.static_stmts.retain(|s| {
            s.hook.is_some() || s.expr.id != crate::world::synthesized_stmt_id(s.class)
        });
    }

    /// The `inherited` hook class `id` runs: the class method `inherited`
    /// method lookup finds from its superclass (an ancestor's, strictly
    /// above `id`), when it is a `static def` of a class (a module's hook
    /// is not one, docs/14 §5).
    fn inherited_hook(&self, id: ClassId) -> Option<MethodId> {
        let sup = self.world.class(id).superclass.clone()?;
        let (m, _) = self
            .world
            .lookup_methods(&Type::type_of(sup), "inherited")
            .into_iter()
            .next()?;
        let info = self.world.method(m);
        (info.is_static && info.singleton && self.world.class(info.owner).kind == ClassKind::Class)
            .then_some(m)
    }

    fn declare_named(
        &mut self,
        path: &ConstPath,
        kind: ClassKind,
        namespace: Option<ClassId>,
        span: Span,
    ) -> Option<ClassId> {
        if let Some(msg) = path
            .names
            .last()
            .and_then(|n| quarz_syntax::reserved_type_name(n))
        {
            self.error(msg, span);
            return None;
        }
        // A library cog declares only inside its root module: `::X` would
        // be the application's top level.
        if path.absolute && self.world.cog_root(namespace).is_some() {
            self.error(
                "a cog declares only in its root module: `::` is the top level (its dependencies and the standard library); write `cog::` or nest the declaration",
                span,
            );
            return None;
        }
        // `class A::B` nests B in A (A must exist, see `resolve_prefix`).
        let ns = match self.resolve_prefix(path, namespace) {
            Ok(ns) => ns,
            Err(PrefixError::Unknown(prefix)) => {
                self.error(format!("unknown namespace `{prefix}`"), span);
                return None;
            }
            Err(PrefixError::Ambiguous(a)) => {
                let message = self.world.ambiguity_message(&a);
                self.error(message, span);
                return None;
            }
        };
        // A qualified declaration adds to the program's own classes and
        // modules only, of its cog: not to a built-in or standard library
        // one, nor to another cog's.
        if let Some(target) = ns.filter(|_| path.names.len() > 1) {
            if self.file != 0
                && !self.world.std_files.contains(&self.file)
                && !self.own_namespace(target, namespace)
            {
                let info = self.world.class(target);
                let whose = if self.world.cogs.iter().any(|c| c.root == Some(target)) {
                    "it is another cog's"
                } else if info.file == 0 {
                    "it is built in"
                } else if self.world.std_files.contains(&info.file) {
                    "it is in the standard library"
                } else {
                    "it is another cog's"
                };
                self.error(
                    format!(
                        "cannot declare in `{}`: {whose}, and a qualified declaration adds only to this cog's own classes and modules",
                        info.name
                    ),
                    span,
                );
                return None;
            }
        }
        let short = path.last().to_string();
        // A cog's files are the body of its root module already: `module
        // Httpx` (or `module cog::Httpx`) in the `Httpx` cog would reopen
        // it.
        if kind == ClassKind::Module {
            // The cog this declaration is in: not a dependency's root
            // reached by a qualified name.
            if let Some(root) = ns.filter(|n| self.world.cog_root(namespace) == Some(*n)) {
                if self.world.class(root).name == short {
                    self.error(
                        format!(
                            "`{short}` is this cog's root module: its files are its body already, and it cannot be reopened"
                        ),
                        span,
                    );
                    return None;
                }
            }
        }
        // Nor a dependency's (its key in the manifest), which any
        // declaration of that name would shadow.
        if path.names.len() == 1 && self.shadows_dependency(namespace, &short) {
            self.dependency_error(&short, span);
            return None;
        }
        if let Some(existing) = self.world.member_in(ns, &short) {
            let written = path.names.join("::");
            match existing {
                Member::Class(id) => {
                    let existing = self.world.class(id);
                    let message = match (existing.kind, kind) {
                        // A module of the program's own: the way to add to
                        // it. Not a built-in module, nor a dependency's
                        // root (another cog's declarations).
                        (ClassKind::Module, ClassKind::Module)
                            if self.own_namespace(id, namespace) =>
                        {
                            // Its name from a file's top level (in a cog,
                            // the root module's body).
                            let root = self.world.cog_root(namespace);
                            let full = root
                                .and_then(|r| {
                                    existing
                                        .name
                                        .strip_prefix(&format!("{}::", self.world.class(r).name))
                                })
                                .unwrap_or(&existing.name);
                            format!(
                                "`{written}` is already defined; modules cannot be reopened (to add to it from elsewhere, declare `class {full}::Name` or `module {full}::Name`)"
                            )
                        }
                        (ClassKind::Module, ClassKind::Module) => {
                            format!("`{written}` is already defined; modules cannot be reopened")
                        }
                        (k, ClassKind::Class) if k != ClassKind::Module => format!(
                            "`{written}` is already defined; classes cannot be reopened (use `extension`)"
                        ),
                        _ => format!("`{written}` is already defined"),
                    };
                    let note = self.class_note(id, "the first definition is here".to_string());
                    self.error_noting(message, span, note);
                }
                _ => self.error(format!("`{short}` is already defined"), span),
            }
            return None;
        }
        let full = match ns {
            Some(ns) => format!("{}::{}", self.world.class(ns).name, short),
            None => short.clone(),
        };
        let mut info = World::blank_class(full, kind, ns, span);
        info.file = self.file;
        // (`class A::B` is written in the file's top level, not in A.)
        if path.names.len() > 1 {
            info.lexical = namespace;
        }
        let id = self.world.add_class(info);
        self.register_member(ns, &short, Member::Class(id), span);
        Some(id)
    }

    /// Whether class or module `id` is the program's own, declared in the
    /// cog `namespace` is in: not built in (nor the prelude's), not the
    /// standard library's, not a cog's root module, nor in another cog.
    fn own_namespace(&self, id: ClassId, namespace: Option<ClassId>) -> bool {
        let info = self.world.class(id);
        info.file != 0
            && !self.world.std_files.contains(&info.file)
            && !self.world.cogs.iter().any(|c| c.root == Some(id))
            && self.world.cog_root(Some(id)) == self.world.cog_root(namespace)
    }

    /// Whether `name`, declared in `namespace`, is a dependency's key of
    /// the cog whose root module `namespace` is: a declaration of that name
    /// there would shadow the dependency.
    fn shadows_dependency(&self, namespace: Option<ClassId>, name: &str) -> bool {
        namespace
            .filter(|n| self.world.cogs.iter().any(|c| c.root == Some(*n)))
            .and_then(|n| self.world.class(n).cog)
            .is_some_and(|c| self.world.cogs[c as usize].imports.contains_key(name))
    }

    fn dependency_error(&mut self, name: &str, span: Span) {
        self.error(
            format!(
                "`{name}` is a dependency of this cog (a key of its Cog.toml): another cog's module cannot be reopened or shadowed"
            ),
            span,
        );
    }

    fn register_member(
        &mut self,
        namespace: Option<ClassId>,
        name: &str,
        member: Member,
        span: Span,
    ) {
        if let Some(msg) = quarz_syntax::reserved_type_name(name) {
            self.error(msg, span);
            return;
        }
        if self.shadows_dependency(namespace, name) {
            self.dependency_error(name, span);
            return;
        }
        if namespace.is_none() && self.in_app {
            self.world.app_names.insert(name.to_string());
        }
        let table = match namespace {
            Some(ns) => &mut self.world.class_mut(ns).members,
            None => &mut self.world.top,
        };
        if table.contains_key(name) {
            self.error(format!("`{name}` is already defined"), span);
            return;
        }
        table.insert(name.to_string(), member);
    }

    // ----- phase 2 ---------------------------------------------------------

    pub fn resolve_headers(&mut self) {
        self.collect_deferred();
        if !self.builtins_resolved {
            self.find_builtins();
            self.builtins_resolved = true;
        }

        // Type parameters first, so that bounds and superclasses may refer
        // to them in any order.
        let pending = std::mem::take(&mut self.pending);
        for p in &pending {
            let (params, _) = match p.def {
                PendingDef::Class(d) => (&d.type_params, ()),
                PendingDef::Module(d) => (&d.type_params, ()),
                PendingDef::Data(d) => (&d.type_params, ()),
                PendingDef::Enum(d) => (&d.type_params, ()),
                PendingDef::Variant(_) | PendingDef::Main | PendingDef::CogRoot(_) => continue,
            };
            self.file = self.pending_file(p);
            let infos: Vec<TypeParamInfo> = self.new_type_params(params, None, Some(p.id));
            self.world.class_mut(p.id).type_params = infos;
        }
        // Variants share the enum's parameters.
        for p in &pending {
            if let PendingDef::Variant(_) = p.def {
                let enum_id = self.world.class(p.id).variant_of.unwrap();
                let params = self.world.class(enum_id).type_params.clone();
                self.world.class_mut(p.id).type_params = params;
            }
        }
        let pending_ext = std::mem::take(&mut self.pending_ext);
        for e in &pending_ext {
            let target = match &e.def.target.kind {
                TypeExprKind::Named { path, .. } => path.to_string(),
                _ => String::new(),
            };
            self.file = e.file;
            let infos: Vec<TypeParamInfo> =
                self.new_type_params(&e.def.type_params, Some(&target), e.namespace);
            self.world.extensions[e.id as usize].type_params = infos;
        }

        self.resolve_alias_bounds();
        // Bounds, superclasses, includes, fields and methods.
        for p in &pending {
            self.file = self.pending_file(p);
            self.resolve_class_header(p);
        }
        for e in &pending_ext {
            self.file = e.file;
            self.resolve_extension(e);
        }
        self.check_expansive_inheritance(
            &pending.iter().map(|p| p.id).collect::<Vec<_>>(),
            &pending_ext.iter().map(|e| e.id).collect::<Vec<_>>(),
        );
        // The fields `initialize`'s `@x` parameters declare (#513): after
        // every body's, before the redeclaration check, which sees them.
        self.declare_param_fields(&pending);
        // (Once every class's own fields are known: a superclass's header
        // may come after its subclass's.)
        for p in &pending {
            self.file = self.pending_file(p);
            self.check_redeclared_fields(p.id);
        }
        for p in &pending {
            self.file = self.pending_file(p);
            self.resolve_class_members(p);
        }
        self.refuse_native_new_superclasses(&pending);
        for e in &pending_ext {
            self.file = e.file;
            self.resolve_extension_members(e);
        }
        self.resolve_usings();
        // (Before the conformance checks, which defer a class with
        // statements: the synthesized `inherited` statements count.)
        let declared: Vec<ClassId> = pending.iter().map(|p| p.id).collect();
        self.inherited_hooks(&declared);
        // (Before the checks below, which ask whether a `data` type is a
        // `Shareable`: `World::derived_shareable`.)
        let mut ids: Vec<ClassId> = pending.iter().map(|p| p.id).collect();
        for &id in &ids.clone() {
            ids.extend(self.world.class(id).variants.clone());
        }
        self.world.ensure_shareable_known(&ids);
        // The conformances the extensions make, first (R0,
        // `check_extension_completes`): the class checks below read their
        // witnesses (the record's rule 4, `World::ext_impls`) and the
        // extensions' overrides their choices (`World::ext_choices`). R0
        // reads only declarations, conformances and resolution orders,
        // complete here, with no extension active but its own.
        let active = std::mem::take(self.world.active_extensions.get_mut());
        self.pending_ids = ids.clone();
        self.reinclude_refused.clear();
        self.pending_ext_ids = pending_ext.iter().map(|e| e.id).collect();
        for e in &pending_ext {
            self.file = e.file;
            self.check_extension_conformance(e);
        }
        // (The third side: a conformance this pass's extensions add to a
        // class declared before, which the conditional extensions declared
        // before reach, #1838 (a), #1865.)
        self.check_conditional_extensions_over(&pending_ext);
        *self.world.active_extensions.get_mut() = active;
        for p in &pending {
            self.file = self.pending_file(p);
            // The top-level extensions of the class's group are active
            // there (they may implement a module's methods for it).
            let file = self.world.class(p.id).file;
            *self.world.active_extensions.get_mut() = self.world.group_extensions(file);
            self.check_class_declared(p.id, Some(p));
            self.check_static_mixins(p);
            self.world.active_extensions.get_mut().clear();
        }
        let modules: Vec<ClassId> = pending.iter().map(|p| p.id).collect();
        self.check_module_static_defs(&modules);
        self.check_cog_root_includes();
        self.check_json_hooks(None);
        self.mark_includer_methods(&modules);
        self.check_extensions_kept_blocks();
        // (The two rules over dispatch pairs read one list, made once:
        // the first only reports, so the second sees the same world.)
        let pairs = dispatch_pairs(&self.world);
        self.check_kept_block_pairs(&pairs);
        self.check_visibility_pairs(None, &pairs);
        self.check_extensions_overrides();
        self.check_extensions_duplicates();
        self.check_extensions_deinitialize();
        self.check_extensions_override_words();
        self.check_shareable_extensions(&modules);
        self.check_quoted_extensions();
        for e in &pending_ext {
            self.file = e.file;
            self.check_extension_static(e);
        }
        self.check_extensions_elsewhere(&pending_ext);
        // (Last, and only where the pass is not refused already: the
        // checks above judge a new extension against the classes declared
        // before from its side, and one cause gets one error.)
        if !self.diagnostics.iter().any(|(_, d)| d.is_error()) {
            self.recheck_earlier_classes(&pending_ext, &ids);
        }
        self.check_class_near_misses_said();
    }

    /// A class an earlier declaration pass declared, checked again
    /// (`check_class_declared` with no pending declaration) when an
    /// extension this pass declares changes its run-time row, as the class
    /// would be checked in one file with the extension: dispatch's walk
    /// over the new row may find nothing for a concrete class's abstract
    /// requirement where it found a method (#1895), the row may make new
    /// include pairs (#1902), and so on for every check of a declared
    /// class that reads its row. An earlier pass is a REPL input or a file
    /// it required (`Session::require`); a class of this pass was checked
    /// with the extension declared and needs nothing more. A module target
    /// reaches the classes whose row holds the module. The row is
    /// `World::shipped_row` (`runtime_ancestors`, complete for every
    /// declared class once this pass's headers are resolved).
    ///
    /// A class of the prelude or of the standard library is not checked
    /// again: a program's own pass comes after theirs (their states are
    /// declared first, cached or not), so a one-file program never checks
    /// them again either: the safety net over the rows
    /// (`witness_net::errors`) judges a requirement an extension's include
    /// leaves them, in the REPL as in a file, and an include pair an
    /// application's extension makes on one of them is judged at that
    /// extension, for every such extension of the program, an earlier
    /// input's too (`check_extensions_elsewhere`, #1914). A dependency cog's class is declared in the
    /// application's pass, and checked there with the application's
    /// extensions (#1896's `Lib::C`); the REPL takes no cogs.
    ///
    /// An error said at the class is moved to the extension that changed
    /// the row, with a note at the class (the class's own text may be an
    /// earlier input's); one said at the extension stays.
    fn recheck_earlier_classes(&mut self, pending_ext: &[PendingExtension<'ast>], ids: &[ClassId]) {
        if pending_ext.is_empty() {
            return;
        }
        let targets: Vec<(ClassId, u32, Span)> = (pending_ext.iter())
            .map(|e| {
                (
                    self.world.extensions[e.id as usize].target,
                    e.file,
                    e.def.target.span,
                )
            })
            .collect();
        let pass_files: Vec<u32> = targets.iter().map(|(_, f, _)| *f).collect();
        for c in 0..self.world.classes.len() as ClassId {
            let file = self.world.class(c).file;
            if ids.contains(&c) || self.world.declaring_unit(file) == DeclaringUnit::Std {
                continue;
            }
            // The extension whose target is nearest the class in its row
            // (an `extension Object` beside an `extension AF` is not the
            // one an error about `AF`'s subclass names; the first of a
            // tie): what dispatch reaches first from the class.
            let row = self.world.shipped_row(c);
            let mut reaching: Vec<(usize, &(ClassId, u32, Span))> = (targets.iter())
                .filter_map(|t| Some((row.iter().position(|r| *r == t.0)?, t)))
                .collect();
            reaching.sort_by_key(|(i, _)| *i);
            let Some(&(_, &(_, efile, espan))) = reaching.first() else {
                continue;
            };
            // (The others reaching the class are named in a note each: which
            // of them makes the verdict is not computed, #1900.)
            let others: Vec<(u32, Span, String)> = reaching[1..]
                .iter()
                .map(|(_, &(t, f, sp))| {
                    (
                        f,
                        sp,
                        format!(
                            "the extension of `{}` here changes the row of `{}` too",
                            self.world.class(t).name,
                            self.world.class(c).name
                        ),
                    )
                })
                .collect();
            let at = self.world.class(c).span;
            self.file = file;
            *self.world.active_extensions.get_mut() = self.world.group_extensions(file);
            let mark = self.diagnostics.len();
            self.check_class_declared(c, None);
            self.world.active_extensions.get_mut().clear();
            let name = self.world.class(c).name.clone();
            for (f, d) in &mut self.diagnostics[mark..] {
                if pass_files.contains(f) {
                    continue;
                }
                d.notes.push(quarz_syntax::Note {
                    message: format!("`{name}` is declared here"),
                    file: *f,
                    span: at,
                });
                for (of, osp, msg) in &others {
                    d.notes.push(quarz_syntax::Note {
                        message: msg.clone(),
                        file: *of,
                        span: *osp,
                    });
                }
                *f = efile;
                d.span = espan;
            }
        }
    }

    /// A generic module with `static def self.` macros (docs/14 §2) is
    /// included as `include M[C]` with `C` the including class itself:
    /// the macros were checked with `self: Meta::ClassDef[T]` (`T` the
    /// module's first type parameter), which holds only where they run on
    /// `C` or a class under it. (A module without type parameters has
    /// `self: Meta::ClassDef[Self]`, which holds anywhere.)
    fn check_static_mixins(&mut self, p: &PendingClass<'ast>) {
        for expr in self.mixin_body(p) {
            let ExprKind::Mixin {
                kind: MixinKind::Include,
                types,
            } = &expr.kind
            else {
                continue;
            };
            for t in types {
                // Resolved again: reported already if it does not resolve.
                let Some(Type::Class(mid, args)) = self.resolve_type_quietly(p.id, t) else {
                    continue;
                };
                if !self.has_static_defs(mid) {
                    continue;
                }
                let params = self.world.class(mid).type_params.clone();
                if params.is_empty() {
                    continue;
                }
                let mname = self.world.class(mid).name.clone();
                // The class's own instance type, its type parameters as
                // they are (`Box[E]`, not `Box[Int]`): what is generated
                // goes into every `Box`.
                let instance = Type::Class(
                    p.id,
                    self.world
                        .class(p.id)
                        .type_params
                        .iter()
                        .map(|tp| Type::Param(tp.id))
                        .collect(),
                );
                if self.world.class(p.id).kind == ClassKind::Module {
                    self.error(
                        format!(
                            "`{mname}` has `static def self.` macros typed by its first type parameter, which run on the class including it: include it in that class (`include {mname}[Post]` in `Post`), not in a module"
                        ),
                        t.span,
                    );
                    continue;
                }
                if args.first() != Some(&instance) {
                    let mut want = args.clone();
                    want[0] = instance.clone();
                    let want = self.world.type_name(&Type::Class(mid, want));
                    self.error(
                        format!(
                            "`{mname}` has `static def self.` macros, which run on the class including it: include it as `{want}`"
                        ),
                        t.span,
                    );
                    continue;
                }
                // The macros were checked under the bounds: the arguments
                // must meet them, with the module's parameters taken as
                // the arguments (`T <: Cmp[T]`).
                let written = self.world.type_name(&Type::Class(mid, args.clone()));
                let map: rustc_hash::FxHashMap<_, _> = params
                    .iter()
                    .map(|p| p.id)
                    .zip(args.iter().cloned())
                    .collect();
                for (p, a) in params.iter().zip(&args) {
                    for b in &p.bounds {
                        let b = b.subst(&map);
                        if !self.world.is_subtype(a, &b) {
                            let an = self.world.type_name(a);
                            let bn = self.world.type_name(&b);
                            self.error(
                                format!(
                                    "`{written}`: `{an}` is not a `{bn}`, which `{mname}`'s `static def`s were checked for (`{}`)",
                                    p.name
                                ),
                                t.span,
                            );
                        }
                    }
                }
            }
        }
    }

    /// The class of `Cog`'s ancestors (`Cog`, `Type`, `Object`, ...) that
    /// has an instance method named `name`: a library cog's root module is
    /// a `Cog` (docs/10 §6), so neither a public function nor an included
    /// module's class method may take such a name.
    fn cog_method_owner(&self, name: &str) -> Option<ClassId> {
        self.world
            .ancestor_ids(self.world.builtin.cog)
            .into_iter()
            .find(|a| self.world.class(*a).methods.contains_key(name))
    }

    /// A library cog's top-level `include M` gives its root module the
    /// class side `M` brings (`M`'s class methods and those of the modules
    /// `M` includes): one named like a method of `Cog`, public or private,
    /// would take the place of `Cog`'s on the root (`Lib.name`, a `Cog`
    /// value's `name`), so the include is refused, once per such name
    /// (#725). Other class methods (`Lib.extra`) stay.
    fn check_cog_root_includes(&mut self) {
        // (Each error is in its include's file; the checks after this one
        // keep the current file.)
        let saved = self.file;
        for (root, module, span, file) in std::mem::take(&mut self.root_includes) {
            let root_name = self.world.class(root).name.clone();
            let module_name = self.world.class(module).name.clone();
            let mut seen: HashSet<String> = HashSet::default();
            for k in self.world.class_own_side(module) {
                let class = self.world.class(k);
                if class.kind != ClassKind::Module {
                    continue;
                }
                let mut names: Vec<&String> = class
                    .singleton_methods
                    .iter()
                    .filter(|(_, ids)| ids.iter().any(|m| self.world.method(*m).owner == k))
                    .map(|(name, _)| name)
                    .collect();
                names.sort();
                let mut found = Vec::new();
                for name in names {
                    if seen.insert(name.clone()) {
                        if let Some(owner) = self.cog_method_owner(name) {
                            found.push((name.clone(), self.world.class(owner).name.clone()));
                        }
                    }
                }
                let via = (k != module).then(|| class.name.clone());
                for (name, owner) in found {
                    let what = match &via {
                        None => format!("its class method `{name}`"),
                        Some(inner) => {
                            format!("the class method `{name}` of `{inner}`, which it includes,")
                        }
                    };
                    self.file = file;
                    self.error(
                        format!(
                            "a cog's root cannot include `{module_name}`: {what} would take the place of `{owner}#{name}` (`{root_name}.{name}` is the `Cog`'s)"
                        ),
                        span,
                    );
                }
            }
        }
        self.file = saved;
    }

    /// A module's macros are class methods (docs/14 §2): an instance-side
    /// `static def` in a module is refused.
    fn check_module_static_defs(&mut self, ids: &[ClassId]) {
        for &id in ids {
            let c = self.world.class(id);
            if c.kind != ClassKind::Module {
                continue;
            }
            let bad: Vec<(String, Span, u32)> = c
                .methods
                .values()
                .flatten()
                .map(|m| self.world.method(*m))
                .filter(|m| m.owner == id && m.is_static && !m.is_native && m.extension.is_none())
                .map(|m| (m.name.clone(), m.span, m.file))
                .collect();
            for (name, span, file) in bad {
                let saved = std::mem::replace(&mut self.file, file);
                self.error(
                    format!(
                        "a module's macro is a class method, run on the class that includes the module: write `static def self.{name}`"
                    ),
                    span,
                );
                self.file = saved;
            }
        }
    }

    /// Mark the class methods of the modules among `ids` that depend on
    /// the class including the module (`MethodInfo::needs_includer`): an
    /// abstract one, one with `Self` in its signature, one calling `new`,
    /// and one calling (with no receiver, or on `self`) a class method of
    /// the module that is marked, until nothing changes.
    fn mark_includer_methods(&mut self, ids: &[ClassId]) {
        let mut todo: Vec<(MethodId, ClassId)> = Vec::new();
        for &id in ids {
            let c = self.world.class(id);
            if c.kind != ClassKind::Module {
                continue;
            }
            let mine: Vec<MethodId> = c.singleton_methods.values().flatten().copied().collect();
            for m in mine {
                let info = self.world.method(m);
                if info.owner != id || info.extension.is_some() {
                    continue;
                }
                // (`new` on `self` anywhere in it, a block's or `self.new`
                // too: on the module itself, any builds the module.)
                let calls_new = info
                    .body
                    .as_ref()
                    .and_then(|d| d.body.as_deref())
                    .is_some_and(|b| crate::check::Checker::self_calls(b).contains("new"));
                let why = if info.is_abstract {
                    Some("is abstract".to_string())
                } else if crate::check::Checker::mentions_self(info) {
                    Some("has `Self` in its signature".to_string())
                } else if info.builds_self || calls_new {
                    Some("calls `new`, which builds the class it is called on".to_string())
                } else {
                    None
                };
                match why {
                    Some(why) => self.world.methods[m as usize].needs_includer = Some(why),
                    None => todo.push((m, id)),
                }
            }
        }
        let calls: Vec<HashSet<String>> = todo
            .iter()
            .map(|(m, _)| {
                self.world
                    .method(*m)
                    .body
                    .as_ref()
                    .and_then(|d| d.body.as_deref())
                    .map(crate::check::Checker::self_calls)
                    .unwrap_or_default()
            })
            .collect();
        let mut changed = true;
        while changed {
            changed = false;
            for (k, &(m, id)) in todo.iter().enumerate() {
                if self.world.method(m).needs_includer.is_some() {
                    continue;
                }
                let on = Type::ClassObject(id, Vec::new());
                let found = calls[k].iter().find_map(|name| {
                    self.world
                        .lookup_methods(&on, name)
                        .into_iter()
                        .map(|(f, _)| self.world.method(f))
                        .find(|f| {
                            f.singleton
                                && f.id != m
                                && self.world.class(f.owner).kind == ClassKind::Module
                                && f.needs_includer.is_some()
                        })
                        .map(|f| f.name.clone())
                });
                if let Some(name) = found {
                    self.world.methods[m as usize].needs_includer = Some(format!(
                        "calls `{name}`, which depends on the class including the module"
                    ));
                    changed = true;
                }
            }
        }
    }

    /// Whether a module declares `static def`s (docs/14 §2).
    fn has_static_defs(&self, module: ClassId) -> bool {
        let m = self.world.class(module);
        m.kind == ClassKind::Module
            && m.singleton_methods.values().flatten().any(|id| {
                let info = self.world.method(*id);
                info.owner == module && info.is_static && !info.is_native
            })
    }

    /// An extension declares no `static def` (its `self` would be typed by
    /// the module it extends, not by the class it runs on), and includes
    /// no module that has some (docs/14 §2); what it includes brings class
    /// methods as conformance (`check_extension_class_side`, #504).
    fn check_extension_static(&mut self, e: &PendingExtension<'ast>) {
        let ids: Vec<MethodId> = self.world.extensions[e.id as usize]
            .methods
            .values()
            .flatten()
            .copied()
            .collect();
        for id in ids {
            let m = self.world.method(id);
            if m.is_static && !m.is_native {
                let span = m.span;
                self.error(
                    "an extension cannot declare a `static def`: declare it in the class or module itself",
                    span,
                );
            }
        }
        let includes = self.world.extensions[e.id as usize].includes.clone();
        // (The last written first, as the resolution order has them, so a
        // later include's witness comes first, #523.)
        for t in includes.iter().cloned().rev() {
            if let Type::Class(mid, margs) = t {
                if self.has_static_defs(mid) {
                    let mname = self.world.class(mid).name.clone();
                    self.error(
                        format!(
                            "`{mname}` has `static def`s, which run on a class: an extension cannot include it"
                        ),
                        e.def.target.span,
                    );
                    continue;
                }
                self.check_extension_class_side(e.id, mid, margs, e.def.target.span);
            }
        }
    }

    /// The conformances extension `e`'s includes make (R0): each holds
    /// once and is completed (`check_extension_completes`, which records
    /// its witnesses). Run before the class checks, which read them; a
    /// module with `static def`s is refused at the end of the pass instead
    /// (`check_extension_static`).
    fn check_extension_conformance(&mut self, e: &PendingExtension<'ast>) {
        let ext = e.id;
        let target = self.world.extensions[ext as usize].target;
        let span = e.def.target.span;
        let includes = self.world.extensions[ext as usize].includes.clone();
        // (The last written first, as `check_extension_static`.)
        for t in includes.iter().cloned().rev() {
            let Type::Class(module, margs) = t else {
                continue;
            };
            if self.has_static_defs(module) {
                continue;
            }
            // (Never a module: `ExtensionInfo::includes` only, which an
            // extension of a module does not have, rule B, #689.)
            if !self.check_not_included_already(target, module, span)
                || !self.check_one_conformance(ext, target, module, &margs, span)
                || !self.check_conforms_once(ext, target, module, &margs, span)
                || !self.check_conditional_reinclude(ext, target, module, &margs, span)
            {
                continue;
            }
            self.check_extension_completes(ext, target, module, &margs, span);
            self.conformance_checked.push((ext, module, margs));
        }
    }

    /// An extension's include brings the module's class methods to the
    /// target class as conformance (#504, Swift's retroactive conformance;
    /// an extension takes no part in dynamic dispatch, docs/01 §7): for
    /// each class method of the module (and of what it includes), its
    /// witness for the class is the extension's own `def self.` or the
    /// class's own (or a superclass's) class method of the signature,
    /// checked as an override here and recorded (`World::class_ext_impls`);
    /// an abstract one without a witness is an error at the extension. A
    /// generic module is included with one set of arguments (a second
    /// conformance with others, by the class or another extension, is an
    /// error naming both).
    fn check_extension_class_side(
        &mut self,
        ext: ExtensionId,
        module: ClassId,
        margs: Vec<Type>,
        span: Span,
    ) {
        let target = self.world.extensions[ext as usize].target;
        // (Only for a conformance R0 checked, before the class checks.)
        if !self
            .conformance_checked
            .iter()
            .any(|(e, m, a)| *e == ext && *m == module && *a == margs)
        {
            return;
        }
        self.check_extension_over_module_override(ext, target, module, &margs, span);
        let own: Vec<MethodId> = self.world.extensions[ext as usize]
            .methods
            .values()
            .flatten()
            .copied()
            .filter(|&m| self.world.method(m).singleton)
            .collect();
        let target_args: Vec<Type> = self
            .world
            .class(target)
            .type_params
            .iter()
            .map(|p| Type::Param(p.id))
            .collect();
        let instance = Type::Class(target, target_args);
        let mut missing: Vec<(String, String, String)> = Vec::new();
        // (The class's class-side order where the extension is declared,
        // with it active: what a direct call there runs, #669.)
        let order: Vec<ClassId> = self
            .world
            .class_side_with(ext)
            .into_iter()
            .map(|(k, _)| k)
            .collect();
        // (A module the class includes itself, through its own or a
        // superclass's include, is its own conformance: ordinary dispatch,
        // no witness, #504.)
        let own_modules: Vec<ClassId> = self
            .world
            .ancestors_with_no_extensions(target)
            .into_iter()
            .map(|(c, _)| c)
            .collect();
        for (anc, aargs) in self.world.ancestors(module, &margs) {
            if self.world.class(anc).kind != ClassKind::Module || own_modules.contains(&anc) {
                continue;
            }
            let ms: Vec<MethodId> = self
                .world
                .class(anc)
                .singleton_methods
                .values()
                .flatten()
                .copied()
                .filter(|&m| self.world.method(m).owner == anc)
                .collect();
            // (The module's arguments in the target's own parameters, for
            // a class's or a module's method; the extension's own are in
            // the extension's.)
            let cargs_t = self
                .conformance_args(ext, &margs, target)
                .unwrap_or_else(|| margs.clone());
            // (The modules this extension's includes bring, in the target's
            // own parameters, after: for D's candidates below.)
            let conf = self.world.conformances(target);
            let in_target: Vec<(ClassId, Vec<Type>)> = self
                .world
                .ancestors_with_no_extensions(target)
                .into_iter()
                .chain(self.world.ancestors(module, &cargs_t))
                .chain(
                    conf.iter()
                        .filter(|(src, _, _)| matches!(src, Some((k, _)) if *k == ext))
                        .map(|(_, k, a)| (*k, a.clone())),
                )
                .collect();
            let aargs_t = in_target
                .iter()
                .find(|(k, _)| *k == anc)
                .map(|(_, a)| a.clone())
                .unwrap_or_else(|| aargs.clone());
            for m in ms {
                let info = self.world.method(m).clone();
                // A witness takes every call the module's method takes, with
                // the module's arguments substituted (`d(x: Int)` for
                // `M[Int]`'s `d(x: T)`); an abstract one is checked as an
                // override below.
                // (The one pairing rule, `World::replaces_seen`, with both
                // sides seen from the target.)
                let fits = |this: &Self, i: MethodId| {
                    if !this.takes_calls_by_shape(i, m) {
                        return false;
                    }
                    if info.is_abstract {
                        return true;
                    }
                    let im = this.world.method(i);
                    let (isubst, msubst) = if own.contains(&i) {
                        (HashMap::default(), this.world.class_subst(anc, &aargs))
                    } else {
                        let isubst = in_target
                            .iter()
                            .find(|(k, _)| *k == im.owner)
                            .map(|(k, a)| this.world.class_subst(*k, a))
                            .unwrap_or_default();
                        (isubst, this.world.class_subst(anc, &aargs_t))
                    };
                    this.world.replaces_seen(i, &isubst, m, &msubst)
                };
                // The extension's own, else the first in the class's
                // class-side order with the extension active
                // (`class_side_with`: its class methods, its own includes,
                // the extension's includes, last written first, each with
                // what it brings, then a superclass's), as a direct call
                // there finds it (#669's decision, (y)). The requirement's
                // own module reached, a class method with a body is its
                // own witness (the module's default); an abstract one is
                // passed over. One filter on that order: a method the
                // requirement itself overrides (the override table,
                // `World::overrides`: `M.d` for `N.d` with `N` including
                // `M`) is never its witness, and the walk goes on (#680's
                // decision, option 1). A method of the name that takes the
                // calls but not the requirement's place by type (another
                // result) is not passed over: it is the witness and is
                // refused as an override below (#669's decision (f2)).
                let overridden = self.world.overrides(m);
                let by = own.iter().copied().find(|&i| fits(self, i)).or_else(|| {
                    order.iter().copied().find_map(|c| {
                        if c == anc {
                            return (!info.is_abstract).then_some(m);
                        }
                        self.world
                            .class(c)
                            .singleton_methods
                            .get(&info.name)
                            .and_then(|ids| {
                                ids.iter().copied().find(|&i| {
                                    let im = self.world.method(i);
                                    im.owner == c
                                        && !im.is_abstract
                                        && !overridden.contains(&i)
                                        && fits(self, i)
                                })
                            })
                    })
                });
                match by {
                    Some(i) if i == m => {
                        let w = ClassWitness {
                            ext,
                            class: target,
                            module,
                            args: margs.clone(),
                            method: m,
                            by: m,
                        };
                        if !self.world.class_ext_impls.contains(&w) {
                            self.world.class_ext_impls.push(w);
                        }
                    }
                    Some(i) => {
                        let w = ClassWitness {
                            ext,
                            class: target,
                            module,
                            args: margs.clone(),
                            method: m,
                            by: i,
                        };
                        if !self.world.class_ext_impls.contains(&w) {
                            self.world.class_ext_impls.push(w);
                        }
                        // The extension's own methods that take an
                        // abstract requirement's calls by arity only, with
                        // nothing else to implement it, are other overloads:
                        // the requirement is missing, said so with them
                        // named, not as an override (#751). (Refused either
                        // way; the extensions' override check leaves them
                        // to this error.)
                        let near = if info.is_abstract {
                            self.class_near_misses(ext, m, &aargs)
                        } else {
                            Vec::new()
                        };
                        if near.contains(&i) {
                            self.class_near_said.insert((ext, m));
                            missing.push((
                                info.name.clone(),
                                self.world.class(anc).name.clone(),
                                format!("; {}", self.near_misses(&near, m)),
                            ));
                            continue;
                        }
                        // (Checked as an override, seen from the class.)
                        // (At the extension, unless its own method.)
                        self.override_span = Some(span);
                        self.override_span_always = !own.contains(&i);
                        // (A superclass's or a module's, seen through the
                        // class's arguments for it: `Base[Int]`'s `T`.
                        // Checked for each conformance, not once per pair.)
                        let owner = self.world.method(i).owner;
                        // (A pair judged at an application's extension of
                        // another unit's class is said there, once, #1914:
                        // the class side as the instance side.)
                        if owner != target && self.judged_at_extension(target, owner, m).is_some() {
                            continue;
                        }
                        // (`in_target`: the target's own ancestry, this
                        // include's modules and every module this
                        // extension's includes bring, in the target's own
                        // parameters: a witness of another include of the
                        // same extension (`E[U]`'s for `R[U]`) is seen
                        // through its arguments too, #775.)
                        let oargs = (owner != target)
                            .then(|| {
                                in_target
                                    .iter()
                                    .find(|(k, _)| *k == owner)
                                    .map(|(_, a)| a.clone())
                            })
                            .flatten();
                        // (The module's arguments in the target's own
                        // parameters for a class's method: the extension's
                        // `U` is not `G`'s.)
                        let aargs_here = if own.contains(&i) {
                            aargs.clone()
                        } else {
                            self.conformance_args(ext, &margs, target)
                                .and_then(|cargs| {
                                    self.world
                                        .ancestors(module, &cargs)
                                        .into_iter()
                                        .find(|(k, _)| *k == anc)
                                        .map(|(_, a)| a)
                                })
                                .unwrap_or_else(|| aargs.clone())
                        };
                        self.override_pairs.remove(&(i, m));
                        let before = self.diagnostics.len();
                        self.check_implementation_seen(
                            i,
                            m,
                            anc,
                            &aargs_here,
                            instance.clone(),
                            owner,
                            oargs,
                        );
                        // (Once: a refusal already reported at the witness
                        // method itself, by the class side's own override
                        // check for an extension active there, is not said
                        // again at this extension, #525; the program is
                        // refused either way, the method being the fix.)
                        let (wfile, wspan) = (self.world.method(i).file, self.world.method(i).span);
                        let (seen, new) = self.diagnostics.split_at(before);
                        let repeated: Vec<bool> = new
                            .iter()
                            .map(|(_, d)| {
                                seen.iter().any(|(f, e)| {
                                    *f == wfile && e.span == wspan && e.message == d.message
                                })
                            })
                            .collect();
                        let mut k = 0;
                        self.diagnostics.retain(|_| {
                            let keep = k < before || !repeated[k - before];
                            k += 1;
                            keep
                        });
                        self.override_span = None;
                        self.override_span_always = false;
                    }
                    None if info.is_abstract => {
                        missing.push((
                            info.name.clone(),
                            self.world.class(anc).name.clone(),
                            String::new(),
                        ));
                    }
                    None => {}
                }
            }
        }
        missing.sort();
        missing.dedup();
        let cname = self.world.class(target).name.clone();
        for (name, owner, near) in missing {
            self.error(
                format!(
                    "`{cname}` must implement `self.{name}` (abstract in `{owner}`, which this extension includes{near}): define `def self.{name}` in the extension or in `{cname}`"
                ),
                span,
            );
        }
    }

    /// An extension cannot include a module its target already has through
    /// its own or a superclass's own `include` (the user's decision on
    /// #504): the class conforms already, and overrides the module's
    /// methods with its own by ordinary dispatch. A superclass's
    /// conformance through an extension does not count (a subclass may
    /// conform on its own, #517), but for a conditional extension
    /// (`check_conditional_reinclude`, #1340). Whether the include may
    /// stand.
    fn check_not_included_already(&mut self, target: ClassId, module: ClassId, span: Span) -> bool {
        // (The module itself: one it brings that the class includes is
        // the class's own conformance, whose methods go by ordinary
        // dispatch through `Type[M]`, #504.)
        let Some(by) = self.world.superclass_chain(target).into_iter().find(|&x| {
            self.world.class(x).includes.iter().any(
                |t| matches!(t, Type::Class(m, _) if self.world.ancestor_ids(*m).contains(&module)),
            )
        }) else {
            return true;
        };
        let (cname, mname) = (
            self.world.class(target).name.clone(),
            self.world.class(module).name.clone(),
        );
        let whose = if by == target {
            "its own `include`".to_string()
        } else {
            format!("`{}`'s `include`", self.world.class(by).name)
        };
        self.reinclude_refused.insert(target);
        self.error(
            format!(
                "`{cname}` already includes `{mname}` (through {whose}): an extension cannot include it again; override its methods in `{cname}` itself"
            ),
            span,
        );
        false
    }

    /// A class conforms to a generic module with one set of arguments
    /// (#504, as `check_reinclude` rules for includes): the class's own
    /// includes (through its ancestors) and every extension of it that
    /// includes the module must agree; a disagreement is an error at the
    /// extension `ext`, naming the other. Whether `ext`'s include agrees.
    fn check_one_conformance(
        &mut self,
        ext: ExtensionId,
        target: ClassId,
        module: ClassId,
        margs: &[Type],
        span: Span,
    ) -> bool {
        let include = self.world.type_name(&Type::Class(module, margs.to_vec()));
        let cur = self.include_position(ext, module, margs);
        // Every class the conformance reaches (the target, a class, and its
        // subclasses), the target first: in each, the generic modules this
        // include brings must have the arguments of every other
        // conformance of the class (`World::conformances`: its own
        // includes, the earlier extensions' and includes'), compared in
        // the class's own parameters.
        let mut reached: Vec<ClassId> = (0..self.world.classes.len() as ClassId)
            .filter(|&c| c != target && self.world.superclass_chain(c).contains(&target))
            .collect();
        reached.insert(0, target);
        for c in reached {
            let Some(mine) = self.brought_in(ext, module, margs, c) else {
                continue;
            };
            let others: Vec<Conformance> = self
                .world
                .conformances(c)
                .into_iter()
                .filter(|(src, _, a)| {
                    !a.is_empty()
                        && match src {
                            None => true,
                            Some((k, i)) => *k < ext || (*k == ext && *i < cur),
                        }
                })
                .collect();
            for (m, args) in &mine {
                let Some((src, _, oargs)) = others.iter().find(|(_, x, a)| x == m && a != args)
                else {
                    continue;
                };
                let cname = self.world.class(c).name.clone();
                let other = self.world.type_name(&Type::Class(*m, oargs.clone()));
                let written = self.world.type_name(&Type::Class(*m, args.clone()));
                let mname = self.world.class(*m).name.clone();
                let through = if *m == module {
                    String::new()
                } else {
                    format!(" (through `{include}`)")
                };
                // (A class of another cog, an application including a
                // library's target, where the library's top-level extension
                // is not active, brings the conflict: reported where that
                // class is declared, naming the extension, #537.)
                let (cfile, cspan) = (self.world.class(c).file, self.world.class(c).span);
                let efile = self.world.extensions[ext as usize].file;
                let group = |f: u32| self.world.file_groups.get(&f).cloned();
                // (Only from a dependency to the program using it: the
                // extension in a library cog or a std module, the class in
                // another group, which names the extension's module and so
                // depends on it; never an application's extension, nor a
                // prelude class.)
                let (cg, eg) = (group(cfile), group(efile));
                let elsewhere = c != target
                    && cg.is_some()
                    && cg != eg
                    && matches!(eg, Some(UnitGroup::Cog(_) | UnitGroup::Std(_)));
                match src {
                    None if elsewhere => {
                        let tname = self.world.class(target).name.clone();
                        let label = self.world.extension_label(ext);
                        let (_, file, at) = self.extension_note(ext);
                        self.diagnostics.push((
                            cfile,
                            Diagnostic::error(
                                format!(
                                    "`{cname}` conforms to `{other}` (its own include) and, through `{tname}`, to `{written}`{through} by an extension ({label}): a generic module `{mname}` is included with one set of arguments"
                                ),
                                cspan,
                            )
                            .with_note("the extension is here", file, at),
                        ));
                    }
                    None => {
                        let note = self.class_note(c, format!("`{cname}` is declared here"));
                        self.error_noting(
                            format!(
                                "`{cname}` already conforms to `{other}` (its own include): this extension cannot include `{written}`{through}, a generic module `{mname}` is included with one set of arguments"
                            ),
                            span,
                            note,
                        )
                    }
                    Some((k, _)) => {
                        let whose = self
                            .world
                            .class(self.world.extensions[*k as usize].target)
                            .name
                            .clone();
                        let via = if *k == ext {
                            "through an earlier `include` of this extension".to_string()
                        } else {
                            format!(
                                "through another extension ({})",
                                self.world.extension_label(*k)
                            )
                        };
                        let message = format!(
                            "`{whose}` already conforms to `{other}` {via}: this extension cannot make `{cname}` conform to `{written}`{through}, a generic module `{mname}` is included with one set of arguments"
                        );
                        if *k == ext {
                            self.error(message, span);
                        } else {
                            let note = self.extension_note(*k);
                            self.error_noting(message, span, note);
                        }
                    }
                }
                return false;
            }
        }
        true
    }

    /// A class conforms to a module at most once through its own
    /// extensions, on both sides (#517, the user's decision): a module
    /// that extension `ext`'s include brings to its target (the module
    /// itself, or one it includes) must not be brought there by an
    /// earlier extension of the same target, whatever the two extensions'
    /// bounds (a class value carries no arguments at run time, so nothing
    /// could choose between the two witnesses) and wherever they are
    /// declared. The conformances are `World::conformances`. One through
    /// the class's own `include` is `check_not_included_already`'s, one
    /// with other arguments is `check_one_conformance`'s, and a
    /// superclass's extension does not count (a subclass may conform on
    /// its own). Whether `ext`'s include may stand.
    fn check_conforms_once(
        &mut self,
        ext: ExtensionId,
        target: ClassId,
        module: ClassId,
        margs: &[Type],
        span: Span,
    ) -> bool {
        let earlier = |w: &World, src: Option<(ExtensionId, usize)>, _: ClassId| {
            src.is_some_and(|(k, _)| k < ext && w.extensions[k as usize].target == target)
        };
        let Some((src, m, args)) = self.brought_elsewhere(ext, target, module, margs, earlier)
        else {
            return true;
        };
        let k = src.expect("an earlier extension").0;
        let cname = self.world.class(target).name.clone();
        let mname = self.world.type_name(&Type::Class(m, args));
        let include = self.world.type_name(&Type::Class(module, margs.to_vec()));
        let again = if m == module {
            "include it again".to_string()
        } else {
            format!("bring it again through `{include}`")
        };
        let label = self.world.extension_label(k);
        let note = self.extension_note(k);
        self.error_noting(
            format!(
                "`{cname}` already conforms to `{mname}` through another extension ({label}): this extension cannot {again}; a class conforms to a module once"
            ),
            span,
            note,
        );
        false
    }

    /// The conformance of `target` from a source `from` admits that gives a
    /// module extension `ext`'s include of `module` brings (the module
    /// itself, or one it includes): the one comparison of "a conformance
    /// already there" between an include and the class's others
    /// (`World::conformances`, the candidates the witness record chooses
    /// from), read by `check_conforms_once` (an earlier extension of the
    /// same target) and `check_conditional_reinclude` (the class's own side
    /// or an ancestor's extension).
    fn brought_elsewhere(
        &self,
        ext: ExtensionId,
        target: ClassId,
        module: ClassId,
        margs: &[Type],
        from: impl Fn(&World, Option<(ExtensionId, usize)>, ClassId) -> bool,
    ) -> Option<Conformance> {
        let cur = self.include_position(ext, module, margs);
        let conformances = self.world.conformances(target);
        let mine: Vec<ClassId> = conformances
            .iter()
            .filter(|(src, _, _)| *src == Some((ext, cur)))
            .map(|(_, m, _)| *m)
            .collect();
        conformances
            .into_iter()
            .find(|(src, m, _)| from(&self.world, *src, *m) && mine.contains(m))
    }

    /// A conditional extension, one whose bounds do not hold for every
    /// value of its target (`World::extension_bounds_hold` over the
    /// target's own parameters; a bound stricter than the class's own, or
    /// mentioning another parameter, counts as one), cannot include a
    /// module (compared on every module the include brings,
    /// `brought_elsewhere`, but a marker that declares no method of either
    /// side, `Shareable`, which no row is for) that a class it reaches has
    /// through another conformance: the run-time table takes the bounds as
    /// met for every value of such a class (`World::bare_walk_assumes`),
    /// so its row would hold the extension's witness for values outside
    /// the bounds too. The classes reached are the target and those below
    /// it that `World::reached_by_assumption` names (a generic subclass at
    /// its own parameters; not `AI < AG[Int]`, every value inside the
    /// bounds, nor `AS < AG[String]`, which the extension does not apply
    /// to: neither its row's modules nor its dispatch candidates hold the
    /// extension's, `RtWorld::find_override`, #1870).
    ///
    /// - For the target (#1340, decided 2026-12-02): a superclass's include
    ///   (`Bx0`'s, for `Bx < Bx0`) or an ancestor's extension, conditional
    ///   or not. Its own include counts only where the extension declares
    ///   a method with the name and the side (instance or class) of one the
    ///   module declares, abstract or not, whatever the signatures (#1850,
    ///   T2, decided 2026-12-15): the class's own modules come before its
    ///   extensions' modules in its dispatch, so only the extension's own
    ///   method can stand in front of the module's (`extension_dispatches`
    ///   in the row builder); `extension Array[T <: Int]; include
    ///   Summable[T]` beside `Array`'s own `Enumerable` stands.
    /// - For a class below the target (#1838 (a), decided 2026-12-15): its
    ///   own include or that of a class between it and the target, and an
    ///   unconditional extension of such a class. (A conditional one is
    ///   that extension's own check; the target's side and above it are
    ///   the target's.) A class whose superclass is reported under the
    ///   same extension is not reported again. Where the extension is
    ///   appended (a scoped one, a library's extension of another cog's
    ///   class: not in `World::walked_extensions`), its modules come after
    ///   the class's own includes and top-level extensions' modules, which
    ///   stand in front of them, and only an appended unconditional
    ///   extension's conformance counts, where those do not hold the
    ///   module already (#1864, decided 2026-12-15, option 1;
    ///   `reinclude_fault_in`).
    ///
    /// The run-time table is global, so the check runs from both sides
    /// (as `check_shareable_extensions`): here for the classes declared
    /// before this pass, and for each class of a pass against every
    /// extension (`check_conditional_extensions_of`).
    ///
    /// An approximation that refuses more: an ancestor's conditional
    /// conformance counts even where its bounds cannot hold at the
    /// class's instantiation (`class Sub[U] < P[String]` under
    /// `extension P[T <: Int]`), #1346's kind of exactness. Whether the
    /// include may stand.
    fn check_conditional_reinclude(
        &mut self,
        ext: ExtensionId,
        target: ClassId,
        module: ClassId,
        margs: &[Type],
        span: Span,
    ) -> bool {
        if !self.world.reached_by_assumption(ext, target) {
            return true;
        }
        let mut ok = true;
        let site = (span, self.file);
        if let Some(found) = self.reinclude_fault(ext, target, module, margs) {
            self.report_reinclude(ext, target, module, margs, found, site);
            ok = false;
        }
        let below: Vec<ClassId> = (self.world.classes.iter())
            .map(|c| c.id)
            .filter(|&c| {
                c != target
                    && !self.pending_ids.contains(&c)
                    && self.world.reached_by_assumption(ext, c)
            })
            .collect();
        for c in below {
            if let Some(found) = self.reinclude_fault_below(ext, c, module, margs) {
                self.report_reinclude(ext, c, module, margs, found, site);
                ok = false;
            }
        }
        ok
    }

    /// `check_conditional_reinclude` for class `id` of a pass, against
    /// every conditional extension declared that reaches it from above
    /// (`World::reached_by_assumption`), for each module it includes: the
    /// class's side of the check, so that the pair is refused whichever
    /// is declared last, in another file or another cog (#1838 (a)).
    fn check_conditional_extensions_of(&mut self, id: ClassId) {
        for (ext, module, margs, found, site) in self.conditional_reinclude_faults_of(id) {
            self.report_reinclude(ext, id, module, &margs, found, site);
        }
    }

    /// What `check_conditional_extensions_of` reports for class `id`, each
    /// fault with the extension, the module, its arguments and the
    /// include's site: asked by it, and before the class's conformance
    /// (`reinclude_refused`).
    #[allow(clippy::type_complexity)]
    fn conditional_reinclude_faults_of(
        &self,
        id: ClassId,
    ) -> Vec<(ExtensionId, ClassId, Vec<Type>, Conformance, (Span, u32))> {
        let mut out = Vec::new();
        let exts: Vec<(ExtensionId, Vec<Type>)> = (self.world.extensions.iter())
            .filter(|e| e.target != id && !e.includes.is_empty())
            .map(|e| (e.id, e.includes.clone()))
            .collect();
        for (ext, includes) in exts {
            if !self.world.reached_by_assumption(ext, id) {
                continue;
            }
            for t in includes.iter().rev() {
                let Type::Class(module, margs) = t else {
                    continue;
                };
                if let Some(found) = self.reinclude_fault_below(ext, id, *module, margs) {
                    out.push((
                        ext,
                        *module,
                        margs.clone(),
                        found,
                        self.include_site(ext, *module),
                    ));
                }
            }
        }
        out
    }

    /// `check_conditional_reinclude` for the conditional extensions
    /// declared before this pass, over the classes declared before it,
    /// where an extension of this pass (`pending`) adds a conformance to
    /// one of them or to a class above it: the third side of the check,
    /// for the declaration that arrives last being neither the
    /// conditional extension nor the class (a later REPL input, #1838
    /// (a); above the target, the target's own check, #1865). The
    /// extensions of the pass and its classes have their own sides
    /// (`check_extension_conformance`, `check_conditional_extensions_of`),
    /// which see this pass's conformances.
    fn check_conditional_extensions_over(&mut self, pending: &[PendingExtension<'ast>]) {
        let changed: Vec<ClassId> = (pending.iter())
            .map(|e| &self.world.extensions[e.id as usize])
            .filter(|e| !e.includes.is_empty())
            .map(|e| e.target)
            .collect();
        if changed.is_empty() {
            return;
        }
        let conditional: Vec<(ExtensionId, Vec<Type>)> = (self.world.extensions.iter())
            .filter(|e| !e.includes.is_empty() && !self.pending_ext_ids.contains(&e.id))
            .map(|e| (e.id, e.includes.clone()))
            .collect();
        for (ext, includes) in conditional {
            let target = self.world.extensions[ext as usize].target;
            if !self.world.reached_by_assumption(ext, target) {
                continue;
            }
            let classes: Vec<ClassId> = (self.world.classes.iter())
                .map(|c| c.id)
                .filter(|&c| !self.pending_ids.contains(&c))
                .filter(|&c| c == target || self.world.reached_by_assumption(ext, c))
                .filter(|&c| {
                    let chain = self.world.superclass_chain(c);
                    changed.iter().any(|t| chain.contains(t))
                })
                .collect();
            for c in classes {
                for t in includes.iter().rev() {
                    let Type::Class(module, margs) = t else {
                        continue;
                    };
                    let found = if c == target {
                        self.reinclude_fault(ext, c, *module, margs)
                    } else {
                        self.reinclude_fault_below(ext, c, *module, margs)
                    };
                    if let Some(found) = found {
                        let site = self.include_site(ext, *module);
                        self.report_reinclude(ext, c, *module, margs, found, site);
                    }
                }
            }
        }
    }

    /// Where extension `ext` includes `module`, for an error or a note:
    /// the include's place, else the extension's.
    fn include_site(&self, ext: ExtensionId, module: ClassId) -> (Span, u32) {
        let site = (self.world.include_sites.iter()).find_map(|(s, m, span, file)| {
            (*s == IncludeSite::Extension(ext) && *m == module).then_some((*span, *file))
        });
        let info = &self.world.extensions[ext as usize];
        site.unwrap_or((info.span, info.file))
    }

    /// The conformance of the target of conditional extension `ext` that
    /// its include of `module` must not bring again
    /// (`check_conditional_reinclude`'s first case).
    fn reinclude_fault(
        &self,
        ext: ExtensionId,
        target: ClassId,
        module: ClassId,
        margs: &[Type],
    ) -> Option<Conformance> {
        let own_includes: Vec<ClassId> = (self.world.class(target).includes.iter())
            .filter_map(|t| match t {
                Type::Class(i, _) => Some(*i),
                _ => None,
            })
            .collect();
        let declares = |w: &World, m: ClassId| -> bool {
            let module = w.class(m);
            w.extensions[ext as usize]
                .methods
                .values()
                .flatten()
                .any(|&k| {
                    let info = w.method(k);
                    if info.singleton {
                        module.singleton_methods.contains_key(&info.name)
                    } else {
                        module.methods.contains_key(&info.name)
                    }
                })
        };
        let elsewhere = |w: &World, src: Option<(ExtensionId, usize)>, m: ClassId| {
            if Self::is_marker(w, m) {
                return false;
            }
            match src {
                // (The class's own side: a superclass's include counts, the
                // class's own where the extension declares a method of the
                // module's, T2.)
                None => {
                    let own =
                        (own_includes.iter()).any(|&i| i == m || w.ancestor_ids(i).contains(&m));
                    !own || declares(w, m)
                }
                Some((k, _)) => k != ext && w.extensions[k as usize].target != target,
            }
        };
        self.brought_elsewhere(ext, target, module, margs, elsewhere)
    }

    /// The conformance of class `c` below the target of conditional
    /// extension `ext` that its include of `module` must not bring again
    /// (`check_conditional_reinclude`'s second case): one of `c`'s own
    /// side or of a class between it and the target, or an unconditional
    /// extension of such a class.
    fn reinclude_fault_below(
        &self,
        ext: ExtensionId,
        c: ClassId,
        module: ClassId,
        margs: &[Type],
    ) -> Option<Conformance> {
        let target = self.world.extensions[ext as usize].target;
        let between: Vec<ClassId> = (self.world.superclass_chain(c).into_iter())
            .take_while(|&k| k != target)
            .collect();
        let walked = !self.world.walked_extensions(&[ext]).is_empty();
        let found = self.reinclude_fault_in(ext, c, module, margs, &between, walked)?;
        // (Reported at the superclass when it faults the same way.)
        if let Some(Type::Class(sc, _)) = &self.world.class(c).superclass {
            if *sc != target
                && self.world.reached_by_assumption(ext, *sc)
                && self
                    .reinclude_fault_in(ext, *sc, module, margs, &between[1..], walked)
                    .is_some()
            {
                return None;
            }
        }
        Some(found)
    }

    /// `reinclude_fault_below` for class `c`, with `between` the classes
    /// from `c` up to the target (exclusive) and `walked` whether `ext` is
    /// a top-level extension of the class's program
    /// (`World::walked_extensions`). For a walked extension every other
    /// conformance counts (#1838 (a)). For an appended one (a scoped
    /// extension, a library's extension of another cog's class) only an
    /// appended unconditional extension's does, and only where the walked
    /// part of the class's row does not hold the module already: the
    /// class's own includes, those of the classes between, and their
    /// top-level unconditional extensions' modules come before an appended
    /// extension's in the class's row and stand in front of it, while
    /// another appended extension's module comes among them (#1864,
    /// decided 2026-12-15, option 1; the walked part, after its review).
    fn reinclude_fault_in(
        &self,
        ext: ExtensionId,
        c: ClassId,
        module: ClassId,
        margs: &[Type],
        between: &[ClassId],
        walked: bool,
    ) -> Option<Conformance> {
        // The walked rule's two arms: an include of `c` or of a class
        // between, and an unconditional extension of such a class.
        let included = |w: &World, m: ClassId| {
            between.iter().any(|&k| {
                w.class(k).includes.iter().any(|t| {
                    matches!(t, Type::Class(i, _) if *i == m || w.ancestor_ids(*i).contains(&m))
                })
            })
        };
        let extended = |w: &World, k: ExtensionId| {
            let info = &w.extensions[k as usize];
            k != ext
                && between.contains(&info.target)
                && w.in_run_time_view(|| w.extension_bounds_hold(info, &w.own_args(info.target)))
        };
        // (For an appended `ext`: whether the walked part of `c`'s row,
        // the includes and the top-level extensions' modules, holds `m`
        // already, in front of every appended module.)
        let conformances = if walked {
            Vec::new()
        } else {
            self.world.conformances(c)
        };
        let walked_holds = |w: &World, m: ClassId| {
            included(w, m)
                || conformances.iter().any(|(src, cm, _)| {
                    *cm == m
                        && src.is_some_and(|(k, _)| {
                            extended(w, k) && !w.walked_extensions(&[k]).is_empty()
                        })
                })
        };
        let elsewhere = |w: &World, src: Option<(ExtensionId, usize)>, m: ClassId| {
            if Self::is_marker(w, m) {
                return false;
            }
            match src {
                None if !walked => false,
                None => included(w, m),
                Some((k, _)) if walked => extended(w, k),
                Some((k, _)) => {
                    extended(w, k) && w.walked_extensions(&[k]).is_empty() && !walked_holds(w, m)
                }
            }
        };
        let found = self.brought_elsewhere(ext, c, module, margs, elsewhere)?;
        // (A generic module brought with other arguments is
        // `check_one_conformance`'s, reported there.)
        let cur = self.include_position(ext, module, margs);
        let mine = (self.world.conformances(c).into_iter())
            .find(|(src, m, _)| *src == Some((ext, cur)) && *m == found.1)
            .map(|(_, _, a)| a);
        if mine.is_some_and(|a| a != found.2) {
            return None;
        }
        Some(found)
    }

    /// A module that declares no method of either side (a marker,
    /// `Shareable`): no row is for it.
    fn is_marker(w: &World, m: ClassId) -> bool {
        let module = w.class(m);
        module.methods.is_empty() && module.singleton_methods.is_empty()
    }

    /// The error of `check_conditional_reinclude` for class `c` (the
    /// target or a class below it), which conforms to the module through
    /// `found`; `site` is where `ext` includes `module`. Once per
    /// (extension, class, module) found.
    ///
    /// Placed by who can change what (#1838's plan 10.4): of the
    /// conditional extension's include, the other conformance's source
    /// (an extension's include, or the class whose `include` it is) and
    /// the class, the first that this pass declares in the program's own
    /// files (the declaration that arrived last); else the first in the
    /// program's own files; else the extension's include. The others are
    /// a note.
    fn report_reinclude(
        &mut self,
        ext: ExtensionId,
        c: ClassId,
        module: ClassId,
        margs: &[Type],
        found: Conformance,
        site: (Span, u32),
    ) {
        if !self.reinclude_reported.insert((ext, c, found.1)) {
            return;
        }
        self.reinclude_refused.insert(c);
        let (src, m, args) = found;
        let target = self.world.extensions[ext as usize].target;
        let cname = self.world.class(c).name.clone();
        let mname = self.world.type_name(&Type::Class(m, args));
        let note;
        // (The other conformance's source: where it is, and whether this
        // pass declares it.)
        let src_place: (Span, u32, bool);
        let by = match src {
            Some((k, _)) => {
                note = self.extension_note(k);
                let (sp, f) = (self.world.include_sites.iter())
                    .find_map(|(s, i, sp, f)| {
                        (*s == IncludeSite::Extension(k)
                            && (*i == m || self.world.ancestor_ids(*i).contains(&m)))
                        .then_some((*sp, *f))
                    })
                    .unwrap_or((note.2, note.1));
                src_place = (sp, f, self.pending_ext_ids.contains(&k));
                self.world.extension_label(k)
            }
            None => {
                let whose = (self.world.superclass_chain(c).into_iter())
                    .filter(|&x| c != target || x != target)
                    .find(|&x| {
                        self.world.class(x).includes.iter().any(|t| {
                            matches!(t, Type::Class(i, _) if *i == m || self.world.ancestor_ids(*i).contains(&m))
                        })
                    })
                    .unwrap_or(c);
                let name = self.world.class(whose).name.clone();
                note = self.class_note(whose, format!("`{name}` is declared here"));
                src_place = (note.2, note.1, self.pending_ids.contains(&whose));
                if whose == c {
                    "its own `include`".to_string()
                } else {
                    format!("`{name}`'s `include`")
                }
            }
        };
        let written = self.world.type_name(&Type::Class(module, margs.to_vec()));
        let through = if m == module {
            String::new()
        } else {
            format!(" (`{written}` brings it)")
        };
        let runs = format!(
            ", since a value of `{cname}` outside its bounds would run its methods through `{mname}` (docs/01 §7)"
        );
        let app = |w: &World, f: u32| w.file_groups.get(&f) == Some(&UnitGroup::App);
        let info = self.world.class(c);
        let places = [
            (site.0, site.1, self.pending_ext_ids.contains(&ext)),
            src_place,
            (info.span, info.file, self.pending_ids.contains(&c)),
        ];
        let chosen = (0..3)
            .find(|&i| places[i].2 && app(&self.world, places[i].1))
            .or_else(|| (0..3).find(|&i| app(&self.world, places[i].1)))
            .unwrap_or(0);
        // (The advice where the class is the program's own, in the
        // extension's group, not the standard library's or another cog's.)
        let group = |f: u32| self.world.file_groups.get(&f).cloned();
        let ext_file = self.world.extensions[ext as usize].file;
        // (Only where the error is at the conditional extension.)
        let advice = if chosen == 0
            && group(self.world.class(c).file) == group(ext_file)
            && self.world.class(c).file != 0
        {
            format!("; define the methods in `{cname}`'s body instead")
        } else {
            String::new()
        };
        let message = if c == target {
            format!(
                "`{cname}` already conforms to `{mname}` through {by}: a conditional extension cannot include it again{through}{runs}{advice}"
            )
        } else {
            let label = self.world.extension_label(ext);
            format!(
                "`{cname}` already conforms to `{mname}` through {by}: {label} cannot bring it{through}, as it reaches `{cname}` below its target{runs}"
            )
        };
        let (at, file, _) = places[chosen];
        let note = if chosen == 0 {
            note
        } else {
            let what = if c == target {
                "the conditional extension is here"
            } else {
                "the extension is here"
            };
            (what.to_string(), site.1, site.0)
        };
        let saved = self.file;
        self.file = file;
        self.error_noting(message, at, note);
        self.file = saved;
    }

    /// An extension that includes a module completes the conformance itself
    /// (the user's rule on #555, 2026-11-13): each abstract instance method
    /// of the module and of what it brings is implemented, where the
    /// extension is declared, by a method that takes its calls among (1) the
    /// extension's own methods, (2) the methods of the modules the
    /// extension's includes bring, (3) the target's own methods and those of
    /// its own includes and superclasses (`World::ancestors_with_no_extensions`;
    /// an `abstract def` there that takes the calls counts, and the
    /// target's concrete classes must implement it). Otherwise an error at
    /// the extension, whatever its bounds. The modules come from
    /// `World::conformances`' sources; "takes its calls" is by type, the
    /// result included (`World::takes_place_of`, #656's decision (a)), with
    /// each side seen in the target's own parameters. The choice is kept
    /// (`World::ext_choices`, and `ext_impls` for a witness that is not the
    /// extension's own method, the witness record's rule 4). It runs before
    /// the class checks, which read it (`check_extension_conformance`).
    fn check_extension_completes(
        &mut self,
        ext: ExtensionId,
        target: ClassId,
        module: ClassId,
        margs: &[Type],
        span: Span,
    ) {
        let cur = self.include_position(ext, module, margs);
        let conf = self.world.conformances(target);
        let mine: Vec<ClassId> = conf
            .iter()
            .filter(|(src, _, _)| *src == Some((ext, cur)))
            .map(|(_, m, _)| *m)
            .collect();
        let ext_mods: Vec<ClassId> = conf
            .iter()
            .filter(|(src, _, _)| matches!(src, Some((k, _)) if *k == ext))
            .map(|(_, m, _)| *m)
            .collect();
        let args_in_conf = |m: ClassId| {
            conf.iter()
                .find(|(_, x, _)| *x == m)
                .map(|(_, _, a)| a.clone())
                .unwrap_or_default()
        };
        let own_args = self.world.own_args(target);
        let typed = self.world.ancestors_with_no_extensions(target);
        let ext_info = self.world.extensions[ext as usize].clone();
        let ext_subst = self.world.extension_subst(&ext_info, &own_args);
        let mut missing: Vec<(String, String, Vec<MethodId>, MethodId, String)> = Vec::new();
        for m in &mine {
            let rsubst = self.world.class_subst(*m, &args_in_conf(*m));
            let abstracts: Vec<MethodId> = self
                .world
                .class(*m)
                .methods
                .values()
                .flatten()
                .copied()
                .filter(|&r| {
                    let rm = self.world.method(r);
                    rm.owner == *m && rm.is_abstract && !rm.singleton
                })
                .collect();
            for r in abstracts {
                let rm = self.world.method(r).clone();
                // (Whether method `i` takes the requirement's calls by type
                // and returns what it does, in the target's frame: #656's
                // decision (a), the result checked too; `takes` asks it of
                // a method with a body.)
                let fits = |s: &Self, i: MethodId, csubst: &HashMap<TypeParamId, Type>| {
                    let im = s.world.method(i);
                    !im.singleton && s.world.takes_place_of(im, csubst, &rm, &rsubst)
                };
                let takes = |s: &Self, i: MethodId, csubst: &HashMap<TypeParamId, Type>| {
                    !s.world.method(i).is_abstract && fits(s, i, csubst)
                };
                let ext_choice = ext_info
                    .methods
                    .get(&rm.name)
                    .and_then(|ids| ids.iter().copied().find(|&i| takes(self, i, &ext_subst)));
                let by_ext = ext_choice.is_some();
                let mods_witness = ext_mods.iter().find_map(|k| {
                    let ks = self.world.class_subst(*k, &args_in_conf(*k));
                    self.world.class(*k).methods.get(&rm.name).and_then(|ids| {
                        ids.iter()
                            .copied()
                            .find(|&i| self.world.method(i).owner == *k && takes(self, i, &ks))
                    })
                });
                let by_mods = mods_witness.is_some();
                // (The first in the target's order: an `abstract def` there
                // counts when it takes the requirement's calls by type too.)
                let own_witness = typed.iter().find_map(|(k, kargs)| {
                    let ks = self.world.class_subst(*k, kargs);
                    self.world.class(*k).methods.get(&rm.name).and_then(|ids| {
                        ids.iter().copied().find(|&i| {
                            self.world.method(i).owner == *k && i != r && fits(self, i, &ks)
                        })
                    })
                });
                let by_own = own_witness.is_some();
                // The witness that runs for the conformance is recorded
                // here, where R0 accepts it, so that "accepted" and "has a
                // row" are one decision; the run time dispatches it for the
                // receiver (`find_override`). It is the first, in the
                // order a call on the target sees with this extension
                // active (`World::resolution`, `View::Static`: the target's
                // own methods and own includes, then the extension's
                // modules, then the superclasses, docs/01 §7; #557,
                // 2026-11-14), of the target's own side and this
                // extension's modules (another extension's never, #555),
                // whose method takes the requirement's calls by type
                // (`takes`), after the extension's own method (the record's
                // rule 4 finds it in the extension, no entry). The first
                // fitting method of the target's own side, then of the
                // extension's modules, comes last. An `abstract def` on the
                // target's side leaves it to the concrete classes.
                let recorded = if by_ext
                    || own_witness.is_some_and(|i| self.world.method(i).is_abstract)
                {
                    None
                } else {
                    let mut set = self.world.active_extension_ids();
                    if !set.contains(&ext) {
                        set.push(ext);
                    }
                    let order = self.world.with_active(set, || {
                        self.world.resolution(target, &own_args, View::Static)
                    });
                    order
                        .iter()
                        .filter(|(k, _)| typed.iter().any(|(t, _)| t == k) || ext_mods.contains(k))
                        .find_map(|(k, kargs)| {
                            let ks = self.world.class_subst(*k, kargs);
                            self.world.class(*k).methods.get(&rm.name).and_then(|ids| {
                                ids.iter().copied().find(|&i| {
                                    let im = self.world.method(i);
                                    // (By type, the result too: what runs
                                    // returns what the requirement does.)
                                    im.owner == *k
                                        && i != r
                                        && !im.is_abstract
                                        && !im.singleton
                                        && self.world.takes_place_of(im, &ks, &rm, &rsubst)
                                })
                            })
                        })
                        .or(own_witness)
                        .or(mods_witness)
                };
                if let Some(i) = ext_choice.or(recorded) {
                    let choice = (ext, r, i);
                    if !self.world.ext_choices.contains(&choice) {
                        self.world.ext_choices.push(choice);
                    }
                }
                if let Some(i) = recorded {
                    let entry = (target, r, i);
                    if !self.world.ext_impls.contains(&entry) {
                        self.world.ext_impls.push(entry);
                    }
                }
                if !(by_ext || by_mods || by_own) {
                    self.r0_refused.insert((ext, r));
                    let near: Vec<MethodId> = ext_info
                        .methods
                        .get(&rm.name)
                        .into_iter()
                        .flatten()
                        .copied()
                        .filter(|&i| {
                            self.takes_calls_by_shape(i, r)
                                && !self.world.takes_calls_of(
                                    self.world.method(i),
                                    &ext_subst,
                                    &rm,
                                    &rsubst,
                                )
                        })
                        .collect();
                    for &i in &near {
                        self.r0_near.insert((ext, r, i));
                    }
                    // (Without such an overload of the extension's own, the
                    // nearest candidate of the name and side, #682: the
                    // first method of the name in this extension's modules,
                    // then on the target's own side, each seen through the
                    // substitutions R0's search uses above. For the wording
                    // only: it decides no verdict, and it may name a
                    // method R0's search would not reach first (its order
                    // with this extension active is `View::Static`'s),
                    // the error then naming another candidate than the
                    // nearest. It is named only when `takes_place_of`
                    // refuses it, with the conjunct that fails: its calls
                    // (`takes_calls_of`), else its result.)
                    let nearest = if near.is_empty() {
                        ext_mods
                            .iter()
                            .map(|k| (*k, args_in_conf(*k)))
                            .chain(typed.iter().cloned())
                            .find_map(|(k, kargs)| {
                                let ids = self.world.class(k).methods.get(&rm.name)?;
                                let i = ids.iter().copied().find(|&i| {
                                    let im = self.world.method(i);
                                    im.owner == k && i != r && !im.is_abstract && !im.singleton
                                })?;
                                Some((i, self.world.class_subst(k, &kargs)))
                            })
                    } else {
                        None
                    };
                    let nearest = nearest
                        .filter(|(i, ks)| {
                            !self
                                .world
                                .takes_place_of(self.world.method(*i), ks, &rm, &rsubst)
                        })
                        .map_or(String::new(), |(i, ks)| {
                            let im = self.world.method(i);
                            let why = if !self.world.takes_calls_of(im, &ks, &rm, &rsubst) {
                                ": it does not take every call".to_string()
                            } else if !self
                                .world
                                .is_subtype(&im.ret.subst(&ks), &rm.ret.subst(&rsubst))
                            {
                                format!(
                                    ": it returns {} for `{}`",
                                    self.world.type_name(&im.ret.subst(&ks)),
                                    self.world.class(target).name
                                )
                            } else {
                                String::new()
                            };
                            format!(
                                "`{}#{}` does not take the place of `{}#{}`{why}",
                                self.world.class(im.owner).name,
                                self.world.method_signature(im),
                                self.world.class(*m).name,
                                self.world.method_signature(&rm)
                            )
                        });
                    missing.push((
                        rm.name.clone(),
                        self.world.class(*m).name.clone(),
                        near,
                        r,
                        nearest,
                    ));
                }
            }
        }
        missing.sort();
        missing.dedup();
        let tname = self.world.class(target).name.clone();
        for (name, owner, near, r, nearest) in missing {
            let near = self.near_misses(&near, r);
            let near = if !near.is_empty() {
                format!(" ({near})")
            } else if !nearest.is_empty() {
                format!(" ({nearest})")
            } else {
                near
            };
            self.error(
                format!(
                    "this extension includes `{owner}` but nothing here implements `{name}`{near}: define it in the extension or in `{tname}` (an extension completes the conformance it makes)"
                ),
                span,
            );
        }
    }

    /// An extension does not define an instance method that a module its
    /// include brings gives with a body, when that module's method
    /// overrides an ancestor's (rule E, the user's decision of 2026-11-13,
    /// #603): calls typed through the module and through the ancestor
    /// would otherwise run different methods (the extension's own through
    /// the module, the module's through the ancestor). The module's method
    /// overrides an ancestor's by the override table (`World::overrides`)
    /// or, for the target, a pair of `World::include_overrides_of`. The
    /// instance side only: on the class side an extension's own class
    /// method is the witness of every class method of its name its
    /// includes bring, so the same method runs through them, and the
    /// class side keeps no such rule (the user's decision on #761).
    fn check_extension_over_module_override(
        &mut self,
        ext: ExtensionId,
        target: ClassId,
        module: ClassId,
        margs: &[Type],
        span: Span,
    ) {
        let cur = self.include_position(ext, module, margs);
        let brought: Vec<ClassId> = self
            .world
            .conformances(target)
            .into_iter()
            .filter(|(src, _, _)| *src == Some((ext, cur)))
            .map(|(_, m, _)| m)
            .collect();
        let by_include: Vec<MethodId> = self
            .world
            .include_overrides_checked(target, Side::Instance)
            .into_iter()
            .map(|io| io.by)
            .collect();
        // (The extension's instance methods only: it keeps both sides in
        // one table, #590, and a class method of the name runs in no
        // instance method's place, #770.)
        let names: Vec<String> = self.world.extensions[ext as usize]
            .methods
            .iter()
            .filter(|(_, ids)| ids.iter().any(|&i| !self.world.method(i).singleton))
            .map(|(n, _)| n.clone())
            .collect();
        let mut found: Vec<(String, String)> = Vec::new();
        for name in names {
            for k in &brought {
                let Some(ids) = self.world.class(*k).methods.get(&name) else {
                    continue;
                };
                for &j in ids {
                    let jm = self.world.method(j);
                    if jm.owner == *k
                        && !jm.is_abstract
                        && !jm.singleton
                        && (!self.world.overrides(j).is_empty() || by_include.contains(&j))
                    {
                        found.push((name.clone(), self.world.class(*k).name.clone()));
                    }
                }
            }
        }
        found.sort();
        found.dedup();
        for (name, kname) in found {
            self.error(
                format!(
                    "this extension defines `{name}`, which `{kname}` (included here) gives over an ancestor's: calls through `{kname}` and through the ancestor would run different methods; leave `{name}` to `{kname}`, or define it in the class"
                ),
                span,
            );
        }
    }

    /// The position of `module` with `margs` among extension `ext`'s
    /// includes.
    fn include_position(&self, ext: ExtensionId, module: ClassId, margs: &[Type]) -> usize {
        self.world.extensions[ext as usize]
            .includes
            .iter()
            .position(|t| matches!(t, Type::Class(m, a) if *m == module && a.as_slice() == margs))
            .unwrap_or(0)
    }

    /// The generic modules extension `ext`'s include of `module` (with
    /// `margs`, in its parameters) brings, the module and what it
    /// includes, with their arguments in class `frame`'s parameters.
    fn brought_in(
        &self,
        ext: ExtensionId,
        module: ClassId,
        margs: &[Type],
        frame: ClassId,
    ) -> Option<Vec<(ClassId, Vec<Type>)>> {
        let args = self.conformance_args(ext, margs, frame)?;
        Some(
            self.world
                .ancestors(module, &args)
                .into_iter()
                .filter(|(m, a)| self.world.class(*m).kind == ClassKind::Module && !a.is_empty())
                .collect(),
        )
    }

    /// The arguments `margs` (written in extension `ext`'s parameters) of a
    /// module the extension includes, in the parameters of class `frame`,
    /// the extension's target or a subclass of it.
    fn conformance_args(
        &self,
        ext: ExtensionId,
        margs: &[Type],
        frame: ClassId,
    ) -> Option<Vec<Type>> {
        self.world.conformance_args(ext, margs, frame)
    }

    /// Expansive inheritance is an error (Kennedy and Pierce): with
    /// variance, `class C[X] < N[N[C[C[X]]]]` makes a subtype question
    /// whose sub-questions grow without end. The graph's nodes are the
    /// classes' parameter positions; a type application `D[.., a, ..]` in a
    /// class's superclass or includes (an extension's includes too, its
    /// parameters taken as the target class's) adds an edge from each of
    /// the class's parameters in `a` to `D`'s position, expansive when `a`
    /// nests the parameter in a class application, a tuple or a procedure
    /// (a union with it as a member does not grow: `T?`). A parameter that
    /// reaches itself through an expansive edge is refused at the class or
    /// extension declared now (`ids`, `exts`; the cycle may go through
    /// earlier files' classes), and the parent that makes it is dropped, so
    /// that what follows terminates.
    fn check_expansive_inheritance(&mut self, ids: &[ClassId], exts: &[ExtensionId]) {
        type Node = (ClassId, usize);
        #[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
        enum Slot {
            Super(ClassId),
            Include(ClassId, usize),
            Ext(ExtensionId, usize),
        }
        type Edges = HashMap<Node, Vec<(Node, bool, Slot)>>;
        fn nests(a: &Type, p: TypeParamId) -> bool {
            match a {
                Type::Param(_) => false,
                Type::Union(ms) => ms.iter().any(|m| nests(m, p)),
                _ => a.mentions_param(p),
            }
        }
        fn walk(t: &Type, params: &[TypeParamId], from: ClassId, slot: Slot, edges: &mut Edges) {
            match t {
                Type::Class(d, args) | Type::ClassObject(d, args) => {
                    for (j, a) in args.iter().enumerate() {
                        for (i, p) in params.iter().enumerate() {
                            if a.mentions_param(*p) {
                                edges.entry((from, i)).or_default().push((
                                    (*d, j),
                                    nests(a, *p),
                                    slot,
                                ));
                            }
                        }
                        walk(a, params, from, slot, edges);
                    }
                }
                Type::Union(ms) | Type::Tuple(ms) => {
                    for m in ms {
                        walk(m, params, from, slot, edges);
                    }
                }
                Type::Proc(rc, ps, r, _, kws) => {
                    for x in rc
                        .iter()
                        .map(|b| &**b)
                        .chain(ps)
                        .chain(std::iter::once(&**r))
                        .chain(kws.iter().map(|k| &k.ty))
                    {
                        walk(x, params, from, slot, edges);
                    }
                }
                Type::TypeOf(x) => walk(x, params, from, slot, edges),
                _ => {}
            }
        }
        let mut edges: Edges = HashMap::default();
        for cid in 0..self.world.classes.len() as ClassId {
            let class = self.world.class(cid);
            if class.type_params.is_empty() {
                continue;
            }
            let params: Vec<TypeParamId> = class.type_params.iter().map(|p| p.id).collect();
            if let Some(t) = &class.superclass {
                walk(t, &params, cid, Slot::Super(cid), &mut edges);
            }
            for (k, t) in class.includes.iter().enumerate() {
                walk(t, &params, cid, Slot::Include(cid, k), &mut edges);
            }
        }
        for (e, ext) in self.world.extensions.iter().enumerate() {
            let target = self.world.class(ext.target);
            if target.type_params.is_empty() || ext.includes.is_empty() {
                continue;
            }
            let params: Vec<TypeParamId> = target.type_params.iter().map(|p| p.id).collect();
            // The extension's parameters as the target's, where its target
            // arguments are bare parameters.
            let subst: HashMap<TypeParamId, Type> = ext
                .target_args
                .iter()
                .zip(&params)
                .filter_map(|(a, p)| match a {
                    Type::Param(q) => Some((*q, Type::Param(*p))),
                    _ => None,
                })
                .collect();
            for (k, t) in ext.includes.iter().enumerate() {
                walk(
                    &t.subst(&subst),
                    &params,
                    ext.target,
                    Slot::Ext(e as ExtensionId, k),
                    &mut edges,
                );
            }
        }
        let new_slot = |slot: &Slot| match slot {
            Slot::Super(c) | Slot::Include(c, _) => ids.contains(c),
            Slot::Ext(e, _) => exts.contains(e),
        };
        // Every expansive edge's cycle (an old one may be closed by a new
        // edge, in the REPL), refused at a slot declared now: the
        // expansive one if new, else the first new edge on the cycle.
        let mut refused: Vec<(Slot, ClassId, usize, Vec<ClassId>)> = Vec::new();
        let sources: Vec<Node> = edges.keys().copied().collect();
        for src in sources {
            for &(to, expansive, slot) in edges[&src].clone().iter() {
                if !expansive {
                    continue;
                }
                let mut seen: HashSet<Node> = HashSet::default();
                let mut prev: HashMap<Node, (Node, Slot)> = HashMap::default();
                let mut queue = std::collections::VecDeque::from([to]);
                seen.insert(to);
                let mut found = false;
                while let Some(u) = queue.pop_front() {
                    if u == src {
                        found = true;
                        break;
                    }
                    for &(v, _, sl) in edges.get(&u).map(|v| v.as_slice()).unwrap_or(&[]) {
                        if seen.insert(v) {
                            prev.insert(v, (u, sl));
                            queue.push_back(v);
                        }
                    }
                }
                if found {
                    let mut through = vec![to.0];
                    let mut path_slots = Vec::new();
                    let mut u = src;
                    while let Some(&(p, sl)) = prev.get(&u) {
                        through.push(u.0);
                        path_slots.push(sl);
                        u = p;
                    }
                    let at = if new_slot(&slot) {
                        Some(slot)
                    } else {
                        path_slots.iter().rev().copied().find(|sl| new_slot(sl))
                    };
                    if let Some(at) = at {
                        refused.push((at, src.0, src.1, through));
                    }
                }
            }
        }
        refused.sort_by_key(|r| r.0);
        refused.dedup_by_key(|r| r.0);
        for (slot, cid, i, through) in &refused {
            let class = self.world.class(*cid).clone();
            let mut names: Vec<String> = Vec::new();
            for c in through {
                let n = self.world.class(*c).name.clone();
                if !names.contains(&n) {
                    names.push(n);
                }
            }
            let names: Vec<String> = names.iter().map(|n| format!("`{n}`")).collect();
            let params: Vec<String> = class
                .type_params
                .iter()
                .map(|p| self.world.type_param_name(p.id))
                .collect();
            let head = format!("{}[{}]", class.name, params.join(", "));
            let (decl, span, file) = match *slot {
                Slot::Super(_) => (
                    format!(
                        "{head} < {}",
                        self.world.type_name(class.superclass.as_ref().unwrap())
                    ),
                    class.span,
                    class.file,
                ),
                Slot::Include(_, k) => (
                    format!(
                        "{head} includes {}",
                        self.world.type_name(&class.includes[k])
                    ),
                    class.span,
                    class.file,
                ),
                Slot::Ext(e, k) => {
                    // (In the extension's own names.)
                    let ext = &self.world.extensions[e as usize];
                    let own: Vec<String> = ext
                        .type_params
                        .iter()
                        .map(|p| self.world.type_param_name(p.id))
                        .collect();
                    (
                        format!(
                            "extension {}[{}] includes {}",
                            self.world.class(ext.target).name,
                            own.join(", "),
                            self.world.type_name(&ext.includes[k])
                        ),
                        ext.span,
                        ext.file,
                    )
                }
            };
            let param = match *slot {
                Slot::Ext(e, _) if self.world.extensions[e as usize].target == *cid => {
                    match self.world.extensions[e as usize].target_args.get(*i) {
                        Some(Type::Param(q)) => self.world.type_param_name(*q),
                        _ => self.world.type_param_name(class.type_params[*i].id),
                    }
                }
                _ => self.world.type_param_name(class.type_params[*i].id),
            };
            // (Whose parameter, when the refused slot is another's.)
            let owner = match *slot {
                Slot::Super(c) | Slot::Include(c, _) => c,
                Slot::Ext(e, _) => self.world.extensions[e as usize].target,
            };
            let of = if owner == *cid {
                String::new()
            } else {
                format!(" of `{}`", class.name)
            };
            self.file = file;
            self.error(
                format!("`{decl}`: expansive inheritance, `{param}`{of} grows through {}; subtyping would not terminate", names.join(" and ")),
                span,
            );
        }
        // Drop the refused parents (includes from the last, so that the
        // others keep their indices).
        let mut slots: Vec<Slot> = refused.into_iter().map(|r| r.0).collect();
        slots.sort_by(|a, b| b.cmp(a));
        for slot in slots {
            match slot {
                Slot::Super(c) => self.world.class_mut(c).superclass = None,
                Slot::Include(c, k) => {
                    self.world.class_mut(c).includes.remove(k);
                }
                Slot::Ext(e, k) => {
                    let ty = self.world.extensions[e as usize].includes.remove(k);
                    // (Nor checked later as an included module.)
                    if let Some(at) = self.ext_includes.iter().position(|x| x.0 == e && x.1 == ty) {
                        self.ext_includes.remove(at);
                    }
                }
            }
        }
    }

    fn same_signature(&self, a: &MethodInfo, b: &MethodInfo) -> bool {
        self.world.same_signature(a, b)
    }

    /// Two methods of one name and the same signature (`same_signature`)
    /// in one class, module or extension: a call could not tell them
    /// apart, so one is an error (a `def` beside an accessor `attr_*`
    /// makes, or two `def`s). Other parameters make an overload (docs/01
    /// §9).
    fn duplicate_errors(&self, ids: &[MethodId], errors: &mut Vec<Located>) {
        for (i, later) in ids.iter().enumerate() {
            let b = self.world.method(*later);
            // (Of the same side: an extension keeps its class methods and
            // instance methods in one table, a class in two, #590.)
            if let Some(earlier) = ids[..i].iter().find(|e| {
                let a = self.world.method(**e);
                a.singleton == b.singleton && self.same_signature(a, b)
            }) {
                // Reported at the one the user wrote (a data type's
                // generated methods are declared after its own).
                let a = self.world.method(*earlier);
                let (at, other) = if b.synth != Synth::None {
                    (a, b)
                } else {
                    (b, a)
                };
                errors.push((
                    format!("`{}` is already defined with the same parameters", b.name),
                    at.span,
                    at.file,
                    Some((
                        "the other definition is here".to_string(),
                        other.file,
                        other.span,
                    )),
                ));
            }
        }
    }

    /// Two top-level `def`s of one name and the same signature in files
    /// one file sees (its cog's, or a script's and what it requires,
    /// `World::function_scopes`): a call could not tell them apart.
    /// `names`: the files' names, by file index.
    pub fn check_function_duplicates(&mut self, names: &[String]) {
        let mains: HashMap<u32, ClassId> = self.units.iter().map(|u| (u.file, u.main)).collect();
        // Each distinct scope once (all a cog's files share one), its
        // `def`s gathered by name.
        let mut scopes: Vec<Vec<u32>> = self
            .world
            .function_scopes
            .values()
            .map(|s| {
                let mut s = s.clone();
                s.sort();
                s
            })
            .collect();
        scopes.sort();
        scopes.dedup();
        let mut seen: HashSet<(MethodId, MethodId)> = HashSet::default();
        let mut errors = Vec::new();
        for scope in scopes {
            let mut by_name: std::collections::BTreeMap<&str, Vec<MethodId>> = Default::default();
            for m in scope.iter().filter_map(|f| mains.get(f)) {
                for (name, ids) in &self.world.class(*m).methods {
                    by_name
                        .entry(name.as_str())
                        .or_default()
                        .extend(ids.iter().copied());
                }
            }
            for (name, mut ids) in by_name {
                ids.sort();
                for (k, p) in ids.iter().enumerate() {
                    for q in &ids[k + 1..] {
                        let (mp, mq) = (self.world.method(*p), self.world.method(*q));
                        // (Two of one file are `check_duplicate_methods`'.)
                        if mp.owner == mq.owner
                            || !seen.insert((*p, *q))
                            || !self.same_signature(mp, mq)
                        {
                            continue;
                        }
                        let other = names.get(mp.file as usize).cloned().unwrap_or_default();
                        errors.push((
                            format!("`{name}` is already defined with the same parameters in {other}: the top-level `def`s a file sees are one set"),
                            mq.span,
                            mq.file,
                            Some(("the other definition is here".to_string(), mp.file, mp.span)),
                        ));
                    }
                }
            }
        }
        self.report_at(errors);
    }

    fn check_duplicate_methods(&mut self, cid: ClassId) {
        let mut errors = Vec::new();
        let class = self.world.class(cid);
        for table in [&class.methods, &class.singleton_methods] {
            for ids in table.values() {
                self.duplicate_errors(ids, &mut errors);
            }
        }
        self.report_at(errors);
    }

    fn check_extensions_duplicates(&mut self) {
        let mut errors = Vec::new();
        for e in &self.world.extensions {
            for ids in e.methods.values() {
                self.duplicate_errors(ids, &mut errors);
            }
        }
        self.report_at(errors);
    }

    fn report_at(&mut self, errors: Vec<Located>) {
        for (msg, span, file, note) in errors {
            let saved = self.file;
            self.file = file;
            match note {
                Some(note) => self.error_noting(msg, span, note),
                None => self.error(msg, span),
            }
            self.file = saved;
        }
    }

    /// `check_override_returns` for the methods of extensions: one the
    /// runtime dispatches to in place of a module's method (the extension
    /// makes its target include the module, or is always active) takes
    /// what that method takes and returns what it returns (docs/01 §3).
    /// The abstract methods an extension implements are checked with the
    /// conformance (`check_conformance_of`).
    fn check_extensions_overrides(&mut self) {
        let mut pairs: Vec<(MethodId, MethodId, ClassId, Vec<Type>, Type)> = Vec::new();
        let mut left: Vec<(MethodId, MethodId, ClassId, Vec<Type>, Type, ExtensionId)> = Vec::new();
        for (ei, e) in self.world.extensions.iter().enumerate() {
            let dispatches = |owner: ClassId| {
                e.always_active
                    || e.includes.iter().any(|t| {
                        matches!(t, Type::Class(m, _)
                            if *m == owner || self.world.ancestor_ids(*m).contains(&owner))
                    })
            };
            let ancestors = self.extension_ancestors(e);
            for ids in e.methods.values() {
                for &mid in ids {
                    let m = self.world.method(mid);
                    if m.synth != Synth::None {
                        continue;
                    }
                    for (a, aargs) in &ancestors {
                        if *a == e.target || !dispatches(*a) {
                            continue;
                        }
                        let ac = self.world.class(*a);
                        let table = if m.singleton {
                            &ac.singleton_methods
                        } else {
                            &ac.methods
                        };
                        let Some(os) = table.get(&m.name) else {
                            continue;
                        };
                        for &o in os {
                            // For an abstract method, unless the target
                            // defines the name: R0's choice
                            // (`World::ext_choices`), made by type, when it
                            // is one of the extension's own methods; the
                            // extension's other methods of the name are then
                            // overloads, not implementations. Without one, a
                            // method of the extension of the name and side
                            // that takes the requirement's calls by shape
                            // (`takes_calls_by_shape`) could be taken for its
                            // implementation, so each is held to the
                            // requirement (rule (1''), #720). Otherwise, as
                            // for any, `find_override`'s.
                            let owned = self.world.class(e.target).methods.contains_key(&m.name);
                            let replaces = if self.world.method(o).is_abstract && !owned {
                                let ext = ei as ExtensionId;
                                let choice = self
                                    .world
                                    .ext_choices
                                    .iter()
                                    .find(|(x, q, _)| *x == ext && *q == o)
                                    .map(|c| c.2)
                                    .filter(|w| self.world.method(*w).extension == Some(ext));
                                // (A method that takes the requirement's place
                                // by type, R0's `takes`, takes its calls by
                                // shape too.)
                                debug_assert!(
                                    choice.is_none_or(|w| self.takes_calls_by_shape(w, o)),
                                    "R0's choice for an extension takes the requirement's calls by type but not by shape"
                                );
                                // (Not a method a missing requirement's error
                                // names as another overload, R0's on the
                                // instance side, `check_extension_class_side`'s
                                // on the class side, #751: its program is
                                // refused there.)
                                match choice {
                                    Some(w) => w == mid,
                                    None => {
                                        !self.r0_near.contains(&(ext, o, mid))
                                            && self.takes_calls_by_shape(mid, o)
                                    }
                                }
                            } else {
                                // (The one pairing rule, `World::replaces`, seen
                                // through the extension's view, not the
                                // override table, #716, #788: the table, which
                                // sees an extension's own method from its
                                // target since #788, agrees on every pair
                                // measured but one kind: an extension
                                // including a generic module with other
                                // arguments than the class's first
                                // conformance to it (`include M[Int]` in one
                                // module's extension of `C`, `include
                                // M[String]` in another's), where the rule
                                // sees `M[String]` through this extension's
                                // own include and the table `M` once, with
                                // the first arguments. Such a program is
                                // refused by the one-set-of-arguments rule;
                                // the rule is the stricter side, so it stays.
                                // #788's oracle, asked / true / differing:
                                // check-diff 84 / 83 / 0, the probes
                                // 228 / 225 / 1, fuzz seeds 1-8000
                                // 13754 / 11724 / 0, the quarz-cli binaries
                                // and quarz-types 283 / 278 / 0.)
                                self.world.method(mid).singleton == self.world.method(o).singleton
                                    && self.world.replaces(mid, o, *a, aargs)
                            };
                            // (On the class side, left to the named error,
                            // and checked as before if it is not given.)
                            let ext = ei as ExtensionId;
                            if replaces
                                && m.singleton
                                && self.world.method(o).is_abstract
                                && !owned
                                && self.class_near_misses(ext, o, aargs).contains(&mid)
                            {
                                left.push((
                                    mid,
                                    o,
                                    *a,
                                    aargs.clone(),
                                    Type::Class(e.target, e.target_args.clone()),
                                    ext,
                                ));
                                continue;
                            }
                            if replaces {
                                pairs.push((
                                    mid,
                                    o,
                                    *a,
                                    aargs.clone(),
                                    Type::Class(e.target, e.target_args.clone()),
                                ));
                            }
                        }
                    }
                }
            }
        }
        self.class_near_left.extend(left);
        for (mid, o, a, aargs, own) in pairs {
            self.check_implementation(mid, o, a, &aargs, own);
        }
        self.check_std_overrides_of_extension_modules();
    }

    /// An extension's view of its target's ancestors and of what it
    /// includes, with type arguments in the extension's own parameters.
    fn extension_ancestors(&self, e: &ExtensionInfo) -> Vec<(ClassId, Vec<Type>)> {
        let mut ancestors = self.world.ancestors(e.target, &e.target_args);
        for t in &e.includes {
            if let Type::Class(m, margs) = t {
                for anc in self.world.ancestors(*m, margs) {
                    if !ancestors.iter().any(|(c, _)| *c == anc.0) {
                        ancestors.push(anc);
                    }
                }
            }
        }
        ancestors
    }

    /// `check_override_pair` for `mid`, which the runtime runs in place of
    /// `o` (of the ancestor `a`, with `aargs`) for values of type `own`
    /// (`Self`), all in the type parameters `mid` is written in.
    fn check_implementation(
        &mut self,
        mid: MethodId,
        o: MethodId,
        a: ClassId,
        aargs: &[Type],
        own: Type,
    ) {
        if !self.override_pairs.insert((mid, o)) {
            return;
        }
        let mut subst = self.world.class_subst(a, aargs);
        subst.insert(SELF_PARAM, own.clone());
        // (The type parameters' mapping: `World::override_substs`.)
        let mut mine_subst = HashMap::default();
        mine_subst.insert(SELF_PARAM, own);
        self.check_override_pair(mid, o, &subst, &mine_subst, None);
    }

    /// `check_implementation` for `mid`, a method of `owner` seen from the
    /// class through `oargs` (its owner's arguments there).
    #[allow(clippy::too_many_arguments)]
    fn check_implementation_seen(
        &mut self,
        mid: MethodId,
        o: MethodId,
        a: ClassId,
        aargs: &[Type],
        own: Type,
        owner: ClassId,
        oargs: Option<Vec<Type>>,
    ) {
        // (Once per class: another class's check is not this one's, #688.)
        if let Type::Class(cid, _) = &own {
            if !self.frame_checked.insert((*cid, mid, o)) {
                return;
            }
        }
        self.override_pairs.insert((mid, o));
        let mine = match oargs {
            Some(args) => self.world.class_subst(owner, &args),
            None => HashMap::default(),
        };
        let (subst, mine_subst) = self.implementation_substs(a, aargs, own, mine);
        self.check_override_pair(mid, o, &subst, &mine_subst, None);
    }

    /// The substitutions `check_override_pair` compares implementation
    /// `mid` and the method `o` it stands in for with, for values of type
    /// `own` (`Self`): `o`'s owner `a` seen through `aargs`, `mid`'s own
    /// parameters through `mine` (its owner's arguments as the class has
    /// them); their type parameters are matched in order by
    /// `World::override_substs`, which `check_override_pair` asks.
    pub(crate) fn implementation_substs(
        &self,
        a: ClassId,
        aargs: &[Type],
        own: Type,
        mine: HashMap<TypeParamId, Type>,
    ) -> (HashMap<TypeParamId, Type>, HashMap<TypeParamId, Type>) {
        let mut subst = self.world.class_subst(a, aargs);
        subst.insert(SELF_PARAM, own.clone());
        // (Their type parameters as the implementation's, in order:
        // `World::override_substs`.)
        let mut mine_subst = mine;
        mine_subst.insert(SELF_PARAM, own);
        (subst, mine_subst)
    }

    /// The other half of `check_kept_block_pairs`' rule: an extension's
    /// own method is bound statically, never dispatched (docs/01 §7), so it
    /// is in no dispatch pair; found before its target's own where the
    /// extension is active, it may not keep a block the one it hides only
    /// yields to.
    fn check_extensions_kept_blocks(&mut self) {
        let mut errors = Vec::new();
        for e in &self.world.extensions {
            let ancestors = self.world.ancestor_ids(e.target);
            for ids in e.methods.values() {
                for mid in ids {
                    let m = self.world.method(*mid);
                    let Some((name, _)) = &m.block else { continue };
                    // (A constructor is never called through a parent's.)
                    if !m.may_keep_block()
                        || m.file == 0
                        || (m.name == "initialize" && !m.singleton)
                    {
                        continue;
                    }
                    let hidden = ancestors.iter().find_map(|a| {
                        self.world
                            .class(*a)
                            .methods
                            .get(&m.name)?
                            .iter()
                            .copied()
                            .find(|o| {
                                let o = self.world.method(*o);
                                o.singleton == m.singleton
                                    && arities_meet(&o.params, &m.params)
                                    && o.block.is_some()
                                    && !o.may_keep_block()
                            })
                    });
                    if let Some(o) = hidden {
                        let owner = self.world.class(self.world.method(o).owner).name.clone();
                        errors.push((
                            m.file,
                            format!(
                                "`{}` cannot keep its block (`&{name}`): `{owner}#{}`, which it hides, only yields to it (`&:`), and callers rely on that",
                                m.name, m.name
                            ),
                            m.span,
                        ));
                    }
                }
            }
        }
        for (file, msg, span) in errors {
            self.file = file;
            self.error(msg, span);
        }
    }

    /// An override returns what the method it overrides does (or a
    /// subtype): a caller typed by the parent, or a native calling `to_s`
    /// or `==` by name, relies on it. A method without a return type
    /// returns nil, so it overrides none that returns a value.
    /// #602: an include (the class's own, or an extension's) whose
    /// method would replace another, or be replaced, only for some of the
    /// type arguments the class (and the extension's bound) admits is an
    /// error at that include (`World::partial_replacements`): a class value
    /// carries no type arguments at run time, so the override table pairs
    /// methods for every instantiation or for none. A pair no include of
    /// the class brings, the class's own method against one a superclass
    /// brings (its own, or a module's it includes), is an error at that
    /// method's declaration, by the same test (#990). `elsewhere`: only
    /// the pairs an application's extension of another unit's class makes
    /// (#1914, judged at that extension, `check_extensions_elsewhere`);
    /// otherwise all but those, where `id` is another unit's.
    fn check_partial_includes(&mut self, id: ClassId, elsewhere: bool) {
        let other_unit = self.world.declaring_unit(self.world.class(id).file) != DeclaringUnit::App;
        let conf = if other_unit {
            self.world.conformances(id)
        } else {
            Vec::new()
        };
        let top = self.world.top_level_conformance_extensions();
        let pairs: Vec<_> = (self.world.partial_replacements(id).into_iter())
            .filter(|p| {
                let judged = other_unit
                    && match p.extension {
                        Some(e) => self.elsewhere_in(e, &top),
                        None => self.judged_by(&conf, &top, p.module, None).is_some(),
                    };
                judged == elsewhere
            })
            .collect();
        if pairs.is_empty() {
            return;
        }
        let shown = |w: &World, m: MethodId| {
            let mi = w.method(m);
            let sep = if mi.singleton { "." } else { "#" };
            format!("{}{sep}{}", w.class(mi.owner).name, w.method_signature(mi))
        };
        let instance = |w: &World, args: &[Type]| w.type_name(&Type::Class(id, args.to_vec()));
        let mut said: HashSet<(MethodId, MethodId)> = HashSet::default();
        for p in pairs {
            if !said.insert((p.by, p.replaced)) {
                continue;
            }
            // The include that brings the module (or a module including
            // it): the extension's the walk named; else the class's own;
            // else an extension of the class's (a top-level unconditional
            // one's modules are in the walk's own part).
            let brings = |m: &ClassId| self.world.class_is_a_at_run_time(*m, p.module);
            let of_extension = |want: &dyn Fn(ExtensionId) -> bool| {
                self.ext_includes.iter().find_map(|(x, ty, span, file)| {
                    (want(*x) && matches!(ty, Type::Class(m, _) if brings(m)))
                        .then(|| (ty.clone(), *span, *file))
                })
            };
            // (An application's extension of another unit's class: its own
            // `include`, as `World::include_sites` keeps it, #1914.)
            let judged_at = elsewhere
                .then(|| {
                    p.extension
                        .or_else(|| self.judged_by(&conf, &top, p.module, None))
                })
                .flatten();
            let site = match (judged_at, p.extension) {
                (Some(e), _) => {
                    (self.world.include_sites.iter()).find_map(|(at, m, span, file)| {
                        (*at == IncludeSite::Extension(e) && brings(m)).then(|| {
                            let args = (self.world.extensions[e as usize].includes.iter())
                                .find(|t| matches!(t, Type::Class(k, _) if k == m))
                                .cloned()
                                .unwrap_or(Type::Class(*m, Vec::new()));
                            (args, *span, *file)
                        })
                    })
                }
                (None, Some(e)) => of_extension(&|x| x == e),
                (None, None) => self
                    .class_includes
                    .get(&id)
                    .and_then(|v| {
                        v.iter()
                            .find(|(m, ..)| brings(m))
                            .map(|(_, ty, span, file)| (ty.clone(), *span, *file))
                    })
                    .or_else(|| of_extension(&|x| self.world.extensions[x as usize].target == id)),
            };
            // (The class's own method against what an extension of another
            // class brings, a superclass's: the method is what this class
            // can change, so the error is there, as for #990's.)
            let elsewhere = p
                .extension
                .is_some_and(|e| self.world.extensions[e as usize].target != id)
                && self.world.method(p.by).owner == id;
            // (No include of the class's own brings it: the class's own
            // method against a method a superclass brings, its own or a
            // module's it includes, reported at the method, #990.)
            if site.is_none() {
                debug_assert!(
                    self.world.class(id).superclass.as_ref().is_some_and(|s| matches!(
                        s, Type::Class(sup, _) if self.world.class_is_a_at_run_time(*sup, p.module)
                    )) && self.world.method(p.by).owner == id,
                    "a partial pair no include of the class brings is its own method's against a superclass's"
                );
            }
            let w = &self.world;
            let (span, file) = match &site {
                Some((_, span, file)) if !elsewhere => (*span, *file),
                _ => {
                    let m = w.method(p.by);
                    (m.span, m.file)
                }
            };
            let include = site
                .as_ref()
                .map(|(ty, ..)| format!("include {}", w.type_name(ty)))
                .unwrap_or_default();
            // (`extension Box[T <: Int]`, as it is written.)
            let header = p.extension.map(|e| {
                let ext = &w.extensions[e as usize];
                let tps: Vec<String> = ext
                    .type_params
                    .iter()
                    .map(|tp| {
                        let bounds: Vec<String> =
                            tp.bounds.iter().map(|b| w.type_name(b)).collect();
                        if bounds.is_empty() {
                            tp.name.clone()
                        } else {
                            format!("{} <: {}", tp.name, bounds.join(" & "))
                        }
                    })
                    .collect();
                if tps.is_empty() {
                    format!("extension {}", w.class(ext.target).name)
                } else {
                    format!("extension {}[{}]", w.class(ext.target).name, tps.join(", "))
                }
            });
            let (by, replaced) = (shown(w, p.by), shown(w, p.replaced));
            let class = &w.class(id).name;
            // (What makes the pair: the include, or the class's method.)
            let lead = match (&site, &header) {
                (None, _) => format!("`{by}` replaces `{replaced}`, which `{class}` inherits,"),
                (Some(_), Some(h)) if elsewhere => format!(
                    "`{by}` replaces `{replaced}`, which `{class}` inherits through `{h}`'s `{include}`,"
                ),
                (Some(_), Some(h)) => {
                    format!("`{h}`'s `{include}` makes `{by}` replace `{replaced}`")
                }
                (Some(_), None) => format!("`{include}` makes `{by}` replace `{replaced}`"),
            };
            // (#1445, decided 2026-12-09, option (3): the same parameters
            // once renamed in order, another number of own type
            // parameters, and no pair.)
            // (#1445, decided 2026-12-09, (C): another number of own type
            // parameters, no pair, and `by` takes every call of `replaced`
            // for some arguments of its own.)
            if let Some((sigma, sure)) = &p.other_count {
                // (With its own type parameters: they are what differs.)
                let shown = |w: &World, m: MethodId| {
                    let mi = w.method(m);
                    let sep = if mi.singleton { "." } else { "#" };
                    let sig = w.method_signature(mi);
                    let tps: Vec<&str> = mi.type_params.iter().map(|tp| tp.name.as_str()).collect();
                    let sig = match sig.strip_prefix(mi.name.as_str()) {
                        Some(rest) if !tps.is_empty() => {
                            format!("{}[{}]{rest}", mi.name, tps.join(", "))
                        }
                        _ => sig,
                    };
                    format!("{}{sep}{sig}", w.class(mi.owner).name)
                };
                let short = |w: &World, m: MethodId| {
                    let mi = w.method(m);
                    let sep = if mi.singleton { "." } else { "#" };
                    format!("{}{sep}{}", w.class(mi.owner).name, mi.name)
                };
                let (bi, ri) = (w.method(p.by), w.method(p.replaced));
                let with = if sigma.is_empty() {
                    String::new()
                } else {
                    let names: Vec<String> = sigma
                        .iter()
                        .map(|(name, t)| format!("{name} = {}", w.type_name(t)))
                        .collect();
                    format!(" (with {})", names.join(", "))
                };
                // (Unsure: the solver did not establish it, and refuses.)
                let (takes, cannot) = if *sure {
                    ("takes", "")
                } else {
                    ("may take", " (this check cannot tell otherwise)")
                };
                let (by, replaced) = (shown(w, p.by), shown(w, p.replaced));
                let lead = match (&site, &header) {
                    (None, _) => format!(
                        "`{by}` {takes} every call of `{replaced}`, which `{class}` inherits{with}{cannot},"
                    ),
                    (Some(_), Some(h)) if elsewhere => format!(
                        "`{by}` {takes} every call of `{replaced}`, which `{class}` inherits through `{h}`'s `{include}`{with}{cannot},"
                    ),
                    (Some(_), header) => {
                        let (brought, other) = if w.method(p.by).owner == id {
                            (p.replaced, p.by)
                        } else {
                            (p.by, p.replaced)
                        };
                        let what = match header {
                            Some(h) => format!("`{h}`'s `{include}`"),
                            None => format!("`{include}`"),
                        };
                        format!(
                            "{what} brings `{}` beside `{}`, and `{}` {takes} every call of `{}`{with}{cannot},",
                            shown(w, brought),
                            shown(w, other),
                            short(w, p.by),
                            short(w, p.replaced),
                        )
                    }
                };
                let message = format!(
                    "{lead} but has another number of type parameters ({}, where it has {}), so it does not override it: a call on a `{class}` would run one or the other by the type it is called through. Give them as many type parameters, or one of them another name",
                    bi.type_params.len(),
                    ri.type_params.len(),
                );
                self.diagnostics
                    .push((file, Diagnostic::error(message, span)));
                continue;
            }
            let params: Vec<String> = w
                .class(id)
                .type_params
                .iter()
                .map(|tp| format!("`{}`", tp.name))
                .collect();
            let advice = format!(
                "give one of them another name, or parameters that do not depend on {}",
                params.join(", ")
            );
            let message = match (&p.replaces_for, &p.not_for, p.extension) {
                (Some(yes), Some(no), _) => format!(
                    "{lead} only for some type arguments of `{class}`: for `{}` it replaces it, for `{}` it does not. A method replaces another for every type argument or for none (a class value carries none at run time): {advice}",
                    instance(w, yes),
                    instance(w, no),
                ),
                // (It may hold for every argument the bound admits: an
                // override the table cannot pair under a bound yet, #556.)
                (Some(yes), None, Some(_)) => format!(
                    "under `{}`, `{by}` replaces `{replaced}` for the type arguments the extension's bound admits (for `{}`, for one), a pair of methods the override table cannot make: {advice}",
                    header.as_deref().unwrap_or_default(),
                    instance(w, yes),
                ),
                (Some(yes), None, None) => format!(
                    "{lead} only for some type arguments of `{class}`: for `{}` it replaces it, not for every one. A method replaces another for every type argument or for none (a class value carries none at run time): {advice}",
                    instance(w, yes),
                ),
                _ => format!(
                    "{lead} for some type arguments of `{class}` but perhaps not for all (their parameters' types depend on {} in a way this check does not decide). A method replaces another for every type argument or for none (a class value carries none at run time): {advice}",
                    params.join(", ")
                ),
            };
            self.diagnostics
                .push((file, Diagnostic::error(message, span)));
        }
    }

    /// The word `override` on class `id`'s own methods (docs/01 §3,
    /// #552), and a program's method replacing a standard library `__`
    /// method (#1224's rule, #1245). Which method replaces which is the
    /// override table's (`World::overrides`); the word changes nothing
    /// but these diagnostics.
    fn check_override_words(&mut self, id: ClassId) {
        let class = self.world.class(id);
        let class_kind = class.kind;
        let main = class_kind == ClassKind::Main;
        let mut own: Vec<MethodId> = class
            .methods
            .values()
            .chain(class.singleton_methods.values())
            .flatten()
            .copied()
            .filter(|&m| self.world.method(m).owner == id)
            .collect();
        own.sort_by_key(|&m| {
            let mi = self.world.method(m);
            (mi.file, mi.span.start)
        });
        own.dedup();
        // (Judged again now: what the statements generated since may be
        // what a word replaces, `World::override_word_errors`.)
        for m in &own {
            self.world.override_word_errors.remove(m);
        }
        let mut declared: Option<Vec<ClassId>> = None;
        let mut class_object: Option<Vec<ClassId>> = None;
        self.own_overrides.clear();
        for m in own {
            let mi = self.world.method(m);
            let (file, span) = (mi.file, mi.span);
            // A method the standard library generates into a program's
            // class (`CommandLine`'s `__spec`, from the program's `flag`
            // statement) is the library's own code: judged by the file its
            // `def_method` block is written in.
            let from = mi.generated.as_ref().map_or(mi.file, |g| {
                g.written_at.map_or(g.by.0, |(_, file, _)| file)
            });
            // Only three kinds of method can draw a diagnostic here: one
            // that says `override`, an accessor, and a `__` method outside
            // the standard library (whose replacement of a library `__`
            // method is refused). Every other one asks the relation for
            // nothing: this runs for every class of every check, the
            // prelude's included, and asking per method made each check
            // several times dearer in a debug build (#1251's CI).
            let accessor = matches!(mi.synth, Synth::FieldGet(_) | Synth::FieldSet(_));
            let std_from = from == 0 || self.world.std_files.contains(&from);
            // The standard library's own words (the prelude and the std
            // modules say `override` some 160 times) are not validated on
            // every check, which checks the prelude each time: once, by
            // `diagnostics.rs`'s `the_standard_librarys_override_words_are_valid`
            // with `QUARZ_CHECK_STD_WORDS=1` (#552).
            let word = mi.is_override && (!std_from || check_std_words());
            // The requirement (#552): a written method outside the
            // standard library that replaces a body says `override`.
            // (Generated methods are judged at their statement,
            // `generated_override`; accessors below.)
            let required = !main
                && !mi.is_override
                && mi.synth == Synth::None
                && mi.generated.is_none()
                && mi.extension.is_none()
                && mi.name != "initialize"
                && (!std_from || check_std_words());
            if !(word || accessor || required || (mi.name.starts_with("__") && !std_from)) {
                continue;
            }
            // An accessor or a method that does not say `override` can
            // replace a body only if a declared ancestor has a method of
            // its name (on the class side, a class method of one, or a
            // method of the class object's classes, `Type` and `Object`):
            // looked up by name in resolutions computed once per class,
            // before the relation is asked.
            if (accessor || required) && !mi.is_override {
                let ancestors = declared.get_or_insert_with(|| {
                    self.world
                        .ancestors_with_no_extensions(id)
                        .into_iter()
                        .map(|(c, _)| c)
                        .filter(|&c| c != id)
                        .collect::<Vec<ClassId>>()
                });
                let singleton = mi.singleton;
                let name = &self.world.method(m).name;
                let named = if singleton {
                    ancestors
                        .iter()
                        .any(|&c| self.world.class(c).singleton_methods.contains_key(name))
                        || class_object
                            .get_or_insert_with(|| {
                                self.world
                                    .ancestors_with_no_extensions(self.world.builtin.meta_classdef)
                                    .into_iter()
                                    .map(|(c, _)| c)
                                    .collect::<Vec<ClassId>>()
                            })
                            .iter()
                            .any(|&c| self.world.class(c).methods.contains_key(name))
                } else {
                    ancestors
                        .iter()
                        .any(|&c| self.world.class(c).methods.contains_key(name))
                        // (A module's instance method stands before
                        // `Object`'s in every includer: `object_overrides`,
                        // #1533.)
                        || (class_kind == ClassKind::Module
                            && (self.world.class(self.world.builtin.object).methods)
                                .contains_key(name))
                };
                if !named {
                    continue;
                }
            }
            let mi = self.world.method(m);
            // (The relation asked once for the method, and kept for
            // `check_override_returns`: `own_overrides`.)
            let entries = if main {
                Vec::new()
            } else {
                // (With the `Object` methods a module's method replaces in
                // every includer, which the word answers for too, #1533.)
                let mut entries = self.world.overrides(m);
                entries.extend(self.world.object_overrides(m));
                self.own_overrides.insert(m, entries.clone());
                entries
            };
            // (The entries that dispatch: an extension's own method is
            // none, `World::dispatched_overrides`.)
            let replaced = self.world.dispatched_of(entries);
            if let Some(&o) = replaced.iter().find(|&&o| self.world.std_private(o, from)) {
                let side = if mi.singleton { "." } else { "#" };
                let oi = self.world.method(o);
                let oside = if oi.singleton { "." } else { "#" };
                let message = format!(
                    "`{}{side}{}` replaces `{}{oside}{}`, the standard library's own: its `__` methods are not for programs",
                    self.world.class(id).name,
                    mi.name,
                    self.world.class(oi.owner).name,
                    oi.name
                );
                self.diagnostics
                    .push((file, Diagnostic::error(message, span)));
                continue;
            }
            // An accessor replaces no method with a body (#552): write the
            // method instead. (One implementing only abstract declarations
            // is the ordinary way.)
            if let Synth::FieldGet(f) | Synth::FieldSet(f) = &mi.synth {
                let bodies = self.world.replaced_bodies_of(m, replaced.clone());
                if let Some(&o) = bodies.first() {
                    let oi = self.world.method(o);
                    let replaced = format!(
                        "`{}{}{}`",
                        self.world.class(oi.owner).name,
                        if oi.singleton { "." } else { "#" },
                        oi.name
                    );
                    let writer = matches!(mi.synth, Synth::FieldSet(_));
                    let what = if self.world.generated_by(m).is_some() {
                        format!(
                            "the {} of `def_field(:{f})`",
                            if writer { "writer" } else { "reader" }
                        )
                    } else if matches!(class_kind, ClassKind::Data | ClassKind::Variant) {
                        format!("the field `{f}` of `{}`", self.world.class(id).name)
                    } else if writer {
                        format!("`attr_writer :{f}`")
                    } else {
                        format!("`attr_reader :{f}`")
                    };
                    let advice = if matches!(class_kind, ClassKind::Data | ClassKind::Variant) {
                        format!(
                            "name the field otherwise, or write `override def {}`",
                            mi.name
                        )
                    } else {
                        format!("write `override def {}` (docs/01 §3)", mi.name)
                    };
                    let message = format!(
                        "{what} would replace {replaced}, which has a body: an accessor replaces no method; {advice}"
                    );
                    self.diagnostics
                        .push((file, Diagnostic::error(message, span)));
                }
                continue;
            }
            if required {
                let bodies = self.world.replaced_bodies_of(m, replaced.clone());
                if !bodies.is_empty() {
                    let shown = |o: MethodId| {
                        let oi = self.world.method(o);
                        format!(
                            "`{}{}{}`",
                            self.world.class(oi.owner).name,
                            if oi.singleton { "." } else { "#" },
                            oi.name
                        )
                    };
                    let list: Vec<String> = bodies.iter().map(|&o| shown(o)).collect();
                    let (them, have) = if list.len() == 1 {
                        (list[0].clone(), "has")
                    } else {
                        (
                            format!(
                                "{} and {}",
                                list[..list.len() - 1].join(", "),
                                list[list.len() - 1]
                            ),
                            "have",
                        )
                    };
                    let message = format!(
                        "`{}{}{}` replaces {them}, which {have} a body: write `override def` (docs/01 §3)",
                        self.world.class(id).name,
                        if mi.singleton { "." } else { "#" },
                        mi.name
                    );
                    self.diagnostics
                        .push((file, Diagnostic::error(message, span)));
                }
                continue;
            }
            // (A generated method's `override: true` was checked at its
            // statement, `generated_override`.)
            if !word || mi.generated.is_some() {
                continue;
            }
            let mut replaces_nothing = false;
            let message = if main {
                format!(
                    "{}: a top-level `def` is a function, which replaces nothing (docs/01 §1)",
                    self.world.shown_override_def(m)
                )
            } else if mi.name == "initialize" {
                "`initialize` takes no `override`: an `initialize` is no override of an inherited one (docs/14 §5)".to_string()
            } else if mi.extension.is_some() {
                // (Reported with the other extensions' methods,
                // `check_extensions_override_words`.)
                continue;
            } else if !replaced.is_empty() && !self.world.declaration_word_overrides(m).is_empty() {
                // (Something to replace in both views, #1873.)
                continue;
            } else {
                replaces_nothing = true;
                self.world.replaces_nothing_message(m)
            };
            // ("Replaces nothing" waits for the statements, #1257: a
            // method one generates later may be what it replaces.)
            let error = if replaces_nothing {
                self.world.replaces_nothing_error(m, span)
            } else {
                Diagnostic::error(message, span)
            };
            if (replaced.is_empty() || replaces_nothing)
                && !main
                && mi.name != "initialize"
                && self.world.defer_override_words
            {
                self.world.override_word_errors.insert(m, (file, error));
                continue;
            }
            self.diagnostics.push((file, error));
        }
    }

    /// `World::overrides(m)`, from `own_overrides` when
    /// `check_override_words` asked it for this class already.
    fn overrides_of(&self, m: MethodId) -> std::borrow::Cow<'_, [MethodId]> {
        match self.own_overrides.get(&m) {
            Some(v) => std::borrow::Cow::Borrowed(v.as_slice()),
            None => std::borrow::Cow::Owned(self.world.overrides(m)),
        }
    }

    fn check_override_returns(&mut self, id: ClassId) {
        self.check_override_words(id);
        let class = self.world.class(id);
        // A file's top-level `def`s are functions: they override nothing
        // (docs/01 §1). One an `Object` method (or an active `extension
        // Object`'s) hides from an implicit call (`World::hides`: of its
        // signature, taking every call it takes, #1653) is reached as
        // `::name` only: said so.
        if class.kind == ClassKind::Main {
            let object = Type::class(self.world.builtin.object);
            let mut warnings = Vec::new();
            for (name, ids) in &class.methods {
                let inherited = self.world.lookup_methods(&object, name);
                for id in ids {
                    let m = self.world.method(*id);
                    if let Some((o, _)) = inherited
                        .iter()
                        .find(|(o, _)| self.world.hides(self.world.method(*o), m))
                    {
                        let owner = self.world.class(self.world.method(*o).owner).name.clone();
                        warnings.push((
                            m.file,
                            Diagnostic::warning(
                                format!("`{name}` is a method of every object (`{owner}#{name}`), which a call without a receiver finds first outside a function: call this `def` as `::{name}`"),
                                m.span,
                            ),
                        ));
                    }
                }
            }
            self.diagnostics.extend(warnings);
            return;
        }
        // (The class-relative part of the override table, once: #536.)
        let include_pairs: Vec<(MethodId, MethodId)> = self
            .world
            .include_overrides_checked(id, Side::Instance)
            .into_iter()
            .chain(self.world.include_overrides_checked(id, Side::Class))
            .map(|e| (e.by, e.overridden))
            .collect();
        let args: Vec<Type> = class
            .type_params
            .iter()
            .map(|p| Type::Param(p.id))
            .collect();
        let own = Type::Class(id, args.clone());
        // (With the conditional extensions' modules, their bounds assumed:
        // the class's own methods override theirs, docs/01 §7.)
        let ancestors: Vec<(ClassId, Vec<Type>)> = self.world.own_ancestors(id);
        // (The class side's methods are checked over the same ancestors,
        // every extension's modules: a module's class method reaches a
        // subclass through the witness record wherever its extension is,
        // scoped and conditional ones included, #681.)
        let class_side: Vec<ClassId> = ancestors.iter().map(|(c, _)| *c).collect();
        // What the superclass brings, it checked itself.
        let inherited: HashSet<ClassId> = match &class.superclass {
            Some(Type::Class(sup, _)) => self.world.ancestor_ids(*sup).into_iter().collect(),
            _ => HashSet::default(),
        };
        // The class's own methods, and those of the modules it includes
        // itself, which override its superclass's here (each module
        // checks its own ancestors).
        // (A module overrides the class's or its ancestors' methods only
        // from its own includes or a top-level unconditional extension,
        // docs/01 §7.)
        let overriding = self.world.overriding_modules(id);
        for (pos, (x, xargs)) in ancestors.iter().enumerate() {
            let x = *x;
            if x != id
                && (self.world.class(x).kind != ClassKind::Module
                    || inherited.contains(&x)
                    || !overriding.contains(&x))
            {
                continue;
            }
            let x_own: HashSet<ClassId> = if x == id {
                HashSet::default()
            } else {
                self.world.ancestor_ids(x).into_iter().collect()
            };
            let mut x_subst = self.world.class_subst(x, xargs);
            x_subst.insert(SELF_PARAM, own.clone());
            let xc = self.world.class(x);
            let mine: Vec<MethodId> = xc
                .methods
                .values()
                .chain(xc.singleton_methods.values())
                .flatten()
                .copied()
                .collect();
            for mid in mine {
                let m = self.world.method(mid).clone();
                // (An included module's abstract method never runs in place
                // of the superclass's: the runtime goes on to it, which
                // implements it, `check_implementation_seen`.)
                // (A synthesized method, `attr_reader`'s or a `data`
                // type's, is paired and checked as a written one, #532:
                // the runtime dispatches to it alike; not a constructor.)
                if m.owner != x
                    || m.synth == Synth::DataInit
                    || (!m.singleton && (m.name == "initialize" || m.name == "deinitialize"))
                    || (m.is_abstract && x != id)
                {
                    continue;
                }
                for (a, aargs) in &ancestors[pos + 1..] {
                    if x_own.contains(a) || *a == x {
                        continue;
                    }
                    // (A class method takes the place of a module's only
                    // where the class includes the module itself: an
                    // extension's include brings no class methods, #494.)
                    if m.singleton && !class_side.contains(a) {
                        continue;
                    }
                    let ac = self.world.class(*a);
                    let table = if m.singleton {
                        &ac.singleton_methods
                    } else {
                        &ac.methods
                    };
                    let Some(ids) = table.get(&m.name).cloned() else {
                        continue;
                    };
                    for o in ids {
                        // (The override table, #536: the class's own
                        // method's entry; a module's, its entry or this
                        // class's module-over-ancestor pairs.)
                        let replaces = if x == id {
                            self.world.method(mid).singleton == self.world.method(o).singleton
                                && self.overrides_of(mid).contains(&o)
                        } else {
                            self.world.method(mid).singleton == self.world.method(o).singleton
                                && (self.overrides_of(mid).contains(&o)
                                    || include_pairs.contains(&(mid, o)))
                        };
                        if !replaces {
                            continue;
                        }
                        // (A prelude method over a program's module, which
                        // an extension makes the prelude class include: the
                        // pair is checked and reported at the extension,
                        // `check_std_overrides_of_extension_modules`.)
                        if m.file == 0 && self.world.method(o).file != 0 {
                            continue;
                        }
                        // (A module's class method that a class method of
                        // the class itself hides runs in place of none.)
                        if x != id && m.singleton {
                            let hidden = self
                                .world
                                .class(id)
                                .singleton_methods
                                .get(&m.name)
                                .is_some_and(|ids| {
                                    ids.iter().any(|&k| {
                                        self.world.method(k).owner == id
                                            && self.world.overrides(k).contains(&o)
                                    })
                                });
                            if hidden {
                                continue;
                            }
                        }
                        let mut subst = self.world.class_subst(*a, aargs);
                        subst.insert(SELF_PARAM, own.clone());
                        let mine_subst = x_subst.clone();
                        let m = self.world.method(mid);
                        // (Its type parameters as the override's, in order:
                        // `World::override_substs`.)
                        // (One error for each pair a module brings, naming
                        // the class that includes it.)
                        // (A class's own method against an included
                        // module's class method is checked again where the
                        // module's requirements are, `check_implementation`:
                        // once.)
                        // (A pair an application's extension of another
                        // unit's class makes is judged at that extension,
                        // #1914.)
                        if x != id && self.judged_at_extension(id, x, o).is_some() {
                            continue;
                        }
                        let within = if x == id {
                            if m.singleton && !self.override_pairs.insert((mid, o)) {
                                continue;
                            }
                            None
                        } else if self.override_pairs.contains(&(mid, o)) {
                            continue;
                        } else {
                            Some(self.world.class(id).name.clone())
                        };
                        // (A failing pair is reported once: at the module
                        // itself, or at the first includer.)
                        if !self.check_override_pair_made(
                            id,
                            mid,
                            o,
                            x,
                            &subst,
                            &mine_subst,
                            within,
                        ) {
                            self.override_pairs.insert((mid, o));
                            self.refused_pairs.insert((mid, o));
                            break;
                        }
                    }
                }
            }
        }
    }

    /// A std (prelude) class's own method overrides the method of a module
    /// an extension of it or of an ancestor includes, as a program class's
    /// does (docs/01 §7, (g)); `check_override_returns` leaves a prelude
    /// method over a program's module to this check, which reports it at the
    /// extension: `hash -> String` in a module `extension Object` includes
    /// is an error, `Int#hash` returning Int (#536).
    fn check_std_overrides_of_extension_modules(&mut self) {
        // (The std method, the module's, the std class, the extension's
        // span and file, and the pair's substitutions when the table gave
        // them: (the module method's, the std method's).)
        #[allow(clippy::type_complexity)]
        let mut todo: Vec<(
            MethodId,
            MethodId,
            ClassId,
            Span,
            u32,
            Option<(HashMap<TypeParamId, Type>, HashMap<TypeParamId, Type>)>,
        )> = Vec::new();
        for e in &self.world.extensions {
            if e.always_active || e.includes.is_empty() {
                continue;
            }
            // The modules it brings, with what they include, each with its
            // arguments as the extension includes it (`OM[Int]`).
            let mut modules: Vec<ClassId> = Vec::new();
            let mut module_args: HashMap<ClassId, Vec<Type>> = HashMap::default();
            for t in &e.includes {
                if let Type::Class(m, margs) = t {
                    for (a, aargs) in self.world.ancestors(*m, margs) {
                        module_args.entry(a).or_insert(aargs);
                    }
                    for a in std::iter::once(*m).chain(self.world.ancestor_ids(*m)) {
                        // (The program's modules: the prelude's are
                        // consistent with its classes by construction.)
                        if self.world.class(a).kind == ClassKind::Module
                            && self.world.class(a).file != 0
                            && !modules.contains(&a)
                        {
                            modules.push(a);
                        }
                    }
                }
            }
            let names: HashSet<&str> = modules
                .iter()
                .flat_map(|m| self.world.class(*m).methods.keys().map(|n| n.as_str()))
                .collect();
            // A class object is an `Object` too, and whatever else `Type`
            // is (its superclasses; a module target includes nothing, rule
            // B): where class objects conform to the target, every std class's class methods come over the
            // module's (`Time.now`, `Random.new_seed`), whether or not the
            // class's instances conform.
            let objects = e.target == self.world.builtin.object
                || self.world.class_is_a(self.world.builtin.class_, e.target);
            for c in &self.world.classes {
                if c.file != 0 || c.kind == ClassKind::Module {
                    continue;
                }
                let instances = c.id == e.target || self.world.class_is_a(c.id, e.target);
                if !instances && !objects {
                    continue;
                }
                for (name, ids) in &c.methods {
                    if !instances || !names.contains(name.as_str()) {
                        continue;
                    }
                    for &pm in ids {
                        if self.world.method(pm).owner != c.id {
                            continue;
                        }
                        for o in self.world.overrides(pm) {
                            if modules.contains(&self.world.method(o).owner) {
                                todo.push((pm, o, c.id, e.span, e.file, None));
                            }
                        }
                    }
                }
                // What its std includes bring over the module's methods, and
                // what implements the module's abstract ones further up
                // (`Enumerable#first` in `Set`, `Object#hash` for `Int`):
                // the class-relative part of the table.
                let includes = if instances {
                    self.world.include_overrides_checked(c.id, Side::Instance)
                } else {
                    Vec::new()
                };
                for ie in includes {
                    if modules.contains(&self.world.method(ie.overridden).owner)
                        && self.world.method(ie.by).file == 0
                    {
                        todo.push((
                            ie.by,
                            ie.overridden,
                            c.id,
                            e.span,
                            e.file,
                            Some((ie.overridden_subst, ie.by_subst)),
                        ));
                    }
                }
                if objects {
                    for (name, ids) in &c.singleton_methods {
                        if !names.contains(name.as_str()) {
                            continue;
                        }
                        for &sm in ids {
                            if self.world.method(sm).owner != c.id {
                                continue;
                            }
                            // (By the one rule, `World::replaces`: the
                            // module's method seen on the class object, with
                            // the module's arguments, #563.)
                            for m in &modules {
                                let margs = module_args.get(m).cloned().unwrap_or_default();
                                for &o in
                                    self.world.class(*m).methods.get(name).into_iter().flatten()
                                {
                                    if self.world.method(o).owner == *m
                                        && self.world.replaces(sm, o, *m, &margs)
                                    {
                                        todo.push((sm, o, c.id, e.span, e.file, None));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        // (Each module method reported once: at the first std class whose
        // own method fails it.)
        let mut failed: HashSet<MethodId> = HashSet::default();
        let saved_file = self.file;
        for (pm, o, cid, span, file, given) in todo {
            if failed.contains(&o) || !self.override_pairs.insert((pm, o)) {
                continue;
            }
            let own_args: Vec<Type> = self
                .world
                .class(cid)
                .type_params
                .iter()
                .map(|p| Type::Param(p.id))
                .collect();
            let own = Type::Class(cid, own_args.clone());
            let module = self.world.method(o).owner;
            let margs = self
                .world
                .own_ancestors(cid)
                .into_iter()
                .find(|(a, _)| *a == module)
                .map(|(_, args)| args)
                .unwrap_or_default();
            let (mut subst, mut mine_subst) = match given {
                Some((os, ms)) => (os, ms),
                None => (
                    self.world.class_subst(module, &margs),
                    self.world.class_subst(cid, &own_args),
                ),
            };
            subst.insert(SELF_PARAM, own.clone());
            mine_subst.insert(SELF_PARAM, own);
            let saved = (self.override_span, self.override_span_always);
            // (Reported at the extension, in its own file.)
            self.file = file;
            self.override_span = Some(span);
            self.override_span_always = true;
            self.override_as_std = true;
            let within = Some(self.world.class(cid).name.clone());
            if !self.check_override_pair(pm, o, &subst, &mine_subst, within) {
                failed.insert(o);
            }
            (self.override_span, self.override_span_always) = saved;
            self.override_as_std = false;
        }
        self.file = saved_file;
    }

    /// What a `native class` may be (#677, docs/15): declared in a cog
    /// that brings native code, with no type parameter, no superclass but
    /// `Object`, no field, no `initialize` and no `deinitialize` (its state
    /// is its native data, made by the cog's natives and ended by the cog's
    /// drop); and no class
    /// is a subclass of one. (`new` on it is refused where it is called,
    /// `check_constructor`.)
    fn check_native_class(&mut self, id: ClassId) {
        let class = self.world.class(id).clone();
        if let Some(Type::Class(s, _)) = &class.superclass {
            if self.world.class(*s).is_native {
                self.error(
                    format!(
                        "`{}` cannot be a subclass of `{}`: a native class has no subclasses (its objects' data is its own Rust type, docs/15)",
                        class.name,
                        self.world.class(*s).name
                    ),
                    class.span,
                );
            }
        }
        if !class.is_native {
            return;
        }
        let refuse = |this: &mut Self, why: &str| {
            this.error(
                format!("native class `{}` {why} (docs/15)", class.name),
                class.span,
            )
        };
        if self.world.native_cog(class.file).is_none() {
            refuse(
                self,
                "is in no cog that brings native code: `native class` is for a cog whose Cog.toml declares `[native]`",
            );
        }
        if !class.type_params.is_empty() {
            refuse(self, "has type parameters: its objects' data is one Rust type, and a class value carries no type arguments at run time");
        }
        let object = self.world.builtin.object;
        if matches!(&class.superclass, Some(Type::Class(s, _)) if *s != object) {
            refuse(self, "has a superclass: it is a subclass of `Object` only (another's fields and `initialize` would be unset)");
        }
        if !class.fields.is_empty() {
            refuse(self, "declares fields: its state is its native data");
        }
        if class.methods.contains_key("initialize") {
            refuse(
                self,
                "declares `initialize`: its objects are made by its cog's native methods",
            );
        }
        if class.methods.contains_key("deinitialize") {
            refuse(
                self,
                "declares `deinitialize`: its data's end is its cog's drop of it",
            );
        }
    }

    /// A class method of the name and signature of a `Type[Self]` method
    /// (`name`, `<=`, `to_s`, ...) replaces it on the class's value, where
    /// a call through `k: Type` reaches it: an override, checked as one
    /// (docs/01 §9).
    fn check_class_side_overrides(&mut self, id: ClassId) {
        let class = self.world.class(id);
        if matches!(class.kind, ClassKind::Main) {
            return;
        }
        let args: Vec<Type> = class
            .type_params
            .iter()
            .map(|p| Type::Param(p.id))
            .collect();
        let own = Type::Class(id, args.clone());
        // (The classes of class objects whose methods a class method may
        // replace, with the class as their argument: `Type[C]`,
        // `Meta::ClassDef[C]`, not `Cog`, `World::replaceable_type_classes`;
        // `Type` first, so a method found through it is checked with
        // `Type[C]` as `Self`'s side.)
        if self.type_classes.is_none() {
            let ks: Vec<(ClassId, bool)> = self
                .world
                .replaceable_type_classes()
                .into_iter()
                .map(|k| (k, self.world.class(k).type_params.len() == 1))
                .collect();
            self.type_classes = Some(ks);
        }
        let ons: Vec<Type> = self
            .type_classes
            .as_ref()
            .unwrap()
            .iter()
            .map(|(k, takes)| {
                Type::Class(
                    *k,
                    if *takes {
                        vec![own.clone()]
                    } else {
                        Vec::new()
                    },
                )
            })
            .collect();
        // Its own class methods, then those of the modules it includes
        // (a call on the class object reaches those too, by
        // `World::class_method_target`'s rows), each module's reported
        // once, naming the class.
        let mut mine: Vec<(MethodId, Option<String>)> = class
            .singleton_methods
            .values()
            .flatten()
            .filter(|m| self.world.method(**m).owner == id)
            .map(|m| (*m, None))
            .collect();
        // (The modules on its class side's dispatch order: its own
        // includes' and the top-level unconditional extensions' modules,
        // whose class methods may take a superclass's place, #681; a
        // scoped or conditional extension's put none there.)
        // (Each module class method's include as written in this class,
        // `M[Object]`, for #950's message.)
        let mut included_as: HashMap<MethodId, String> = HashMap::default();
        for (anc, aargs) in self.world.class_modules_included(id, &args) {
            let mc = self.world.class(anc);
            let shown = self.world.type_name(&Type::Class(anc, aargs.clone()));
            for x in mc.singleton_methods.values().flatten() {
                if self.world.method(*x).owner == anc {
                    included_as.insert(*x, shown.clone());
                }
            }
            mine.extend(
                mc.singleton_methods
                    .values()
                    .flatten()
                    .filter(|x| self.world.method(**x).owner == anc)
                    .map(|x| (*x, Some(class.name.clone()))),
            );
        }
        let mut mine_subst = self.world.class_subst(id, &args);
        mine_subst.insert(SELF_PARAM, own.clone());
        for (mid, within) in mine {
            let m = self.world.method(mid);
            if m.synth == Synth::DataInit || m.name == "new" {
                continue;
            }
            let name = m.name.clone();
            // (Whether it replaces a method on the class object: the override
            // table, #536, checked for each class a class object may be an
            // instance of: `Type` and its subclasses, `Meta::ClassDef`, a
            // static def's `self`; each pair once.)
            // (Computed at the first candidate of the name.)
            let mut table: Option<Vec<MethodId>> = None;
            let mut checked: Vec<MethodId> = Vec::new();
            for (i, on) in ons.iter().enumerate() {
                // (A subclass of `Type` adds only what it declares itself:
                // the rest `Type[C]`'s lookup found.)
                if i > 0
                    && matches!(on, Type::Class(k, _) if !self.world.class(*k).methods.contains_key(&name))
                {
                    continue;
                }
                for (o, osubst) in self.world.lookup_methods(on, &name) {
                    let om = self.world.method(o);
                    // (An extension's method takes no part in dispatch.)
                    if om.singleton || om.extension.is_some() || checked.contains(&o) {
                        continue;
                    }
                    if !table
                        .get_or_insert_with(|| self.world.overrides(mid))
                        .contains(&o)
                    {
                        continue;
                    }
                    checked.push(o);
                    // (A module's pair is checked for every includer: what
                    // it overrides may name the includer, `ClassDef#type`'s
                    // `Type[T]`; it is reported once, at the first includer
                    // that fails it.)
                    if within.is_some() && self.override_pairs.contains(&(mid, o)) {
                        break;
                    }
                    // (#950: a method of the class object's class whose
                    // result mentions that class's type parameter or `Self`
                    // (`Object#dup`, `Type#cast`) gives the receiver's own
                    // class at each call: a class method in its place would
                    // be checked for this class alone, and its subclasses
                    // inherit it, where the result is theirs. No override
                    // is right for every subclass, so none is taken.)
                    // (Wherever the pair is found: at the class method's own
                    // class or module, or at an includer whose arguments
                    // make it take the place (`include M[Object]` for a
                    // `def self.cast(value: U)`). Reported once per pair, at
                    // the class method, naming the includer when it is the
                    // one that pairs it. The pairs are the override table's
                    // (`World::overrides`, which the run time reads): what
                    // is refused here is what would run in the method's
                    // place.)
                    if self.result_names_receiver(o) {
                        if self.override_pairs.insert((mid, o)) {
                            let by = within.as_ref().map(|c| {
                                (
                                    c.clone(),
                                    included_as.get(&mid).cloned().unwrap_or_default(),
                                )
                            });
                            self.refuse_receiver_override(mid, o, by);
                        }
                        break;
                    }
                    let mut subst = osubst;
                    subst.insert(SELF_PARAM, on.clone());
                    // (Their type parameters as the class method's, in order:
                    // `World::override_substs`.)
                    if within.is_some() {
                        self.override_span = Some(self.world.class(id).span);
                    }
                    let module = within.is_some();
                    if !self.check_override_pair(mid, o, &subst, &mine_subst, within.clone())
                        && module
                    {
                        self.override_pairs.insert((mid, o));
                    }
                    self.override_span = None;
                    break;
                }
            }
        }
    }

    /// Whether method `o` of a class object's class (`Type`,
    /// `Meta::ClassDef`, or an ancestor of theirs, `Object`'s included)
    /// returns something that names its receiver: its result, as declared,
    /// mentions its owner's type parameters or `Self`. On a class value
    /// those are the class itself (`Type[C]`'s `T` is `C`; `Self` is
    /// `Type[C]`), which differs for each subclass (#950).
    fn result_names_receiver(&self, o: MethodId) -> bool {
        let om = self.world.method(o);
        om.ret.mentions_param(SELF_PARAM)
            || self
                .world
                .class(om.owner)
                .type_params
                .iter()
                .any(|p| om.ret.mentions_param(p.id))
    }

    /// The error for class method `mid` taking the place of `o`, whose
    /// result names its receiver (`result_names_receiver`, #950), at the
    /// class method's declaration; `by`, the includer (and its include as
    /// written) whose arguments make a module's class method take the
    /// place, when that is where the pair is found.
    fn refuse_receiver_override(
        &mut self,
        mid: MethodId,
        o: MethodId,
        by: Option<(String, String)>,
    ) {
        let (m, om) = (self.world.method(mid), self.world.method(o));
        let owner = self.world.class(m.owner).name.clone();
        let oname = format!("{}#{}", self.world.class(om.owner).name, om.name);
        let shown = self.world.type_name(&om.ret);
        let name = m.name.clone();
        let span = m.span;
        let (place, checked) = match by {
            Some((c, inc)) => (
                format!(" in `{c}`, which includes `{inc}`,"),
                format!("`{c}`"),
            ),
            None => (",".to_string(), format!("`{owner}`")),
        };
        self.error(
            format!(
                "`{owner}.{name}` would take the place of `{oname}` on the class value{place} whose result ({shown}) names the class it is called on: a class method there would be checked for {checked} alone and inherited by its subclasses, for which it is wrong; give it another name or other parameters"
            ),
            span,
        );
    }

    /// #1914 (decided 2026-12-18, option 2 narrowed): an application's
    /// top-level unconditional extension of a class another unit declares
    /// (the standard library's, a dependency cog's; `elsewhere_extension`),
    /// which #1533's check skips (only the program's own classes are
    /// checked there), is judged at the extension's `include`. Where this
    /// pass declares one, its target and each class of another unit below
    /// it are judged, for every such extension (an earlier REPL input's
    /// too: the file's answer in either order): their include pairs
    /// (`World::include_overrides_checked`, both sides) whose module only
    /// such extensions make pairs over (`judged_by`) go through #1533's rule
    /// (`check_module_over_superclass`, its `elsewhere` caller), and a pair
    /// it does not refuse (a module method meeting an abstract
    /// requirement) is type-checked there; the partial pairs on a generic
    /// target, #602's (`check_partial_includes`), too. A scoped or conditional extension makes
    /// no pair; a cog's makes none on another unit's class
    /// (`top_level_conformance_extensions`).
    fn check_extensions_elsewhere(&mut self, pending_ext: &[PendingExtension<'ast>]) {
        let mine: Vec<ExtensionId> = (pending_ext.iter())
            .map(|pe| pe.id)
            .filter(|&e| self.elsewhere_extension(e))
            .collect();
        if mine.is_empty() {
            return;
        }
        // (A pair, or a #602 partial pair, needs two methods of one name
        // with this pass's extension on one side: a module it brings (or
        // that module's ancestor) and a method of another class or module
        // (the class's own, an earlier extension's module, an abstract
        // one, whose pair is type-checked), in a class at or below the
        // extension's target. Only the classes whose row holds such a
        // method, for some extension, are walked: `extension Object;
        // include M` walks the classes with a method named as one of
        // `M`'s, not every class. The filter skips no pair nor partial
        // pair: a class's own method counts, decided on #1914,
        // 2026-12-18.)
        let mut classes: Vec<ClassId> = Vec::new();
        for &e in &mine {
            let info = &self.world.extensions[e as usize];
            let (target, eunit) = (info.target, self.world.declaring_unit(info.file));
            let mut brought: HashSet<ClassId> = HashSet::default();
            for t in &info.includes {
                if let Type::Class(m, _) = t {
                    brought.insert(*m);
                    brought.extend(self.world.ancestor_ids(*m));
                }
            }
            let names: HashSet<(String, bool)> = (brought.iter())
                .flat_map(|&m| {
                    let c = self.world.class(m);
                    (c.methods.keys().map(|n| (n.clone(), false)))
                        .chain(c.singleton_methods.keys().map(|n| (n.clone(), true)))
                        .collect::<Vec<_>>()
                })
                .collect();
            // (A module this extension brings is another definer too when
            // it is inherited without it, `inherited_at`: a redundant
            // include on the target.)
            let defines: HashSet<ClassId> = (self.world.classes.iter())
                .filter(|c| !brought.contains(&c.id) || self.inherited_at(e, c.id))
                .filter(|c| {
                    let world = &self.world;
                    let own =
                        |ids: &Vec<MethodId>| ids.iter().any(|&m| world.method(m).owner == c.id);
                    (c.methods.iter())
                        .any(|(n, ids)| names.contains(&(n.clone(), false)) && own(ids))
                        || (c.singleton_methods.iter())
                            .any(|(n, ids)| names.contains(&(n.clone(), true)) && own(ids))
                })
                .map(|c| c.id)
                .collect();
            if defines.is_empty() {
                continue;
            }
            for c in 0..self.world.classes.len() as ClassId {
                if classes.contains(&c) {
                    continue;
                }
                let unit = self.world.declaring_unit(self.world.class(c).file);
                if !(c == target || (unit != eunit && self.world.ancestor_ids(c).contains(&target)))
                {
                    continue;
                }
                // (The run-time row: the modules extensions bring are in
                // it, `World::shipped_row`.)
                let row = self.world.shipped_row(c);
                if row.iter().any(|a| defines.contains(a)) {
                    classes.push(c);
                }
            }
        }
        classes.sort_unstable();
        let top = self.world.top_level_conformance_extensions();
        for c in classes {
            let conf = self.world.conformances(c);
            for side in [Side::Instance, Side::Class] {
                for io in self.world.include_overrides_checked(c, side) {
                    let (o, by) = (io.overridden, io.by);
                    let owner = self.world.method(o).owner;
                    let Some(e) = self.judged_by(&conf, &top, io.module, Some(owner)) else {
                        continue;
                    };
                    if self.world.method(by).is_abstract {
                        continue;
                    }
                    // (A pair another check refused already, an application's
                    // subclass's, is not said again.)
                    if self.check_module_over_superclass(c, by, o, io.module, Some(e))
                        || self.refused_pairs.contains(&(by, o))
                        || self.override_pairs.contains(&(by, o))
                        || !self.frame_checked.insert((c, by, o))
                    {
                        continue;
                    }
                    self.check_pair_at_extension(c, io, e);
                }
            }
            self.check_partial_includes(c, true);
        }
    }

    /// Whether extension `e` is the application's top-level unconditional
    /// extension of a class another unit declares (#1914): one whose
    /// include pairs are judged at it (`check_extensions_elsewhere`).
    fn elsewhere_extension(&self, e: ExtensionId) -> bool {
        self.elsewhere_in(e, &self.world.top_level_conformance_extensions())
    }

    /// `elsewhere_extension`, with `top` the top-level conformance
    /// extensions (`World::top_level_conformance_extensions`).
    fn elsewhere_in(&self, e: ExtensionId, top: &[ExtensionId]) -> bool {
        let info = &self.world.extensions[e as usize];
        let unit = self.world.declaring_unit(info.file);
        unit == DeclaringUnit::App
            && self
                .world
                .declaring_unit(self.world.class(info.target).file)
                != unit
            && top.contains(&e)
    }

    /// The application's extension a pair over `module`'s method (and, for
    /// a pair, over a method of `owner`) is judged at, in a class whose
    /// conformances are `conf` (#1914), if any. Of the sources that make
    /// pairs over `module` (`pair_makers`), every one must be such an
    /// extension (`elsewhere_in`): one the class's own include or another
    /// unit's extension makes is that unit's doing (#1922's round one,
    /// B1); the first is said, whatever the order of the declarations.
    /// Only the replacing module's bringers decide (decided on #1914,
    /// 2026-12-18): of the replaced method, `owner`'s, only whether it is
    /// inherited is asked (`inherited_at`), whoever else brings it (a
    /// redundant include on the target too); a pair over a method that
    /// is not inherited is the witness net's, as on main (#683).
    fn judged_by(
        &self,
        conf: &[Conformance],
        top: &[ExtensionId],
        module: ClassId,
        owner: Option<ClassId>,
    ) -> Option<ExtensionId> {
        let makers = pair_makers(conf, top, module);
        if !makers
            .iter()
            .all(|m| m.is_some_and(|e| self.elsewhere_in(e, top)))
        {
            return None;
        }
        let e = (*makers.first()?)?;
        owner.is_none_or(|k| self.inherited_at(e, k)).then_some(e)
    }

    /// Whether the methods of class or module `k` are inherited at
    /// extension `e`'s target (decided on #1914, 2026-12-18): present in
    /// its row without `e`, i.e. a class, a module of the target's own
    /// ancestry (its includes), or one in the run-time row of its
    /// superclass (`World::shipped_row`: a superclass's extension's
    /// modules too). A module only extensions of the target itself bring
    /// is not.
    fn inherited_at(&self, e: ExtensionId, k: ClassId) -> bool {
        let target = self.world.extensions[e as usize].target;
        self.world.class(k).kind != ClassKind::Module
            || self.world.ancestor_ids(target).contains(&k)
            || matches!(&self.world.class(target).superclass,
                Some(Type::Class(s, _)) if self.world.shipped_row(*s).contains(&k))
    }

    /// The extension a pair of class `c` (`module`'s method over `o`) is
    /// judged at, `c` being another unit's (#1914, `judged_by`). Such a pair is not checked in `c`'s own
    /// pass, which runs too where the prelude or the cog is checked with
    /// the program: one error, at the `include` the user wrote.
    fn judged_at_extension(&self, c: ClassId, module: ClassId, o: MethodId) -> Option<ExtensionId> {
        if self.world.declaring_unit(self.world.class(c).file) == DeclaringUnit::App {
            return None;
        }
        let conf = self.world.conformances(c);
        let top = self.world.top_level_conformance_extensions();
        self.judged_by(&conf, &top, module, Some(self.world.method(o).owner))
    }

    /// The type check of include pair `io` of class `c`, which another
    /// unit declares, made by the application's extension `e`: said at
    /// `e`'s `include` that brings the module (#1914), not in the class's
    /// file.
    fn check_pair_at_extension(&mut self, c: ClassId, io: IncludeOverride, e: ExtensionId) {
        let (o, by) = (io.overridden, io.by);
        let brings =
            |w: &World, m: ClassId| m == io.module || w.ancestor_ids(m).contains(&io.module);
        let Some((span, file)) = (self.world.include_sites.iter())
            .find(|(at, m, ..)| *at == IncludeSite::Extension(e) && brings(&self.world, *m))
            .map(|(_, _, span, file)| (*span, *file))
        else {
            panic!(
                "internal error: an extension of `{}` makes a pair of `{}` through no `include` written for it (#1914)",
                self.world.class(c).name,
                self.world.method(by).name
            );
        };
        let own_args: Vec<Type> = (self.world.class(c).type_params.iter())
            .map(|p| Type::Param(p.id))
            .collect();
        let own = Type::Class(c, own_args);
        let mut subst = io.overridden_subst;
        subst.insert(SELF_PARAM, own.clone());
        let mut mine_subst = io.by_subst;
        mine_subst.insert(SELF_PARAM, own);
        let within = Some(self.world.class(c).name.clone());
        let saved = (
            self.file,
            self.override_span,
            self.override_span_always,
            self.override_named,
        );
        self.file = file;
        self.override_span = Some(span);
        self.override_span_always = true;
        self.override_named = true;
        let ok = self.check_override_pair(by, o, &subst, &mine_subst, within);
        (
            self.file,
            self.override_span,
            self.override_span_always,
            self.override_named,
        ) = saved;
        if !ok {
            self.override_pairs.insert((by, o));
            self.refused_pairs.insert((by, o));
        }
    }

    /// `check_override_pair` for the overrides class `id`'s includes make
    /// (`World::include_overrides_of`), each checked once in `id`'s frame:
    /// a pair checked for another class does not stand for this one's
    /// (#688, the user's decision of 2026-11-14).
    fn check_include_overrides(&mut self, id: ClassId) {
        for io in self.world.include_overrides_checked(id, Side::Instance) {
            self.check_include_pair(id, io);
        }
    }

    /// #1533's decision (b): a module's method does not replace a method
    /// with a body that runs for the superclass's instances (one of the
    /// superclass's ancestors: a class of its chain, a module one of them
    /// includes, a top-level unconditional extension's module of one;
    /// `Object`'s excepted, which a module's method replaces saying
    /// `override`, (b-3)); the
    /// pair, from the include pairs (`World::include_overrides_of` and
    /// `class_include_overrides_of`), is an error at the `include` that
    /// brings the module: the class's own (naming the module, or a module
    /// that includes it) or a top-level unconditional extension's of the
    /// class (whose modules override the class's ancestors; a scoped or
    /// conditional one's make no pair). A class that inherits the include
    /// is not told again. Only the program's own classes are checked
    /// (#1533's decision (ア), 2026-12-08): a class of the standard
    /// library (the prelude or a `require`d module) or of a dependency cog
    /// is not checked again against the program's extensions, by its
    /// file's group (`World::file_groups`), wherever the check runs (with
    /// the prelude's precompiled state or without).
    ///
    /// `elsewhere`: the application's top-level unconditional extension
    /// whose include brings the module to a class another unit declares
    /// (the standard library's, a dependency cog's), judged at that
    /// extension's `include` (#1914, decided 2026-12-18): the same rule,
    /// one error per extension, module method and replaced method, and
    /// none of the class's own file. Whether an error was given.
    fn check_module_over_superclass(
        &mut self,
        id: ClassId,
        by: MethodId,
        o: MethodId,
        module: ClassId,
        elsewhere: Option<ExtensionId>,
    ) -> bool {
        let file = self.world.class(id).file;
        if elsewhere.is_none() && self.world.declaring_unit(file) != DeclaringUnit::App {
            return false;
        }
        // (One error per extension, module method and replaced method,
        // whichever class below the target shows it.)
        let said = match elsewhere {
            Some(e) => (self.world.extensions[e as usize].target, by, o),
            None => (id, by, o),
        };
        let om = self.world.method(o);
        let owner = om.owner;
        // (The replaced method's owner among the superclass's: a class of
        // its chain, or one of the modules whose methods override in it,
        // `World::overriding_modules`: its chain's includes and top-level
        // unconditional extensions' modules, not a scoped or conditional
        // extension's, which override nothing, #504 (e). A module the
        // class itself includes is not the superclass's.)
        let of_superclass = match &self.world.class(id).superclass {
            Some(Type::Class(s, _)) if self.world.class(owner).kind == ClassKind::Module => {
                self.world.overriding_modules(*s).contains(&owner)
            }
            Some(Type::Class(s, _)) => self.world.ancestor_ids(*s).contains(&owner),
            _ => false,
        };
        if om.is_abstract
            || owner == self.world.builtin.object
            || !of_superclass
            || self.world.module_over_said.contains(&said)
        {
            return false;
        }
        // (A class between that re-abstracts the method, `abstract override
        // def`, hides the body, #687 option 1: the module meets that
        // requirement and replaces no body, read from the override
        // relation.)
        let between: Vec<ClassId> = (self.world.ancestor_ids(id).into_iter())
            .take_while(|c| *c != owner)
            .filter(|c| self.world.class(*c).kind != ClassKind::Module)
            .collect();
        let reabstracted = between.iter().any(|c| {
            let cl = self.world.class(*c);
            let side = if self.world.method(o).singleton {
                &cl.singleton_methods
            } else {
                &cl.methods
            };
            side.get(&self.world.method(o).name).is_some_and(|ids| {
                ids.iter().any(|&a| {
                    self.world.method(a).is_abstract && self.world.overrides(a).contains(&o)
                })
            })
        });
        if reabstracted {
            return false;
        }
        // The `include` that brings the module, as written
        // (`World::include_sites`, kept for a check after a `static`
        // statement): the class's own, else a top-level unconditional
        // extension's of the class (the only others that make a pair,
        // `overriding_modules`). A pair with neither is an internal error.
        let brings = |w: &World, m: ClassId| m == module || w.ancestor_ids(m).contains(&module);
        let exts = self.world.top_level_conformance_extensions();
        let site = |w: &World, at: IncludeSite| match (at, elsewhere) {
            (IncludeSite::Extension(e), Some(x)) => e == x,
            (_, Some(_)) => false,
            (IncludeSite::Class(c), None) => c == id,
            (IncludeSite::Extension(e), None) => {
                w.extensions[e as usize].target == id && exts.contains(&e)
            }
        };
        let own = (self.world.include_sites.iter())
            .filter(|(at, m, ..)| site(&self.world, *at) && brings(&self.world, *m))
            .min_by_key(|(at, ..)| !matches!(at, IncludeSite::Class(_)))
            .map(|(_, m, span, file)| (*m, *span, *file));
        let Some((written, span, file)) = own else {
            panic!(
                "internal error: `{}` gets a pair of `{}` from `{}` through no `include` written for it (#1533)",
                self.world.class(id).name,
                self.world.method(by).name,
                self.world.class(module).name
            );
        };
        self.world.module_over_said.insert(said);
        let (bm, om) = (self.world.method(by), self.world.method(o));
        let sep = if bm.singleton { "." } else { "#" };
        let wname = self.world.class(written).name.clone();
        let through = if written == module {
            String::new()
        } else {
            format!(" (through `{wname}`)")
        };
        let text = if elsewhere.is_some() {
            let whose = match self.world.declaring_unit(self.world.class(id).file) {
                DeclaringUnit::Cog(i) => match self.world.cogs.get(i as usize) {
                    Some(c) => format!("of the cog `{}`", c.name),
                    None => "of a dependency cog".to_string(),
                },
                _ => "of the standard library".to_string(),
            };
            format!(
                "`include {wname}` makes `{}{sep}{}`{through} replace `{}{sep}{}`, which has a body, in `{}`, a class {whose}: an extension does not replace a method of a class declared elsewhere; rename it, or define a function taking the value",
                self.world.class(bm.owner).name,
                bm.name,
                self.world.class(om.owner).name,
                om.name,
                self.world.class(id).name,
            )
        } else {
            format!(
                "`include {wname}` makes `{}{sep}{}`{through} replace `{}{sep}{}`, which has a body: a module's method does not replace a superclass's; define `{}` in `{}` (it may call `super`), or rename it (#1533)",
                self.world.class(bm.owner).name,
                bm.name,
                self.world.class(om.owner).name,
                om.name,
                bm.name,
                self.world.class(id).name,
            )
        };
        // (Until the statements ran, the error waits: one may generate the
        // class's own method, which takes the pair away; the flush asks
        // the include pairs again, `World::module_over_errors`.)
        if self.world.defer_override_words {
            let error = quarz_syntax::Diagnostic::error(text, span);
            self.world.module_over_errors.push((id, by, o, file, error));
            return true;
        }
        let saved = std::mem::replace(&mut self.file, file);
        self.error(text, span);
        self.file = saved;
        true
    }

    /// One include pair of class `id`, in its frame.
    fn check_include_pair(&mut self, id: ClassId, io: IncludeOverride) {
        let (o, by) = (io.overridden, io.by);
        self.check_module_over_superclass(id, by, o, io.module, None);
        if self.judged_at_extension(id, io.module, o).is_some() {
            return;
        }
        if self.refused_pairs.contains(&(by, o)) || !self.frame_checked.insert((id, by, o)) {
            return;
        }
        let own_args: Vec<Type> = self
            .world
            .class(id)
            .type_params
            .iter()
            .map(|p| Type::Param(p.id))
            .collect();
        let own = Type::Class(id, own_args);
        let mut subst = io.overridden_subst;
        subst.insert(SELF_PARAM, own.clone());
        let mut mine_subst = io.by_subst;
        mine_subst.insert(SELF_PARAM, own);
        let within = Some(self.world.class(id).name.clone());
        self.override_span = Some(self.world.class(id).span);
        let ok = self.check_override_pair_made(id, by, o, io.module, &subst, &mine_subst, within);
        self.override_span = None;
        // (A refused pair is not reported again by the other passes over
        // the table, as before.)
        if !ok {
            self.override_pairs.insert((by, o));
            self.refused_pairs.insert((by, o));
        }
    }

    /// `check_override_pair` for `by` over `o` in class `id`, where `by`
    /// comes from `module`'s include. A pair an extension's include makes
    /// (of `module`, or of `o`'s owner) from another file or cog than `by`
    /// (an application's extension of a library's class over the library's
    /// modules) is reported at that extension, which the user wrote, naming
    /// the method with its owner, as `Checker::reach_source` does for the
    /// constructor rule (#683). Otherwise (a prelude method included) as
    /// `check_override_pair`.
    #[allow(clippy::too_many_arguments)]
    fn check_override_pair_made(
        &mut self,
        id: ClassId,
        by: MethodId,
        o: MethodId,
        module: ClassId,
        subst: &HashMap<TypeParamId, Type>,
        mine_subst: &HashMap<TypeParamId, Type>,
        within: Option<String>,
    ) -> bool {
        let conf = self.world.conformances(id);
        // (Only where the error is said: the first extension that brings
        // `k`, a scoped one too, as on main; who judges the pair is
        // `judged_by`'s, #1922's round three.)
        let made_by = |k: ClassId| {
            conf.iter()
                .find(|(_, x, _)| *x == k)
                .and_then(|(src, _, _)| src.map(|(e, _)| e))
        };
        // (A prelude method has its own place, the class whose include
        // brings it, `override_span`, and its own wording.)
        let by_file = self.world.method(by).file;
        let away = made_by(module)
            .or_else(|| made_by(self.world.method(o).owner))
            .map(|e| &self.world.extensions[e as usize])
            .filter(|e| by_file != 0 && e.file != by_file)
            .map(|e| (e.file, e.span));
        let Some((file, span)) = away else {
            return self.check_override_pair(by, o, subst, mine_subst, within);
        };
        let saved = (
            self.file,
            self.override_span,
            self.override_span_always,
            self.override_named,
        );
        self.file = file;
        self.override_span = Some(span);
        self.override_span_always = true;
        self.override_named = true;
        let ok = self.check_override_pair(by, o, subst, mine_subst, within);
        (
            self.file,
            self.override_span,
            self.override_span_always,
            self.override_named,
        ) = saved;
        ok
    }

    /// `check_override_pair` for the overrides class `id`'s includes make
    /// on its class side (`World::class_include_overrides_of`), each
    /// reported once.
    fn check_class_include_overrides(&mut self, id: ClassId) {
        let own_args: Vec<Type> = self
            .world
            .class(id)
            .type_params
            .iter()
            .map(|p| Type::Param(p.id))
            .collect();
        let own = Type::Class(id, own_args);
        for eo in self.world.include_overrides_checked(id, Side::Class) {
            let (o, by) = (eo.overridden, eo.by);
            self.check_module_over_superclass(id, by, o, eo.module, None);
            if self.override_pairs.contains(&(by, o))
                || self.judged_at_extension(id, eo.module, o).is_some()
            {
                continue;
            }
            // (`Self` as in `check_class_side_overrides`.)
            let mut subst = eo.overridden_subst;
            subst.insert(SELF_PARAM, own.clone());
            let mut mine_subst = eo.by_subst;
            mine_subst.insert(SELF_PARAM, own.clone());
            let within = Some(self.world.class(id).name.clone());
            self.override_span = Some(self.world.class(id).span);
            let ok = self.check_override_pair(by, o, &subst, &mine_subst, within);
            self.override_span = None;
            if !ok {
                self.override_pairs.insert((by, o));
            }
        }
    }

    /// An override `m` of `o` (their types seen through `subst` and
    /// `mine_subst`) takes what callers of `o` pass, returns what they
    /// expect, and takes their block (docs/01 §3). False after an error.
    pub(crate) fn check_override_pair(
        &mut self,
        mid: MethodId,
        o: MethodId,
        subst: &HashMap<TypeParamId, Type>,
        mine_subst: &HashMap<TypeParamId, Type>,
        within: Option<String>,
    ) -> bool {
        let (m, om) = (self.world.method(mid).clone(), self.world.method(o).clone());
        // A `Kernel` function is private and bound where it is called (a
        // function, docs/01 §1): no call through it reaches a method of the
        // name, so it constrains none.
        if om.owner == self.world.builtin.kernel {
            return true;
        }
        // An accessor that replaces a method with a body is refused as
        // such (`check_override_words`, #552): its signature against that
        // method's is not reported besides.
        if matches!(m.synth, Synth::FieldGet(_) | Synth::FieldSet(_))
            && self.world.replaced_bodies(mid).contains(&o)
        {
            return true;
        }
        // Where the overridden signature says `Self`, the override says
        // `Self` too (docs/01 §3): compared opaquely, `Self` bounded by the
        // class, unless no class can inherit from it (`Self` is then the
        // class itself), `World::override_substs`. Its own name there would
        // reach a subclass typed as that subclass.
        let (own, osubst, msubst) = self.world.override_substs(mid, o, subst, mine_subst);
        let fault = self.world.override_fault(mid, o, subst, mine_subst);
        let Some(fault) = fault else {
            return true;
        };
        let saved_self = own
            .as_ref()
            .map(|(c, _)| self.self_opaque_class.replace(*c));
        let saved_bound = own.map(|(_, b)| std::mem::replace(&mut self.world.self_bound, b));
        let before = self.diagnostics.len();
        let at = (om.file, om.span);
        self.report_override_fault(&osubst, &msubst, within, m, om, fault);
        self.note_overridden(before, at);
        if let Some(saved) = saved_bound {
            self.world.self_bound = saved;
        }
        if let Some(saved) = saved_self {
            self.self_opaque_class = saved;
        }
        false
    }

    /// The errors from `before` on, an override's, with a note at the
    /// method it overrides (#1354): not a prelude method's, whose place is
    /// no file of the program.
    fn note_overridden(&mut self, before: usize, (file, span): (u32, Span)) {
        if file == 0 {
            return;
        }
        for (_, d) in &mut self.diagnostics[before..] {
            if d.is_error() && d.notes.is_empty() {
                d.notes.push(quarz_syntax::Note {
                    message: "the overridden method is here".to_string(),
                    file,
                    span,
                });
            }
        }
    }

    /// The error for an override pair's first failing condition
    /// (`World::override_fault`, which decides it).
    fn report_override_fault(
        &mut self,
        subst: &HashMap<TypeParamId, Type>,
        mine_subst: &HashMap<TypeParamId, Type>,
        within: Option<String>,
        m: MethodInfo,
        om: MethodInfo,
        fault: OverrideFault,
    ) {
        let owner = self.world.class(om.owner).name.clone();
        let sep = if om.singleton { "." } else { "#" };
        // (`M#f` against `A#f` in `C`, which includes `M`.)
        // (A std class's own method over an extension's module method:
        // `Int#hash` against `OM#hash`, checked at the extension.)
        let context = match within {
            Some(c) if self.override_as_std => {
                let by = self.world.class(m.owner).name.clone();
                let msep = if m.singleton { "." } else { "#" };
                if by == c {
                    format!(" as `{c}{msep}{}`", m.name)
                } else {
                    format!(" as `{by}{msep}{}` in `{c}`", m.name)
                }
            }
            // (A class's method implementing an included module's abstract
            // one: the module is what the class includes.)
            Some(c) if self.world.class(m.owner).kind != ClassKind::Module => format!(
                " in `{c}`, which includes `{}`",
                self.world.class(om.owner).name
            ),
            Some(c) => format!(
                " in `{c}`, which includes `{}`",
                self.world.class(m.owner).name
            ),
            None => String::new(),
        };
        let mname = m.name.clone();
        // (The overriding method as the error's subject: with its owner when
        // reported away from it, `override_named`.)
        let lead = if self.override_named {
            let msep = if m.singleton { "." } else { "#" };
            format!("{}{msep}{mname}", self.world.class(m.owner).name)
        } else {
            mname.clone()
        };
        // (A prelude method's own span is in no file of the program.)
        let span = match self.override_span {
            Some(class) if m.file == 0 || self.override_span_always => class,
            _ => m.span,
        };
        let see = |t: &Type| {
            if mine_subst.is_empty() {
                t.clone()
            } else {
                t.subst(mine_subst)
            }
        };
        let message = match fault {
            OverrideFault::Renamed { from, to } => format!(
                "`{lead}` renames parameter `{from}` to `{to}`; callers of `{owner}{sep}{mname}`, which it overrides{context}, may pass it as `{from}:`"
            ),
            OverrideFault::BoundNarrowed {
                param,
                bound,
                theirs,
            } => format!(
                "`{lead}` bounds its type parameter `{param}` by {}, but `{owner}{sep}{mname}`, which it overrides{context}, admits {}: an override's type parameters take what the method it overrides does",
                self.world.type_name(&bound),
                match theirs.as_slice() {
                    [] => "any type".to_string(),
                    bs => bs.iter().map(|b| self.world.type_name(b)).collect::<Vec<_>>().join(" & "),
                }
            ),
            OverrideFault::LowerNarrowed { param, lower } => format!(
                "`{lead}` gives its type parameter `{param}` the lower bound {}, but `{owner}{sep}{mname}`, which it overrides{context}, admits types below it: an override's type parameters take what the method it overrides does",
                self.world.type_name(&lower),
            ),
            OverrideFault::DefaultDropped { param } => format!(
                "`{}` overrides `{owner}{sep}{}`{context}{} but drops the default of `{param}`",
                self.params_text(&m, &see),
                self.params_text(&om, &|t: &Type| t.subst(subst)),
                if context.is_empty() { "" } else { "," },
            ),
            OverrideFault::Param {
                param,
                mine,
                theirs,
                own: None,
            } => format!(
                "`{lead}` takes {} for `{param}` but `{owner}{sep}{mname}`, which it overrides{context}, is given {}: an override takes what the method it overrides does",
                self.world.type_name(&mine),
                self.world.type_name(&theirs)
            ),
            // (Each side in its own terms, #1443.)
            OverrideFault::Param {
                param,
                mine,
                own: Some(own),
                ..
            } => format!(
                "`{lead}` takes {} for `{param}`{}, but `{owner}{sep}{mname}`, which it overrides{context}, takes {} there{}: {}",
                self.world.type_name(&mine),
                World::place_note(&own.mine_at),
                self.world.type_name(&own.theirs),
                World::place_note(&own.theirs_at),
                if own.mine_at.is_empty() || own.theirs_at.is_empty() {
                    "an override takes what the method it overrides does"
                } else {
                    "an override's type parameters stand for the overridden method's in order"
                },
            ),
            OverrideFault::Block { mine, theirs } => {
                let hint = self.write_self_hint(&theirs, &mine);
                format!(
                    "`{lead}` takes a block of type {} but `{owner}{sep}{mname}`, which it overrides{context}, is given one of type {}{hint}",
                    self.world.type_name(&mine),
                    self.world.type_name(&theirs)
                )
            }
            OverrideFault::BlockRequired => format!(
                "`{lead}` requires a block but `{owner}{sep}{mname}`, which it overrides{context}, may be called without one: make it optional"
            ),
            OverrideFault::Result { mine, theirs } => {
                let hint = if m.ret == Type::Void {
                    " (a `-> Void` method, as one without a return type, returns nil)".to_string()
                } else {
                    self.write_self_hint(&theirs, &mine)
                };
                format!(
                    "`{lead}` returns {} but `{owner}{sep}{mname}`, which it overrides{context}, returns {}{hint}",
                    self.world.type_name(&mine),
                    self.world.type_name(&theirs)
                )
            }
        };
        self.error(message, span);
    }

    /// Where an override compared with `Self` opaque fails on a signature
    /// that says `Self`: write `Self` (docs/01 §3).
    fn write_self_hint(&self, theirs: &Type, mine: &Type) -> String {
        // (Where the override names the class, or its type would fit
        // with `Self` as the class.)
        let fits_as_class = |c: ClassId| {
            let mut as_class: HashMap<TypeParamId, Type> = HashMap::default();
            as_class.insert(SELF_PARAM, Type::class(c));
            self.world.is_subtype(mine, &theirs.subst(&as_class))
        };
        match self.self_opaque_class {
            Some(c) if theirs.mentions_param(SELF_PARAM) && fits_as_class(c) => {
                let name = &self.world.class(c).name;
                format!(
                    ": write `Self` where it says `Self` (`{name}` there would hand a subclass of `{name}` a `{name}` typed as that subclass)"
                )
            }
            _ => String::new(),
        }
    }

    /// Whether a method may keep its block is part of its signature: an
    /// anonymous block (`&:`) is only yielded to, and a caller relies on
    /// it (a narrowing holds across a call given a block that cannot run
    /// later). So no method that may keep its block (`&blk`) runs in the
    /// place of one declared `&:` by a dynamic dispatch (#1322): over every
    /// pair the run time can dispatch by, `World::dispatch_pairs_over`
    /// (the override table, the include pairs of both sides, the class
    /// side's extension witnesses) and the witness record (an abstract
    /// method's dispatch, `World::witness_record`). A pair is reported
    /// where it is made: at the method when the override table pairs it
    /// (its owner made it), else at the extension whose conformance it
    /// is, else at each class that has it and whose ancestors do not. It
    /// runs once, after the declarations, always (no skip is exact, see
    /// below): the `static` statements add no
    /// pair (they make no class and no include, and a method they generate
    /// takes no block, docs/14 §5). The other half of the rule, an
    /// extension's own method merely hiding another, is bound statically,
    /// never dispatched: `check_extensions_kept_blocks`.
    fn check_kept_block_pairs(&mut self, pairs: &[DispatchPair]) {
        let w = &self.world;
        // (An instance `initialize` is never dispatched in the place of
        // another; what `new` on `Self` reaches is
        // `World::constructor_fault`'s rule, the same `keeps_yielded_block`,
        // #1328, #1600.) No skip: the standard library always has methods
        // that may keep their block, which a program's class may pair with
        // its own
        // `&:` declaration (a `Logger` subclass including a module whose
        // `with_fields` only yields), so no cheaper exact test exists; #1329
        // makes the standard library's part of the tables once.
        let keeping: HashSet<MethodId> = (w.methods.iter())
            .filter(|m| m.may_keep_block() && !(m.name == "initialize" && !m.singleton))
            .map(|m| m.id)
            .collect();
        let sites = dispatch_pair_sites(w, pairs, |p| {
            keeping.contains(&p.by) && w.keeps_yielded_block(w.method(p.by), w.method(p.replaced))
        });
        let mut errors: Vec<(u32, Span, String)> = Vec::new();
        let mut at_class: HashSet<ClassId> = HashSet::default();
        for (i, d, sites) in sites {
            let (im, dm) = (w.method(i), w.method(d));
            let name = im
                .block
                .as_ref()
                .map(|(n, _)| n.clone())
                .unwrap_or_default();
            let sep = |m: &MethodInfo| if m.singleton { "." } else { "#" };
            let dname = format!("{}{}{}", w.class(dm.owner).name, sep(dm), dm.name);
            let iname = format!("{}{}{}", w.class(im.owner).name, sep(im), im.name);
            for site in sites {
                match site {
                    PairSite::Method => errors.push((im.file, im.span, format!("`{}` cannot keep its block (`&{name}`): `{dname}`, which it overrides, only yields to it (`&:`), and callers rely on that", im.name))),
                    PairSite::Extension(e) => {
                        let x = &w.extensions[e as usize];
                        let class = w.class(x.target).name.clone();
                        errors.push((x.file, x.span, format!("this extension makes `{iname}`, which keeps its block (`&{name}`), run for `{dname}` on `{class}`, which only yields to it (`&:`), and callers rely on that")));
                    }
                    PairSite::Class(c) => {
                        if !at_class.insert(c) {
                            continue;
                        }
                        let cl = w.class(c);
                        errors.push((cl.file, cl.span, format!("`{}` gets `{dname}`, which only yields to its block (`&:`), and its implementation is `{iname}`, which keeps it (`&{name}`): callers of `{dname}` rely on that; define `{}` in `{}` without keeping the block", cl.name, dm.name, cl.name)));
                    }
                }
            }
        }
        for (file, span, msg) in errors {
            let saved = std::mem::replace(&mut self.file, file);
            self.error(msg, span);
            self.file = saved;
        }
    }

    /// An override is at least as visible as what it replaces (#1578,
    /// decided 2026-12-07, option 1; #1515's decision (i) its first case):
    /// a call typed by the replaced method's owner reaches the overrider
    /// from outside. Over every pair of the dispatch
    /// (`dispatch_pairs`): a class's own method over a superclass's
    /// (with a body, or abstract) or a module's (a default or a
    /// requirement), on both sides; a module's method put over a
    /// superclass's by an `include`; an inherited method meeting a module's
    /// requirement; an extension's conformance. Widening is allowed. Not
    /// checked: an instance `initialize` or `deinitialize`, reached only
    /// through `new` (a constructor's visibility is `new`'s); an
    /// extension's own method over the class's, bound statically where the
    /// extension is active (docs/01 §7), not a pair.
    ///
    /// It runs once after the declarations (`only` None) and again after a
    /// `static` statement generated methods (`recheck_classes`, `only` the
    /// classes it reached): then over the pairs a generated method is in,
    /// reported at the statement (`Generated::by`). A pair is reported
    /// once (`World::visibility_said`).
    fn check_visibility_pairs(&mut self, only: Option<&[ClassId]>, pairs: &[DispatchPair]) {
        let w = &self.world;
        let sites = dispatch_pair_sites(w, pairs, |p| {
            if w.visibility_said.contains(&(p.by, p.replaced)) {
                return false;
            }
            if let Some(todo) = only {
                let generated =
                    w.method(p.by).generated.is_some() || w.method(p.replaced).generated.is_some();
                let touched = todo.contains(&w.method(p.by).owner)
                    || p.class.is_some_and(|c| todo.contains(&c));
                if !(generated && touched) {
                    return false;
                }
            }
            let bm = w.method(p.by);
            // (An extension's own method over a method of the class's own
            // side is bound statically, not a pair; over one of a module
            // the extension includes, it is the conformance's.)
            let static_over = bm.extension.is_some()
                && p.ext.is_none()
                && p.class.is_none()
                && (w.ancestors_with_no_extensions(bm.owner).into_iter())
                    .any(|(c, _)| c == w.method(p.replaced).owner);
            !static_over
                && !(!bm.singleton && (bm.name == "initialize" || bm.name == "deinitialize"))
                && narrower_than(w, p.by, p.replaced)
        });
        let mut errors: Vec<(u32, Span, String)> = Vec::new();
        // (A method replacing several, `Object#hash` and a superclass's,
        // is told of the nearest, in its owner's ancestors: one error at
        // the `def`.)
        let mut said: HashSet<MethodId> = HashSet::default();
        let mut sites = sites;
        sites.sort_by_key(|(i, d, _)| {
            let near = (w.ancestor_ids(w.method(*i).owner).iter())
                .position(|c| *c == w.method(*d).owner)
                .unwrap_or(usize::MAX);
            (*i, near)
        });
        let mut reported: Vec<(MethodId, MethodId)> = Vec::new();
        for (i, d, sites) in sites {
            let im = w.method(i);
            let text = narrower_text(w, i, d);
            reported.push((i, d));
            let sites: Vec<PairSite> = sites
                .into_iter()
                .filter(|s| !matches!(s, PairSite::Method) || said.insert(i))
                .collect();
            for site in sites {
                // (A generated overrider at its `static` statement; one the
                // class wrote at its `def`, also when an extension's
                // include makes the pair.)
                let written = im.extension.is_none() && im.generated.is_none();
                let (file, span) = match (&im.generated, site) {
                    (Some(g), _) => g.by,
                    (None, PairSite::Method) => (im.file, im.span),
                    (None, PairSite::Extension(_)) if written => (im.file, im.span),
                    (None, PairSite::Extension(e)) => {
                        let x = &w.extensions[e as usize];
                        (x.file, x.span)
                    }
                    (None, PairSite::Class(c)) => (w.class(c).file, w.class(c).span),
                };
                if !errors
                    .iter()
                    .any(|(f, sp, t)| *f == file && *sp == span && *t == text)
                {
                    errors.push((file, span, text.clone()));
                }
            }
        }
        self.world.visibility_said.extend(reported);
        for (file, span, msg) in errors {
            let saved = std::mem::replace(&mut self.file, file);
            self.error(msg, span);
            self.file = saved;
        }
    }

    /// A method that overrides or implements another takes its block the
    /// same way, as a `Quoted` or as a procedure (docs/14 §6): a caller
    /// gives what the method it sees declares.
    fn check_quoted_overrides(&mut self, id: ClassId) {
        let quoted = self.world.builtin.quoted;
        let is_quoted = |t: &Type| matches!(t, Type::Class(c, _) if *c == quoted);
        // Only the lowering makes a `Quoted`, whose shareability and
        // `new` the checker trusts: no subclass. Nor of a handle, which
        // only `Meta::ClassDef`'s methods make (its `get` reads the field
        // it names in place, docs/14 §5).
        let handles = [
            (
                self.world.builtin.meta_field_ref,
                "Meta::FieldRef",
                "`def_field` or `field_ref`",
            ),
            (
                self.world.builtin.meta_method,
                "Meta::Method",
                "`def_method`, `def_class_method`, `method_ref` or `class_method_ref`",
            ),
        ];
        for (handle, name, by) in handles {
            if matches!(&self.world.class(id).superclass, Some(Type::Class(c, _)) if *c == handle) {
                let span = self.world.class(id).span;
                self.error(
                    format!("`{name}` cannot be subclassed: a handle is made by {by}"),
                    span,
                );
            }
        }
        if matches!(&self.world.class(id).superclass, Some(Type::Class(c, _)) if *c == quoted) {
            let span = self.world.class(id).span;
            self.error(
                "`Quoted` cannot be subclassed: a `Quoted` is made from a block literal",
                span,
            );
        }
        // A key's identity is its `@id`, which only `Task::Local.new`
        // gives: a subclass's own `initialize` could take another key's
        // and read or shadow its bindings (#1213).
        let task_local = self.world.builtin.task_local;
        if matches!(&self.world.class(id).superclass, Some(Type::Class(c, _)) if *c == task_local) {
            let span = self.world.class(id).span;
            self.error(
                "`Task::Local` cannot be subclassed: a key is made by `Task::Local.new`, which gives it its identity",
                span,
            );
        }
        let class = self.world.class(id);
        let mine: Vec<MethodId> = class
            .methods
            .values()
            .chain(class.singleton_methods.values())
            .flatten()
            .copied()
            .collect();
        let ancestors: Vec<ClassId> = self
            .world
            .ancestor_ids(id)
            .into_iter()
            .filter(|a| *a != id)
            .collect();
        for mid in mine {
            let m = self.world.method(mid);
            if m.owner != id {
                continue;
            }
            let mine_quoted = m.block.as_ref().is_some_and(|(_, t)| is_quoted(t));
            let other = ancestors.iter().find_map(|a| {
                let c = self.world.class(*a);
                let table = if m.singleton {
                    &c.singleton_methods
                } else {
                    &c.methods
                };
                table.get(&m.name)?.iter().copied().find(|o| {
                    let o = self.world.method(*o);
                    o.singleton == m.singleton
                        && arities_meet(&o.params, &m.params)
                        && o.block.is_some()
                        && m.block.is_some()
                        && o.block.as_ref().is_some_and(|(_, t)| is_quoted(t)) != mine_quoted
                })
            });
            if let Some(o) = other {
                let owner = self.world.class(self.world.method(o).owner).name.clone();
                let (mname, span) = (m.name.clone(), m.span);
                let how = |q: bool| if q { "a `Quoted`" } else { "a procedure" };
                self.error(
                    format!(
                        "`{mname}` takes its block as {}, but `{owner}#{mname}`, which it overrides, takes {}",
                        how(mine_quoted),
                        how(!mine_quoted)
                    ),
                    span,
                );
            }
        }
    }

    /// An extension's method that implements a module's method (one it
    /// includes, or one of its target's ancestors) takes its block as
    /// that one does, as a `Quoted` or as a procedure (docs/14 §6).
    fn check_quoted_extensions(&mut self) {
        let quoted = self.world.builtin.quoted;
        let is_quoted = |t: &Type| matches!(t, Type::Class(c, _) if *c == quoted);
        let mut errors: Vec<(String, Span, u32)> = Vec::new();
        for e in &self.world.extensions {
            let mut sources: Vec<ClassId> = e
                .includes
                .iter()
                .filter_map(|t| match t {
                    Type::Class(c, _) => Some(*c),
                    _ => None,
                })
                .collect();
            sources.extend(self.world.ancestor_ids(e.target));
            for ids in e.methods.values() {
                for &mid in ids {
                    let m = self.world.method(mid);
                    let Some((_, bt)) = &m.block else { continue };
                    let mine = is_quoted(bt);
                    let other = sources.iter().find_map(|c| {
                        let class = self.world.class(*c);
                        let table = if m.singleton {
                            &class.singleton_methods
                        } else {
                            &class.methods
                        };
                        table.get(&m.name)?.iter().copied().find(|o| {
                            let o = self.world.method(*o);
                            o.extension.is_none()
                                && arities_meet(&o.params, &m.params)
                                && o.block.as_ref().is_some_and(|(_, t)| is_quoted(t) != mine)
                        })
                    });
                    if let Some(o) = other {
                        let owner = self.world.class(self.world.method(o).owner).name.clone();
                        let how = |q: bool| if q { "a `Quoted`" } else { "a procedure" };
                        errors.push((
                            format!(
                                "`{}` takes its block as {}, but `{owner}#{}`, which it implements, takes {}",
                                m.name,
                                how(mine),
                                m.name,
                                how(!mine)
                            ),
                            m.span,
                            m.file,
                        ));
                    }
                }
            }
        }
        for (message, span, file) in errors {
            self.file = file;
            self.error(message, span);
        }
    }

    /// A covariant (`out`) type parameter may appear only where values
    /// come out (results, the parameters of a block the method takes,
    /// lower bounds), a contravariant (`in`) one only where they go in,
    /// and neither in a `var` field. `initialize`, class methods and
    /// private methods are not checked: they see the exact type. In a
    /// class no subclass can have (`World::has_no_subclass`), `Self` is
    /// exactly the class applied to its own parameters, and is read so
    /// (#1777): `-> Cell[Self]` in `data D[out T]` is `-> Cell[D[T]]`,
    /// `T` in an invariant position. (Elsewhere `Self` is narrower than
    /// that, and the `Self` rules refuse it where values go in.)
    fn check_variance(&mut self, id: ClassId) {
        let class = self.world.class(id);
        let params: Vec<(TypeParamId, Variance, String)> = class
            .type_params
            .iter()
            .filter(|p| p.variance != Variance::Invariant)
            .map(|p| (p.id, p.variance, p.name.clone()))
            .collect();
        if params.is_empty() {
            return;
        }
        let class_name = class.name.clone();
        let own_self: HashMap<TypeParamId, Type> = if self.world.has_no_subclass(id) {
            let args = class
                .type_params
                .iter()
                .map(|p| Type::Param(p.id))
                .collect();
            [(SELF_PARAM, Type::Class(id, args))].into_iter().collect()
        } else {
            HashMap::default()
        };
        // (What the walk reports says so where `T` came through `Self`.)
        let via_self = std::cell::Cell::new(false);
        let self_note = own_self
            .get(&SELF_PARAM)
            .map(|t| {
                format!(
                    " (through `Self`, which is `{}` here)",
                    self.world.type_name(t)
                )
            })
            .unwrap_or_default();
        let note = || {
            if via_self.get() {
                self_note.as_str()
            } else {
                ""
            }
        };
        let read = |t: &Type| {
            via_self.set(!own_self.is_empty() && t.mentions_param(SELF_PARAM));
            if own_self.is_empty() {
                t.clone()
            } else {
                t.subst(&own_self)
            }
        };
        // (Each with the method type parameter to take instead, where one
        // serves: for a method, by the class parameter's variance.)
        let mut found: Vec<(String, Span, Option<String>)> = Vec::new();
        // A value is one of its superclass and of the modules it includes:
        // their arguments are results (an upcast must keep it sound).
        let span = class.span;
        for t in class.superclass.iter().chain(&class.includes) {
            let owner = match t {
                Type::Class(c, _) => self.world.class(*c).name.clone(),
                _ => continue,
            };
            self.world.variance_walk(&read(t), 1, &params, &mut |p, _| {
                found.push((
                    format!("`{p}` appears in the type arguments of `{owner}`{}", note()),
                    span,
                    None,
                ))
            });
        }
        for f in &class.fields {
            // A field is read as a result (by its reader, by methods); a
            // `var` one is written too.
            let (pol, what) = if f.mutable {
                (0, "the `var` field")
            } else {
                (1, "a result position of the field")
            };
            self.world
                .variance_walk(&read(&f.ty), pol, &params, &mut |p, _| {
                    found.push((
                        format!("`{p}` appears in {what} `@{}`{}", f.name, note()),
                        f.span,
                        None,
                    ))
                });
        }
        let methods: Vec<MethodId> = class.methods.values().flatten().copied().collect();
        for mid in methods {
            let m = self.world.method(mid);
            if m.owner != id
                || m.name == "initialize"
                || m.visibility == Visibility::Private
                || m.synth != Synth::None
            {
                continue;
            }
            let mut report = |p: &str, pol: i8| {
                let place = if pol > 0 {
                    "a result position"
                } else if pol < 0 {
                    "a parameter position"
                } else {
                    "an invariant position"
                };
                // A covariant `T` where values go in takes a `U >: T`; a
                // contravariant one where they come out, a `U <: T`
                // (#1375).
                let hint = match params.iter().find(|(_, _, n)| n == p).map(|x| x.1) {
                    Some(Variance::Covariant) => Some(format!("`[U >: {p}]`")),
                    Some(Variance::Contravariant) => Some(format!("`[U <: {p}]`")),
                    _ => None,
                };
                found.push((
                    format!("`{p}` appears in {place} of `{}`{}", m.name, note()),
                    m.span,
                    hint,
                ));
            };
            for p in &m.params {
                self.world
                    .variance_walk(&read(&p.ty), -1, &params, &mut report);
            }
            if let Some((_, t)) = &m.block {
                self.world.variance_walk(&read(t), -1, &params, &mut report);
            }
            self.world
                .variance_walk(&read(&m.ret), 1, &params, &mut report);
            for tp in &m.type_params {
                for b in &tp.bounds {
                    self.world.variance_walk(&read(b), -1, &params, &mut report);
                }
                if let Some(l) = &tp.lower {
                    self.world.variance_walk(&read(l), 1, &params, &mut report);
                }
            }
        }
        found.sort_by_key(|(_, span, _)| span.start);
        found.dedup();
        for (what, span, hint) in found {
            let hint = hint
                .map(|h| format!(" (take a method type parameter such as {h} instead)"))
                .unwrap_or_default();
            self.error(
                format!("{what}, against its variance in {class_name}{hint}"),
                span,
            );
        }
    }

    /// `Self` given to a superclass or an included module (`class Foo <
    /// Base[Self]`, `include M[Self]`) reaches the signatures of their
    /// methods, instance and class side, with the arguments substituted: each is asked where
    /// `Self` may appear (`World::self_occurs_contravariantly`, #1765),
    /// as a method declared in the class is, through every ancestor the
    /// written type brings with those arguments. Reported once per
    /// written type, at the class. (Not an extension's `include
    /// M[Self]`: there `Self` is the extended class itself, which no
    /// subclass narrows.)
    fn check_self_through_ancestors(&mut self, id: ClassId) {
        // (Not in a class no subclass can have: `World::has_no_subclass`,
        // #1771.)
        if self.world.has_no_subclass(id) {
            return;
        }
        let class = self.world.class(id);
        let span = class.span;
        let written: Vec<Type> = class
            .superclass
            .iter()
            .chain(&class.includes)
            .cloned()
            .collect();
        let mut found: Vec<(String, String)> = Vec::new();
        for t in &written {
            let Type::Class(c, args) = t else {
                continue;
            };
            if !args.iter().any(|a| a.mentions_param(SELF_PARAM)) {
                continue;
            }
            let mut where_: Vec<String> = Vec::new();
            for (anc, aargs) in self.world.ancestors(*c, args) {
                if !aargs.iter().any(|a| a.mentions_param(SELF_PARAM)) {
                    continue;
                }
                let k = self.world.class(anc);
                let subst: HashMap<TypeParamId, Type> = k
                    .type_params
                    .iter()
                    .map(|p| p.id)
                    .zip(aargs.iter().cloned())
                    .collect();
                // Both sides: a class method of `Base[T]` reached as
                // `Foo.take` takes its `T` as `Self` too.
                let mut names: Vec<(&String, &Vec<MethodId>, &str)> = k
                    .methods
                    .iter()
                    .map(|(n, ms)| (n, ms, "#"))
                    .chain(k.singleton_methods.iter().map(|(n, ms)| (n, ms, ".")))
                    .collect();
                names.sort_by(|a, b| (a.0, a.2).cmp(&(b.0, b.2)));
                for (_, ms, side) in names {
                    for &m in ms {
                        let mi = self.world.method(m);
                        let w = &self.world;
                        let bare = |t: &Type| matches!(t, Type::Param(p) if *p == SELF_PARAM);
                        let bad = mi
                            .params
                            .iter()
                            .any(|p| w.self_occurs_contravariantly(&p.ty.subst(&subst), -1))
                            || mi.block.as_ref().is_some_and(|(_, t)| {
                                w.self_occurs_contravariantly(&t.subst(&subst), -1)
                            })
                            || w.self_occurs_contravariantly(&mi.ret.subst(&subst), 1)
                            || mi.type_params.iter().any(|tp| {
                                tp.bounds
                                    .iter()
                                    .any(|b| w.self_occurs_contravariantly(&b.subst(&subst), 0))
                                    || tp.lower.as_ref().is_some_and(|l| {
                                        let l = l.subst(&subst);
                                        !bare(&l) && w.self_occurs_contravariantly(&l, 0)
                                    })
                            });
                        let shown = format!("`{}{side}{}`", k.name, mi.name);
                        // (Once per name: overloads share it.)
                        if bad && !where_.contains(&shown) {
                            where_.push(shown);
                        }
                    }
                }
            }
            if !where_.is_empty() {
                let verb = if where_.len() == 1 { "takes" } else { "take" };
                found.push((
                    self.world.type_name(t),
                    format!("{} {verb}", where_.join(", ")),
                ));
            }
        }
        for (t, methods) in found {
            self.error(
                format!("`Self` in `{t}` reaches where {methods} a value in: a subclass would receive values of its parent; give the class itself, or a type parameter"),
                span,
            );
        }
    }

    /// The file a pending declaration is in (a cog's root module is in
    /// all of the cog's files).
    fn pending_file(&self, p: &PendingClass<'ast>) -> u32 {
        match p.def {
            PendingDef::CogRoot(file) => file,
            _ => self.world.class(p.id).file,
        }
    }

    /// A class that includes `Shareable`, or inherits it, must be
    /// Shareable by its fields: the promise covers every subclass, so
    /// that a value of a Shareable type is one whatever its class.
    fn check_shareable_promise(&mut self, id: ClassId) {
        let Some(via) = self.world.shareable_promise(id) else {
            return;
        };
        if self.world.class(id).kind == ClassKind::Module {
            return;
        }
        let Some(why) = self.world.shareable_violation(id) else {
            return;
        };
        let class = self.world.class(id);
        let promise = if via == id {
            "it includes `Shareable`".to_string()
        } else {
            format!("`{}` includes `Shareable`", self.world.class(via).name)
        };
        let message = format!(
            "`{}` must be Shareable, since {promise}, but {why}",
            class.name
        );
        let span = class.span;
        self.error(message, span);
    }

    /// What `JSON.generate` will not call (#1333, decided 2026-12-01): a
    /// migration aid tied to the `JSON::Serializable` protocol, a check of
    /// a name, not a type rule (docs/06's `json`). Warned, in the
    /// program's files (not the standard library's), each in the file of
    /// what it names:
    /// - a class that conforms to `JSON::Serializable` at run time but
    ///   whose values the generator does not write by `to_json`: one it
    ///   writes or refuses by itself whatever it includes
    ///   (`World::json_written_as`, `quarz_ir::JSON_STD_CLASSES`: a
    ///   built-in value, `JSON::Value`), said at the program's extension
    ///   including the module; or one whose conformance, or witness, a
    ///   conditional extension makes, which the run time cannot test for a
    ///   value (#1340), said at that extension, naming every such class
    ///   it concerns;
    /// - a method `to_json` a class or a module declares itself (not an
    ///   extension's own method: it takes no part in dynamic dispatch, and
    ///   the generator never called one), an instance method taking no
    ///   required argument (what could implement the requirement), whose
    ///   owner is not a `JSON::Serializable`: for a class, for every value
    ///   (`class_is_a_at_run_time` and `runtime_test_exact`, as the set
    ///   reads); for a module, one that does not include it. A rule about
    ///   the owner (decided on #1333 after three rounds of a rule about
    ///   witnesses), true whoever calls the method: the generator calls a
    ///   `to_json` only through a class including the module. Not one of a
    ///   class the generator writes by itself unless it includes the module
    ///   (`Decimal#to_json`, for direct calls; a subclass's is warned).
    ///
    /// `only`: after a `static` statement generated methods into these
    /// classes (`recheck_classes`), their generated `to_json` methods only
    /// (a statement adds no include and no extension, so no class
    /// conformance changes).
    ///
    /// Nothing without the `json` library loaded.
    fn check_json_hooks(&mut self, only: Option<&[ClassId]>) {
        let Some(ser) = self.world.std_class("JSON::Serializable") else {
            return;
        };
        let std = |w: &World, file: u32| file == 0 || w.std_files.contains(&file);
        let hooked = self.world.json_serializable_classes();
        let module = "the standard library's `JSON::Serializable`";
        let mut warnings: Vec<(String, Span, u32)> = Vec::new();
        if only.is_none() {
            // Classes conforming that are not written by `to_json`, by the
            // place to say it: (message kind, the classes).
            let mut places: Vec<(Span, u32, Option<quarz_ir::JsonWrite>, Vec<String>)> = Vec::new();
            for c in &self.world.classes {
                if matches!(c.kind, ClassKind::Module | ClassKind::Main)
                    || hooked.contains(&c.id)
                    || !self.world.class_is_a_at_run_time(c.id, ser)
                {
                    continue;
                }
                let brings = |e: &ExtensionInfo| {
                    !std(&self.world, e.file)
                        && self.world.class_is_a(c.id, e.target)
                        && e.includes.iter().any(|inc| match inc {
                            Type::Class(k, _) => {
                                *k == ser || self.world.ancestor_ids_at_run_time(*k).contains(&ser)
                            }
                            _ => false,
                        })
                };
                let conditional =
                    |e: &ExtensionInfo| e.type_params.iter().any(|tp| !tp.bounds.is_empty());
                let written = match self.world.json_written_as(c.id) {
                    Some((_, w @ (quarz_ir::JsonWrite::Itself | quarz_ir::JsonWrite::Refused))) => {
                        Some(w)
                    }
                    _ => None,
                };
                // (A class with no witness at all is refused for the missing
                // implementation; one whose conformance or witness no
                // conditional extension makes is not this case.)
                let by_conditional = (self.world.extensions.iter())
                    .any(|e| brings(e) && conditional(e))
                    || (self.world.witnesses_of(c.id).into_iter())
                        .filter(|w| self.world.method(w.1).owner == ser)
                        .any(|(_, _, wit, ext)| {
                            [ext, wit.and_then(|w| self.world.method(w).extension)]
                                .into_iter()
                                .flatten()
                                .any(|e| conditional(&self.world.extensions[e as usize]))
                        });
                if written.is_none() && !by_conditional {
                    continue;
                }
                let place = (self.world.extensions.iter())
                    .filter(|e| brings(e))
                    .max_by_key(|e| conditional(e))
                    .map(|e| (e.span, e.file));
                let Some((span, file)) =
                    place.or_else(|| (!std(&self.world, c.file)).then_some((c.span, c.file)))
                else {
                    continue;
                };
                match places.iter_mut().find(|p| p.0 == span && p.2 == written) {
                    Some(p) => p.3.push(c.name.clone()),
                    None => places.push((span, file, written, vec![c.name.clone()])),
                }
            }
            // (Spans are distinct across files: each unit's positions start
            // at its own base, `load::unit_base(n) = (n + 1) << 22`, so one
            // span names one place in one file.)
            for (span, file, written, names) in places {
                let list = names
                    .iter()
                    .map(|n| format!("`{n}`"))
                    .collect::<Vec<_>>()
                    .join(", ");
                let message = match written {
                    Some(quarz_ir::JsonWrite::Refused) => format!(
                        "`JSON.generate` refuses {list} values (`JSON::GeneratorError`) whatever they include: it does not call `to_json` on them"
                    ),
                    Some(_) => format!(
                        "`JSON.generate` writes {list} values itself whatever they include: it does not call `to_json` on them"
                    ),
                    None => format!(
                        "`JSON.generate` does not call `to_json` on {list} objects: whether one is a `JSON::Serializable`, or which `to_json` it has, depends on a conditional extension's bounds, which the run time does not test"
                    ),
                };
                warnings.push((message, span, file));
            }
        }
        // `to_json` methods whose owner is not a `JSON::Serializable`.
        for m in &self.world.methods {
            let required = m.params.iter().any(|p| {
                matches!(p.kind, ParamKind::Positional | ParamKind::KeywordOnly)
                    && p.default.is_none()
            });
            if m.name != "to_json"
                || m.singleton
                || required
                || m.extension.is_some()
                || std(&self.world, m.file)
                || m.owner == ser
                || only.is_some_and(|cs| m.generated.is_none() || !cs.contains(&m.owner))
            {
                continue;
            }
            let owner = self.world.class(m.owner);
            let conforms = if matches!(owner.kind, ClassKind::Module) {
                self.world.ancestor_ids_at_run_time(m.owner).contains(&ser)
            } else {
                self.world.class_is_a_at_run_time(m.owner, ser)
                    && self
                        .world
                        .runtime_test_exact(m.owner, &self.world.own_args(m.owner), ser)
            };
            let native_own = matches!(
                self.world.json_written_as(m.owner),
                Some((n, quarz_ir::JsonWrite::ItselfUnlessSerializable)) if n == m.owner
            );
            if conforms || native_own {
                continue;
            }
            let name = owner.name.clone();
            warnings.push((
                format!("`{name}#to_json`: `{name}` is not a `JSON::Serializable`, so `JSON.generate` does not call it on `{name}` objects (it is called only through a class that includes {module}); include it in `{name}`"),
                m.span,
                m.file,
            ));
        }
        for (message, span, file) in warnings {
            self.diagnostics
                .push((file, Diagnostic::warning(message, span)));
        }
    }

    /// A class defining `==` defines `hash` too, and the other way round:
    /// a hash's keys and a set's members are compared by them, and equal
    /// values must hash the same (a warning, as Rust's clippy has). It
    /// reads what the keys compare by (`World::key_methods`, #813): the
    /// class's own method is one of them, and nothing of the program's is
    /// the other, inherited or generated included.
    fn check_eq_with_hash(&mut self, id: ClassId) {
        let class = self.world.class(id);
        // A module may bring one, the classes including it the other; a
        // file's top-level `def`s are functions, not its object's.
        if class.file == 0 || matches!(class.kind, ClassKind::Module | ClassKind::Main) {
            return;
        }
        let Some((defined, missing, mid)) = self.eq_hash_verdict(id) else {
            return;
        };
        let span = self.world.method(mid).span;
        let name = self.world.class(id).name.clone();
        self.warning(
            format!("`{name}` defines `{defined}` but not `{missing}`: as a Hash key or a Set member, equal values must hash the same"),
            span,
        );
    }

    /// `check_eq_with_hash`'s verdict: the name class `id` defines, the
    /// name it lacks, and the method defining it.
    fn eq_hash_verdict(&self, id: ClassId) -> Option<(&'static str, &'static str, MethodId)> {
        let own = |m: MethodId| self.world.method(m).owner == id;
        match self.world.key_methods(id) {
            (Some(eq), None) if own(eq) => Some(("==", "hash", eq)),
            (None, Some(hash)) if own(hash) => Some(("hash", "==", hash)),
            _ => None,
        }
    }

    /// Whether instances of `id` are copied by the language or the
    /// implementation, so that a `deinitialize` would run once per copy: a
    /// `data` type, an enum or its variants, a built-in value class, and an
    /// exception class (copied when raised while referred to).
    fn copied_class(&self, id: ClassId) -> bool {
        matches!(
            self.world.class(id).kind,
            ClassKind::Data | ClassKind::Enum | ClassKind::Variant
        ) || self.world.is_value_class(id)
            || id == self.world.builtin.integer
            || self.world.is_exception_class(id)
    }

    /// The `deinitialize` module `ty` brings (itself or a module it
    /// includes), if any, outside the prelude.
    fn deinitializing_module(&self, ty: &Type) -> Option<ClassId> {
        let Type::Class(m, _) = ty else {
            return None;
        };
        let d = self.world.deinitializer(*m)?;
        let dm = self.world.method(d);
        (dm.file != 0).then_some(dm.owner)
    }

    /// A class whose instances are copied (`copied_class`) has no
    /// `deinitialize`, defined or included (a `data` type's or an enum's
    /// own `def` is refused where it is declared): it would run once per
    /// copy (docs/03 §4).
    fn check_copied_deinitialize(&mut self, id: ClassId) {
        if !self.copied_class(id) {
            return;
        }
        let class = self.world.class(id);
        let own = class.methods.get("deinitialize").and_then(|ms| {
            ms.iter()
                .copied()
                .find(|m| !self.world.method(*m).singleton)
        });
        if let Some(m) = own {
            // A data type's or an enum's is an error already.
            if self.world.is_exception_class(id) {
                let span = self.world.method(m).span;
                self.error(
                    "an exception class cannot define `deinitialize`: an exception is copied when raised while referred to, so it would run once per copy",
                    span,
                );
            }
            return;
        }
        let includes = class.includes.clone();
        let span = class.span;
        let name = class.name.clone();
        for inc in &includes {
            if let Some(owner) = self.deinitializing_module(inc) {
                let module = self.world.class(owner).name.clone();
                self.error(
                    format!("`{name}` cannot include `{module}`, which defines `deinitialize`: its values are copied, so it would run once per copy"),
                    span,
                );
                return;
            }
        }
    }

    /// `override` on an extension's own method: it replaces nothing (it
    /// takes no part in dispatch, docs/01 §7), so the word is an error
    /// there (#552).
    fn check_extensions_override_words(&mut self) {
        let mut marked: Vec<MethodId> = self
            .world
            .extensions
            .iter()
            .flat_map(|e| e.methods.values().flatten().copied())
            .filter(|&m| self.world.method(m).is_override)
            .collect();
        marked.sort_by_key(|&m| {
            let mi = self.world.method(m);
            (mi.file, mi.span.start)
        });
        marked.dedup();
        for m in marked {
            let mi = self.world.method(m);
            let message = format!(
                "{}: an extension's own methods replace nothing (docs/01 §7)",
                self.world.shown_override_def(m)
            );
            self.diagnostics
                .push((mi.file, Diagnostic::error(message, mi.span)));
        }
    }

    /// `check_copied_deinitialize` for the modules extensions include: a
    /// copied class as the target, or a module some copied class includes
    /// (the prelude's too: `Exception` includes `Shareable`).
    fn check_extensions_deinitialize(&mut self) {
        for (ext, ty, span, file) in self.ext_includes.clone() {
            let Some(owner) = self.deinitializing_module(&ty) else {
                continue;
            };
            let target = self.world.extensions[ext as usize].target;
            let copied = if self.copied_class(target) {
                Some(target)
            } else {
                (0..self.world.classes.len() as ClassId).find(|&c| {
                    c != target
                        && self.copied_class(c)
                        && self
                            .world
                            .ancestors(c, &[])
                            .iter()
                            .any(|(a, _)| *a == target)
                })
            };
            let Some(copied) = copied else {
                continue;
            };
            self.file = file;
            let target_name = self.world.class(target).name.clone();
            let module = self.world.class(owner).name.clone();
            let message = if copied == target {
                format!("`{target_name}` cannot include `{module}`, which defines `deinitialize`: its values are copied, so it would run once per copy")
            } else {
                let by = self.world.class(copied).name.clone();
                format!("`{target_name}` cannot include `{module}`, which defines `deinitialize`: `{by}` includes `{target_name}`, and its values are copied, so it would run once per copy")
            };
            self.error(message, span);
        }
    }

    /// An extension that makes its target include a Shareable module
    /// promises that the target is Shareable: it must be by its fields,
    /// its parameters by the extension's bounds (#1833, decided
    /// 2026-12-14), by the check a class's own include gets
    /// (`World::shareable_violation_at`). The promise is global at run
    /// time, so every class below the target is held to it too, wherever
    /// and whenever it is declared (another cog, an extension under
    /// `using`, a later REPL input) and after a `static` statement adds a
    /// field: a new extension is checked here against the classes that
    /// exist and are not `pending`; a pending or rechecked class against
    /// every extension (`check_shareable_extensions_of`).
    ///
    /// An approximation for a class below the target: it is judged by its
    /// own parameters and bounds, not by whether the arguments it gives
    /// the target meet the extension's bounds. So it refuses more than the
    /// exact rule, never less: `class Holder < Box[Counter]` under
    /// `extension Box[T <: Shareable]` is refused though no `Holder` is a
    /// value of the module. quarz#1841 makes it exact. (An enum's
    /// variants are judged with the enum, by the extension's arguments.)
    fn check_shareable_extensions(&mut self, pending: &[ClassId]) {
        for (ext, ty, span, file) in std::mem::take(&mut self.ext_includes) {
            let Type::Class(mid, _) = ty else {
                continue;
            };
            if self.world.shareable_promise(mid).is_none() {
                continue;
            }
            let target = self.world.extensions[ext as usize].target;
            let reached: Vec<ClassId> = (self.world.classes.iter())
                .map(|c| c.id)
                .filter(|&c| !pending.contains(&c) && self.under_extension(c, target))
                .collect();
            let found = reached
                .into_iter()
                .find_map(|c| self.shareable_under_extension(ext, c).map(|why| (c, why)));
            if let Some((c, why)) = found {
                self.report_shareable_extension(ext, mid, c, &why, span, file);
            }
        }
    }

    /// `check_shareable_extensions` for one class, pending or rechecked,
    /// against every extension that includes a Shareable module and
    /// reaches it, once per such module, as a class's own includes are
    /// reported. A class below the target whose superclass is reported
    /// under the same extension is not reported again: the cause is the
    /// superclass's.
    fn check_shareable_extensions_of(&mut self, id: ClassId) {
        // (The extensions that include a Shareable module first: usually
        // none, and the ancestors are read only for them.)
        let promising: Vec<(ExtensionId, Vec<ClassId>)> = (self.world.extensions.iter())
            .map(|e| {
                let mods = (e.includes.iter())
                    .filter_map(|ty| match ty {
                        Type::Class(m, _) if self.world.shareable_promise(*m).is_some() => Some(*m),
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                (e.id, mods)
            })
            .filter(|(_, mods)| !mods.is_empty())
            .collect();
        for (ext, mods) in promising {
            let target = self.world.extensions[ext as usize].target;
            if !self.under_extension(id, target) {
                continue;
            }
            let Some(why) = self.shareable_under_extension(ext, id) else {
                continue;
            };
            if id != target {
                let sup = match &self.world.class(id).superclass {
                    Some(Type::Class(sc, _)) => Some(*sc),
                    _ => None,
                };
                if let Some(sc) = sup {
                    if self.under_extension(sc, target)
                        && self.shareable_under_extension(ext, sc).is_some()
                    {
                        continue;
                    }
                }
            }
            for mid in mods {
                // (At the include, when this check recorded it; else at
                // the extension.)
                let site = (self.world.include_sites.iter()).find_map(|(s, m, span, file)| {
                    (*s == IncludeSite::Extension(ext) && *m == mid).then_some((*span, *file))
                });
                let info = &self.world.extensions[ext as usize];
                let (span, file) = site.unwrap_or((info.span, info.file));
                self.report_shareable_extension(ext, mid, id, &why, span, file);
            }
        }
    }

    /// Whether an extension of `target` makes a value of `c` a value of
    /// what it includes: the target, and a class below it but the target's
    /// own variants (judged with it).
    fn under_extension(&self, c: ClassId, target: ClassId) -> bool {
        let class = self.world.class(c);
        if class.kind == ClassKind::Module {
            return false;
        }
        c == target
            || (class.variant_of != Some(target)
                && (self.world.ancestors(c, &[]).iter()).any(|(a, _)| *a == target))
    }

    /// Why `c` is not Shareable under extension `ext`: the target by the
    /// extension's arguments, a class below it by its own parameters (the
    /// approximation of `check_shareable_extensions`).
    fn shareable_under_extension(&mut self, ext: ExtensionId, c: ClassId) -> Option<String> {
        let info = &self.world.extensions[ext as usize];
        let args: Vec<Type> = if c == info.target {
            info.target_args.clone()
        } else {
            (self.world.class(c).type_params.iter())
                .map(|p| Type::Param(p.id))
                .collect()
        };
        self.world.shareable_violation_at(c, Some(&args))
    }

    fn report_shareable_extension(
        &mut self,
        ext: ExtensionId,
        mid: ClassId,
        c: ClassId,
        why: &str,
        span: Span,
        file: u32,
    ) {
        let target = self.world.extensions[ext as usize].target;
        let what = if c == target {
            format!("`{}`", self.world.class(target).name)
        } else {
            format!(
                "`{}` (through its subclass `{}`)",
                self.world.class(target).name,
                self.world.class(c).name
            )
        };
        let message = format!(
            "{what} cannot include `{}`, which is Shareable: {why}",
            self.world.class(mid).name
        );
        let saved = std::mem::replace(&mut self.file, file);
        self.error(message, span);
        self.file = saved;
    }

    fn warning(&mut self, message: impl Into<String>, span: Span) {
        self.diagnostics
            .push((self.file, Diagnostic::warning(message, span)));
    }

    /// A concrete class must implement every abstract method it inherits
    /// or includes, and on its class side the abstract class methods of
    /// the modules it includes. Including a module that has no methods (a
    /// namespace of types and constants) is pointless, and said so with a
    /// warning.
    /// The declaration-time checks of `classes` again, after a `static`
    /// statement generated members into one of them (docs/14 §5): each
    /// with its descendants and the classes that include it, since what
    /// they inherit changed.
    pub fn recheck_classes(&mut self, classes: &[ClassId]) {
        self.reinclude_refused.clear();
        let mut todo: Vec<ClassId> = Vec::new();
        for &c in classes {
            if !todo.contains(&c) {
                todo.push(c);
            }
        }
        let mut i = 0;
        while i < todo.len() {
            let c = todo[i];
            i += 1;
            for k in &self.world.classes {
                let inherits = k.superclass.iter().chain(&k.includes);
                if inherits
                    .clone()
                    .any(|t| matches!(t, Type::Class(id, _) if *id == c))
                    && !todo.contains(&k.id)
                {
                    todo.push(k.id);
                }
            }
        }
        todo.sort_unstable();
        let rechecked = todo.clone();
        for id in todo {
            let class = self.world.class(id);
            self.file = class.file;
            // The shareable promise is checked from scratch: a field may
            // have been added.
            self.world.class_mut(id).shareable = None;
            // (Known again at once for a `data` type or enum, which
            // `World::derived_shareable` reads.)
            self.world.ensure_shareable_known(&[id]);
            let file = self.world.class(id).file;
            *self.world.active_extensions.get_mut() = self.world.group_extensions(file);
            // A class whose conformance waits for its file's statements
            // (`World::conformance_deferred`, docs/14 §5) is checked once
            // they all ran, not after each: a later one may generate what
            // it still lacks.
            if !self.world.conformance_deferred.contains(&id) {
                self.check_conformance_of(id);
            }
            self.check_shareable_promise(id);
            self.check_shareable_extensions_of(id);
            self.check_variance(id);
            self.check_self_through_ancestors(id);
            self.check_quoted_overrides(id);
            self.check_override_returns(id);
            self.check_partial_includes(id, false);
            self.check_include_overrides(id);
            self.check_class_include_overrides(id);
            self.check_class_side_overrides(id);
            self.check_copied_deinitialize(id);
            if !self.world.conformance_deferred.contains(&id) {
                self.check_eq_with_hash(id);
            }
            self.check_duplicate_methods(id);
            self.world.active_extensions.get_mut().clear();
        }
        // (A generated `to_json` is warned as a written one, #1333.)
        self.check_json_hooks(Some(classes));
        // (No `check_kept_block_pairs` here: a `static` statement makes no
        // class and no include, and a method it generates takes no block,
        // docs/14 §5, so it makes no pair a method keeping its block is in.
        // The visibility rule does: a generated method has one, #1578.)
        let pairs = dispatch_pairs(&self.world);
        self.check_visibility_pairs(Some(&rechecked), &pairs);
    }

    fn check_conformance(&mut self, p: &PendingClass<'ast>) {
        let mut included: Vec<(ClassId, Vec<Type>, Span)> = Vec::new();
        // Namespace modules used as mixins.
        for expr in self.mixin_body(p) {
            let ExprKind::Mixin {
                kind: MixinKind::Include,
                types,
            } = &expr.kind
            else {
                continue;
            };
            for t in types {
                let Some(Type::Class(mid, margs)) = self.resolve_type_quietly(p.id, t) else {
                    continue;
                };
                included.push((mid, margs.clone(), t.span));
                self.class_includes.entry(p.id).or_default().push((
                    mid,
                    Type::Class(mid, margs.clone()),
                    t.span,
                    self.file,
                ));
                (self.world.include_sites).push((IncludeSite::Class(p.id), mid, t.span, self.file));
                let module = self.world.class(mid);
                if module.kind != ClassKind::Module {
                    continue;
                }
                // (Its class methods are the class's: docs/01 §6.)
                let adds = !module.methods.is_empty()
                    || !module.includes.is_empty()
                    || !module.singleton_methods.is_empty();
                if !adds && !module.members.is_empty() {
                    self.warning(
                        format!(
                            "`{}` has no methods, so including it adds nothing; \
                             it is a namespace, use `{}::Name` instead",
                            module.name, module.name
                        ),
                        t.span,
                    );
                }
            }
        }
        // A class with `static` statements in an ancestor (itself
        // included) may get the implementations it lacks from them
        // (docs/14 §5): checked after they ran.
        let with_statements: Vec<ClassId> =
            self.world.static_stmts.iter().map(|s| s.class).collect();
        let deferred = !with_statements.is_empty()
            && self
                .world
                .ancestors(p.id, &[])
                .iter()
                .any(|(anc, _)| with_statements.contains(anc));
        if deferred {
            self.world.conformance_deferred.push(p.id);
        } else {
            self.check_conformance_of(p.id);
        }
        self.check_reinclude(p.id, &included);
    }

    /// The conformance of `classes`, deferred when they were declared
    /// (`World::conformance_deferred`), checked now, with the warning
    /// for a `==` without a `hash` or the other way round (the statements
    /// may have generated either).
    pub fn recheck_conformance(&mut self, classes: &[ClassId]) {
        self.reinclude_refused.clear();
        for &id in classes {
            let class = self.world.class(id);
            self.file = class.file;
            let file = class.file;
            *self.world.active_extensions.get_mut() = self.world.group_extensions(file);
            self.check_conformance_of(id);
            self.check_eq_with_hash(id);
            self.world.active_extensions.get_mut().clear();
        }
    }

    /// The conformance of class `id` to what it inherits: the abstract
    /// methods its ancestors leave to it, implemented.
    fn check_conformance_of(&mut self, id: ClassId) {
        let class = self.world.class(id).clone();
        let concrete = match class.kind {
            ClassKind::Class => !class.is_abstract,
            ClassKind::Data | ClassKind::Variant => true,
            ClassKind::Module | ClassKind::Enum | ClassKind::Main => false,
        };
        if concrete {
            // Instance side: abstract methods of ancestors.
            let ancestors: Vec<ClassId> = self
                .world
                .ancestors(id, &[])
                .into_iter()
                .map(|(id, _)| id)
                .collect();
            let mut missing: Vec<(String, ClassId)> = Vec::new();
            let mut found_impls: Vec<(MethodId, MethodId, ClassId)> = Vec::new();
            let mut inherited_impls: Vec<(MethodId, MethodId, ClassId)> = Vec::new();
            // (The ancestors with their arguments, once for every abstract
            // method.)
            let own_args: Vec<Type> = class
                .type_params
                .iter()
                .map(|p| Type::Param(p.id))
                .collect();
            let typed = self.world.ancestors(id, &own_args);
            // (Requirements from the class's own side (a module it includes
            // itself, or a superclass) that an extension's method would
            // implement: refused, rule A.)
            let own_side: Vec<ClassId> = self
                .world
                .ancestors_with_no_extensions(id)
                .into_iter()
                .map(|(k, _)| k)
                .collect();
            let mut by_extension: Vec<(String, ClassId, String)> = Vec::new();
            // (A requirement dispatch's walk finds nothing for, while the
            // lookup by name finds a method: the requirement, its owner,
            // the method passed over. Read only to word the error.)
            let mut passed: Vec<(MethodId, ClassId, MethodId)> = Vec::new();
            // (Dispatch's tables over the world as it stands, for this
            // class only: never kept across a declaration, #1890.)
            let world = &self.world;
            let tables = crate::dispatch::DispatchWorld::new(world);
            // (A class #1838's check refuses, or one below it: that error
            // stands for the include, and a method passed over is not said
            // again, `reinclude_refused`; a requirement nothing of the name
            // answers is.)
            let reincluded = (self.world.superclass_chain(id).iter())
                .any(|c| self.reinclude_refused.contains(c));
            // (The witness record's entries for the class, once.)
            let record = self.world.witnesses_of(id);
            for anc in &ancestors {
                for ids in self.world.class(*anc).methods.values() {
                    for mid in ids {
                        let m = self.world.method(*mid);
                        if !m.is_abstract {
                            continue;
                        }
                        // The witness: the record's (`World::witnesses_of`)
                        // for a module's requirement, the conformance that
                        // holds for the class (its own, or the one an
                        // extension makes, whose witness R0 chose by type,
                        // #679's decision (k2)); `own_witness` for an
                        // abstract superclass's. None: nothing implements
                        // it (a method taking the calls by arity only is no
                        // witness, the decision of 2026-11-14 on #536).
                        // (Which table the run time answers the requirement
                        // by: `dispatch_target`'s split, asked of the same
                        // predicate, #1890.)
                        let by_record = tables.in_witness_rows(id, *mid);
                        let (witness, by_conformance) = if by_record {
                            match record.iter().find(|(_, r, _, _)| r == mid) {
                                Some((_, _, w, src)) => (*w, *src),
                                None => (None, None),
                            }
                        } else {
                            (self.world.own_witness(id, *mid), None)
                        };
                        // The class's own conformance, witnessed by `j`,
                        // with an active extension's method of the shape
                        // on an ancestor strictly before `j`'s owner:
                        // refused by rule A, as main's walk by arity
                        // refused it (the user's decision of 2026-11-15
                        // on #720, recorded on #536). A call through the
                        // module dispatches to the class side's method
                        // (the witness, a subclass's over an extension of
                        // a superclass, which takes no part in dispatch),
                        // while a call typed by the class binds
                        // statically to the extension's method; main's
                        // verdict is kept while that picture holds. This
                        // is the by-type form of main's order-dependent
                        // rule: it refuses every program main refused for
                        // it, and also a few main refused for another
                        // reason only (its walk stopped at an overload
                        // taking the calls by arity), the direction of
                        // more refusals. An extension of the witness's
                        // owner itself (the same position) is not refused
                        // here, as on main.
                        // (Neither an extension's own method, for the
                        // conformance it makes, nor an extension's
                        // conformance, which R0 checked.)
                        let rule_a = match witness {
                            Some(j)
                                if own_side.contains(anc)
                                    && by_conformance.is_none()
                                    && self.world.method(j).extension.is_none() =>
                            {
                                self.taken_extension(&ancestors, *mid, Some(j))
                            }
                            _ => None,
                        };
                        if let Some(e) = rule_a {
                            by_extension.push((
                                m.name.clone(),
                                *anc,
                                self.world.extension_label(e),
                            ));
                            continue;
                        }
                        // A requirement the run time answers by the walk
                        // (`find_override_in`; an abstract class's, or a
                        // module's outside the row): implemented when the
                        // walk finds a method for it, and only then. The
                        // walk takes a method the override table pairs with
                        // the requirement (checked at the override) or one
                        // an include pair puts over it (checked here, in the
                        // class's frame); nothing unpaired is an
                        // implementation any more, neither a method only
                        // standing in front (#1890, #1884) nor an overload
                        // taking the calls by type (#1892).
                        if !by_record {
                            let found = tables.find_override(id, *mid);
                            world.dispatch_asked.borrow_mut().push((id, *mid, found));
                            match found {
                                // (An extension's method the walk takes
                                // (an always-active extension's, paired
                                // over the requirement, whose bound may not
                                // even hold for the class) is no
                                // implementation of the class's own side:
                                // rule A's refusal, as on main.)
                                Some(w) if world.method(w).extension.is_some() => {
                                    let e = world.method(w).extension.unwrap();
                                    by_extension.push((
                                        m.name.clone(),
                                        *anc,
                                        world.extension_label(e),
                                    ));
                                }
                                Some(w) => {
                                    if !world.overrides(w).contains(mid) {
                                        inherited_impls.push((w, *mid, *anc));
                                    }
                                }
                                None => match witness {
                                    None if own_side.contains(anc) => {
                                        match self.taken_extension(&ancestors, *mid, None) {
                                            Some(e) => by_extension.push((
                                                m.name.clone(),
                                                *anc,
                                                self.world.extension_label(e),
                                            )),
                                            None => missing.push((m.name.clone(), *anc)),
                                        }
                                    }
                                    None => missing.push((m.name.clone(), *anc)),
                                    Some(_) if reincluded => {}
                                    Some(j) => passed.push((*mid, *anc, j)),
                                },
                            }
                            continue;
                        }
                        match witness {
                            // An extension's method (active where the class
                            // is declared) of the name would have been taken
                            // for it: on the class's own side, an extension's
                            // method never is its implementation (rule A,
                            // the user's decision of 2026-11-13), said so.
                            None if own_side.contains(anc) => {
                                match self.taken_extension(&ancestors, *mid, None) {
                                    Some(e) => by_extension.push((
                                        m.name.clone(),
                                        *anc,
                                        self.world.extension_label(e),
                                    )),
                                    None => missing.push((m.name.clone(), *anc)),
                                }
                            }
                            // A conformance an extension makes that R0
                            // refused for this requirement: its error, at
                            // the extension, says it once for every class
                            // under the target. (One R0 accepted, through an
                            // `abstract def` of the target, leaves it to the
                            // class: reported here.)
                            None if by_conformance
                                .is_some_and(|e| self.r0_refused.contains(&(e, *mid))) => {}
                            None => missing.push((m.name.clone(), *anc)),
                            // An extension's own method, for the conformance
                            // it makes (docs/01 §7's exception; #665's
                            // decision (α)): checked in the extension's view
                            // below.
                            Some(j) if self.world.method(j).extension.is_some() => {
                                found_impls.push((j, *mid, *anc));
                            }
                            // A conformance an extension makes, witnessed by
                            // a method of the target's side or of the
                            // extension's modules: R0 checked it by type.
                            Some(_) if by_conformance.is_some() => {}
                            // A module's requirement the record answers, its
                            // witness one the override table does not pair
                            // with it (a concrete method further up, or one
                            // taking the calls by type, which the record
                            // ships and the run time calls): checked here,
                            // in the class's frame.
                            Some(j) => {
                                let further = ancestors
                                    .iter()
                                    .position(|a| *a == self.world.method(j).owner)
                                    > ancestors.iter().position(|a| a == anc);
                                if further || !self.world.overrides(j).contains(mid) {
                                    inherited_impls.push((j, *mid, *anc));
                                }
                            }
                        }
                    }
                }
            }
            // An abstract method from the class's own side (a module it
            // includes itself, or a superclass) is implemented on that side
            // (its own methods, own includes, superclasses); an extension's
            // method never is its implementation (rule A, the user's
            // decision of 2026-11-13).
            // A requirement the walk finds nothing for, while a method of
            // the name stands in the class's lookup (`own_witness`): the
            // verdict is the walk's; the positions below only choose the
            // sentence (#1890).
            // (By name, as the other errors here are said.)
            passed.sort_by(|x, y| {
                let n = |m: MethodId| &self.world.method(m).name;
                (n(x.0), x).cmp(&(n(y.0), y))
            });
            passed.dedup();
            for (abs, anc, j) in passed {
                let text = self.passed_over_text(id, &class.name, &typed, abs, anc, j);
                self.error(text, class.span);
            }
            by_extension.sort();
            by_extension.dedup();
            for (name, anc, ext) in by_extension {
                let owner = self.world.class(anc).name.clone();
                let from = if self.world.class(anc).kind == ClassKind::Module {
                    format!("the module `{owner}` it includes itself")
                } else {
                    format!("its superclass `{owner}`")
                };
                self.error(
                    format!(
                        "`{}` has `{owner}#{name}` from {from}, so it is implemented in `{}` (its own methods, includes or superclasses), not by {ext}'s method",
                        class.name, class.name
                    ),
                    class.span,
                );
            }
            for (i, abs, anc) in inherited_impls {
                let Some((_, aargs)) = typed.iter().find(|(c, _)| *c == anc) else {
                    continue;
                };
                let aargs = aargs.clone();
                let own = Type::Class(id, own_args.clone());
                let ims = self.world.method(i);
                // (`i` is written in its owner's parameters: seen from here.)
                let owner = ims.owner;
                let iargs = typed
                    .iter()
                    .find(|(c, _)| *c == owner)
                    .map(|(_, a)| a.clone());
                self.check_implementation_seen(i, abs, anc, &aargs, own, owner, iargs);
            }
            // (An extension's method implements it whatever its signature,
            // at run time: it must take and return what it declares.)
            for (i, abs, anc) in found_impls {
                let im = self.world.method(i);
                let Some(ext) = im.extension else { continue };
                if im.file == 0 {
                    continue;
                }
                let e = self.world.extensions[ext as usize].clone();
                let view = self.extension_ancestors(&e);
                if let Some((_, aargs)) = view.iter().find(|(c, _)| *c == anc) {
                    let aargs = aargs.clone();
                    let own = Type::Class(e.target, e.target_args.clone());
                    self.check_implementation(i, abs, anc, &aargs, own);
                }
            }
            missing.sort();
            missing.dedup();
            for (name, owner) in missing {
                self.error(
                    format!(
                        "`{}` must implement `{name}` (abstract in `{}`)",
                        class.name,
                        self.world.class(owner).name
                    ),
                    class.span,
                );
            }
        }
        // Class side: the abstract class methods of included modules
        // (`abstract def self.name`) must be implemented as class methods
        // (or by another included module), by a concrete class as on the
        // instance side (an abstract one's concrete subclasses are checked
        // with the modules of their whole chain).
        if class.kind != ClassKind::Module {
            // The modules whose class methods the class answers for, with
            // their arguments: those of its own side (`World::class_own_side`
            // with the modules' arguments, the declared view), the modules
            // it and its superclasses include themselves; an extension's
            // modules' are completed at the extension, #504. What runs for
            // each is `World::class_method_target`, below: the class side's
            // twin of the instance side's witness (`own_witness_in` over
            // `View::Lookup`), the answer the witness net and the runtime
            // read (#733).
            let modules: Vec<(ClassId, Vec<Type>)> = self
                .world
                .resolution(id, &[], View::Declared)
                .into_iter()
                .filter(|(c, _)| self.world.class(*c).kind == ClassKind::Module)
                .collect();
            // (The class object's dispatch order, where rule A's order
            // check places an extension's target and the witness's owner.)
            let dispatch = self.world.class_dispatch_order(id);
            let mut missing: Vec<(String, ClassId)> = Vec::new();
            let mut by_extension: Vec<(String, ClassId, String)> = Vec::new();
            let mut class_impls: Vec<(MethodId, MethodId, ClassId, Vec<Type>)> = Vec::new();
            for (mid, margs) in modules {
                let ids: Vec<MethodId> = self
                    .world
                    .class(mid)
                    .singleton_methods
                    .values()
                    .flatten()
                    .copied()
                    .filter(|&m| self.world.method(m).owner == mid)
                    .collect();
                for abs in ids {
                    let m = self.world.method(abs);
                    // What a call of it on the class object runs: one the
                    // override table pairs with it, of the class's chain, a
                    // module it includes or a top-level extension's module
                    // (its own side, as the instance side's witness reads,
                    // #672), else itself.
                    let runs =
                        self.world
                            .class_method_target(&|k| self.world.overrides(k), id, abs);
                    // Rule A's order check, as on the instance side: the
                    // class's own conformance, implemented by `runs`, with
                    // an active extension's class method of the shape on an
                    // ancestor strictly before `runs`'s owner in the class
                    // object's dispatch order (`taken_extension`, whose
                    // `takes_calls_by_shape` keeps to the requirement's side).
                    let rule_a = if m.is_abstract
                        && !class.is_abstract
                        && runs != abs
                        && self.world.method(runs).extension.is_none()
                    {
                        self.taken_extension(&dispatch, abs, Some(runs))
                    } else {
                        None
                    };
                    if let Some(e) = rule_a {
                        by_extension.push((m.name.clone(), mid, self.world.extension_label(e)));
                        continue;
                    }
                    if runs != abs {
                        class_impls.push((runs, abs, mid, margs.clone()));
                    } else if m.is_abstract && !class.is_abstract {
                        missing.push((m.name.clone(), mid));
                    }
                }
            }
            // A concrete class implements every abstract class method an
            // abstract superclass leaves to it (#1898): implemented exactly
            // when what a call on the class object runs
            // (`class_method_target`, the answer the run time ships in
            // `class_override_rows`) is a method other than the
            // requirement, as on the instance side (#1890). The two cannot
            // differ: the class object's order (`class_dispatch_order`) is
            // `View::Lookup`'s, which no active extension changes, and only
            // the top-level unconditional extensions' modules, global at
            // run time, are in it. Whether the method found takes the
            // requirement's calls by type is the override checks' (an
            // override of it is one: `check_override_returns` and the
            // others, through `report_override_fault`).
            let mut missing_in_class: Vec<(String, ClassId, MethodId)> = Vec::new();
            let mut super_by_extension: Vec<(String, ClassId, String)> = Vec::new();
            if !class.is_abstract {
                for anc in self.world.superclass_chain(id) {
                    let a = self.world.class(anc);
                    if a.kind == ClassKind::Module || !a.is_abstract {
                        continue;
                    }
                    for &abs in a.singleton_methods.values().flatten() {
                        let m = self.world.method(abs);
                        if m.owner != anc || !m.is_abstract {
                            continue;
                        }
                        let runs =
                            self.world
                                .class_method_target(&|k| self.world.overrides(k), id, abs);
                        let found = !self.world.method(runs).is_abstract;
                        // Rule A, as on the instance side and the module
                        // arm above (`taken_extension`): an active
                        // extension's class method of the shape on an
                        // ancestor before what runs (or anywhere, where
                        // nothing does) implements nothing. (What runs is
                        // never an extension's method here: for a class's
                        // own class method `class_method_target` walks the
                        // class object's dispatch order, classes and
                        // modules; an extension's witness answers only for
                        // a module's method. Kept as the module arm has it.)
                        let before =
                            (found && self.world.method(runs).extension.is_none()).then_some(runs);
                        let rule_a = if found && before.is_none() {
                            None
                        } else {
                            self.taken_extension(&dispatch, abs, before)
                        };
                        if let Some(e) = rule_a {
                            super_by_extension.push((
                                m.name.clone(),
                                anc,
                                self.world.extension_label(e),
                            ));
                        } else if !found {
                            missing_in_class.push((m.name.clone(), anc, abs));
                        }
                    }
                }
            }
            super_by_extension.sort();
            super_by_extension.dedup();
            for (name, owner, ext) in super_by_extension {
                let owner = self.world.class(owner).name.clone();
                self.error(
                    format!(
                        "`{}` has `{owner}.{name}` from its superclass `{owner}`, so it is implemented in `{}` (its own class methods, includes or superclasses), not by {ext}'s class method",
                        class.name, class.name
                    ),
                    class.span,
                );
            }
            missing_in_class.sort();
            // (One error per name and owner, as before the text named
            // what stands: of two abstract overloads, the one an overload
            // stands for, else one a hidden method stands for, else the
            // first: the same text in any order of the declarations.)
            let mut texts: Vec<((String, ClassId), String, u8)> = Vec::new();
            for (name, owner, abs) in missing_in_class {
                let mut text = format!(
                    "`{}` must implement `self.{name}` (abstract in `{}`)",
                    class.name,
                    self.world.class(owner).name
                );
                // What stands in the requirement's place, said as the
                // instance side says it (`passed_over_text`): a class method
                // of the name that takes the requirement's place
                // (`World::takes_place_of`, the instance side's witness
                // test) from the class up to the requirement's owner (the
                // owner's own included) is an overload (the first from the
                // class); one above the owner is hidden by the abstract
                // declaration. A method of the name that does not take its
                // place is not named, as on the instance side. (Class
                // methods cannot mention the class's type parameters: the
                // parameters are shown as declared. A module's class method
                // the class includes is not named, a known limit.)
                let id_sub = |t: &Type| t.clone();
                let want = self.params_text(self.world.method(abs), &id_sub);
                let chain = self.world.superclass_chain(id);
                let at = chain
                    .iter()
                    .position(|k| *k == owner)
                    .unwrap_or(chain.len());
                let none = HashMap::default();
                // (A method's own type parameters stand for the
                // requirement's, in order, as `World::own_witness_in` maps
                // them on the instance side.)
                let renamed = |o: MethodId| {
                    let (om, am) = (self.world.method(o), self.world.method(abs));
                    let mut sub: HashMap<TypeParamId, Type> = HashMap::default();
                    if om.type_params.len() == am.type_params.len() {
                        for (p, q) in om.type_params.iter().zip(&am.type_params) {
                            sub.insert(p.id, Type::Param(q.id));
                        }
                    }
                    sub
                };
                let standing = |k: ClassId| {
                    (self
                        .world
                        .class(k)
                        .singleton_methods
                        .get(&name)
                        .into_iter()
                        .flatten())
                    .copied()
                    .find(|&o| {
                        o != abs
                            && !self.world.method(o).is_abstract
                            && self.world.method(o).owner == k
                            && self.world.takes_place_of(
                                self.world.method(o),
                                &renamed(o),
                                self.world.method(abs),
                                &none,
                            )
                    })
                };
                let overload = chain[..(at + 1).min(chain.len())]
                    .iter()
                    .find_map(|&k| standing(k));
                let hidden = (chain.get(at + 1..).into_iter().flatten()).find_map(|&k| standing(k));
                if let Some(o) = overload {
                    text = format!(
                        "{text}: `{}.{}` is another overload, not an override of `self.{want}`; write `override def self.{want}`",
                        self.world.class(self.world.method(o).owner).name,
                        self.params_text(self.world.method(o), &id_sub)
                    );
                } else if let Some(o) = hidden {
                    text = format!(
                        "{text}: `{}.{name}`, a superclass's, is hidden by the abstract declaration; define it in `{}` or in a module it includes",
                        self.world.class(self.world.method(o).owner).name,
                        class.name
                    );
                }
                let rank = if overload.is_some() {
                    2
                } else {
                    u8::from(hidden.is_some())
                };
                texts.push(((name, owner), text, rank));
            }
            let mut said: HashSet<(String, ClassId)> = HashSet::default();
            for (key, _, _) in texts.clone() {
                if !said.insert(key.clone()) {
                    continue;
                }
                // (`max_by_key` keeps the last of equals: reversed, the
                // first declared.)
                let (_, text, _) = (texts.iter().rev())
                    .filter(|(k, _, _)| *k == key)
                    .max_by_key(|(_, _, rank)| *rank)
                    .expect("a text per name and owner");
                self.error(text.clone(), class.span);
            }
            missing.sort();
            missing.dedup();
            for (name, owner) in missing {
                self.error(
                    format!(
                        "`{}` must implement `self.{name}` (abstract in the included module `{}`)",
                        class.name,
                        self.world.class(owner).name
                    ),
                    class.span,
                );
            }
            by_extension.sort();
            by_extension.dedup();
            for (name, owner, ext) in by_extension {
                let owner = self.world.class(owner).name.clone();
                self.error(
                    format!(
                        "`{}` has `{owner}.{name}` from the module `{owner}` it includes itself, so it is implemented in `{}` (its own class methods, includes or superclasses), not by {ext}'s class method",
                        class.name, class.name
                    ),
                    class.span,
                );
            }
            // (What runs in place of an included module's class method must
            // take and return what that one declares.)
            let own_args: Vec<Type> = class
                .type_params
                .iter()
                .map(|p| Type::Param(p.id))
                .collect();
            // (Each seen from the class, as on the instance side: the
            // requirement's module and what runs's owner with their
            // arguments in the class's own parameters, along the class
            // object's dispatch order, where `runs` was found.)
            let typed = self.world.resolution(id, &own_args, View::Lookup);
            for (i, abs, module, margs) in class_impls {
                // (A pair another check reported is not reported again, as
                // `check_implementation` skips it.)
                if self.world.method(i).file != 0 && !self.override_pairs.contains(&(i, abs)) {
                    let own = Type::Class(id, own_args.clone());
                    let aargs = typed
                        .iter()
                        .find(|(c, _)| *c == module)
                        .map_or(margs, |(_, a)| a.clone());
                    let owner = self.world.method(i).owner;
                    let iargs = typed
                        .iter()
                        .find(|(c, _)| *c == owner)
                        .map(|(_, a)| a.clone());
                    self.check_implementation_seen(i, abs, module, &aargs, own, owner, iargs);
                }
            }
        }
    }

    /// The checks of a declared class that read what its ancestors, its
    /// rows and its include pairs are (everything the declaration pass
    /// asks of each of its classes but `check_static_mixins`, which reads
    /// the class's body): from the pass with `p`, or again for a class an
    /// earlier pass declared (`p` `None`: a later REPL unit's extension
    /// reached it, #1895), which says only errors (the warnings were said
    /// with the class's own pass) and takes its own includes from the
    /// world (`check_conformance_again`). The caller
    /// sets the file and the active extensions.
    fn check_class_declared(&mut self, id: ClassId, p: Option<&PendingClass<'ast>>) {
        let reported = self.diagnostics.len();
        // (#1838's check below will refuse the class: the abstract-
        // method check leaves a method passed over to it,
        // `reinclude_refused`.)
        let reinclude = !self.conditional_reinclude_faults_of(id).is_empty()
            && self.reinclude_refused.insert(id);
        match p {
            Some(p) => self.check_conformance(p),
            None => self.check_conformance_again(id),
        }
        self.check_shareable_promise(id);
        self.check_shareable_extensions_of(id);
        // (Not where the class's own conformance was just refused: the
        // module it includes is then its error, one per cause.)
        if !(self.diagnostics[reported..].iter()).any(|(_, d)| d.is_error()) {
            self.check_conditional_extensions_of(id);
        }
        // (No error came after all, #1838's being reported already:
        // the class's conformance again, with nothing left unsaid.)
        if reinclude && !(self.diagnostics[reported..].iter()).any(|(_, d)| d.is_error()) {
            self.reinclude_refused.remove(&id);
            if !self.world.conformance_deferred.contains(&id) {
                self.check_conformance_of(id);
            }
        }
        self.check_variance(id);
        self.check_self_through_ancestors(id);
        self.check_quoted_overrides(id);
        self.check_override_returns(id);
        self.check_partial_includes(id, false);
        self.check_include_overrides(id);
        self.check_class_include_overrides(id);
        self.check_class_side_overrides(id);
        self.check_native_class(id);
        self.check_copied_deinitialize(id);
        // (A class whose conformance waits for the statements is
        // warned once they ran: they may generate the other one. A class
        // checked again has had the warning.)
        if p.is_some() && !self.world.conformance_deferred.contains(&id) {
            self.check_eq_with_hash(id);
        }
        self.check_duplicate_methods(id);
        // (Checked again, only what refuses is said: a warning was said
        // with the class's own pass, `check_override_returns`'s on a
        // file's functions among them.)
        if p.is_none() {
            let mut at = 0;
            self.diagnostics.retain(|(_, d)| {
                at += 1;
                at <= reported || d.is_error()
            });
        }
    }

    /// `check_conformance` for a class an earlier pass declared (#1895):
    /// its own includes as the world keeps them (`World::include_sites`
    /// for the spans, `ClassInfo::includes` for the arguments), its
    /// conformance unless it waits for statements, and `check_reinclude`.
    fn check_conformance_again(&mut self, id: ClassId) {
        let sites: Vec<(ClassId, Span)> = (self.world.include_sites.iter())
            .filter(|(at, _, _, _)| matches!(at, IncludeSite::Class(c) if *c == id))
            .map(|(_, m, span, _)| (*m, *span))
            .collect();
        let included: Vec<(ClassId, Vec<Type>, Span)> = (self.world.class(id).includes.iter())
            .filter_map(|t| match t {
                Type::Class(m, args) => {
                    let span = sites.iter().find(|(k, _)| k == m)?.1;
                    Some((*m, args.clone(), span))
                }
                _ => None,
            })
            .collect();
        if !self.world.conformance_deferred.contains(&id) {
            self.check_conformance_of(id);
        }
        self.check_reinclude(id, &included);
    }

    /// A generic module is included with one set of type arguments (docs/02
    /// §3): `include M[X]` in class `id` where an ancestor already has `M`
    /// (or a module `M[X]` brings) with others, through the superclass
    /// chain or another include, is an error. One `each` or `<=>` serves
    /// both at run time, which would hand values of one to the other.
    fn check_reinclude(&mut self, id: ClassId, included: &[(ClassId, Vec<Type>, Span)]) {
        if included.is_empty() {
            return;
        }
        let class = self.world.class(id).clone();
        // What each brings, once: the superclass chain's ancestors, and
        // each include's (by its module).
        let mut others: Vec<(ClassId, Vec<Type>, String, Option<ClassId>)> = Vec::new();
        if let Some(Type::Class(sup, sargs)) = &class.superclass {
            let through = self.world.class(*sup).name.clone();
            for (c, a) in self.world.ancestors(*sup, sargs) {
                others.push((c, a, through.clone(), None));
            }
        }
        for t in &class.includes {
            if let Type::Class(m, a) = t {
                let through = self.world.class(*m).name.clone();
                for (c, ca) in self.world.ancestors(*m, a) {
                    others.push((c, ca, through.clone(), Some(*m)));
                }
            }
        }
        for (at, (module, _, span)) in included.iter().enumerate() {
            // (Against what is there before it: the superclass chain and the
            // includes declared earlier.)
            let before: Vec<ClassId> = included[..at].iter().map(|(m, _, _)| *m).collect();
            let mine = others.iter().filter(|o| o.3 == Some(*module));
            for (x, xargs, _, _) in mine {
                if xargs.is_empty() {
                    continue;
                }
                let Some((_, oargs, through, _)) = others.iter().find(|(c, oa, _, by)| {
                    by.is_none_or(|b| before.contains(&b))
                        && c == x
                        && (oa.len() != xargs.len()
                            || oa
                                .iter()
                                .zip(xargs)
                                .any(|(a, b)| !self.world.same_type(a, b)))
                }) else {
                    continue;
                };
                let had = self.world.type_name(&Type::Class(*x, oargs.clone()));
                self.error(
                    format!(
                        "`{}` already has `{had}` through `{through}`; a module is included with one set of type arguments (docs/02 §3)",
                        class.name
                    ),
                    *span,
                );
                return;
            }
        }
    }

    /// Rule A's extension: an active extension of one of `ancestors` with a
    /// method that takes the calls of requirement `r` by shape
    /// (`takes_calls_by_shape`), which could be taken for its implementation on the
    /// class's own side, where an extension's method never is one. With a
    /// witness `before`, only one whose target comes strictly before the
    /// witness's owner in `ancestors` (`check_conformance_of`'s order rule).
    fn taken_extension(
        &self,
        ancestors: &[ClassId],
        r: MethodId,
        before: Option<MethodId>,
    ) -> Option<ExtensionId> {
        let name = &self.world.method(r).name;
        let limit = before.map(|j| {
            let owner = self.world.method(j).owner;
            ancestors
                .iter()
                .position(|a| *a == owner)
                .unwrap_or(ancestors.len())
        });
        self.world.active_extension_ids().into_iter().find(|&e| {
            let x = &self.world.extensions[e as usize];
            ancestors
                .iter()
                .position(|a| *a == x.target)
                .is_some_and(|tp| limit.is_none_or(|l| tp < l))
                && x.methods
                    .get(name)
                    .is_some_and(|ids| ids.iter().any(|&i| self.takes_calls_by_shape(i, r)))
        })
    }

    /// Whether module `m` is `target` or includes it, directly or not
    /// (through the includes resolved so far, its extensions' too, which
    /// have no cycle).
    fn includes_module(&self, m: ClassId, target: ClassId) -> bool {
        let mut todo = vec![m];
        let mut seen: Vec<ClassId> = Vec::new();
        while let Some(c) = todo.pop() {
            if c == target {
                return true;
            }
            if seen.contains(&c) {
                continue;
            }
            seen.push(c);
            let exts = self.world.extensions.iter().filter(|e| e.target == c);
            for t in self
                .world
                .class(c)
                .includes
                .iter()
                .chain(exts.flat_map(|e| e.includes.iter()))
            {
                if let Type::Class(i, _) = t {
                    todo.push(*i);
                }
            }
        }
        false
    }

    /// Each class-side pair the extensions' override check left to
    /// `check_extension_class_side`'s named "must implement" (#751) whose
    /// error that check did not give is checked as the override check
    /// checks any (`check_implementation`), with main's error: whatever
    /// `class_near_misses` answers, a pair it passes over is refused by
    /// one error or the other, never by none.
    fn check_class_near_misses_said(&mut self) {
        let file = self.file;
        for (mid, o, a, aargs, own, ext) in std::mem::take(&mut self.class_near_left) {
            if !self.class_near_said.contains(&(ext, o)) {
                self.file = self.world.method(mid).file;
                self.check_implementation(mid, o, a, &aargs, own);
            }
        }
        self.file = file;
    }

    /// The extension `ext`'s own class methods that take abstract class
    /// method `r`'s calls by shape (`takes_calls_by_shape`) but not by type in their
    /// parameters (`World::takes_calls_of`, `aargs` being `r`'s module's
    /// arguments in the extension's parameters), when nothing else would
    /// implement it: none of the extension's own methods of the name takes
    /// its calls by type, and no other class method of the name is in the
    /// class side's order with the extension active (`class_side_with`).
    /// Empty otherwise. `check_extension_class_side` says them in its
    /// "must implement" error; the extensions' override check leaves them
    /// to it (#751), and `check_class_near_misses_said` checks any it
    /// leaves without that error as before. So this only chooses between
    /// two messages, never a verdict: "nothing else would implement it" is
    /// an approximation by name (a class method of the name elsewhere,
    /// whatever its signature, keeps main's override error).
    fn class_near_misses(&self, ext: ExtensionId, r: MethodId, aargs: &[Type]) -> Vec<MethodId> {
        let rm = self.world.method(r);
        let rsubst = self.world.class_subst(rm.owner, aargs);
        let none = HashMap::default();
        let own: Vec<MethodId> = self.world.extensions[ext as usize]
            .methods
            .get(&rm.name)
            .into_iter()
            .flatten()
            .copied()
            .filter(|&i| self.world.method(i).singleton)
            .collect();
        let takes = |i: MethodId| {
            self.world
                .takes_calls_of(self.world.method(i), &none, rm, &rsubst)
        };
        if own.iter().any(|&i| takes(i)) {
            return Vec::new();
        }
        let elsewhere = self.world.class_side_with(ext).iter().any(|(k, _)| {
            *k != rm.owner
                && self
                    .world
                    .class(*k)
                    .singleton_methods
                    .get(&rm.name)
                    .is_some_and(|ids| {
                        ids.iter().any(|&i| {
                            let im = self.world.method(i);
                            im.owner == *k && !im.is_abstract && im.extension.is_none()
                        })
                    })
        });
        if elsewhere {
            return Vec::new();
        }
        own.into_iter()
            .filter(|&i| self.takes_calls_by_shape(i, r))
            .collect()
    }

    /// The note a "nothing implements it" error gives for `near`, an
    /// extension's own methods of requirement `r`'s name and side that
    /// take its calls by shape (`takes_calls_by_shape`) but not by type in their
    /// parameters (`World::takes_calls_of`): another overload, not its
    /// implementation (#751). The caller puts it in parentheses.
    fn near_misses(&self, near: &[MethodId], r: MethodId) -> String {
        if near.is_empty() {
            return String::new();
        }
        let rm = self.world.method(r);
        let sigs: Vec<String> = near
            .iter()
            .map(|&i| format!("`{}`", self.world.method_signature(self.world.method(i))))
            .collect();
        let sep = if rm.singleton { "." } else { "#" };
        let owner = &self.world.class(rm.owner).name;
        let (verb, what) = if sigs.len() == 1 {
            ("does", "another overload")
        } else {
            ("do", "other overloads")
        };
        format!(
            "{} here {verb} not take the place of `{owner}{sep}{}`: {what}",
            sigs.join(", "),
            self.world.method_signature(rm)
        )
    }

    /// Whether `candidate` takes the calls of `abstract_id` by shape: a
    /// concrete method of the same name and side whose positional arity
    /// covers the other's, with a block exactly when it has one, accepting
    /// its keyword calls. Each condition is necessary for
    /// `World::takes_calls_of` (the pairing rule, by type), so this is a
    /// necessary condition of it, not an implementation rule (#808). Its
    /// uses:
    /// - a pre-filter before the typed test (an extension's witness,
    ///   `fits`);
    /// - the methods an error names as near misses (R0's, an extension's
    ///   class side, `class_near_misses`), messages only;
    /// - a debug assertion of R0's typed choice;
    /// - rule (1''): without R0's choice, an extension's method of the
    ///   shape is held to the requirement as an override would be;
    /// - rule A (`taken_extension`, instance and class side): an active
    ///   extension's method of the shape before the witness's owner refuses
    ///   the class.
    ///
    /// The last two are verdicts by shape: approximations in the
    /// direction of more checks and more refusals, decided on #720
    /// (2026-11-15).
    fn takes_calls_by_shape(&self, candidate: MethodId, abstract_id: MethodId) -> bool {
        let (c, a) = (self.world.method(candidate), self.world.method(abstract_id));
        // (Of the same side: an extension keeps both in one table, #590.)
        if c.is_abstract || c.name != a.name || c.singleton != a.singleton {
            return false;
        }
        let (cmin, cmax) = c.positional_arity();
        let (amin, amax) = a.positional_arity();
        cmin <= amin
            && cmax >= amax
            && c.block.is_some() == a.block.is_some()
            && c.keywords_accept(a)
    }

    /// Type parameters bounded by one another in a cycle (`U <: T, T <:
    /// U`, `T <: T`, longer ones): an error at the first of each cycle,
    /// whose bounds by the others are dropped, so that nothing following
    /// bounds (method lookup) goes round it.
    fn refuse_bound_cycles(&mut self, params: &mut [TypeParamInfo], spans: &[Span]) {
        let index =
            |id: TypeParamId, params: &[TypeParamInfo]| params.iter().position(|p| p.id == id);
        // (Until a pass finds none: the edges between two cycles found may
        // make another. Each cycle found drops at least one edge.)
        let mut found = true;
        while found {
            found = false;
            let mut done = vec![false; params.len()];
            for start in 0..params.len() {
                if done[start] {
                    continue;
                }
                // Follow the bounds that are parameters of this list, depth
                // first, with the path from `start`.
                let mut path = vec![start];
                let mut seen = vec![false; params.len()];
                seen[start] = true;
                let mut stack: Vec<(usize, usize)> = vec![(start, 0)];
                let mut cycle: Option<Vec<usize>> = None;
                while let Some(&mut (at, ref mut next)) = stack.last_mut() {
                    let targets: Vec<usize> = params[at]
                        .bounds
                        .iter()
                        .filter_map(|b| match b {
                            Type::Param(q) => index(*q, params),
                            _ => None,
                        })
                        .collect();
                    if *next >= targets.len() {
                        stack.pop();
                        path.pop();
                        continue;
                    }
                    let to = targets[*next];
                    *next += 1;
                    if let Some(k) = path.iter().position(|&p| p == to) {
                        cycle = Some(path[k..].to_vec());
                        break;
                    }
                    if !seen[to] {
                        seen[to] = true;
                        path.push(to);
                        stack.push((to, 0));
                    }
                }
                let Some(cycle) = cycle else {
                    done[start] = true;
                    continue;
                };
                let names: Vec<&str> = cycle
                    .iter()
                    .chain(std::iter::once(&cycle[0]))
                    .map(|&i| params[i].name.as_str())
                    .collect();
                let msg = format!("type parameter bounds form a cycle: {}", names.join(" <: "));
                let at = spans.get(cycle[0]).copied().unwrap_or_default();
                self.error(msg, at);
                let ids: Vec<TypeParamId> = cycle.iter().map(|&i| params[i].id).collect();
                for &i in &cycle {
                    params[i]
                        .bounds
                        .retain(|b| !matches!(b, Type::Param(q) if ids.contains(q)));
                    done[i] = true;
                }
                found = true;
            }
        }
    }

    /// The error for class `class` (named `cname`) whose requirement `abs`
    /// (abstract in `anc`) dispatch's walk finds nothing for, while the
    /// lookup by name finds `j`. Wording only, the verdict being the
    /// walk's: `j` above the abstract declaration in the row dispatch
    /// walks is hidden by it; in front of it, of the
    /// requirement's signature, it is a module's method that a conditional
    /// extension gives the class (an `include` that takes no part in
    /// dispatch, #1884, #1890), named when one can be; of another
    /// signature, an overload (#1892).
    #[allow(clippy::too_many_arguments)]
    fn passed_over_text(
        &self,
        class: ClassId,
        cname: &str,
        typed: &[(ClassId, Vec<Type>)],
        abs: MethodId,
        anc: ClassId,
        j: MethodId,
    ) -> String {
        let am = self.world.method(abs).clone();
        let jm = self.world.method(j).clone();
        let name = am.name.clone();
        let an = self.world.class(anc).name.clone();
        let jo = self.world.class(jm.owner).name.clone();
        let module = self.world.class(jm.owner).kind == ClassKind::Module;
        // (Above or in front of the abstract declaration in the row
        // dispatch walks, `World::shipped_row`.)
        let row = self.world.shipped_row(class);
        let pos = |k: ClassId| row.iter().position(|a| *a == k);
        let head = format!("`{cname}` must implement `{name}` (abstract in `{an}`)");
        if pos(jm.owner) > pos(anc) {
            // (The method named is the one of the requirement's signature
            // the run-time order reaches first after `anc`, as #1888's and
            // #1884's texts name it.)
            let first = self.world.own_witness_after(class, abs, anc);
            let jo = first.map_or(jo, |m| {
                self.world.class(self.world.method(m).owner).name.clone()
            });
            let module = first.map_or(module, |m| {
                self.world.class(self.world.method(m).owner).kind == ClassKind::Module
            });
            let how = if module {
                format!("the module `{jo}`'s `{name}`, which comes after it")
            } else {
                format!("`{jo}#{name}`, a superclass's")
            };
            return format!(
                "{head}: {how}, is hidden by the abstract declaration; define it in `{cname}` or in a module it includes"
            );
        }
        // (Each seen from the class: its owner's arguments there.)
        let seen = |owner: ClassId| {
            let args = (typed.iter().find(|(c, _)| *c == owner))
                .map(|(_, a)| a.clone())
                .unwrap_or_default();
            self.world.class_subst(owner, &args)
        };
        let (asub, jsub) = (seen(anc), seen(jm.owner));
        let positional = |m: &MethodInfo, sub: &HashMap<TypeParamId, Type>| {
            (m.params.iter())
                .filter(|p| p.kind == ParamKind::Positional)
                .map(|p| self.world.type_name(&p.ty.subst(sub)))
                .collect::<Vec<_>>()
                .join(", ")
        };
        let (at, jt) = (positional(&am, &asub), positional(&jm, &jsub));
        if at != jt || !module {
            return format!(
                "{head}: `{jo}#{}` is another overload, not an override of `{}`; write `override def {}`",
                self.params_text(&jm, &|t: &Type| t.subst(&jsub)),
                self.params_text(&am, &|t: &Type| t.subst(&asub)),
                self.params_text(&am, &|t: &Type| t.subst(&asub))
            );
        }
        // (The conditional extension whose `include` gives the class the
        // module: one applying to it, its target in the class's row.)
        let brings = (self.world.extensions.iter()).find(|e| {
            e.is_conditional()
                && row.contains(&e.target)
                && self
                    .world
                    .applied_conditional_extensions(class)
                    .contains(&e.id)
                && e.includes.iter().any(|t| match t {
                    Type::Class(k, _) => {
                        *k == jm.owner
                            || (self.world.ancestors(*k, &[]).iter()).any(|(a, _)| *a == jm.owner)
                    }
                    _ => false,
                })
        });
        match brings {
            Some(e) => format!(
                "{head}: `{jo}#{name}` does not take its place, since `{cname}` is a `{jo}` through {}, whose `include` takes no part in dynamic dispatch; define `{name}` in `{cname}`",
                self.world.extension_label(e.id)
            ),
            // (A fallback: no known program reaches it; the tests, the
            // corpus and #1896's review's generated programs all name an
            // extension.)
            None => format!("{head}: `{jo}#{name}` does not take its place; define `{name}` in `{cname}`"),
        }
    }

    /// `name(x: T, *, y: U = ...)`, for a message: the parameters' types
    /// as `see` shows them (`*r: T` and `**o: T` by their element types,
    /// as declared).
    fn params_text(&self, m: &MethodInfo, see: &dyn Fn(&Type) -> Type) -> String {
        let mut params: Vec<String> = Vec::new();
        let mut starred = false;
        for p in &m.params {
            let prefix = match p.kind {
                ParamKind::Rest => {
                    starred = true;
                    "*"
                }
                ParamKind::KeywordRest => "**",
                ParamKind::KeywordOnly if !starred => {
                    starred = true;
                    params.push("*".to_string());
                    ""
                }
                _ => "",
            };
            let ty = see(&p.ty);
            let ty = match (&p.kind, &ty) {
                (ParamKind::Rest, Type::Class(_, args)) if args.len() == 1 => args[0].clone(),
                (ParamKind::KeywordRest, Type::Class(_, args)) if args.len() == 2 => {
                    args[1].clone()
                }
                _ => ty,
            };
            let default = if p.default.is_some() { " = ..." } else { "" };
            params.push(format!(
                "{prefix}{}: {}{default}",
                p.name,
                self.world.type_name(&ty)
            ));
        }
        format!("{}({})", m.name, params.join(", "))
    }

    /// Resolve a type expression without reporting (the mixin was already
    /// resolved, and diagnosed, when the header was built).
    fn resolve_type_quietly(&mut self, class: ClassId, expr: &TypeExpr) -> Option<Type> {
        let before = self.diagnostics.len();
        let scope = self.class_scope(class);
        let t = self.resolve_type(expr, &scope);
        self.diagnostics.truncate(before);
        t
    }

    fn find_builtins(&mut self) {
        let get = |world: &World, name: &str| -> ClassId {
            match world.top.get(name) {
                Some(Member::Class(id)) => *id,
                _ => panic!("prelude does not define `{name}`"),
            }
        };
        let w = &self.world;
        let class_alias = match w.top.get("Class") {
            Some(Member::Alias(id)) => *id,
            _ => panic!("prelude does not define `type Class`"),
        };
        let meta = |name: &str| -> ClassId {
            match w.top.get("Meta") {
                Some(Member::Class(meta)) => match w.class(*meta).members.get(name) {
                    Some(Member::Class(id)) => *id,
                    _ => panic!("prelude does not define `Meta::{name}`"),
                },
                _ => panic!("prelude does not define `Meta`"),
            }
        };
        let task_local = match w.top.get("Task") {
            Some(Member::Class(task)) => match w.class(*task).members.get("Local") {
                Some(Member::Class(id)) => *id,
                _ => panic!("prelude does not define `Task::Local`"),
            },
            _ => panic!("prelude does not define `Task`"),
        };
        let meta_classdef = meta("ClassDef");
        let meta_expr = meta("Expr");
        let meta_method_ref = meta("MethodRef");
        let meta_field_ref = meta("FieldRef");
        let meta_method = meta("Method");
        let builtin = Builtin {
            meta_field_ref,
            meta_method,
            class_alias,
            meta_classdef,
            meta_expr,
            meta_method_ref,
            quoted: get(w, "Quoted"),
            task_local,
            cog: get(w, "Cog"),
            object: get(w, "Object"),
            nil: get(w, "Nil"),
            bool_: get(w, "Bool"),
            int: get(w, "Int"),
            integer: get(w, "Integer"),
            float: get(w, "Float"),
            string: get(w, "String"),
            symbol: get(w, "Symbol"),
            array: get(w, "Array"),
            hash: get(w, "Hash"),
            set: get(w, "Set"),
            range: get(w, "Range"),
            regexp: get(w, "Regexp"),
            proc_: get(w, "Proc"),
            kernel: get(w, "Kernel"),
            exception: get(w, "Exception"),
            standard_error: get(w, "StandardError"),
            comparable: get(w, "Comparable"),
            enumerable: get(w, "Enumerable"),
            class_: get(w, "Type"),
            shareable: get(w, "Shareable"),
            task: get(w, "Task"),
            channel: get(w, "Channel"),
            atom: get(w, "Atom"),
            scope: 0,
            duration: get(w, "Duration"),
            bytes: get(w, "Bytes"),
            time: get(w, "Time"),
            array_builder: 0,
            bytes_builder: 0,
            hash_builder: 0,
            string_builder: 0,
            set_builder: 0,
            match_data: get(w, "MatchData"),
            bytes_match_data: 0,
        };
        self.world.builtin = builtin;
        let nested = |world: &World, outer: ClassId, name: &str| -> ClassId {
            match world.class(outer).members.get(name) {
                Some(Member::Class(id)) => *id,
                _ => panic!(
                    "prelude does not define `{name}` in `{}`",
                    world.class(outer).name
                ),
            }
        };
        self.world.builtin.array_builder = nested(&self.world, self.world.builtin.array, "Builder");
        self.world.builtin.hash_builder = nested(&self.world, self.world.builtin.hash, "Builder");
        self.world.builtin.scope = nested(&self.world, self.world.builtin.task, "Scope");
        self.world.builtin.string_builder =
            nested(&self.world, self.world.builtin.string, "Builder");
        self.world.builtin.set_builder = nested(&self.world, self.world.builtin.set, "Builder");
        self.world.builtin.bytes_builder = nested(&self.world, self.world.builtin.bytes, "Builder");
        self.world.builtin.bytes_match_data =
            nested(&self.world, self.world.builtin.bytes, "MatchData");
    }

    /// The body whose includes, `extend`s and fields a pending declaration
    /// takes. A library cog's file is pending twice, as its own top level
    /// (`Main`) and as the root module's body (`CogRoot`): the root takes
    /// them, and the file's `main` none, so that each is resolved and
    /// reported once (#729).
    fn mixin_body(&self, p: &PendingClass<'ast>) -> &'ast [Expr] {
        if matches!(p.def, PendingDef::Main) && self.world.cog_root(Some(p.id)).is_some() {
            &[]
        } else {
            p.body
        }
    }

    fn class_scope(&self, id: ClassId) -> TypeScope {
        let class = self.world.class(id);
        let params: Vec<(String, TypeParamId)> = class
            .type_params
            .iter()
            .map(|p| (p.name.clone(), p.id))
            .collect();
        TypeScope {
            namespace: Some(id),
            params,
            self_type: None,
        }
    }

    /// The bounds of the type aliases' parameters (#1530), in the alias's
    /// own scope, as a class's are (`resolve_class_header`): met by each
    /// use's arguments, which the checker checks (`check_alias_uses`).
    fn resolve_alias_bounds(&mut self) {
        let pending = std::mem::take(&mut self.pending_alias);
        for (id, file, tps, _) in &pending {
            let (id, file) = (*id, *file);
            self.file = file;
            let al = self.world.aliases[id as usize].clone();
            let scope = TypeScope {
                namespace: al.owner,
                params: al
                    .type_params
                    .iter()
                    .map(|p| (p.name.clone(), p.id))
                    .collect(),
                self_type: None,
            };
            // (Its own name in a bound is the alias entered again, #1373.)
            self.expanding.push(id);
            for (i, tp) in tps.iter().enumerate() {
                let bounds: Vec<Type> = tp
                    .bounds
                    .iter()
                    .filter_map(|b| self.resolve_type(b, &scope))
                    .collect();
                if let Some(l) = &tp.lower {
                    self.error(
                        "only a method's type parameters take a lower bound `>:`",
                        l.span,
                    );
                }
                self.world.aliases[id as usize].type_params[i].bounds = bounds;
            }
            self.expanding.pop();
            let mut params = self.world.aliases[id as usize].type_params.clone();
            let spans: Vec<Span> = tps.iter().map(|tp| tp.span).collect();
            self.refuse_bound_cycles(&mut params, &spans);
            self.world.aliases[id as usize].type_params = params;
        }
        // Each alias's right side, expanded once (quietly: its uses report
        // what else is wrong), for an alias entered again in its own
        // expansion (#1373, decided (a)): an error at its declaration.
        for (id, _, _, _) in &pending {
            let al = self.world.aliases[*id as usize].clone();
            let scope = TypeScope {
                namespace: al.owner,
                params: al
                    .type_params
                    .iter()
                    .map(|p| (p.name.clone(), p.id))
                    .collect(),
                self_type: None,
            };
            let before = self.diagnostics.len();
            let uses = self.world.alias_uses.len();
            self.expanding.push(*id);
            self.resolve_type(&al.expr, &scope);
            self.expanding.pop();
            self.diagnostics.truncate(before);
            // (Nor the generic aliases it names at its own parameters:
            // each use of this one meets them, #1530.)
            self.world.alias_uses.truncate(uses);
        }
        let mut reported: Vec<u32> = Vec::new();
        for (id, through) in std::mem::take(&mut self.alias_cycles) {
            let Some((_, file, _, span)) = pending.iter().find(|p| p.0 == id) else {
                continue;
            };
            if reported.contains(&id) {
                continue;
            }
            reported.push(id);
            let name = self.world.aliases[id as usize].name.clone();
            let via = if through.is_empty() {
                String::new()
            } else {
                let names: Vec<String> = (through.iter())
                    .map(|a| format!("`{}`", self.world.aliases[*a as usize].name))
                    .collect();
                format!(" (through {})", names.join(", "))
            };
            self.file = *file;
            self.error(
                format!(
                    "a type alias cannot refer to itself: `{name}` is expanded inside its own definition{via}; use a class, or `JSON::Value` for JSON-like data"
                ),
                *span,
            );
        }
    }

    /// A class cannot inherit from one with a native `self.new` of its own:
    /// the prelude's `Random` (#1417), std's `Crypto::AES::GCM`,
    /// `TCPServer`, ... (#1620). A subclass's `new` is that native, which
    /// makes the superclass's object, so no instance of the subclass could
    /// exist. Only the standard library declares natives. This runs once
    /// every class of the unit has its methods, not in the superclass arm
    /// of `resolve_class_header`: a header may be resolved before its
    /// superclass's singleton methods exist (the prelude's, when it is
    /// declared with the program, as in quarz-types' tests). Every unit's
    /// classes pass here: a program's, a cog's, a REPL input's.
    fn refuse_native_new_superclasses(&mut self, pending: &[PendingClass<'ast>]) {
        for p in pending {
            let PendingDef::Class(d) = p.def else {
                continue;
            };
            let Some(sup) = &d.superclass else { continue };
            let Some(Type::Class(sid, _)) = self.world.class(p.id).superclass.clone() else {
                continue;
            };
            if !self.world.declares_native_new(sid) {
                continue;
            }
            let name = self.world.class(sid).name.clone();
            self.file = self.pending_file(p);
            self.error(
                format!("cannot inherit from the built-in class `{name}`"),
                sup.span,
            );
        }
    }

    fn resolve_class_header(&mut self, p: &PendingClass<'ast>) {
        let id = p.id;
        let scope = self.class_scope(id);
        // Bounds.
        let type_param_exprs: Option<&Vec<TypeParam>> = match p.def {
            PendingDef::Class(d) => Some(&d.type_params),
            PendingDef::Module(d) => Some(&d.type_params),
            PendingDef::Data(d) => Some(&d.type_params),
            PendingDef::Enum(d) => Some(&d.type_params),
            _ => None,
        };
        if let Some(tps) = type_param_exprs {
            for (i, tp) in tps.iter().enumerate() {
                let bounds: Vec<Type> = tp
                    .bounds
                    .iter()
                    .filter_map(|b| self.resolve_type(b, &scope))
                    .collect();
                if let Some(l) = &tp.lower {
                    self.error(
                        "only a method's type parameters take a lower bound `>:`",
                        l.span,
                    );
                }
                // `Self` in the bound of a `data` type's or an enum's
                // parameter (an alias of it too: over the resolved
                // bounds), decided 2026-12-14 (#1766 (a)): a bound's `Self`
                // is the `Self` of the head that passes the argument
                // (`include M[Self]`, `class Sub < Foo[Self]`), and no head
                // passes one to a type that has no subclass and is not
                // included, so no use could meet it. A class's or module's
                // is kept.
                let closed = matches!(p.def, PendingDef::Data(_) | PendingDef::Enum(_));
                let with_self = if !closed {
                    None
                } else if bounds.len() == tp.bounds.len() {
                    (bounds.iter().zip(&tp.bounds))
                        .find(|(b, _)| b.mentions_param(SELF_PARAM))
                        .map(|(_, e)| e.span)
                } else {
                    bounds
                        .iter()
                        .any(|b| b.mentions_param(SELF_PARAM))
                        .then_some(tp.span)
                };
                if let Some(span) = with_self {
                    self.error(
                        "`Self` cannot be in the bound of a `data` type's or an enum's type parameter: a bound's `Self` is that of the head passing the argument, and no head passes one to a type with no subclass, so no use could meet it; bound the parameter by a type that does not name `Self`",
                        span,
                    );
                }
                self.world.class_mut(id).type_params[i].bounds = bounds;
            }
            let mut params = self.world.class(id).type_params.clone();
            let spans: Vec<Span> = tps.iter().map(|tp| tp.span).collect();
            self.refuse_bound_cycles(&mut params, &spans);
            // Variants share the enum's parameters (taken when declared,
            // before these bounds): with their bounds too, which a
            // variant's construction is checked against (#1464).
            for v in self.world.class(id).variants.clone() {
                self.world.class_mut(v).type_params = params.clone();
            }
            self.world.class_mut(id).type_params = params;
        }
        match p.def {
            PendingDef::Class(d) => {
                if let Some(sup) = &d.superclass {
                    if let Some(t) = self.resolve_type(sup, &scope) {
                        // `Type[X]` resolves to the class object of `X`; as
                        // a superclass it is the class `Type` itself, which
                        // only the prelude's `Meta::ClassDef` extends.
                        let class_ = self.world.builtin.class_;
                        let t = match t {
                            Type::TypeOf(inner) => Type::Class(class_, vec![*inner]),
                            Type::ClassObject(c, args) => {
                                Type::Class(class_, vec![Type::Class(c, args)])
                            }
                            t => t,
                        };
                        if matches!(&t, Type::Class(sid, _) if self.world.class_is_a(*sid, class_))
                            && self.world.class(id).file != 0
                        {
                            let named = if matches!(&t, Type::Class(sid, _) if *sid == self.world.builtin.cog)
                            {
                                "Cog"
                            } else {
                                "Type"
                            };
                            self.error(format!("cannot inherit from `{named}`"), sup.span);
                        } else {
                            match &t {
                                Type::Class(sid, _)
                                    if (self.world.is_value_class(*sid)
                                        || *sid == self.world.builtin.integer)
                                        && !(*sid == class_ && self.world.class(id).file == 0) =>
                                {
                                    // Its values are built in: a subclass would
                                    // make objects the runtime cannot use as them.
                                    // (And a class with a native `self.new`:
                                    // `refuse_native_new_superclasses`.)
                                    let name = self.world.class(*sid).name.clone();
                                    self.error(
                                        format!("cannot inherit from the built-in class `{name}`"),
                                        sup.span,
                                    );
                                }
                                Type::Class(sid, _)
                                    if matches!(self.world.class(*sid).kind, ClassKind::Class) =>
                                {
                                    // (The chains set so far have no cycle: one
                                    // through `id` would be closed by this one.)
                                    let mut c = Some(*sid);
                                    let mut cycle = false;
                                    while let Some(k) = c {
                                        if k == id {
                                            cycle = true;
                                            break;
                                        }
                                        c = match &self.world.class(k).superclass {
                                            Some(Type::Class(s, _)) => Some(*s),
                                            _ => None,
                                        };
                                    }
                                    if cycle {
                                        let name = self.world.class(id).name.clone();
                                        self.error(
                                            format!(
                                            "superclass cycle: `{name}` would inherit from itself"
                                        ),
                                            sup.span,
                                        );
                                    } else {
                                        self.world.class_mut(id).superclass = Some(t);
                                    }
                                }
                                Type::Class(sid, _) => {
                                    let class = self.world.class(*sid);
                                    let name = class.name.clone();
                                    let msg = match class.kind {
                                    ClassKind::Data => format!(
                                        "cannot inherit from data type `{name}`: a data type cannot be subclassed (include a module to share behaviour)"
                                    ),
                                    ClassKind::Enum => format!(
                                        "cannot inherit from enum `{name}`: its variants are the ones it declares"
                                    ),
                                    ClassKind::Variant => {
                                        format!("cannot inherit from enum variant `{name}`")
                                    }
                                    ClassKind::Module => format!(
                                        "cannot inherit from module `{name}`: include it instead"
                                    ),
                                    ClassKind::Class | ClassKind::Main => {
                                        format!("cannot inherit from `{name}`")
                                    }
                                };
                                    self.error(msg, sup.span);
                                }
                                _ => self.error("superclass must be a class", sup.span),
                            }
                        }
                    }
                }
            }
            PendingDef::Variant(_) => {
                let enum_id = self.world.class(id).variant_of.unwrap();
                let args: Vec<Type> = self
                    .world
                    .class(enum_id)
                    .type_params
                    .iter()
                    .map(|p| Type::Param(p.id))
                    .collect();
                self.world.class_mut(id).superclass = Some(Type::Class(enum_id, args));
            }
            _ => {}
        }
        if self.world.class(id).superclass.is_none()
            && id != self.world.builtin.object
            && !matches!(self.world.class(id).kind, ClassKind::Module)
        {
            self.world.class_mut(id).superclass = Some(self.world.object());
        }
        // Fields of data/variants come from the header.
        let header_fields: Option<&Vec<FieldDecl>> = match p.def {
            PendingDef::Data(d) => Some(&d.fields),
            PendingDef::Variant(v) => Some(&v.fields),
            _ => None,
        };
        if let Some(fields) = header_fields {
            for f in fields {
                if let Some(why) = reserved_field_name(&f.name) {
                    self.error(why, f.span);
                }
                if let Some(ty) = self.resolve_type(&f.ty, &scope) {
                    self.world.class_mut(id).fields.push(FieldInfo {
                        name: f.name.clone(),
                        ty,
                        mutable: false,
                        default: f.default.as_ref().map(|d| Rc::new(d.clone())),
                        baked_default: None,
                        span: f.span,
                        by_param: false,
                    });
                }
            }
        }
        // Body-level items that affect the header: includes and fields.
        for expr in self.mixin_body(p) {
            match &expr.kind {
                ExprKind::Mixin {
                    kind: MixinKind::Extend,
                    ..
                } => {
                    self.error(
                        "`extend` is not supported: a module's class methods reach a class through `include` (write them as `def self.` methods of the module, and include it)",
                        expr.span,
                    );
                }
                ExprKind::Mixin { kind, types } => {
                    for t in types {
                        let Some(ty) = self.resolve_type(t, &scope) else {
                            continue;
                        };
                        match &ty {
                            // (docs/01 §1: no object has them as methods.)
                            Type::Class(mid, _) if *mid == self.world.builtin.kernel => {
                                self.error(KERNEL_MIXIN, t.span)
                            }
                            Type::Class(mid, _)
                                if self.world.class(*mid).kind == ClassKind::Module =>
                            {
                                match kind {
                                    MixinKind::Include if self.includes_module(*mid, id) => {
                                        let name = self.world.class(id).name.clone();
                                        self.error(
                                            format!(
                                                "cyclic include: `{name}` would include itself"
                                            ),
                                            t.span,
                                        );
                                    }
                                    MixinKind::Include | MixinKind::Extend => {
                                        if matches!(p.def, PendingDef::CogRoot(_)) {
                                            self.root_includes.push((id, *mid, t.span, self.file));
                                        }
                                        self.world.class_mut(id).includes.push(ty)
                                    }
                                }
                            }
                            _ => self.error("only modules can be included", t.span),
                        }
                    }
                }
                ExprKind::FieldDecl(f) => {
                    if matches!(
                        self.world.class(id).kind,
                        ClassKind::Data
                            | ClassKind::Enum
                            | ClassKind::Variant
                            | ClassKind::Module
                            | ClassKind::Main
                    ) {
                        // (An enum has no fields, docs/01 §4: its variants'
                        // constructors assign their headers' fields only,
                        // #1314.)
                        self.error("fields can only be declared in classes", f.span);
                        continue;
                    }
                    if self.world.class(id).fields.iter().any(|x| x.name == f.name) {
                        self.error(format!("field `@{}` is already declared", f.name), f.span);
                        continue;
                    }
                    if let Some(why) = reserved_field_name(&f.name) {
                        self.error(why, f.span);
                    }
                    if let Some(ty) = self.resolve_type(&f.ty, &scope) {
                        self.world.class_mut(id).fields.push(FieldInfo {
                            name: f.name.clone(),
                            ty,
                            mutable: f.mutable,
                            default: f.default.as_ref().map(|d| Rc::new(d.clone())),
                            baked_default: None,
                            span: f.span,
                            by_param: false,
                        });
                    }
                }
                _ => {}
            }
        }
    }

    /// The fields an `@x` parameter of a class's `initialize` declares
    /// (#513, docs/01 §3): one that names a field neither the class's
    /// body, a superclass, nor an earlier parameter declares, the
    /// `initialize`s in text order and parameters in order, declares it
    /// with the parameter's type (or its literal default's) and `var`,
    /// after the body's fields. The classes are taken superclass first
    /// (`World::superclass_chain`'s length), so that a superclass's
    /// parameter fields are inherited fields of its subclasses. A
    /// parameter of a field declared already only assigns it, its type
    /// checked against the field's (`Checker`, #1311); one without a type
    /// declaring nothing is an error, and so is a type that uses the
    /// method's own type parameters (a field's type is the class's).
    fn declare_param_fields(&mut self, pending: &[PendingClass<'ast>]) {
        let mut order: Vec<&PendingClass<'ast>> = (pending.iter())
            .filter(|p| self.world.class(p.id).kind == ClassKind::Class)
            .collect();
        order.sort_by_key(|p| self.world.superclass_chain(p.id).len());
        for p in order {
            self.file = self.pending_file(p);
            let id = p.id;
            let mut scope = self.class_scope(id);
            scope.self_type = None;
            for expr in p.body {
                let ExprKind::MethodDef(def) = &expr.kind else {
                    continue;
                };
                if def.name != "initialize" || def.singleton || def.is_native {
                    continue;
                }
                let own: Vec<&str> = def.type_params.iter().map(|t| t.name.as_str()).collect();
                for param in def.params.list.iter().filter(|p| p.assigns_ivar) {
                    self.param_fields_seen.insert(param.span);
                    if self.world.find_field(id, &param.name).is_some() {
                        continue;
                    }
                    if let Some(why) = reserved_field_name(&param.name) {
                        self.error(why, param.span);
                        continue;
                    }
                    let ty = match &param.ty {
                        Some(t) if type_names_any(t, &own) => {
                            self.error(
                                format!(
                                    "the parameter `@{}` declares a field, whose type cannot use `initialize`'s own type parameters ({}): declare `@{}` in the class body, or use the class's type parameters",
                                    param.name,
                                    own.join(", "),
                                    param.name
                                ),
                                param.span,
                            );
                            continue;
                        }
                        Some(t) => self.resolve_type(t, &scope),
                        None => param.default.as_ref().and_then(|d| self.literal_type(d)),
                    };
                    let Some(ty) = ty else {
                        if param.ty.is_none() {
                            self.error(
                                format!(
                                    "the parameter `@{0}` declares the field `@{0}`, which nothing else declares: give it a type (`@{0}: T`), or declare `@{0}` in the class body",
                                    param.name
                                ),
                                param.span,
                            );
                        }
                        continue;
                    };
                    self.world.class_mut(id).fields.push(FieldInfo {
                        name: param.name.clone(),
                        ty,
                        mutable: param.mutable,
                        default: None,
                        baked_default: None,
                        span: param.span,
                        by_param: true,
                    });
                }
            }
        }
    }

    /// A field a class declares that an ancestor declares already is an
    /// error naming that ancestor (#1312): an object has one slot per
    /// name, and every `@x` of the class reaches the inherited one.
    fn check_redeclared_fields(&mut self, id: ClassId) {
        let Some(Type::Class(sup, _)) = self.world.class(id).superclass.clone() else {
            return;
        };
        let own: Vec<(String, Span)> = (self.world.class(id).fields.iter())
            .map(|f| (f.name.clone(), f.span))
            .collect();
        for (name, span) in own {
            if self.world.find_field(sup, &name).is_some() {
                let owner = self.world.field_declarer(sup, &name);
                let owner = self.world.class(owner).name.clone();
                self.error(
                    format!("field `@{name}` is already declared in `{owner}`, which this class inherits"),
                    span,
                );
            }
        }
    }

    fn resolve_extension(&mut self, e: &PendingExtension<'ast>) {
        let ext = &self.world.extensions[e.id as usize];
        let mut scope = TypeScope {
            namespace: e.namespace,
            params: ext
                .type_params
                .iter()
                .map(|p| (p.name.clone(), p.id))
                .collect(),
            self_type: None,
        };
        // Bounds.
        for (i, tp) in e.def.type_params.iter().enumerate() {
            let bounds: Vec<Type> = tp
                .bounds
                .iter()
                .filter_map(|b| self.resolve_type(b, &scope))
                .collect();
            if let Some(l) = &tp.lower {
                self.error(
                    "only a method's type parameters take a lower bound `>:`",
                    l.span,
                );
            }
            self.world.extensions[e.id as usize].type_params[i].bounds = bounds;
        }
        let mut params = self.world.extensions[e.id as usize].type_params.clone();
        let spans: Vec<Span> = e.def.type_params.iter().map(|tp| tp.span).collect();
        self.refuse_bound_cycles(&mut params, &spans);
        self.world.extensions[e.id as usize].type_params = params;
        let Some(target) = self.resolve_type(&e.def.target, &scope) else {
            return;
        };
        let Type::Class(tid, targs) = target else {
            self.error(
                "an extension target must be a class or module",
                e.def.target.span,
            );
            return;
        };
        // The target's arguments are the extension's own type parameters,
        // each at most once (#1904): what `extension Box[T]` has by syntax,
        // its brackets declaring the parameters, and what everything that
        // reads `ExtensionInfo::target_args` assumes (the substitution of
        // the target's parameters by the extension's, `extension_subst`;
        // the run-time walk's bounds at the class's arguments,
        // `walk_meets`; the lowering's extension rows). Written through a
        // type alias the target can name an instantiation (`type IB =
        // Box[Int]; extension IB`, which then applied to every `Box`) or
        // nest a parameter (`type AB[U] = Box[Array[U]]`): refused, as the
        // direct spelling cannot express it. Swapped parameters
        // (`type Q[X, Y] = P[Y, X]`) keep the invariant.
        let own: Vec<TypeParamId> = (self.world.extensions[e.id as usize].type_params.iter())
            .map(|p| p.id)
            .collect();
        let mut seen: Vec<TypeParamId> = Vec::new();
        let by_params = targs.iter().all(|a| match a {
            Type::Param(p) if own.contains(p) && !seen.contains(p) => {
                seen.push(*p);
                true
            }
            _ => false,
        });
        if !by_params {
            let written = match &e.def.target.kind {
                TypeExprKind::Named { path, .. } => path.to_string(),
                _ => self.world.class(tid).name.clone(),
            };
            let name = self.world.class(tid).name.clone();
            let params: Vec<String> = (self.world.class(tid).type_params.iter())
                .map(|p| p.name.clone())
                .collect();
            self.error(
                format!(
                    "`{written}` is `{}`: an extension's target takes the extension's own type parameters as its arguments (`extension {name}[{}]`); an extension for one instantiation is not supported",
                    self.world.type_name(&Type::Class(tid, targs.clone())),
                    params.join(", ")
                ),
                e.def.target.span,
            );
            return;
        }
        scope.self_type = Some(Type::Class(tid, targs.clone()));
        self.world.extensions[e.id as usize].target = tid;
        self.world.extensions[e.id as usize].target_args = targs;
        let mut refused_include = false;
        for expr in &e.def.body {
            if let ExprKind::Mixin {
                kind: MixinKind::Include,
                types,
            } = &expr.kind
            {
                for t in types {
                    if let Some(ty) = self.resolve_type(t, &scope) {
                        if let Type::Class(mid, _) = &ty {
                            if *mid == self.world.builtin.kernel {
                                self.error(KERNEL_MIXIN, t.span);
                                continue;
                            }
                            if self.includes_module(*mid, tid) {
                                let name = self.world.class(tid).name.clone();
                                self.error(
                                    format!("cyclic include: `{name}` would include itself"),
                                    t.span,
                                );
                                continue;
                            }
                        }
                        // An extension of a module cannot include (rule B,
                        // the user's decision of 2026-11-13): refused here,
                        // and the module is kept out of the extension's
                        // includes, so that no conformance, witness or row
                        // ever has a module target (#536 step 3's S3).
                        if self.world.class(tid).kind == ClassKind::Module {
                            if let Type::Class(mid, _) = &ty {
                                let (tname, mname) = (
                                    self.world.class(tid).name.clone(),
                                    self.world.class(*mid).name.clone(),
                                );
                                self.error(
                                    format!(
                                        "an extension of the module `{tname}` cannot include `{mname}`: include it in `{tname}` itself, or in the classes (or extend them)"
                                    ),
                                    e.def.target.span,
                                );
                            }
                            continue;
                        }
                        // An extension whose type parameters have bounds
                        // cannot include, outside the prelude (#1899, the
                        // maintainer's decision of 2026-12-17: not supported
                        // in 0.1.0). Syntactic: a bound written on the
                        // extension's parameter, whether or not the class's
                        // own parameter has it already. `always_active` is
                        // set exactly while the prelude's file is declared
                        // (`collect_prelude`), so it tells the prelude's own
                        // extension apart by its file. Said once for the
                        // extension, at its first include; none of its
                        // includes is kept, so no later check speaks of the
                        // extension's includes (a class's own include is
                        // then checked as if the extension were not
                        // there). After rule B: a module target keeps its
                        // own error.
                        let info = &self.world.extensions[e.id as usize];
                        if info.is_conditional()
                            && !info.always_active
                            && !self.world.unsupported_bounded_include
                        {
                            if !refused_include {
                                refused_include = true;
                                let written = self.extension_written(e.id);
                                let module = self.world.type_name(&ty);
                                self.error(
                                    format!(
                                        "`{written}` cannot include `{module}`: an `include` in an extension whose type parameters have bounds is not supported yet (#1899); the extension may define methods, and an extension without bounds may include modules"
                                    ),
                                    t.span,
                                );
                            }
                            continue;
                        }
                        self.ext_includes
                            .push((e.id, ty.clone(), t.span, self.file));
                        if let Type::Class(m, _) = &ty {
                            (self.world.include_sites).push((
                                IncludeSite::Extension(e.id),
                                *m,
                                t.span,
                                self.file,
                            ));
                        }
                        self.world.extensions[e.id as usize].includes.push(ty);
                    }
                }
            }
        }
    }

    /// `extension Target[T <: B, U]` as written: the target's name, and
    /// the extension's parameters with their bounds, for a message.
    fn extension_written(&self, id: ExtensionId) -> String {
        let info = &self.world.extensions[id as usize];
        let params: Vec<String> = (info.type_params.iter())
            .map(|tp| {
                let name = self.world.type_param_name(tp.id);
                if tp.bounds.is_empty() {
                    name
                } else {
                    let bounds: Vec<String> =
                        tp.bounds.iter().map(|b| self.world.type_name(b)).collect();
                    format!("{name} <: {}", bounds.join(" & "))
                }
            })
            .collect();
        let target = self.world.class(info.target).name.clone();
        if params.is_empty() {
            format!("extension {target}")
        } else {
            format!("extension {target}[{}]", params.join(", "))
        }
    }

    fn resolve_class_members(&mut self, p: &PendingClass<'ast>) {
        let id = p.id;
        let class_self = {
            let class = self.world.class(id);
            Type::Class(
                id,
                class
                    .type_params
                    .iter()
                    .map(|tp| Type::Param(tp.id))
                    .collect(),
            )
        };
        let mut scope = self.class_scope(id);
        scope.self_type = None; // `self` in signatures is the SELF_PARAM marker
        let mut visibility = Visibility::Public;
        let is_main = matches!(p.def, PendingDef::Main);
        if is_main {
            visibility = Visibility::Private;
        }
        // In a library cog's file, every top-level `def` is the file's (a
        // function of the cog); a `def self.name` there is an error, given
        // the root module's pass (it has no class methods).
        let cog_root = matches!(p.def, PendingDef::CogRoot(_));
        let in_cog_file = is_main && self.world.cog_root(Some(id)).is_some();
        if cog_root {
            visibility = Visibility::Public;
        }
        for expr in p.body {
            if cog_root || in_cog_file {
                let singleton = matches!(&expr.kind, ExprKind::MethodDef(def) if def.singleton);
                if singleton != cog_root {
                    continue;
                }
            }
            match &expr.kind {
                // A cog's exported function is a `public def` (docs/10
                // §6): the root module has no class methods.
                ExprKind::MethodDef(def) if cog_root => {
                    self.error(
                        format!(
                            "a cog's file declares no `def self.{0}`: a function other cogs call is written `public def {0}` (called `{1}.{0}`)",
                            def.name,
                            self.world.class(id).name
                        ),
                        def.span,
                    );
                }
                // A top-level `def` is a function of its cog: private to it
                // (the default, or `private def`) or `public def` (docs/10
                // §6); `protected` is for methods.
                ExprKind::MethodDef(def)
                    if is_main && def.visibility == Some(Visibility::Protected) =>
                {
                    self.error(
                        format!(
                            "a top-level `def` is a function, not a method: `protected` does not apply to `{}`; write `def` (private to the cog) or `public def`",
                            def.name
                        ),
                        def.span,
                    );
                    self.declare_method(id, None, def, visibility, &scope, &class_self);
                }
                ExprKind::MethodDef(def) => {
                    let vis = def.visibility.unwrap_or(visibility);
                    // `Lib.name` is the root module's own method of the
                    // name, a `Cog`'s (docs/10 §6): a public function cannot
                    // take it.
                    if in_cog_file && vis == Visibility::Public {
                        if let Some(owner) = self.cog_method_owner(&def.name) {
                            let module = self
                                .world
                                .class(self.world.cog_root(Some(id)).unwrap_or(id))
                                .name
                                .clone();
                            self.error(
                                format!(
                                    "a public function cannot be named like a method of `Cog`: `{module}.{0}` is `{1}#{0}`; name it otherwise",
                                    def.name,
                                    self.world.class(owner).name
                                ),
                                def.span,
                            );
                        }
                    }
                    self.declare_method(id, None, def, vis, &scope, &class_self);
                }
                // A library cog's file: a function is exported by `public
                // def` alone (docs/10 §6).
                ExprKind::Visibility { .. } if in_cog_file => {
                    self.error(
                        "a cog's file has no visibility lines: write `public def name` for a function other cogs call",
                        expr.span,
                    );
                }
                ExprKind::Visibility {
                    visibility: v,
                    names,
                } => {
                    if names.is_empty() {
                        visibility = *v;
                    } else {
                        for name in names {
                            let ids = self
                                .world
                                .class(id)
                                .methods
                                .get(name)
                                .cloned()
                                .unwrap_or_default();
                            if ids.is_empty() {
                                self.error(format!("undefined method `{name}`"), expr.span);
                            }
                            for mid in ids {
                                self.world.method_mut(mid).visibility = *v;
                            }
                        }
                    }
                }
                ExprKind::AttrDecl { kind, names } => {
                    for name in names {
                        let Some((field, _)) = self.world.find_field(id, name) else {
                            self.error(format!("no field `@{name}` for the accessor"), expr.span);
                            continue;
                        };
                        // `Self` in the field's type, where an override may
                        // narrow it (`World::has_no_subclass`): the reader
                        // hands it out, a result (at 1, #1780); the writer
                        // takes it in (at -1, #1767). As a written method
                        // with that signature is asked.
                        let overridable = !self.world.has_no_subclass(id);
                        let reader_refused = overridable
                            && matches!(kind, AttrKind::Reader | AttrKind::Accessor)
                            && self.world.self_occurs_contravariantly(&field.ty, 1);
                        if reader_refused {
                            self.error(
                                format!("`attr_reader :{name}`: the field's type has `Self` where the reader's result takes values in: an override's result would receive values of its parent; declare the field with a type parameter instead"),
                                expr.span,
                            );
                        }
                        if matches!(kind, AttrKind::Reader | AttrKind::Accessor) && !reader_refused
                        {
                            self.add_synthetic(
                                id,
                                name.clone(),
                                vec![],
                                field.ty.clone(),
                                Synth::FieldGet(name.clone()),
                                expr.span,
                                visibility,
                            );
                        }
                        if matches!(kind, AttrKind::Writer | AttrKind::Accessor) {
                            if !field.mutable {
                                let how = if field.by_param {
                                    let owner =
                                        &self.world.class(self.world.field_declarer(id, name)).name;
                                    format!("write `var @{name}` on the `@{name}` parameter of `{owner}#initialize` that declares it")
                                } else {
                                    "declare it with `var`".to_string()
                                };
                                self.error(
                                    format!("`@{name}` is immutable; {how} to add a writer"),
                                    expr.span,
                                );
                                continue;
                            }
                            if overridable && self.world.self_occurs_contravariantly(&field.ty, -1)
                            {
                                self.error(
                                    format!("`attr_writer :{name}`: the field's type has `Self` where the writer takes a value in: a subclass would receive values of its parent; declare the field with a type parameter instead"),
                                    expr.span,
                                );
                                continue;
                            }
                            let param = ParamInfo {
                                name: "value".to_string(),
                                kind: ParamKind::Positional,
                                ty: field.ty.clone(),
                                default: None,
                                assigns_ivar: false,
                                span: expr.span,
                            };
                            self.add_synthetic(
                                id,
                                format!("{name}="),
                                vec![param],
                                field.ty.clone(),
                                Synth::FieldSet(name.clone()),
                                expr.span,
                                visibility,
                            );
                        }
                    }
                }
                ExprKind::Alias { new_name, old_name } => {
                    self.check_sealed(self.world.class(id).file, new_name, expr.span);
                    // An alias named `initialize` would skip definite
                    // assignment, and one of `initialize` would run it on
                    // a built object, assigning its immutable fields again.
                    if new_name == "initialize" || old_name == "initialize" {
                        self.error(
                            "`initialize` cannot be aliased: it runs only from `new` and `super`",
                            expr.span,
                        );
                        continue;
                    }
                    // Nor `deinitialize`, run only by the runtime at the
                    // release (an alias of it would run it again before).
                    if new_name == "deinitialize" || old_name == "deinitialize" {
                        self.error(
                            "`deinitialize` cannot be aliased: it runs when the object is released; it cannot be called",
                            expr.span,
                        );
                        continue;
                    }
                    let ids = self
                        .world
                        .class(id)
                        .methods
                        .get(old_name)
                        .cloned()
                        .unwrap_or_default();
                    if ids.is_empty() {
                        self.error(
                            format!("undefined method `{old_name}` for alias"),
                            expr.span,
                        );
                    }
                    for mid in ids {
                        let mut info = self.world.method(mid).clone();
                        info.name = new_name.clone();
                        info.alias_of = Some(mid);
                        // Its errors (a duplicate, an override) are the
                        // `alias` line's.
                        info.span = expr.span;
                        info.file = self.file;
                        if !info.singleton {
                            self.check_equality_params(
                                new_name,
                                &info.params,
                                info.block.is_some(),
                                expr.span,
                            );
                        }
                        self.world.add_method(info);
                    }
                }
                _ => {}
            }
        }
        // Generated methods for data types and enum variants.
        if matches!(p.def, PendingDef::Data(_) | PendingDef::Variant(_)) {
            self.declare_data_methods(
                id,
                class_self.clone(),
                p.body
                    .first()
                    .map(|e| e.span)
                    .unwrap_or(self.world.class(id).span),
            );
        }
    }

    fn resolve_extension_members(&mut self, e: &PendingExtension<'ast>) {
        let ext = &self.world.extensions[e.id as usize];
        let target_self = Type::Class(ext.target, ext.target_args.clone());
        let scope = TypeScope {
            namespace: e.namespace,
            params: ext
                .type_params
                .iter()
                .map(|p| (p.name.clone(), p.id))
                .collect(),
            self_type: None,
        };
        let target = ext.target;
        for expr in &e.def.body {
            match &expr.kind {
                ExprKind::MethodDef(def) => {
                    let vis = def.visibility.unwrap_or(Visibility::Public);
                    self.declare_method(target, Some(e.id), def, vis, &scope, &target_self);
                }
                ExprKind::Mixin {
                    kind: MixinKind::Include,
                    ..
                } => {}
                _ => self.error(
                    "only methods and `include` are allowed in an extension",
                    expr.span,
                ),
            }
        }
    }

    /// `nil?` and `is_a?` are the prelude's only: the checker narrows
    /// types by them, and lowering relies on them, so a definition of its
    /// own (a method, an alias, a data field's reader) would make both
    /// wrong. `equal?` is identity, the one comparison a class cannot
    /// change.
    fn check_sealed(&mut self, file: u32, name: &str, span: Span) {
        self.check_sealed_as(file, name, span, "");
    }

    /// `check_sealed` with `hint` after the message (a field's reader:
    /// name the field otherwise).
    fn check_sealed_as(&mut self, file: u32, name: &str, span: Span, hint: &str) {
        if file == 0 {
            return;
        }
        if let Some(message) = sealed_name(name) {
            self.error(format!("{message}{hint}"), span);
        }
    }

    /// `==`, `!=` and `===` take one parameter, an `Object`: the runtime calls a
    /// class's own by name with any value (`x == y` with an operand typed
    /// `Object`, `Array#==`, `case`/`when`), so one taking less would
    /// receive a value not of its type. A method of another signature is not an override
    /// of `Object#==` but an overload, which the check for an `Object`
    /// parameter rules out as well.
    fn check_equality_params(&mut self, name: &str, params: &[ParamInfo], block: bool, span: Span) {
        if self.file == 0 {
            return;
        }
        if let Some(message) = equality_params_rule(&self.world, name, params, block) {
            self.error(message, span);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn add_synthetic(
        &mut self,
        owner: ClassId,
        name: String,
        params: Vec<ParamInfo>,
        ret: Type,
        synth: Synth,
        span: Span,
        visibility: Visibility,
    ) {
        // (A field's reader: the field's name is what to change.)
        let hint = if matches!(synth, Synth::FieldGet(_)) {
            "; name the field otherwise"
        } else {
            ""
        };
        self.check_sealed_as(self.world.class(owner).file, &name, span, hint);
        self.world.add_method(MethodInfo {
            id: 0,
            name,
            owner,
            singleton: false,
            type_params: Vec::new(),
            params,
            block: None,
            block_optional: false,
            block_usings: Vec::new(),
            ret,
            body: None,
            is_abstract: false,
            is_native: true,
            is_static: false,
            is_override: false,
            visibility,
            span,
            extension: None,
            frame_size: 0,
            checked: true,
            synth,
            alias_of: None,
            generated: None,
            builds_self: false,
            needs_includer: None,
            file: self.file,
        });
    }

    /// The methods a data type generates: defaults, each left out when
    /// the body defines a method of its name (docs/01 §4), or for an enum
    /// variant, when the enum's body does (§5).
    fn declare_data_methods(&mut self, id: ClassId, class_self: Type, span: Span) {
        let fields = self.world.class(id).fields.clone();
        let enum_id = self.world.class(id).variant_of;
        // (A variant keeps its own `initialize`: the enum's cannot assign
        // the variant's fields.)
        let own = |s: &Self, name: &str| {
            s.world.class(id).methods.contains_key(name)
                || name != "initialize"
                    && enum_id.is_some_and(|e| s.world.class(e).methods.contains_key(name))
        };
        // Readers.
        for f in &fields {
            if own(self, &f.name) {
                continue;
            }
            self.add_synthetic(
                id,
                f.name.clone(),
                vec![],
                f.ty.clone(),
                Synth::FieldGet(f.name.clone()),
                f.span,
                Visibility::Public,
            );
        }
        let own_init = own(self, "initialize");
        if !own_init {
            self.declare_data_init(id, &fields, span);
        }
        // `with` builds its value through `initialize`: the generated one,
        // or the body's when it takes the fields, in order
        // (`World::with_initialize`). With another `initialize` there is
        // none (the body may define its own).
        if !own(self, "with") && (!own_init || self.world.with_initialize(id).is_some()) {
            self.declare_data_with(id, &fields, class_self, span);
        }
        if !own(self, "to_h") {
            let to_h = self.world.hash_of(self.world.symbol(), self.world.object());
            self.add_synthetic(
                id,
                "to_h".to_string(),
                vec![],
                to_h,
                Synth::DataToH,
                span,
                Visibility::Public,
            );
        }
    }

    /// initialize(field..., positional or keyword)
    fn declare_data_init(&mut self, id: ClassId, fields: &[FieldInfo], span: Span) {
        let params: Vec<ParamInfo> = fields
            .iter()
            .map(|f| ParamInfo {
                name: f.name.clone(),
                kind: ParamKind::Positional,
                ty: f.ty.clone(),
                default: f.default.clone(),
                assigns_ivar: true,
                span: f.span,
            })
            .collect();
        self.add_synthetic(
            id,
            "initialize".to_string(),
            params,
            Type::Void,
            Synth::DataInit,
            span,
            Visibility::Public,
        );
    }

    /// with(field: value = current, ...)
    fn declare_data_with(
        &mut self,
        id: ClassId,
        fields: &[FieldInfo],
        class_self: Type,
        span: Span,
    ) {
        let with_params: Vec<ParamInfo> = fields
            .iter()
            .map(|f| ParamInfo {
                name: f.name.clone(),
                kind: ParamKind::KeywordOnly,
                ty: f.ty.clone(),
                default: Some(Rc::new(Expr {
                    id: u32::MAX,
                    span: f.span,
                    kind: ExprKind::Nil,
                })),
                assigns_ivar: false,
                span: f.span,
            })
            .collect();
        self.add_synthetic(
            id,
            "with".to_string(),
            with_params,
            class_self,
            Synth::DataWith,
            span,
            Visibility::Public,
        );
    }

    /// What a cog's `native def` may declare in ABI 1.0 (docs/15):
    /// positional and keyword-only parameters, each default a literal
    /// (`world::literal_default`, which the runtime fills in), and a
    /// block; no `*rest`, no `**rest`.
    fn check_cog_native(&mut self, def: &MethodDef) {
        for p in &def.params.list {
            if matches!(p.kind, ParamKind::Rest | ParamKind::KeywordRest) {
                self.error(
                    "a cog's native method takes no `*rest` or `**rest` (docs/15)",
                    p.span,
                );
            }
            if let Some(d) = &p.default {
                if crate::world::literal_default(d).is_none() {
                    self.error(
                        format!(
                            "a cog's native method's default is a literal (nil, true, false, an Int, a Float or a Symbol): `{}`'s is not (docs/15)",
                            p.name
                        ),
                        p.span,
                    );
                }
            }
        }
    }

    fn declare_method(
        &mut self,
        owner: ClassId,
        extension: Option<ExtensionId>,
        def: &MethodDef,
        visibility: Visibility,
        class_scope: &TypeScope,
        class_self: &Type,
    ) {
        self.check_sealed(self.file, &def.name, def.span);
        // A native's code is the runtime's, bound by its key (`Int#to_s`)
        // whoever declares it: a program's `native def` would run a
        // standard native under the program's own types (#1198). Only the
        // prelude (file 0) and the standard library's modules declare one.
        // A cog whose manifest declares native code (#677) declares its
        // own, bound to its own module's entries (`World::native_cog`).
        let cog_native = def.is_native && self.world.native_cog(self.file).is_some();
        if def.is_native
            && !cog_native
            && self.file != 0
            && !self.world.std_files.contains(&self.file)
        {
            self.error(
                "`native def` is for the standard library: a method of a program or a cog is written in Quarz, with a body",
                def.span,
            );
        }
        if cog_native {
            self.check_cog_native(def);
        }
        // A cog's native has no overload (#677): its entry is found by its
        // key (`Owner#name`), which overloads share. Refused: a method of
        // that name and side beside a cog's native, in the class's own
        // methods (a standard one too: `extension String; native def
        // upcase(x: Int)` would overload `String#upcase`), in the same
        // cog's extensions of the class (one block or several, one file or
        // several), or in the standard library's extensions of it (the
        // prelude's `extension Range[T]; native def size` holds the key
        // `Range#size`, which a built program binds by key). Another cog's
        // or the application's method of the name stays allowed: it is
        // bound on its own (its own module's entry, or its body), so it
        // shares no entry.
        let world = &self.world;
        let mine = world.native_cog(self.file);
        let cog_native_of = |m: &MethodInfo| m.is_native && world.native_cog(m.file).is_some();
        let class = world.class(owner);
        let same_side = if def.singleton {
            &class.singleton_methods
        } else {
            &class.methods
        };
        let in_class = same_side.get(&def.name).is_some_and(|ms| {
            ms.iter()
                .any(|m| cog_native || cog_native_of(world.method(*m)))
        });
        let in_extensions = mine.is_some()
            && world
                .extensions
                .iter()
                .filter(|e| e.target == owner)
                .filter_map(|e| e.methods.get(&def.name))
                .flatten()
                .map(|m| world.method(*m))
                .filter(|m| m.singleton == def.singleton && world.native_cog(m.file) == mine)
                .any(|m| cog_native || m.is_native);
        let standard = |f: u32| f == 0 || world.std_files.contains(&f);
        let in_standard_extensions = cog_native
            && world
                .extensions
                .iter()
                .filter(|e| e.target == owner)
                .filter_map(|e| e.methods.get(&def.name))
                .flatten()
                .map(|m| world.method(*m))
                .any(|m| m.singleton == def.singleton && standard(m.file));
        let overloaded = in_class || in_extensions || in_standard_extensions;
        if overloaded {
            let sep = if def.singleton { "." } else { "#" };
            self.error(
                format!(
                    "a cog's native method has no overloads: `{}{sep}{}` is declared twice",
                    self.world.class(owner).name,
                    def.name
                ),
                def.span,
            );
        }
        // An extension's `initialize` would make objects its target's
        // `new` in an inherited class method does not (docs/01 §7).
        if def.name == "initialize" && !def.singleton && extension.is_some() {
            self.error(
                "an extension cannot define `initialize`: objects are made by their class's own",
                def.span,
            );
        }
        // `Kernel.puts` always calls the built-in function (docs/01 §1):
        // no method of the module object may take its name.
        if def.singleton && extension.is_some() && owner == self.world.builtin.kernel {
            let builtin = self
                .world
                .class(owner)
                .methods
                .get(&def.name)
                .is_some_and(|ms| ms.iter().any(|m| self.world.method(*m).is_native));
            if builtin {
                self.error(
                    format!(
                        "`{0}` is a built-in function: `Kernel.{0}` always calls it; name the method otherwise",
                        def.name
                    ),
                    def.span,
                );
            }
        }
        // `Kernel` holds functions only, which no object inherits: an
        // extension adds module methods (docs/01 §1).
        if !def.singleton && extension.is_some() && owner == self.world.builtin.kernel {
            self.error(
                format!(
                    "`extension Kernel` declares no instance methods: `Kernel` holds functions, which no object inherits; write `def self.{0}` and call `Kernel.{0}`, or a top-level `def`",
                    def.name
                ),
                def.span,
            );
        }
        // Both belong to the class's construction chain (docs/01 §6): a
        // module's would be reached by `super` in place of the superclass's.
        if matches!(def.name.as_str(), "initialize" | "deinitialize")
            && !def.singleton
            && extension.is_none()
            && self.world.class(owner).kind == ClassKind::Module
        {
            self.error(
                if def.name == "initialize" {
                    "a module cannot declare `initialize`: it is the class's; initialize fields in the including class".to_string()
                } else {
                    "a module cannot declare `deinitialize`: it is the class's; declare it in the including class".to_string()
                },
                def.span,
            );
        }
        // An enum has no fields, and its variants their own `initialize`
        // (docs/01 §5).
        if def.name == "initialize"
            && !def.singleton
            && extension.is_none()
            && self.world.class(owner).kind == ClassKind::Enum
        {
            self.error(
                "an enum cannot define `initialize`: its variants make their own values",
                def.span,
            );
        }
        // (Seen from where the signature's types are: an extension's
        // namespace for its methods.)
        let type_params: Vec<TypeParamInfo> =
            self.new_type_params(&def.type_params, None, class_scope.namespace);
        let mut scope = class_scope.with_params(&type_params);
        scope.self_type = None;
        let _ = class_self;
        let mut type_params = type_params;
        for (i, tp) in def.type_params.iter().enumerate() {
            type_params[i].bounds = tp
                .bounds
                .iter()
                .filter_map(|b| self.resolve_type(b, &scope))
                .collect();
            type_params[i].lower = tp.lower.as_ref().and_then(|l| self.resolve_type(l, &scope));
            if let Some(l) = &type_params[i].lower {
                self.world.lower_bounds.insert(type_params[i].id, l.clone());
            }
        }
        // `Self` in a type parameter's bound, anywhere in it (`U <: Self`,
        // `Type[Self]`, `G[Self]`, `U >: (Self) -> R`), of a method a subclass may
        // override: the bound is met at a call against the receiver's
        // static class, while the override run has a narrower `Self`, so
        // it would receive values of its parent, as a parameter of type
        // `Self` would (#1761, decided 2026-12-12). A `static def` is under
        // it too: one that reaches nothing compile-time-only is a run-time
        // method an `override static def` replaces (docs/14 §1). Out of
        // the rule: a method of a class that can have no subclass
        // (`World::has_no_subclass`, #1771, decided 2026-12-12: a `data`
        // type, a variant, a built-in value class, `Integer`, a std class
        // with a native `self.new` of its own; not an enum, whose variants are its
        // subclasses), where `Self` is the class itself and no override
        // runs (its own parameters' variance is still checked through
        // `Self`: `check_variance`, #1777). No cog can add a subclass to
        // one: every class declaration refuses it
        // (`refuse_native_new_superclasses`), and `native def` is the
        // standard library's. (Read while the class's members are
        // declared, a std class's method before its own `native def
        // self.new` reads "may have one": refused, the safe side; an
        // extension's method comes after.) And a bare
        // lower bound, `U >: Self`: met at a call against the static class
        // (`Foo`), it makes `U` `Foo` or above, which is above an
        // override's narrower `Self` too. `Self` elsewhere in a lower
        // bound is refused (#1761 (C)): `U >: (Self) -> String` is met as
        // `(Foo) -> String`, and an override would hand out a
        // `(Sub) -> String` as that `U`.
        let overridable = !self.world.has_no_subclass(owner);
        // (Over the resolved bounds, `World::self_occurs_contravariantly`
        // at 0: an alias of `Self` too, #1765.)
        if overridable {
            for (tp, info) in def.type_params.iter().zip(&type_params) {
                let bad = |t: &Type| self.world.self_occurs_contravariantly(t, 0);
                let bare = |t: &Type| matches!(t, Type::Param(p) if *p == SELF_PARAM);
                let upper = if info.bounds.len() == tp.bounds.len() {
                    info.bounds
                        .iter()
                        .zip(&tp.bounds)
                        .find(|(b, _)| bad(b))
                        .map(|(_, e)| e.span)
                } else {
                    info.bounds.iter().any(bad).then_some(tp.span)
                };
                let lower = info
                    .lower
                    .as_ref()
                    .filter(|l| !bare(l) && bad(l))
                    .map(|_| tp.lower.as_ref().map_or(tp.span, |e| e.span));
                if let Some(span) = upper.or(lower) {
                    self.error(
                        "`Self` cannot be in a type parameter's bound of a method a subclass may override: an override would receive values of its parent; use a type parameter of the class",
                        span,
                    );
                }
            }
        }
        let spans: Vec<Span> = def.type_params.iter().map(|tp| tp.span).collect();
        self.refuse_bound_cycles(&mut type_params, &spans);
        // A parameter list has one block parameter at most, its last
        // (decided 2026-12-06, #1557, as in Ruby): every method, written or
        // generated (`def_method`), is declared here.
        if let Some((p, text)) = def.params.misplaced_block_param() {
            self.error(text, p.span);
        }
        let mut params = Vec::new();
        let mut block = None;
        let mut block_optional = false;
        let mut block_usings: Vec<ExtensionId> = Vec::new();
        for p in &def.params.list {
            if p.kind == ParamKind::Block {
                for path in &p.usings {
                    if let Some(found) = self.resolve_using(scope.namespace, path, p.span) {
                        block_usings.extend(found);
                    }
                }
                match &p.ty {
                    Some(t) => {
                        if let Some(mut ty) = self.resolve_type(t, &scope) {
                            let nil = self.world.builtin.nil;
                            if let Type::Union(ms) = &ty {
                                if let [Type::Proc(..), Type::Class(c, _)]
                                | [Type::Class(c, _), Type::Proc(..)] = ms.as_slice()
                                {
                                    if *c == nil {
                                        block_optional = true;
                                        ty = ty.without_nil(nil);
                                    }
                                }
                            }
                            // `Quoted[P]`: the block as a tree (docs/14 §6).
                            let quoted = matches!(&ty, Type::Class(c, args)
                                if *c == self.world.builtin.quoted
                                    && matches!(args.as_slice(), [Type::Proc(..)]));
                            if !matches!(ty, Type::Proc(..)) && !quoted {
                                self.error(
                                    "a block parameter must have a procedure type `(A) -> R` (or `Quoted[(A) -> R]`)",
                                    t.span,
                                );
                            }
                            block = Some((p.name.clone(), ty));
                        }
                    }
                    None => self.error(
                        "a block parameter needs a type, e.g. `&block: (Int) -> Void`",
                        p.span,
                    ),
                }
                continue;
            }
            // Seen by `declare_param_fields` (#513): it declared the field
            // or reported why not.
            let param_fields_seen = self.param_fields_seen.contains(&p.span);
            // An `@x` parameter without a type takes the declared field's
            // (#513): the class's type arguments applied.
            let field_ty = (p.assigns_ivar && p.ty.is_none() && p.default.is_none())
                .then(|| self.world.find_field(owner, &p.name))
                .flatten()
                .map(|(f, subst)| f.ty.subst(&subst));
            let ty = match &p.ty {
                Some(t) => self.resolve_type(t, &scope).unwrap_or(Type::Nothing),
                None if field_ty.is_some() => field_ty.unwrap(),
                // (An `@x` that declared nothing was reported where
                // parameter fields are declared: once.)
                None if p.assigns_ivar
                    && param_fields_seen
                    && self.world.find_field(owner, &p.name).is_none() =>
                {
                    Type::Nothing
                }
                None => match &p.default {
                    Some(d) => match self.literal_type(d) {
                        Some(t) => t,
                        None => {
                            self.error(
                                format!("parameter `{}` needs a type annotation", p.name),
                                p.span,
                            );
                            Type::Nothing
                        }
                    },
                    None => {
                        self.error(
                            format!("parameter `{}` needs a type annotation", p.name),
                            p.span,
                        );
                        Type::Nothing
                    }
                },
            };
            let ty = match p.kind {
                ParamKind::Rest => self.world.array_of(ty),
                ParamKind::KeywordRest => self.world.hash_of(self.world.symbol(), ty),
                _ => ty,
            };
            let field = p
                .assigns_ivar
                .then(|| self.world.find_field(owner, &p.name))
                .flatten();
            // (Unless `declare_param_fields` saw it: it declared the field
            // or said why not.)
            if p.assigns_ivar && field.is_none() && !param_fields_seen {
                self.error(format!("no field `@{}` to assign", p.name), p.span);
            }
            // `var @x` (#513): declares a mutable field, or names one
            // declared mutable; only `initialize` declares.
            if p.mutable {
                match &field {
                    _ if def.name != "initialize" => self.error(
                        format!("`var @{0}` declares a mutable field, which only a parameter of `initialize` does: write `@{0}`", p.name),
                        p.span,
                    ),
                    Some((f, _)) if !f.mutable => {
                        let owner_name = self.world.class(self.world.field_declarer(owner, &p.name)).name.clone();
                        self.error(
                            format!("`var @{0}`: the field `@{0}` (declared in `{owner_name}`) is immutable, and a parameter does not change that: declare it `var @{0}` where it is declared, or drop `var`", p.name),
                            p.span,
                        );
                    }
                    _ => {}
                }
            }
            params.push(ParamInfo {
                name: p.name.clone(),
                kind: p.kind,
                ty,
                default: p.default.as_ref().map(|d| Rc::new(d.clone())),
                assigns_ivar: p.assigns_ivar,
                span: p.span,
            });
        }
        if let Some((i, message)) = late_default_rule(&params) {
            self.error(message, params[i].span);
        }
        let ret = match &def.ret {
            Some(t) => self.resolve_result_type(t, &scope).unwrap_or(Type::Nothing),
            None if def.name == "initialize" || def.name == "deinitialize" => Type::Void,
            None if def.is_abstract || def.is_native => {
                self.error("abstract and native methods need a return type", def.span);
                Type::Void
            }
            // Return types are declared, not inferred: without one, a
            // method is `-> Void` (its body's value is discarded and it
            // returns nil).
            None => Type::Void,
        };
        // `Self` only covariantly in the signature, over its resolved types
        // (`World::self_occurs_contravariantly`, #1765, #1767): where the
        // caller hands a value in (a parameter, a block's result, a
        // procedure's parameter in the result), an override would receive
        // values of its parent. The parameters and the block in every
        // method, as before; the result in an overridable one.
        let written = def
            .params
            .list
            .iter()
            .filter(|p| p.kind != ParamKind::Block);
        for (p, info) in written.zip(&params) {
            if self.world.self_occurs_contravariantly(&info.ty, -1) {
                self.error(
                    "`Self` cannot be the type of a value the caller passes in (a parameter, or a block's result): a subclass would receive values of its parent; use a type parameter instead (`module M[T]` with `other: T`)",
                    p.ty.as_ref().map_or(p.span, |t| t.span),
                );
            }
        }
        if let Some((_, t)) = &block {
            if self.world.self_occurs_contravariantly(t, -1) {
                let p = def.params.list.iter().find(|p| p.kind == ParamKind::Block);
                self.error(
                    "`Self` cannot be the type of a value the caller passes in (a parameter, or a block's result): a subclass would receive values of its parent; use a type parameter instead (`module M[T]` with `other: T`)",
                    p.and_then(|p| p.ty.as_ref()).map_or(def.span, |t| t.span),
                );
            }
        }
        if overridable && self.world.self_occurs_contravariantly(&ret, 1) {
            self.error(
                "`Self` cannot be where the result takes values in (a procedure's parameter, an `in` or unmarked type argument): an override's result would receive values of its parent; use a type parameter instead",
                def.ret.as_ref().map_or(def.span, |t| t.span),
            );
        }
        if def.is_abstract && extension.is_some() {
            // An extension declares no abstract method (#534): the
            // requirement belongs to the module or abstract class itself,
            // and nothing would implement it.
            self.error(
                "an extension cannot declare an abstract method: declare it in the module or abstract class itself",
                def.span,
            );
        } else if def.is_abstract
            && !self.world.class(owner).is_abstract
            && self.world.class(owner).kind != ClassKind::Module
        {
            self.error(
                "abstract methods are only allowed in abstract classes and modules",
                def.span,
            );
        }
        if let Some(message) = logical_operator_rule(
            &self.world,
            &def.name,
            def.singleton,
            def.params.list.len(),
            block.as_ref().map(|(_, t)| t),
            owner,
        ) {
            self.error(message, def.span);
        }
        // (An extension's `==`/`!=` are ordinary methods, chosen
        // statically where it is in scope and never by the runtime's
        // callers by name, which use the class's own: docs/01 §3, §7.)
        if !def.singleton && extension.is_none() {
            self.check_equality_params(&def.name, &params, block.is_some(), def.span);
        }
        if def.singleton && def.name == "===" {
            self.error(CLASS_SIDE_CASE_EQ, def.span);
        }
        if def.name == "deinitialize" && !def.singleton {
            // Run by the runtime when an instance's last reference goes.
            if !def.params.list.is_empty() || block.is_some() {
                self.error("`deinitialize` takes no parameters", def.span);
            }
            let kind = self.world.class(owner).kind;
            if extension.is_some()
                || self.world.is_value_class(owner)
                || !matches!(kind, ClassKind::Class | ClassKind::Module)
            {
                self.error(
                    "`deinitialize` can only be defined in a class (not a built-in value class, `data` type, enum or extension)",
                    def.span,
                );
            }
        }
        let anonymous_block = block.as_ref().is_some_and(|(n, _)| n == "&");
        let mid = self.world.add_method(MethodInfo {
            id: 0,
            name: def.name.clone(),
            owner,
            singleton: def.singleton,
            type_params,
            params,
            block,
            block_optional,
            block_usings,
            ret,
            body: def.body.as_ref().map(|_| Rc::new(def.clone())),
            is_abstract: def.is_abstract,
            is_native: def.is_native,
            is_static: def.is_static,
            is_override: def.is_override,
            visibility,
            span: def.span,
            extension,
            frame_size: 0,
            // (The defaults of one without a body are checked, an abstract
            // method's #2297 and a native's #2360.)
            checked: (def.is_native || def.is_abstract)
                && def.params.list.iter().all(|p| p.default.is_none()),
            synth: Synth::None,
            alias_of: None,
            generated: None,
            builds_self: def.singleton
                && def
                    .body
                    .as_deref()
                    .is_some_and(crate::check::Checker::calls_new),
            needs_includer: None,
            file: self.file,
        });
        // A native's anonymous block (`&:`) is a promise the checker
        // trusts (`MethodInfo::may_keep_block`): it is allowed only for
        // the standard natives read for it, `quarz_ir::KEEPS_NO_BLOCK`,
        // declared by the standard library itself (the prelude or a std
        // module's file, not a cog's: a key alone is a name). Any other
        // (a cog's) names its block (#1323).
        if def.is_native && anonymous_block {
            let key = self.world.method(mid).native_key(&self.world);
            if cog_native || !quarz_ir::KEEPS_NO_BLOCK.contains(&key.as_str()) {
                let span = (def.params.list.iter())
                    .find(|p| p.kind == ParamKind::Block)
                    .map_or(def.span, |p| p.span);
                self.error(
                    format!(
                        "`{key}`: a native method cannot take an anonymous block (`&:`), which would promise its callers that the block is not kept after the call; name it (`&blk: ...`)"
                    ),
                    span,
                );
            }
        }
    }

    fn literal_type(&self, expr: &Expr) -> Option<Type> {
        Some(match &expr.kind {
            ExprKind::Int(lit) if lit.value.is_none() => self.world.integer(),
            ExprKind::Int(_) => self.world.int(),
            ExprKind::Float(_) => self.world.float(),
            ExprKind::Str(_) => self.world.string(),
            ExprKind::Bytes(_) => Type::class(self.world.builtin.bytes),
            ExprKind::Symbol(_) => self.world.symbol(),
            ExprKind::True | ExprKind::False => self.world.bool_(),
            _ => return None,
        })
    }

    fn resolve_usings(&mut self) {
        #[allow(clippy::type_complexity)]
        let unit_usings: Vec<(u32, ClassId, Vec<(&'ast ConstPath, u32)>)> = self
            .units
            .iter_mut()
            .map(|u| (u.file, u.main, std::mem::take(&mut u.usings)))
            .collect();
        for (file, main, paths) in unit_usings {
            self.file = file;
            // (From the file's namespace, as the rest of it: a cog's root
            // module, with the cog's own names and its dependencies'.)
            let namespace = self.world.class(main).parent;
            let mut ids = Vec::new();
            for (path, pos) in paths {
                if let Some(found) = self.resolve_using(namespace, path, Span::empty(0)) {
                    ids.extend(found.into_iter().map(|e| (pos, e)));
                }
            }
            self.world.class_mut(main).usings.extend(ids);
        }
        let per_class = std::mem::take(&mut self.class_usings);
        for (cid, paths) in per_class {
            let mut ids = Vec::new();
            for (path, pos) in paths {
                if let Some(found) = self.resolve_using(Some(cid), path, Span::empty(0)) {
                    ids.extend(found.into_iter().map(|e| (pos, e)));
                }
            }
            self.world.class_mut(cid).usings = ids;
        }
    }

    fn resolve_using(
        &mut self,
        namespace: Option<ClassId>,
        path: &ConstPath,
        span: Span,
    ) -> Option<Vec<ExtensionId>> {
        match self.resolve_path(namespace, path, span) {
            Some(Member::Class(id)) if self.world.class(id).kind == ClassKind::Module => {
                Some(self.world.class(id).extensions.clone())
            }
            _ => {
                self.error(format!("`using {path}`: not a module"), span);
                None
            }
        }
    }

    // ----- type expressions ----------------------------------------------------

    pub fn resolve_path(
        &mut self,
        namespace: Option<ClassId>,
        path: &ConstPath,
        span: Span,
    ) -> Option<Member> {
        let mut member = if path.cog {
            match self.world.resolve_cog_path_start(namespace, path) {
                Ok(m) => Some(m),
                Err(message) => {
                    self.error(message, span);
                    return None;
                }
            }
        } else if path.absolute {
            self.world.resolve_absolute(namespace, &path.names[0])
        } else {
            match self.world.resolve_member(namespace, &path.names[0]) {
                Lookup::Ambiguous(a) => {
                    let message = self.world.ambiguity_message(&a);
                    self.error(message, span);
                    return None;
                }
                found => found.found(),
            }
        };
        if member.is_none() {
            self.error(format!("unknown constant `{}`", path.names[0]), span);
            return None;
        }
        for name in path.names.get(1..).unwrap_or_default() {
            let Some(Member::Class(cid)) = member.map(|m| self.world.through_alias(m)) else {
                self.error(format!("`{}` is not a namespace", path), span);
                return None;
            };
            member = self.world.member_in(Some(cid), name);
            if member.is_none() {
                // Inherited members (e.g. constants of a superclass).
                for (anc, _) in self.world.ancestors(cid, &[]) {
                    if let Some(m) = self.world.class(anc).members.get(name) {
                        member = Some(*m);
                        break;
                    }
                }
            }
            if member.is_none() {
                self.error(
                    format!(
                        "unknown constant `{name}` in `{}`",
                        self.world.class(cid).name
                    ),
                    span,
                );
                return None;
            }
        }
        member
    }

    /// A result type: a method's or a procedure type's, the only places
    /// `Void` may be written.
    pub fn resolve_result_type(&mut self, expr: &TypeExpr, scope: &TypeScope) -> Option<Type> {
        match expr.kind {
            TypeExprKind::Void => Some(Type::Void),
            _ => self.resolve_type(expr, scope),
        }
    }

    /// The type parameters `tps` declare (`Self`, `Void` and `Nothing`
    /// cannot name one, nor a type of the prelude or the standard library:
    /// `class Box[Int]`, `extension Array[Int]` meant a type argument).
    /// `extension`: the extension's target, for the message; `scope`: where
    /// the names are declared. A type the program declares (seen from
    /// there before the prelude's) is shadowed, as any outer name.
    fn new_type_params(
        &mut self,
        tps: &[TypeParam],
        extension: Option<&str>,
        scope: Option<ClassId>,
    ) -> Vec<TypeParamInfo> {
        let names: Vec<&str> = tps.iter().map(|p| p.name.as_str()).collect();
        tps.iter()
            .map(|tp| {
                // An extension's parameter may not have the name of a class,
                // module or alias visible there either (#1911, the maintainer's
                // decision of 2026-12-17): `extension Box[Foo]` meant
                // `Box[Foo]`, and declared a parameter `Foo` applying to
                // every `Box`.
                // (Not the prelude's or the standard library's own
                // extensions, declared with a program in one pass by the
                // checker's tests.)
                let std_file = self.file == 0 || self.world.std_files.contains(&self.file);
                let visible = (extension.is_some() && !std_file)
                    .then(|| self.visible_class_kind(&tp.name, scope))
                    .flatten();
                if let Some(msg) = quarz_syntax::reserved_type_name(&tp.name) {
                    self.error(msg, tp.span);
                } else if let (Some(kind), Some(target)) = (visible, extension) {
                    let fresh = ["T", "U", "V", "W", "S", "R"]
                        .into_iter()
                        .find(|c| {
                            !names.contains(c)
                                && !self.is_builtin_type_name(c, scope)
                                && self.visible_class_kind(c, scope).is_none()
                        })
                        .unwrap_or("T");
                    let meant: Vec<&str> = names
                        .iter()
                        .map(|n| if *n == tp.name { fresh } else { n })
                        .collect();
                    self.error(
                        format!(
                            "`{}` cannot be a type parameter name: it is a {kind} (an extension's brackets declare type parameters, `extension {target}[{}]`; an extension for one instantiation is not supported)",
                            tp.name,
                            meant.join(", ")
                        ),
                        tp.span,
                    );
                } else if self.is_builtin_type_name(&tp.name, scope) {
                    // A fresh name to suggest.
                    let fresh = ["T", "U", "V", "W", "S", "R"]
                        .into_iter()
                        .find(|c| !names.contains(c) && !self.is_builtin_type_name(c, scope))
                        .unwrap_or("T");
                    let mut msg = format!(
                        "`{}` cannot be a type parameter name: it is a built-in type (name it `{fresh}`)",
                        tp.name
                    );
                    if let Some(target) = extension {
                        let meant: Vec<&str> = names
                            .iter()
                            .map(|n| if *n == tp.name { fresh } else { n })
                            .collect();
                        msg = format!(
                            "`{}` cannot be a type parameter name: it is a built-in type (an extension's brackets declare type parameters, `extension {target}[{}]`; an extension for one instantiation is not supported)",
                            tp.name,
                            meant.join(", ")
                        );
                    }
                    self.error(msg, tp.span);
                }
                self.world.new_type_param(&tp.name, tp.variance)
            })
            .collect()
    }

    /// "class", "module" or "type alias" when `name`, seen from `scope`,
    /// is a class, module or alias of the program or a cog (a built-in one
    /// is `is_builtin_type_name`'s), for an extension's parameter (#1911).
    fn visible_class_kind(&self, name: &str, scope: Option<ClassId>) -> Option<&'static str> {
        if self.is_builtin_type_name(name, scope) {
            return None;
        }
        match self.world.resolve_member(scope, name).found() {
            Some(Member::Class(c)) => Some(match self.world.class(c).kind {
                ClassKind::Module => "module",
                _ => "class",
            }),
            Some(Member::Alias(_)) => Some("type alias"),
            _ => None,
        }
    }

    /// Whether `name`, seen from `scope`, is a type of the prelude or the
    /// standard library (a class, module or alias). A cog's root module
    /// is made, not declared, with file 0 too, and is the program's name
    /// for the cog (a dependency's key): not built in (#1121).
    fn is_builtin_type_name(&self, name: &str, scope: Option<ClassId>) -> bool {
        let std = |file: u32| file == 0 || self.world.std_files.contains(&file);
        // (An ambiguous name is reported where it is resolved.)
        match self.world.resolve_member(scope, name).found() {
            Some(Member::Class(c)) if self.world.class(c).cog.is_some() => false,
            Some(Member::Class(c)) => std(self.world.class(c).file),
            Some(Member::Alias(a)) => std(self.world.aliases[a as usize].file),
            _ => false,
        }
    }

    pub fn resolve_type(&mut self, expr: &TypeExpr, scope: &TypeScope) -> Option<Type> {
        match &expr.kind {
            TypeExprKind::Nothing => Some(Type::Nothing),
            TypeExprKind::Void => {
                self.error(
                    "`Void` is only a result type (`-> Void`, `(A) -> Void`): a value's type is `Nil`",
                    expr.span,
                );
                Some(self.world.nil())
            }
            TypeExprKind::SelfType => {
                Some(scope.self_type.clone().unwrap_or(Type::Param(SELF_PARAM)))
            }
            TypeExprKind::Nilable(inner) => {
                let t = self.resolve_type(inner, scope)?;
                Some(self.world.nilable(t))
            }
            TypeExprKind::Union(members) => {
                let mut out = Vec::new();
                for m in members {
                    out.push(self.resolve_type(m, scope)?);
                }
                Some(self.world.simplify_union(Type::union_of(out)))
            }
            TypeExprKind::Tuple(items) => {
                let mut out = Vec::new();
                for i in items {
                    out.push(self.resolve_type(i, scope)?);
                }
                Some(Type::Tuple(out))
            }
            TypeExprKind::Proc {
                recv,
                params,
                ret,
                shareable,
                keywords,
            } => {
                let rc = match recv {
                    Some(t) => Some(Box::new(self.resolve_type(t, scope)?)),
                    None => None,
                };
                let mut ps = Vec::new();
                for p in params {
                    ps.push(self.resolve_type(p, scope)?);
                }
                // (A written type lists required keywords only.)
                let mut kws = Vec::new();
                for k in keywords {
                    kws.push(ProcKw {
                        name: k.name.clone(),
                        ty: self.resolve_type(&k.ty, scope)?,
                        required: true,
                    });
                }
                let r = self.resolve_result_type(ret, scope)?;
                Some(Type::Proc(
                    rc,
                    ps,
                    Box::new(r),
                    *shareable,
                    ProcKw::sorted(kws),
                ))
            }
            TypeExprKind::Named { path, args } => {
                // A type parameter in scope?
                if path.names.len() == 1 && !path.absolute && !path.cog {
                    if let Some((_, id)) =
                        scope.params.iter().rev().find(|(n, _)| *n == path.names[0])
                    {
                        if !args.is_empty() {
                            self.error("type parameters cannot take arguments", expr.span);
                        }
                        return Some(Type::Param(*id));
                    }
                }
                let member = self.resolve_path(scope.namespace, path, expr.span)?;
                let member = self.world.through_alias(member);
                let mut resolved_args = Vec::new();
                for a in args {
                    resolved_args.push(self.resolve_type(a, scope)?);
                }
                match member {
                    // `Type[X]`: the class object of `X`, which must be a
                    // class (`Type[Point]`) or a type parameter (`Type[T]`).
                    Member::Class(id) if id == self.world.builtin.class_ => {
                        if resolved_args.len() > 1 {
                            self.error("`Type` takes at most 1 type argument", expr.span);
                            return None;
                        }
                        // `Type` alone is `Type[Object]`, any class.
                        let inner = resolved_args
                            .pop()
                            .unwrap_or_else(|| Type::class(self.world.builtin.object));
                        match inner {
                            Type::Class(..) | Type::Param(_) | Type::Var(_) => {
                                Some(Type::type_of(inner))
                            }
                            _ => {
                                self.error(
                                    format!(
                                        "`Type[{}]`: the argument must be a class or a type parameter",
                                        self.world.type_name(&inner)
                                    ),
                                    expr.span,
                                );
                                None
                            }
                        }
                    }
                    Member::Class(id) => {
                        let class = self.world.class(id);
                        if class.type_params.len() != resolved_args.len() {
                            self.error(
                                format!(
                                    "`{}` takes {} type argument(s), {} given",
                                    class.name,
                                    class.type_params.len(),
                                    resolved_args.len()
                                ),
                                expr.span,
                            );
                            return None;
                        }
                        Some(Type::Class(id, resolved_args))
                    }
                    Member::Alias(aid) => {
                        // (Entered again while it is expanded: a cycle, an
                        // error at its declaration, #1373; no type here.)
                        if let Some(at) = self.expanding.iter().position(|a| *a == aid) {
                            let through = self.expanding[at + 1..].to_vec();
                            self.alias_cycles.push((aid, through));
                            return None;
                        }
                        let alias = self.world.aliases[aid as usize].clone();
                        if alias.type_params.len() != resolved_args.len() {
                            self.error(
                                format!(
                                    "type alias `{}` takes {} argument(s)",
                                    alias.name,
                                    alias.type_params.len()
                                ),
                                expr.span,
                            );
                            return None;
                        }
                        let inner_scope = TypeScope {
                            namespace: alias.owner,
                            params: alias
                                .type_params
                                .iter()
                                .map(|p| (p.name.clone(), p.id))
                                .collect(),
                            self_type: scope.self_type.clone(),
                        };
                        let inner_uses = self.world.alias_uses.len();
                        self.expanding.push(aid);
                        let body = self.resolve_type(&alias.expr, &inner_scope);
                        self.expanding.pop();
                        let body = body?;
                        // (The generic aliases its right side names: at
                        // this use's arguments, and reported here.)
                        let sub: HashMap<TypeParamId, Type> = alias
                            .type_params
                            .iter()
                            .map(|p| p.id)
                            .zip(resolved_args.iter().cloned())
                            .collect();
                        for u in &mut self.world.alias_uses[inner_uses..] {
                            u.args = u.args.iter().map(|a| a.subst(&sub)).collect();
                            u.file = self.file;
                            u.span = expr.span;
                            u.self_type = scope.self_type.clone();
                            u.namespace = scope.namespace;
                        }
                        if !alias.type_params.is_empty() {
                            self.world.alias_uses.push(crate::world::AliasUse {
                                alias: aid,
                                args: resolved_args.clone(),
                                file: self.file,
                                span: expr.span,
                                self_type: scope.self_type.clone(),
                                namespace: scope.namespace,
                            });
                        }
                        let map: HashMap<TypeParamId, Type> = alias
                            .type_params
                            .iter()
                            .map(|p| p.id)
                            .zip(resolved_args)
                            .collect();
                        Some(body.subst(&map))
                    }
                    Member::Const(_) => {
                        self.error(format!("`{path}` is a constant, not a type"), expr.span);
                        None
                    }
                }
            }
        }
    }
}

/// The names a program cannot define a method of (#948): why, when
/// `name` is one. `nil?` and `is_a?` narrow types; `equal?` is
/// identity; `x.as(T)` and `x.as?(T)` are casts the checker reads before
/// any method lookup, so a method of the name is never called with one
/// argument; `class`, `shareable?` and `frozen?` say what the runtime
/// knows of a value, which no method of a class may answer otherwise.
fn sealed_name(name: &str) -> Option<String> {
    let why = match name {
        "nil?" | "is_a?" => "types are narrowed by it",
        "equal?" => "it is identity",
        "as" | "as?" => "`x.as(T)` and `x.as?(T)` are casts, which never call a method",
        "class" => "it is the value's class, which the runtime knows",
        "shareable?" | "frozen?" => "it is what the runtime knows of the value",
        _ => return None,
    };
    Some(format!("`{name}` cannot be redefined: {why}"))
}

/// A default on a parameter past the 64th (#1002, decided: an error at
/// the declaration): an activation records the arguments given in a mask
/// of 64 bits, so `HasArg` of a later parameter could not tell one left
/// out from one given, and its default would never run. The first such
/// parameter, with the message. (`data` constructors track the fields
/// given themselves and are not declared through here.)
pub(crate) fn late_default_rule(params: &[ParamInfo]) -> Option<(usize, String)> {
    let (i, p) = params
        .iter()
        .enumerate()
        .skip(64)
        .find(|(_, p)| p.default.is_some())?;
    Some((
        i,
        format!(
            "parameter `{}` is parameter {} and has a default: only a method's first 64 parameters can have one; make the later ones required, or pass them in a `data` value or a hash",
            p.name,
            i + 1
        ),
    ))
}

/// `==`, `!=` and `===` take one parameter, an `Object`: the runtime calls a
/// class's own by name with any value (`x == y` with an operand typed
/// `Object`, `Array#==`, `case`/`when`), so one taking less would
/// receive a value not of its type. A method of another signature is not an override
/// of `Object#==` but an overload, which the check for an `Object`
/// parameter rules out as well.
fn equality_params_rule(
    world: &World,
    name: &str,
    params: &[ParamInfo],
    block: bool,
) -> Option<String> {
    if !matches!(name, "==" | "!=" | "===") {
        return None;
    }
    let one_object = match params {
        [p] => p.kind == ParamKind::Positional && p.default.is_none() && world.is_object(&p.ty),
        _ => false,
    };
    (!one_object || block).then(|| {
    format!(
        "`{name}` takes one parameter of type `Object`: it is called with any value (`x == y` with an operand typed `Object`, `Array#==`, `case`/`when`); test the class in the body (`other.is_a?(Foo) && ...`)"
    )
})
}

/// `&&` and `||` are called as `a && b` with `b` as the block: the
/// method decides whether `b` is evaluated. So they take only a block
/// without parameters, and not on Bool or Nil, whose own are the
/// language's.
fn logical_operator_rule(
    world: &World,
    name: &str,
    singleton: bool,
    nparams: usize,
    block: Option<&Type>,
    owner: ClassId,
) -> Option<String> {
    if name != "&&" && name != "||" {
        return None;
    }
    let only_block = nparams == 1
        && matches!(block, Some(Type::Proc(_, ps, _, _, kws)) if ps.is_empty() && kws.is_empty());
    if !only_block || singleton {
        return Some(format!(
        "`{name}` takes only a block with no parameters, the right operand (`def {name}(&: () -> T) -> R`)"
    ));
    }
    let b = &world.builtin;
    (owner == b.bool_ || owner == b.nil)
        .then(|| format!("`{name}` cannot be defined on Bool or Nil"))
}

/// What a method's name demands of it, for one declared by a program or
/// generated at compile time (docs/14 §5): the rules above, and that the
/// constructor and destructor names are written (their bodies are held
/// to rules of their own, docs/03 §4).
/// A field (and so its reader) cannot be named after a method only the
/// runtime calls (docs/01 §3): its reader would be that method.
pub fn reserved_field_name(name: &str) -> Option<String> {
    match name {
        "initialize" => {
            Some("`initialize` is a reserved name: `new` runs it to make the object".to_string())
        }
        "deinitialize" => Some(
            "`deinitialize` is a reserved name: the runtime runs it when the object is released"
                .to_string(),
        ),
        _ => None,
    }
}

/// A class method `===` would replace `Type#===` on the class's value,
/// the test `when` runs for a class pattern (narrowing the subject and
/// counting for exhaustiveness, docs/01 §11, #1075): written or
/// generated, it is refused.
const CLASS_SIDE_CASE_EQ: &str = "`===` on the class side would replace `Type#===`, which `when` uses for class patterns: it cannot be defined";

pub fn method_name_rule(
    world: &World,
    name: &str,
    singleton: bool,
    params: &[ParamInfo],
    block: Option<&Type>,
    owner: ClassId,
) -> Option<String> {
    let special = if singleton {
        matches!(name, "new" | "allocate")
    } else {
        matches!(name, "initialize" | "deinitialize")
    };
    if special {
        // (`def_initialize` makes `initialize` overloads, docs/14 §5.)
        let hint = if name == "initialize" {
            ": `def_initialize` generates its overloads"
        } else {
            ""
        };
        return Some(format!("`{name}` cannot be generated{hint}"));
    }
    // (Either side, as a written `def` and `def self.` are: a class value
    // is a value, whose `class`, `is_a?`, `as` are the same forms, #948.)
    if let Some(m) = sealed_name(name) {
        return Some(m);
    }
    if !singleton {
        if let Some(m) = equality_params_rule(world, name, params, block.is_some()) {
            return Some(m);
        }
    } else if name == "===" {
        return Some(CLASS_SIDE_CASE_EQ.to_string());
    }
    // A generated method's block parameter would be a `&block` of the
    // block: refused before, so `nparams` is the parameters' count.
    logical_operator_rule(
        world,
        name,
        singleton,
        params.len() + usize::from(block.is_some()),
        block,
        owner,
    )
}

/// Why `Declarer::resolve_prefix` found no namespace: a part not declared,
/// or a first part that names two things (#1105).
enum PrefixError<'p> {
    Unknown(&'p str),
    Ambiguous(Ambiguity),
}

/// Validate the standard library's own `override` words too
/// (`Declarer::check_override_words`), which a check otherwise takes on
/// trust so that checking the prelude stays cheap (#552). Set by the tests
/// that check them: in process (the prelude) or through
/// `QUARZ_CHECK_STD_WORDS=1` (`quarz test --std`, the std modules).
pub static CHECK_STD_WORDS: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);

fn check_std_words() -> bool {
    static ENV: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    CHECK_STD_WORDS.load(std::sync::atomic::Ordering::Relaxed)
        || *ENV.get_or_init(|| std::env::var_os("QUARZ_CHECK_STD_WORDS").is_some_and(|v| v == "1"))
}

/// Whether type `t` names any of `names` (a method's type parameters).
fn type_names_any(t: &TypeExpr, names: &[&str]) -> bool {
    use quarz_syntax::ast::TypeExprKind as K;
    if names.is_empty() {
        return false;
    }
    match &t.kind {
        K::Named { path, args } => {
            (path.names.len() == 1 && !path.absolute && names.contains(&path.names[0].as_str()))
                || args.iter().any(|a| type_names_any(a, names))
        }
        K::Nilable(a) => type_names_any(a, names),
        K::Union(ts) | K::Tuple(ts) => ts.iter().any(|a| type_names_any(a, names)),
        K::Proc {
            recv,
            params,
            ret,
            shareable: _,
            keywords,
        } => {
            recv.as_deref().is_some_and(|r| type_names_any(r, names))
                || params.iter().any(|a| type_names_any(a, names))
                || type_names_any(ret, names)
                || keywords.iter().any(|k| type_names_any(&k.ty, names))
        }
        // (No name in these; a new variant is a compile error here.)
        K::SelfType | K::Nothing | K::Void => false,
    }
}

/// Whether `by`, run in the place of `replaced` by a dispatch, is less
/// visible than it (public > protected > private): #1578's rule, an
/// override is at least as visible as what it replaces (#1515's decision
/// (i) for a module's requirement, the first case of it).
fn narrower_than(w: &World, by: MethodId, replaced: MethodId) -> bool {
    let rank = |v: Visibility| match v {
        Visibility::Public => 2,
        Visibility::Protected => 1,
        Visibility::Private => 0,
    };
    rank(w.method(by).visibility) < rank(w.method(replaced).visibility)
}

/// The error for `by`, less visible than `replaced`, which it replaces (a
/// method with a body) or implements (an abstract one).
fn narrower_text(w: &World, by: MethodId, replaced: MethodId) -> String {
    let (bm, rm) = (w.method(by), w.method(replaced));
    let vis = |v: Visibility| match v {
        Visibility::Public => "public",
        Visibility::Protected => "protected",
        Visibility::Private => "private",
    };
    let sep = |m: &MethodInfo| if m.singleton { "." } else { "#" };
    let (bo, ro) = (&w.class(bm.owner).name, &w.class(rm.owner).name);
    let verb = if rm.is_abstract {
        "implements"
    } else {
        "replaces"
    };
    let what = if rm.is_abstract {
        "the requirement it implements"
    } else {
        "the method it replaces"
    };
    format!(
        "`{bo}{}{}` is {} but {verb} `{ro}{}{}`, which is {}: a method is at least as visible as {what}, since a call through `{ro}` reaches it from outside (make it {} in `{bo}`)",
        sep(bm),
        bm.name,
        vis(bm.visibility),
        sep(rm),
        rm.name,
        vis(rm.visibility),
        vis(rm.visibility),
    )
}

/// Where a pair of the dispatch is reported (`dispatch_pair_sites`).
enum PairSite {
    /// At the method `by`: the override table pairs it, its owner made it.
    Method,
    /// At the extension whose conformance makes it.
    Extension(ExtensionId),
    /// At a class that has it (and whose ancestors do not).
    Class(ClassId),
}

/// Every pair a dynamic dispatch can put one method in the place of
/// another by: `World::dispatch_pairs_over` (the override table, the
/// include pairs of both sides, the class side's extension witnesses) and
/// the witness record (an abstract method's dispatch,
/// `World::witness_record`). Over every class of the world, the standard
/// library's included: `resolve_headers` makes it once for the two rules
/// it runs over it (the first step of #1329).
fn dispatch_pairs(w: &World) -> Vec<DispatchPair> {
    let table = w.override_table();
    let mut all =
        w.dispatch_pairs_over(&table, &w.include_overrides(), &w.class_include_overrides());
    for (c, r, wit, ext) in w.witness_record() {
        if let Some(wit) = wit {
            all.push(DispatchPair {
                by: wit,
                replaced: r,
                class: Some(c),
                ext,
            });
        }
    }
    all
}

/// Those of `pairs` (`dispatch_pairs`) that `keep` takes, each with where
/// it is reported: at the method when the override table pairs it (its
/// owner made it), else at the extension whose conformance it is, else at
/// each class that has it and whose ancestors do not. The one walk of the
/// rules over dispatch pairs (#1322's kept blocks, #1578's visibility).
fn dispatch_pair_sites(
    w: &World,
    pairs: &[DispatchPair],
    keep: impl Fn(&DispatchPair) -> bool,
) -> Vec<(MethodId, MethodId, Vec<PairSite>)> {
    let all: Vec<DispatchPair> = pairs.iter().copied().filter(|p| keep(p)).collect();
    let mut keys: Vec<(MethodId, MethodId)> = all.iter().map(|p| (p.by, p.replaced)).collect();
    keys.sort();
    keys.dedup();
    let mut out = Vec::new();
    for (i, d) in keys {
        let (im, dm) = (w.method(i), w.method(d));
        let here: Vec<&DispatchPair> = all
            .iter()
            .filter(|p| (p.by, p.replaced) == (i, d))
            .collect();
        // (The override table is asked with every extension's
        // conformance: a pair whose declaration only an extension's
        // include brings to the method's owner is that extension's.)
        let own =
            (w.ancestors_with_no_extensions(im.owner).into_iter()).any(|(c, _)| c == dm.owner);
        let by_ext: Vec<ExtensionId> = if own {
            Vec::new()
        } else {
            (0..w.extensions.len() as ExtensionId)
                .filter(|&e| {
                    let x = &w.extensions[e as usize];
                    w.class_is_a(im.owner, x.target)
                        && x.includes.iter().any(|t| {
                            matches!(t, Type::Class(m, _) if w.ancestor_ids(*m).contains(&dm.owner))
                        })
                })
                .collect()
        };
        if here.iter().any(|p| p.class.is_none()) && by_ext.is_empty() {
            out.push((i, d, vec![PairSite::Method]));
            continue;
        }
        let mut sites = Vec::new();
        let mut exts: Vec<ExtensionId> = here.iter().filter_map(|p| p.ext).chain(by_ext).collect();
        exts.sort();
        exts.dedup();
        sites.extend(exts.into_iter().map(PairSite::Extension));
        let classes: Vec<ClassId> = here
            .iter()
            .filter(|p| p.ext.is_none())
            .filter_map(|p| p.class)
            .collect();
        for &c in &classes {
            let above = w
                .ancestor_ids(c)
                .into_iter()
                .any(|a| a != c && classes.contains(&a));
            if !above {
                sites.push(PairSite::Class(c));
            }
        }
        out.push((i, d, sites));
    }
    out
}

/// The sources that make include pairs over module `k` in a class whose
/// conformances are `conf` (`World::conformances`), in their order: `None`
/// for the class's own include (or a superclass's), `Some(e)` for one of
/// `top`, the top-level unconditional extensions
/// (`World::top_level_conformance_extensions`). A scoped or conditional
/// extension, or a cog's of a class it does not enclose, brings the module
/// without making a pair, and is not one (#1914). The one reading of
/// `conformances` for who makes a pair (`check_override_pair_made`,
/// `Declarer::judged_by`).
fn pair_makers(conf: &[Conformance], top: &[ExtensionId], k: ClassId) -> Vec<Option<ExtensionId>> {
    (conf.iter())
        .filter(|(_, x, _)| *x == k)
        .filter_map(|(src, _, _)| match src {
            None => Some(None),
            Some((e, _)) => top.contains(e).then_some(Some(*e)),
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What `recheck_earlier_classes` runs again (`check_class_declared`
    /// with no pending declaration, #1895) says nothing and changes nothing
    /// where the class was accepted: over every accepted fixture, declared
    /// in one pass after the prelude's, each of the fixture's classes
    /// checked again leaves the diagnostics as they were and the world's
    /// encoding byte for byte.
    #[test]
    fn checking_a_declared_class_again_changes_nothing() {
        let dir =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../quarz-cli/tests/fixtures");
        let prelude = quarz_syntax::parse(crate::PRELUDE_SOURCE);
        let encode =
            |w: &World| bincode::serde::encode_to_vec(w, bincode::config::standard()).unwrap();
        let mut entries: Vec<_> = std::fs::read_dir(&dir)
            .unwrap()
            .flatten()
            .map(|e| e.path())
            .collect();
        entries.sort();
        let (mut files, mut classes) = (0, 0);
        for path in entries {
            if path.extension().is_none_or(|e| e != "qz") || !path.with_extension("out").exists() {
                continue;
            }
            let text = std::fs::read_to_string(&path).unwrap();
            let parsed = quarz_syntax::parse(&text);
            if !parsed.diagnostics.is_empty() {
                continue;
            }
            let mut d = Declarer::new();
            d.collect_prelude(&prelude.program);
            d.resolve_headers();
            d.collect_unit(&parsed.program, 1);
            d.resolve_headers();
            if d.diagnostics.iter().any(|(_, x)| x.is_error()) {
                continue;
            }
            files += 1;
            for c in 0..d.world.classes.len() as ClassId {
                if d.world.class(c).file != 1 {
                    continue;
                }
                classes += 1;
                let (said, before) = (d.diagnostics.len(), encode(&d.world));
                d.file = 1;
                *d.world.active_extensions.get_mut() = d.world.group_extensions(1);
                d.check_class_declared(c, None);
                d.world.active_extensions.get_mut().clear();
                let name = d.world.class(c).name.clone();
                assert_eq!(
                    d.diagnostics.len(),
                    said,
                    "{path:?} {name}: {:?}",
                    &d.diagnostics[said..]
                );
                assert!(
                    encode(&d.world) == before,
                    "{path:?} {name}: the world changed"
                );
            }
        }
        assert!(
            files > 100 && classes > 500,
            "{files} files, {classes} classes"
        );
    }
}
