//! Classes, modules, methods and constants, plus subtyping and method lookup.

use rustc_hash::FxHashMap as HashMap;
use rustc_hash::FxHashSet as HashSet;
use std::rc::Rc;

use quarz_syntax::ast::{Expr, MethodDef, ParamKind, TypeExpr, Variance, Visibility};
use quarz_syntax::Span;

use crate::types::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum ClassKind {
    Class,
    Module,
    Data,
    Enum,
    /// An enum variant: a data-like class whose superclass is the enum.
    Variant,
    /// The pseudo-class holding a file's top-level methods.
    Main,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct TypeParamInfo {
    pub id: TypeParamId,
    pub name: String,
    pub variance: Variance,
    pub bounds: Vec<Type>,
    /// `U >: T` (method type parameters): `U` is at least `T`.
    pub lower: Option<Type>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct FieldInfo {
    pub name: String,
    pub ty: Type,
    pub mutable: bool,
    pub default: Option<Rc<Expr>>,
    /// The default of a field a `static` statement generated
    /// (`Meta::ClassDef#def_field`, docs/14 §5): a value, not an
    /// expression.
    pub baked_default: Option<Baked>,
    pub span: Span,
    /// Declared by an `@x` parameter of `initialize` (#513), `span` being
    /// the parameter's: what an error naming the declaration says.
    #[serde(default)]
    pub by_param: bool,
}

impl FieldInfo {
    /// Whether the field has a default (written or generated): an
    /// `initialize` need not assign it.
    pub fn has_default(&self) -> bool {
        self.default.is_some() || self.baked_default.is_some()
    }
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct ParamInfo {
    pub name: String,
    pub kind: ParamKind,
    pub ty: Type,
    pub default: Option<Rc<Expr>>,
    /// `def initialize(@x: Int)`
    pub assigns_ivar: bool,
    pub span: Span,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct MethodInfo {
    pub id: MethodId,
    pub name: String,
    pub owner: ClassId,
    pub singleton: bool,
    pub type_params: Vec<TypeParamInfo>,
    pub params: Vec<ParamInfo>,
    /// The `&block` parameter: its name and proc type.
    pub block: Option<(String, Type)>,
    /// `&block: ((A) -> R)?`: the block may be left out, and the
    /// parameter is then `nil`.
    pub block_optional: bool,
    /// Extensions active inside a block literal passed to this method
    /// (`&: (A) -> R using M`).
    pub block_usings: Vec<ExtensionId>,
    /// Declared: a method without one returns nil.
    pub ret: Type,
    pub body: Option<Rc<MethodDef>>,
    pub is_abstract: bool,
    pub is_native: bool,
    /// `static def`: callable at compile time, by a class body's `static`
    /// statement (docs/14). A `static native def` only there.
    pub is_static: bool,
    /// Written `override def` (docs/01 §3, #552): checked by
    /// `check_override_returns`, read by nothing else.
    #[serde(default)]
    pub is_override: bool,
    pub visibility: Visibility,
    pub span: Span,
    /// The extension the method was declared in, if any.
    pub extension: Option<ExtensionId>,
    /// Number of local variable slots the body needs (set by the checker).
    pub frame_size: u32,
    /// Whether the body has been checked.
    pub checked: bool,
    /// Generated accessors and data-type methods.
    pub synth: Synth,
    /// For `alias`: the original method.
    pub alias_of: Option<MethodId>,
    /// Source file index (0 = prelude, 1 = the user program).
    pub file: u32,
    /// A method a `static` statement generated (`Meta::ClassDef#def_method`,
    /// docs/14 §5): its body is a block lifted to a method.
    pub generated: Option<Generated>,
    /// A class method that calls `new` on its receiver (`def self.run =
    /// new.perform`): called with an abstract class written as the
    /// receiver it is refused (#423). Part of the interface, so that
    /// callers in other files see it.
    #[serde(default)]
    pub builds_self: bool,
    /// A module's class method that depends on the class including the
    /// module, and why (`Self` in its signature, `new`, an abstract class
    /// method of the module it calls, or abstract itself): calling it on
    /// the module itself (`M.make`) is refused (#494). Part of the
    /// interface, so that callers in other files see it.
    #[serde(default)]
    pub needs_includer: Option<String>,
}

/// What a `static` statement's `def_method` recorded (docs/14 §5): the
/// block function the body is a copy of, with the values it captured
/// baked in where it read them, and where it was generated.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Generated {
    /// The block's function, in the compile-time lowering.
    pub func: u32,
    /// For each frame slot the block read outside itself (`depth` frames
    /// above its own, counted as `FrameGet` does), its value.
    pub captures: Vec<(u32, u32, Baked)>,
    /// The `static` statement: its file and position.
    pub by: (u32, Span),
    /// The block the body was lifted from (`quarz check --expand` shows
    /// it in place of the body).
    pub block: Span,
    /// The `doc` text given before `def_method`.
    pub doc: Option<String>,
    /// Made with `keywords:` (docs/14 §5): the method's keyword
    /// parameters are bound at run time as one `**` parameter, the hash
    /// of those a call passed, which the body (the block) takes.
    #[serde(default)]
    pub keywords: bool,
    /// Made by `def_initialize` (docs/14 §5): an `initialize` overload.
    #[serde(default)]
    pub initialize: bool,
    /// Generated with `override: true` (docs/14 §5): judged again, with
    /// the methods without it, once the statements have ran
    /// (`World::generated_missing_override`, #552).
    #[serde(default)]
    pub override_: bool,
    /// Made from a block given to `def_field` (#890, docs/14 §5): the
    /// initializer of that field, whose result each generated
    /// `initialize` of the class assigns to it at its end.
    #[serde(default)]
    pub initializes: Option<String>,
    /// Where the block is written: the class or module whose method it is
    /// in (`None`: a file's top level), its file and position. Its types
    /// were resolved, and its body checked, there; an inherited `new`'s
    /// choice among `initialize` overloads asks under the extensions
    /// active there (`Checker::inherited_init_fits`, #871, decided
    /// 2026-11-20). Errors about the method are reported at `by`.
    #[serde(default)]
    pub written_at: Option<(Option<ClassId>, u32, u32)>,
    /// The `JSON.decode[T]` descriptors of the body whose `T` mentions a
    /// type parameter the method carries: where each marker is (the
    /// function, in the compile-time lowering, and the constant's index)
    /// and the descriptor with the statement's classes, which the
    /// method's lowering puts in its place.
    #[serde(default)]
    pub decode: Vec<(u32, u32, String)>,
}

/// A compile-time value a generated method embeds as a constant (docs/14
/// §5): what is immutable and has a literal or a construction without
/// code of its own. Anything else cannot be captured by a lifted block.
#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum Baked {
    Nil,
    Bool(bool),
    Int(i64),
    BigInt {
        digits: String,
        base: u8,
    },
    Float(f64),
    Str(String),
    Symbol(String),
    Regexp {
        source: String,
        flags: String,
    },
    Bytes(Vec<u8>),
    /// A class object (a `Type[T]` value).
    Class(ClassId),
    /// An enum variant without fields.
    Variant(ClassId),
    Array(Vec<Baked>),
    Hash(Vec<(Baked, Baked)>),
    Range {
        lo: Option<Box<Baked>>,
        hi: Option<Box<Baked>>,
        exclusive: bool,
    },
    /// A `data` value or a variant with fields: the class and its fields
    /// in layout order, set without running `initialize`.
    Data(ClassId, Vec<Baked>),
}

/// Methods generated by the compiler rather than written by the user.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Synth {
    None,
    /// `attr_reader` / data field reader.
    FieldGet(String),
    /// `attr_writer`.
    FieldSet(String),
    /// The constructor of a data type or enum variant.
    DataInit,
    /// `with(field: value)` on a data type.
    DataWith,
    /// `to_h` on a data type.
    DataToH,
}

impl MethodInfo {
    /// Whether the method may keep the block it is given beyond its call:
    /// its block parameter is named (`&blk`). An anonymous one (`&:`) is
    /// only yielded to, passed on to methods that do not keep it either
    /// (the checker refuses the rest), and an override or an extension
    /// hiding such a method may not name its own (`declare`), so a call
    /// resolved to it reaches no method that keeps its block.
    ///
    /// For a native, the name is its declaration's, and only a native
    /// read for it, listed in `quarz_ir::KEEPS_NO_BLOCK`, may declare
    /// `&:` (the declarer refuses any other, a cog's included, #1323): a
    /// test (`builtins.rs`) keeps the list in step with the standard
    /// library's declarations (#1299).
    pub fn may_keep_block(&self) -> bool {
        self.block.as_ref().is_some_and(|(n, _)| n != "&")
    }

    /// The key under which the runtime registers a native implementation:
    /// `Int#+` for instance methods, `Int.parse` for singleton methods.
    pub fn native_key(&self, world: &World) -> String {
        let owner = &world.classes[self.owner as usize].name;
        let sep = if self.singleton { "." } else { "#" };
        let key = format!("{owner}{sep}{}", self.name);
        // (An overload served by a native of its own, #1339.)
        let first = self.params.first().map(|p| p.name.as_str());
        match (quarz_ir::OVERLOAD_KEYS.iter()).find(|(k, p, _)| *k == key && Some(*p) == first) {
            Some((_, _, own)) => own.to_string(),
            None => key,
        }
    }

    /// Whether this method takes every keyword call `other` takes (as an
    /// override or an implementation of it must, docs/01 §3): each of
    /// `other`'s keywords by name, optional where it is, a `**rest` where
    /// it has one, and no other keyword it requires (one with a default
    /// only beside no `**rest`).
    pub fn keywords_accept(&self, other: &MethodInfo) -> bool {
        let kw = |m: &MethodInfo| -> Vec<(String, bool)> {
            m.params
                .iter()
                .filter(|p| p.kind == ParamKind::KeywordOnly)
                .map(|p| (p.name.clone(), p.default.is_some()))
                .collect()
        };
        let rest = |m: &MethodInfo| m.params.iter().any(|p| p.kind == ParamKind::KeywordRest);
        let (mine, theirs) = (kw(self), kw(other));
        // (Each by name: a `**rest` taking one in place of a keyword, or
        // the other's `**rest` feeding a keyword of this one, would let a
        // value of another type through.)
        theirs
            .iter()
            .all(|(n, optional)| match mine.iter().find(|(m, _)| m == n) {
                Some((_, o)) => *o || !optional,
                None => false,
            })
            && mine.iter().all(|(n, optional)| {
                theirs.iter().any(|(t, _)| t == n) || (*optional && !rest(other))
            })
            && rest(other) == rest(self)
    }

    /// The parameters given by position (and `*rest`), in order.
    pub fn positional_params(&self) -> Vec<&ParamInfo> {
        self.params
            .iter()
            .filter(|p| matches!(p.kind, ParamKind::Positional | ParamKind::Rest))
            .collect()
    }

    pub fn positional_arity(&self) -> (usize, usize) {
        let mut min = 0;
        let mut max = 0;
        for p in &self.params {
            match p.kind {
                ParamKind::Positional => {
                    max += 1;
                    if p.default.is_none() {
                        min += 1;
                    }
                }
                ParamKind::Rest => max = usize::MAX,
                _ => {}
            }
        }
        (min, max)
    }
}

/// A method of the program's that a lookup finds (`World::user_method_with`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UserMethod {
    /// Declared.
    Declared(MethodId),
    /// One of the methods supposed added.
    Added,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct ConstInfo {
    pub id: ConstId,
    pub name: String,
    pub owner: Option<ClassId>,
    pub ty: Option<Type>,
    pub value: Option<Rc<Expr>>,
    pub span: Span,
    /// Set while the initializer is being checked.
    pub checking: bool,
    pub file: u32,
}

/// A `static` statement of a class body: a call, on the class being
/// declared, of a `static def` of a dependency (docs/14; a module body
/// takes none, §2). `Checker::eval_static_exprs` also wraps a
/// `static(...)` expression in one (§8).
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct StaticStmt {
    /// The class whose body holds it; for a `static(...)` expression, the
    /// class or module whose class methods its implicit receiver names.
    pub class: ClassId,
    pub file: u32,
    pub expr: Rc<Expr>,
    pub span: Span,
    /// A statement written nowhere: the `inherited` hook of an ancestor
    /// run for this class (docs/14 §5, #421), the hook's method, which the
    /// checker calls instead of resolving `expr`'s name (an override the
    /// class declares itself runs for its subclasses, not for it). `expr`
    /// is a receiverless call `inherited` at the class's `class` line, with
    /// an id of its own (`synthesized_stmt_id`).
    #[serde(default)]
    pub hook: Option<MethodId>,
}

/// Where a `static def` is when the staging rule (docs/14 §2) refuses to
/// run it from some code (`World::static_callee_allowed`, and the REPL's
/// input, `Checker`'s `static_stage`): shown as "a `static def` of
/// {this}" by its `Display`, and matched by the messages that say where
/// the code must be instead.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StageRefusal {
    /// The same cog.
    Cog,
    /// A cog the code's cog does not depend on (its name).
    OtherCog(String),
    /// The application, from a cog.
    App,
    /// The same script file, or one it does not require.
    File,
    /// The same REPL input.
    Input,
}

impl std::fmt::Display for StageRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            StageRefusal::Cog => f.write_str("this cog"),
            StageRefusal::OtherCog(name) => {
                write!(f, "the cog `{name}`, which this cog does not depend on")
            }
            StageRefusal::App => f.write_str("the application"),
            StageRefusal::File => f.write_str("this file"),
            StageRefusal::Input => f.write_str("this input"),
        }
    }
}

/// The node id of the `inherited` statement synthesized for class `c`
/// (`StaticStmt::hook`): one per class, in the unit no file is loaded
/// into (`load::SYNTH_UNIT`), so that the checker's tables and the runner
/// keyed by a statement's node tell them apart, and no file's cached
/// results hold them (the statements are made again from the
/// declarations on each check, and run before the files are read back).
pub fn synthesized_stmt_id(c: ClassId) -> u32 {
    debug_assert!(c < (1 << crate::load::UNIT_BITS) - 1, "class {c}");
    crate::load::unit_base(crate::load::SYNTH_UNIT) + c
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct TypeAliasInfo {
    pub name: String,
    pub owner: Option<ClassId>,
    pub type_params: Vec<TypeParamInfo>,
    pub expr: TypeExpr,
    pub resolved: Option<Type>,
    /// The file that declares it.
    #[serde(default)]
    pub file: u32,
}

/// A use of a generic type alias, as `World::alias_uses` records it: the
/// alias, its arguments, where it is written, and the `Self` and the
/// namespace of the scope it is written in.
#[derive(Clone, Debug)]
pub struct AliasUse {
    pub alias: u32,
    pub args: Vec<Type>,
    pub file: u32,
    pub span: Span,
    pub self_type: Option<Type>,
    pub namespace: Option<ClassId>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct ExtensionInfo {
    pub id: ExtensionId,
    /// The module the extension is declared in (activated by `using`).
    pub module: Option<ClassId>,
    pub target: ClassId,
    pub type_params: Vec<TypeParamInfo>,
    /// The target's type arguments in terms of `type_params`.
    pub target_args: Vec<Type>,
    pub includes: Vec<Type>,
    pub methods: HashMap<String, Vec<MethodId>>,
    pub span: Span,
    /// Prelude extensions are active everywhere.
    pub always_active: bool,
    /// An extension declared at a file's top level (in a library cog, its
    /// root module's body) is active in the files of its group
    /// (`UnitGroup`): the application's or script's, the cog's, the
    /// standard library module's; not in the prelude, nor in other groups.
    pub group: Option<UnitGroup>,
    /// The file that declares it.
    #[serde(default)]
    pub file: u32,
}

impl ExtensionInfo {
    /// Whether the extension is conditional: one of its type parameters
    /// has a bound (`extension G[T <: Int]`). What
    /// `RtExtension::conditional` ships, and every reader asks.
    pub fn is_conditional(&self) -> bool {
        self.type_params.iter().any(|tp| !tp.bounds.is_empty())
    }
}

/// What a tuple is against a class (`World::tuple_reading`).
#[derive(Clone, Debug, PartialEq)]
pub enum TupleReading {
    /// Member by member, against these compared types (a `Comparable`
    /// of a tuple of its length).
    Elementwise(Vec<Type>),
    /// As this `Array` of its members' join.
    AsArray(Type),
}

/// The unit that declares a file (`World::declaring_unit`): the
/// standard library (the prelude and its modules), the application (a
/// script and the files it requires, the REPL's inputs), or one
/// dependency cog, by index.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DeclaringUnit {
    Std,
    App,
    Cog(u32),
}

/// The files a file belongs with (`World::file_groups`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum UnitGroup {
    /// The application's files, or a script and the files it requires.
    App,
    /// A library cog's files, by index.
    Cog(u32),
    /// A standard library module, by file.
    Std(u32),
}

/// What `World::resolve_member` found for a bare name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Lookup {
    Found(Member),
    /// Found both through an ancestor and, later in the walk, in an
    /// enclosing scope, as different things (#1105).
    Ambiguous(Ambiguity),
    Unknown,
}

impl Lookup {
    /// The member, unless there is none or it is ambiguous (for a caller
    /// that reports nothing: the program's checking reports it).
    pub fn found(self) -> Option<Member> {
        match self {
            Lookup::Found(m) => Some(m),
            _ => None,
        }
    }
}

/// The two things a bare name names (`Lookup::Ambiguous`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ambiguity {
    pub name: String,
    /// The scope the walk started in.
    pub scope: Option<ClassId>,
    /// The ancestor's member the walk found first, the ancestor, and the
    /// lexical level whose ancestor it is.
    pub inherited: Member,
    pub through: ClassId,
    pub at: ClassId,
    /// The enclosing scope's member, and where it comes from.
    pub lexical: Member,
    pub from: Origin,
}

/// Where an enclosing scope's member comes from (`Ambiguity`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Origin {
    /// A member of this enclosing class or module.
    Member(ClassId),
    /// An import of the library cog whose root this is.
    Import(ClassId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Member {
    Class(ClassId),
    Const(ConstId),
    Alias(u32),
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct ClassInfo {
    pub id: ClassId,
    /// Qualified name, e.g. `Shape::Circle`.
    pub name: String,
    pub kind: ClassKind,
    pub type_params: Vec<TypeParamInfo>,
    pub superclass: Option<Type>,
    pub includes: Vec<Type>,
    pub fields: Vec<FieldInfo>,
    pub methods: HashMap<String, Vec<MethodId>>,
    pub singleton_methods: HashMap<String, Vec<MethodId>>,
    /// Nested classes, constants and type aliases.
    pub members: HashMap<String, Member>,
    /// The enclosing namespace (`class A::B`: A).
    pub parent: Option<ClassId>,
    /// The namespace whose body holds the declaration: the parent, but for
    /// a qualified declaration (`class A::B` at a file's top level), whose
    /// code sees A's names but not its `using`s nor its own extensions
    /// (`Checker::extensions_at`).
    #[serde(default)]
    pub lexical: Option<ClassId>,
    pub is_abstract: bool,
    /// `native class` (#677, docs/15): objects holding a cog's native
    /// data, made only by the cog's natives.
    #[serde(default)]
    pub is_native: bool,
    pub variants: Vec<ClassId>,
    pub variant_of: Option<ClassId>,
    pub extensions: Vec<ExtensionId>,
    pub span: Span,
    pub shareable: Option<bool>,
    /// For a `data`, enum or variant: whether what it holds may be
    /// released observably (see `World::release_observable`), computed
    /// once.
    pub observable: Option<bool>,
    /// Whether `initialize` is generated (data, variants).
    pub auto_initialize: bool,
    /// Source file index (0 = prelude, 1 = the user program).
    pub file: u32,
    /// Extensions activated by `using` inside the class body (for a
    /// file's main pseudo-class, at its top level), each with the
    /// position of its `using`: in effect from there to the end of the
    /// body (`Checker::usings_at`).
    pub usings: Vec<(u32, ExtensionId)>,
    /// For the root module of a library cog: the cog's index in
    /// `World::cogs`.
    pub cog: Option<u32>,
}

/// A cog (package) of the movement being checked.
#[derive(Clone, Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct CogInfo {
    /// `[cog] name` and `version`, what `Cog#name` and `Cog#version` give.
    pub name: String,
    pub version: String,
    /// The module its declarations live in; `None` for the application,
    /// whose declarations are at the top level.
    pub root: Option<ClassId>,
    /// Its dependencies by the keys of its manifest, bound to their root
    /// modules in its scope.
    pub imports: HashMap<String, ClassId>,
    /// Whether it brings native code (`[native]`, #677): its `native def`s
    /// are bound to its own native module's entries, never to a standard
    /// native.
    pub native: bool,
}

/// A parameter's default as a native's call fills it in when the caller
/// leaves the parameter out: a literal (`literal_default`).
#[derive(Clone, Debug, PartialEq)]
pub enum LiteralDefault {
    Nil,
    Bool(bool),
    Int(i64),
    Float(f64),
    Symbol(String),
}

/// `e` as a literal default (nil, a Bool, an Int that fits a machine
/// word, a Float, a Symbol), or `None`: what a native's skipped parameter
/// can take (`RtParam::default`, `quarz_lower::rtworld::literal_constant`),
/// and what a cog's native may declare (#677).
pub fn literal_default(e: &quarz_syntax::ast::Expr) -> Option<LiteralDefault> {
    use quarz_syntax::ast::ExprKind;
    Some(match &e.kind {
        ExprKind::Nil => LiteralDefault::Nil,
        ExprKind::True => LiteralDefault::Bool(true),
        ExprKind::False => LiteralDefault::Bool(false),
        ExprKind::Int(i) => LiteralDefault::Int(i.value?),
        ExprKind::Float(f) => LiteralDefault::Float(*f),
        ExprKind::Symbol(s) => LiteralDefault::Symbol(s.clone()),
        _ => return None,
    })
}

impl ClassInfo {
    pub fn short_name(&self) -> &str {
        self.name.rsplit("::").next().unwrap_or(&self.name)
    }
}

/// Ids of the classes the checker needs to know by name.
#[derive(Clone, Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct Builtin {
    /// `Cog`: the type of a cog's root module as a value (docs/10 §6).
    pub cog: ClassId,
    pub object: ClassId,
    pub nil: ClassId,
    pub bool_: ClassId,
    pub int: ClassId,
    pub integer: ClassId,
    pub float: ClassId,
    pub string: ClassId,
    pub symbol: ClassId,
    pub array: ClassId,
    pub hash: ClassId,
    pub set: ClassId,
    pub range: ClassId,
    pub regexp: ClassId,
    pub proc_: ClassId,
    pub kernel: ClassId,
    pub exception: ClassId,
    pub standard_error: ClassId,
    pub comparable: ClassId,
    pub enumerable: ClassId,
    pub class_: ClassId,
    /// The prelude's `type Class = Type[Object]`.
    pub class_alias: u32,
    /// `Meta::ClassDef`, the `self` of a `static` statement (docs/14).
    pub meta_classdef: ClassId,
    /// `Meta::Expr` and `Meta::MethodRef`, a quoted block's tree, and
    /// `Quoted` (docs/14 §6).
    pub meta_expr: ClassId,
    pub meta_method_ref: ClassId,
    pub quoted: ClassId,
    /// `Task::Local` (#1213): a key, whose identity only its `new` gives.
    pub task_local: ClassId,
    /// `Meta::FieldRef`, a handle to a field (docs/14 §5).
    pub meta_field_ref: ClassId,
    /// `Meta::Method`, a handle to a method (docs/14 §5).
    pub meta_method: ClassId,
    pub shareable: ClassId,
    pub task: ClassId,
    pub channel: ClassId,
    pub atom: ClassId,
    pub scope: ClassId,
    pub duration: ClassId,
    pub bytes: ClassId,
    pub time: ClassId,
    pub array_builder: ClassId,
    pub bytes_builder: ClassId,
    pub hash_builder: ClassId,
    pub string_builder: ClassId,
    pub set_builder: ClassId,
    pub match_data: ClassId,
    pub bytes_match_data: ClassId,
}

/// The deepest `is_subtype` recursion: a defensive limit (expansive
/// inheritance, which would recurse without end, is refused at the class:
/// `Declarer::check_expansive_inheritance`).
const SUBTYPE_DEPTH: u32 = 256;

/// A conformance of a class to a module (`World::conformances`): its
/// source (`None` an own include, else the extension and the index of its
/// include), the module, and its arguments in the class's parameters.
pub type Conformance = (Option<(ExtensionId, usize)>, ClassId, Vec<Type>);

/// One pair of `World::dispatch_pairs_over`: method `by` runs in the
/// place of `replaced`, for the values of `class` (none: wherever the
/// override table says, `by`'s owner and below) through extension `ext`'s
/// conformance (none: the class's own).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DispatchPair {
    pub by: MethodId,
    pub replaced: MethodId,
    pub class: Option<ClassId>,
    pub ext: Option<ExtensionId>,
}

/// A class-side witness of an extension's conformance
/// (`World::class_ext_impls`).
#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct ClassWitness {
    /// The extension whose include makes the conformance.
    pub ext: ExtensionId,
    pub class: ClassId,
    /// The module, with its arguments as the extension includes it.
    pub module: ClassId,
    pub args: Vec<Type>,
    /// The module's class method, and what runs in its place.
    pub method: MethodId,
    pub by: MethodId,
}

/// Which side's include pairs `World::include_overrides_on` builds (#732):
/// the instance methods' or the class methods'.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Side {
    Instance,
    Class,
}

/// A pair the override table tests that does not hold with the class's
/// type parameters as they are but would for some of their arguments
/// (#602): `by` would replace `replaced` only for some instantiations of
/// `class`, through the include of `module` (the class's own, or that of
/// `extension`), which is an error at that include.
#[derive(Clone, Debug)]
pub struct PartialReplace {
    pub class: ClassId,
    pub by: MethodId,
    pub replaced: MethodId,
    /// The module whose include brings the pair (its method is `by` or
    /// `replaced`).
    pub module: ClassId,
    /// The extension that includes `module`; `None` for the class's own.
    pub extension: Option<ExtensionId>,
    /// The class's type arguments for which the pair holds, and some for
    /// which it does not; `None` where none was found (the fallback of
    /// `replaces_for_some`, or no argument that fails it within the
    /// bounds).
    pub replaces_for: Option<Vec<Type>>,
    pub not_for: Option<Vec<Type>>,
    /// Not partial (#1445, decided 2026-12-09, (C)): the two have another
    /// number of own type parameters and do not pair, but `by` takes every
    /// call of `replaced` for some arguments of its own type parameters
    /// (`replaces_for_some` over them): a call on the class would run one
    /// or the other by the type it is called through. `Some((σ, sure))`:
    /// for those arguments, the class's and the method's own parameters
    /// by name, as found; `sure` false where the solver was unsure, which
    /// refuses all the same.
    pub other_count: Option<(Vec<(String, Type)>, bool)>,
}

/// A method of a module a class includes over one of its superclass's
/// (`World::include_overrides_of`), or a module's class method over a
/// superclass's class method (`World::class_include_overrides_of`).
pub struct IncludeOverride {
    pub class: ClassId,
    pub overridden: MethodId,
    /// How the overridden method's parameters are seen from the class.
    pub overridden_subst: HashMap<TypeParamId, Type>,
    pub by: MethodId,
    pub by_subst: HashMap<TypeParamId, Type>,
    /// The module whose include brings `by`.
    pub module: ClassId,
}

/// The view a class's include pairs are asked in (#1873): the same walk
/// (`World::include_overrides_on`) under one of two sets of active
/// extensions.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PairView {
    /// Every extension (`World::in_run_time_view`): the run-time table,
    /// global, whatever is active where a call is written.
    RunTime,
    /// The class's declaration view (`World::declaration_view`, #606):
    /// the static order a call written there runs.
    Declaration,
}

/// Which extensions' conformances a resolution order takes
/// (`World::resolution`, #536 step 2): one relation, these views of it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum View {
    /// The extensions active where the checker asks (docs/01 §7: static
    /// conformance is lexical): static subtyping, static lookup on a
    /// value's type. The one view that reads the active set.
    Static,
    /// Every extension's include, whichever are active: membership at run
    /// time (`RtClass::ancestors`, `is_a?`, `as`, patterns, typed checks).
    /// A conditional extension's bound is checked at the arguments given;
    /// at none (the bare table: some value of the class may be a member),
    /// it is taken as met for the bare class (`World::bounds_met_in_walk`,
    /// #1849): this view's alone, no static view's. At the arguments of a
    /// static type it is not assumed: `runtime_test_exact` compares the
    /// two.
    Runtime,
    /// Own includes and the modules of top-level unconditional extensions
    /// (on the classes their cog declares): dispatch by name
    /// (`RtClass::lookup`, decision (h)).
    Lookup,
    /// `Runtime`, then the conditional extensions' modules with their bound
    /// assumed: what a class's methods may override (the override table).
    Override,
    /// The class's own declarations only: what it must implement itself.
    Declared,
}

/// `World::replaceable_type_classes`' kept result: each class's superclass
/// (its whole input), and the result.
type TypeClassesMemo = (Vec<Option<ClassId>>, Vec<ClassId>);

/// Who writes an `include` (`World::include_sites`): a class or module
/// itself, or an extension.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IncludeSite {
    Class(ClassId),
    Extension(ExtensionId),
}

#[derive(Clone, Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct World {
    /// Whether an `include` in an extension whose type parameters have
    /// bounds is accepted outside the prelude (#1899): only where the
    /// tests turn on the unsupported form (`crate::bounded_include_allowed`).
    /// Set by `Declarer::with_world` on every world it declares into,
    /// never kept: not in the file cache nor the prelude's snapshot, so a
    /// world declared with it on is never read back with it off (the
    /// cache's key holds it, `cache::key`).
    #[serde(skip)]
    pub unsupported_bounded_include: bool,
    /// Every (class, requirement, answer) the abstract-method check took
    /// from dispatch's walk (`Declarer::check_conformance_of`, #1890), for
    /// the lowering's oracle to ask again of the finished tables
    /// (`quarz_lower::rtworld`). Not kept in the file cache: a warm run's
    /// list holds only the files checked again.
    #[serde(skip)]
    pub dispatch_asked: std::cell::RefCell<Vec<(ClassId, MethodId, Option<MethodId>)>>,
    /// A type not yet known passes the Shareable checks: set only while
    /// an overloaded call is tried again as if it were known
    /// (`Checker::resolve_pretyped`).
    #[serde(skip)]
    pub undecided_passes: std::cell::Cell<bool>,
    /// How many Shareable checks refused a type only because it is not
    /// yet known (`refuse_undecided`).
    #[serde(skip)]
    pub undecided_refusals: std::cell::Cell<u64>,
    /// The last conditional extension bound a check could not decide
    /// because a type argument is not inferred yet (`extension_bounds_hold`,
    /// #519), said in a diagnostic.
    #[serde(skip)]
    pub undecided_bound: std::cell::RefCell<Option<String>>,
    /// The same, kept for an overloaded call's choice
    /// (`Checker::resolve_pretyped`), which clears it.
    #[serde(skip)]
    pub undecided_bound_seen: std::cell::RefCell<Option<String>>,
    /// How many of `undecided_refusals` were such bounds (the others are
    /// Shareable checks): an overloaded call's error names the bound only
    /// when no Shareable check refused.
    #[serde(skip)]
    pub undecided_bound_refusals: std::cell::Cell<u64>,
    /// How many answers have been taken from the context of a question
    /// rather than from the declarations: `ancestors_under` does not keep
    /// a walk during which this moved, since its key does not hold that
    /// context (#917). Each point counts where an answer depends on more
    /// than the walk's key:
    ///
    /// 1. `param_bounds(SELF_PARAM)`: `Self`'s bound is `self_bound`, set
    ///    per method checked (a module's `static def` keeps `Self` as a
    ///    parameter); a narrowed parameter whose bounds mention `Self`
    ///    reaches it through `param_bounds` too.
    /// 2. `is_subtype`'s `false` for a pair already open (`subtype_open`):
    ///    a coinductive assumption of the question enclosing the walk.
    /// 3. `is_subtype`'s `false` at `SUBTYPE_DEPTH`: how deep the walk was
    ///    entered.
    /// 4. `data_fields_shareable`'s `true` for an instance being judged
    ///    (`shareable_instances_seen`), and its answer by the arguments
    ///    for the class met again with others: assumptions of the
    ///    judgement enclosing the walk.
    ///
    /// The undecided bounds keep their own test (#519, in
    /// `ancestors_under`). The extensions active where a bound's
    /// `is_subtype` walks (`conformance_extensions`) are in the key
    /// instead: every bound on a class reads them. Everything else a walk
    /// reaches is fixed while the memo is on (the class graph, declared
    /// bounds, `narrowed_params`, `lower_bounds`, the definite answers of
    /// `shareable_seen_known`): an argument that the debug guard of
    /// `ancestors_under` checks.
    #[serde(skip)]
    context_reads: std::cell::Cell<u64>,
    /// `replaceable_type_classes`' last result, with the input it was
    /// computed from: every class's superclass (#717).
    #[serde(skip)]
    type_classes_memo: std::cell::RefCell<Option<TypeClassesMemo>>,
    /// (Debug builds.) The guard of `type_classes_memo`: a hit is made
    /// again and compared on its first in each method checked, as the
    /// ancestor walks' are (#917, #1809).
    #[serde(skip)]
    type_classes_guarded: TypeClassesGuard,
    #[serde(skip)]
    subtype_depth: std::cell::Cell<u32>,
    /// The subtype questions being answered: one met again is answered
    /// no (inductively; without expansive inheritance the questions are
    /// finitely many, so a search that keeps none open again ends).
    #[serde(skip)]
    subtype_open: std::cell::RefCell<Vec<(Type, Type)>>,
    /// The documentation comments of every file, by the line they
    /// document (spans are unique across files), in order. (Not encoded
    /// with the world: `PreludeState` keeps them apart.)
    #[serde(skip)]
    pub docs: Vec<quarz_syntax::doc::Doc>,
    /// `Program::it_hints` of every file, by the call's span.
    #[serde(skip)]
    pub it_hints: HashMap<(u32, u32), String>,
    /// `Program::symbols` of every file declared, in the order they were
    /// (a symbol may appear more than once): with the methods' and
    /// fields' names, the symbols of the program (#1129,
    /// `quarz_lower::rtworld::declared_symbols`). Kept in the prelude's and
    /// the standard library's ahead-of-time states, which parse nothing.
    #[serde(default)]
    pub symbol_literals: Vec<String>,
    pub classes: Vec<ClassInfo>,
    pub methods: Vec<MethodInfo>,
    pub consts: Vec<ConstInfo>,
    pub aliases: Vec<TypeAliasInfo>,
    /// Each use of a generic type alias the declarer expanded (#1530): its
    /// arguments, met against the alias's parameters' bounds by the
    /// checker (`Checker::check_alias_uses`), the expansion having left
    /// no trace of the alias in the type.
    #[serde(skip)]
    pub alias_uses: Vec<AliasUse>,
    pub extensions: Vec<ExtensionInfo>,
    pub top: HashMap<String, Member>,
    pub builtin: Builtin,
    /// Extensions activated by `using` in the current lexical scope. A
    /// cell, so that a question can be asked under another set from `&self`
    /// (`with_active`, #606); the checker sets it through `get_mut`.
    pub active_extensions: std::cell::RefCell<Vec<ExtensionId>>,
    pub(crate) next_type_param: TypeParamId,
    pub type_param_names: HashMap<TypeParamId, String>,
    /// The lower bounds of method type parameters (`U >: T`).
    pub lower_bounds: HashMap<TypeParamId, Type>,
    /// Type parameters made by a test narrowing a `T` (`in Box` on a
    /// `T`): a value that is both, with both as bounds.
    pub(crate) narrowed_params: HashMap<TypeParamId, Vec<Type>>,
    pub(crate) narrowed_by: HashMap<(TypeParamId, Type), TypeParamId>,
    /// While checking a method body (#1837: every one but a file's
    /// top-level methods' without `Self` in their signature): the class
    /// `Self` is bounded by (there, `Self` is that class
    /// or a subclass, not known which).
    pub self_bound: Option<Type>,
    /// The type parameters whose shareability is being decided
    /// (`is_shareable`: bounds may be cyclic).
    #[serde(skip)]
    pub(crate) shareable_params: Vec<TypeParamId>,
    /// The parameters taken as Shareable while their own class bound's
    /// arguments are checked (`U <: B[U]`, `B` promising: every `U` is a
    /// `B`, Shareable whatever the cycle).
    #[serde(skip)]
    shareable_assumed: Vec<TypeParamId>,
    /// The `data` types and enums whose observability is being computed
    /// (`data_observable`), and whether a computation leaned on one of
    /// them (its negative answer then holds only once they are done).
    observable_pending: Vec<ClassId>,
    observable_tentative: bool,
    /// The classes `class_shareable` is deciding, and whether an answer
    /// assumed one of them.
    #[serde(skip)]
    shareable_pending: Vec<ClassId>,
    #[serde(skip)]
    shareable_tentative: bool,
    /// The classes decided Shareable in the current outermost run, under
    /// an assumption (`class_shareable`).
    #[serde(skip)]
    shareable_provisional: Vec<ClassId>,
    /// The instances of `data` types and enums whose fields
    /// `instance_shareable` is judging: met again (a recursive type),
    /// taken as Shareable, as their fields decide.
    #[serde(skip)]
    shareable_instances: Vec<Type>,
    /// The lowest index of `shareable_instances` an answer leaned on (an
    /// instance met again), while judging one: an answer leaning on none
    /// below the instance's own is definite.
    #[serde(skip)]
    shareable_instance_floor: usize,
    /// The definite answers (`instance_shareable`), so that a type reached
    /// by many paths is judged once.
    #[serde(skip)]
    shareable_instance_known: HashMap<Type, bool>,
    /// Likewise for `data_fields_shareable`, which subtyping calls.
    #[serde(skip)]
    shareable_instances_seen: std::cell::RefCell<Vec<Type>>,
    #[serde(skip)]
    shareable_seen_floor: std::cell::Cell<usize>,
    #[serde(skip)]
    shareable_seen_known: std::cell::RefCell<HashMap<Type, bool>>,
    /// The cogs of the movement (empty for a script).
    pub cogs: Vec<CogInfo>,
    /// Names the application declares or imports at the top level: a
    /// library cog does not see them.
    pub app_names: rustc_hash::FxHashSet<String>,
    /// The files of the standard library (`require "json"`): their
    /// modules are not the program's to add to.
    pub std_files: rustc_hash::FxHashSet<u32>,
    /// Each user file's group (`UnitGroup`); the prelude has none.
    pub file_groups: HashMap<u32, UnitGroup>,
    /// The standard library modules loaded, by name (`json`), with their
    /// files.
    pub std_module_files: HashMap<String, u32>,
    /// By file: the standard library modules it `require`s, and those its
    /// text names and declares a name of (`load::std_mentions`), which
    /// decide the modules whose top-level extensions are active in its
    /// group (`group_std_modules`, #936).
    pub file_std: HashMap<u32, FileStd>,
    /// Bumped at each change of `file_std` and `std_module_files`: with
    /// the numbers of files and extensions, what `group_std_memo` and
    /// `group_ext_memo` are valid for. Their writers: `Declarer::
    /// note_std_use` (both maps) and `Session::require_unit` (a file's
    /// requires); `file_groups` and `extensions` only grow (the declarer's
    /// `collect_*` and extension declarations), and an extension's
    /// `group` is set when it is made. A debug build checks each memo's
    /// entry against a remake once per group and state in each method
    /// checked (`guard_new_method` re-arms it).
    pub std_use_version: u64,
    /// `group_std_modules` by group, made once per state of `file_std` and
    /// `file_groups` (it is asked for every file's active set, often).
    #[serde(skip)]
    group_std_memo: std::cell::RefCell<(u64, usize, HashMap<UnitGroup, Vec<String>>)>,
    /// `group_extensions` by group, made once per state of `file_std`,
    /// `file_groups` and `extensions`.
    #[serde(skip)]
    group_ext_memo: std::cell::RefCell<GroupExtMemo>,
    /// `top_level_conformance_extensions` and `overriding_extensions_for`
    /// by class, made once per state (`OverridingMemo`): asked by every
    /// walk (`walked_extensions`), #1917.
    #[serde(skip)]
    overriding_memo: std::cell::RefCell<OverridingMemo>,
    /// `untestable_against`'s answers, per static type (with the numbers
    /// of classes and extensions) and module.
    #[serde(skip)]
    pub(crate) untestable_memo:
        std::cell::RefCell<HashMap<(String, ClassId, bool), crate::testable::Untestable>>,
    /// (Debug builds.) The memos' entries checked against a remake
    /// (`group_memo_unchecked`), in the state they were made for.
    #[serde(skip)]
    group_memo_checked: std::cell::RefCell<GroupMemoChecked>,
    /// The pseudo-class of each file's top-level methods, by file index
    /// (set by the checker for the files of a run).
    #[serde(skip)]
    pub file_mains: Vec<Option<ClassId>>,
    /// The files whose top-level `def`s each file sees, its own first
    /// (docs/01 §1): every file of its cog, or a script's and those it
    /// requires (transitively). A file without an entry sees its own.
    pub function_scopes: HashMap<u32, Vec<u32>>,
    /// The `static` statements of class and module bodies (docs/14), in
    /// the order they are declared: run at compile time, after the
    /// declarations, by the cog they belong to.
    pub static_stmts: Vec<StaticStmt>,
    /// A written `override` that replaces nothing, per method, kept
    /// aside until the `static` statements have run (#1257): a method a
    /// statement generates later may be what it replaces. The check of a
    /// class's words replaces its methods' entries, and what is left is
    /// judged again and reported once the statements ran
    /// (`flush_override_word_errors`). Kept only while
    /// `defer_override_words` is on.
    #[serde(skip)]
    pub override_word_errors: std::collections::BTreeMap<MethodId, (u32, quarz_syntax::Diagnostic)>,
    /// On between a check's declarations and the end of its statements'
    /// runs, where every way out flushes `override_word_errors`: the
    /// whole check (`check_with_extra`) and each REPL input or `require`
    /// (`Session`). Off, a word over nothing is reported at once.
    #[serde(skip)]
    pub defer_override_words: bool,
    /// The generated methods whose `override: true` overrode nothing at
    /// their statement and wait for the others (#1262): the flush judges
    /// them again, and only them. One that overrode something then still
    /// does (no method is ever removed), and a nearer one generated later
    /// is the recheck's pair check's.
    #[serde(skip)]
    pub override_waits: std::collections::BTreeSet<MethodId>,
    /// Classes whose conformance (the abstract methods they must
    /// implement) is checked after the `static` statements of their file
    /// ran, not when they are declared: one of their ancestors has
    /// statements, which may generate the implementations (docs/14 §5).
    pub conformance_deferred: Vec<ClassId>,
    /// The witnesses R0 records for the conformances extensions make
    /// (target class, abstract method, implementation:
    /// `Declarer::check_extension_completes`), a method of the target's
    /// side or of the extension's modules, chosen by type; the witness
    /// record's rule 4 reads them. Conformance holds wherever the value
    /// goes.
    pub ext_impls: Vec<(ClassId, MethodId, MethodId)>,
    /// R0's choice for each (extension, requirement) it completes
    /// (`Declarer::check_extension_completes`): the extension's own method
    /// that takes the requirement's calls by type, else the witness it
    /// records for the target (`ext_impls`). Kept with the world (the
    /// prelude's too): what the extension's methods are checked against
    /// (#536 step 3, item 2's (ii)). No `serde(default)`: an encoding
    /// without it (the prelude's, made by another build) fails to decode
    /// rather than read as "R0 has no choice".
    pub ext_choices: Vec<(ExtensionId, MethodId, MethodId)>,
    /// The class-side witnesses of extensions' conformances (#504): for a
    /// class that conforms to a module through an extension's `include`,
    /// each class method of the module that the extension's own `def
    /// self.` or the class's own (or a superclass's) implements or
    /// overrides, checked at the extension. A call of the module's class
    /// method through a `Type[M]` value holding the class runs the
    /// witness; an extension takes no other part in dynamic dispatch
    /// (docs/01 §7).
    pub class_ext_impls: Vec<ClassWitness>,
    /// The pairs (overrider, replaced) the visibility rule reported
    /// (`Declarer::check_visibility_pairs`), so that a walk after a
    /// `static` statement does not report one again. Within one check.
    #[serde(skip)]
    pub visibility_said: Vec<(MethodId, MethodId)>,
    /// Where each `include` is written (#1533 (b)): a class's own
    /// (class, module, span, file), and an extension's (extension,
    /// module, span, file), recorded at declaration, so that a check
    /// after a `static` statement (a fresh `Declarer`,
    /// `recheck_classes`) reports a pair a generated method makes at the
    /// `include` too. Within one check.
    #[serde(skip)]
    pub include_sites: Vec<(IncludeSite, ClassId, Span, u32)>,
    /// #1533's (b) pairs reported (class, replacing, replaced), so that a
    /// walk after a `static` statement does not report one again. Within
    /// one check.
    #[serde(skip)]
    pub module_over_said: HashSet<(ClassId, MethodId, MethodId)>,
    /// #1533's (b) errors found while `defer_override_words` is on (class,
    /// replacing, replaced, file, error): a `static` statement may yet
    /// give the class its own method, which takes the pair away (the
    /// class says what runs, as the rule asks). The flush reports those
    /// whose pair the include pairs still hold once the statements ran
    /// (`flush_override_word_errors`). Within one check.
    #[serde(skip)]
    pub module_over_errors: Vec<(ClassId, MethodId, MethodId, u32, quarz_syntax::Diagnostic)>,
    /// What `static` statements changed in the world, in order (#717):
    /// pushed by the `StaticHost` hooks and the checker's conformance
    /// recheck, the only ways a compile-time run changes the world, and
    /// read by the lowering (`quarz_lower::kept`) to rebuild the rows of
    /// what changed. A change made without its event leaves a kept row
    /// stale. Grows within a program; a rolled-back REPL input may leave
    /// it shorter than a reader's cursor, which then rebuilds everything.
    #[serde(skip)]
    pub static_events: Vec<StaticEvent>,
    /// `ancestors` remembered while the classes do not change (checking;
    /// `freeze_ancestors`): a lookup computed them again and again.
    #[serde(skip)]
    ancestors_memo: AncestorsMemo,
}

/// A change a compile-time run made to the world (`World::static_events`,
/// #717). Each kind names the rows of the lowering's tables it may change
/// (the table on #717, "M2 note, refreshed"); `quarz_lower::kept` matches
/// them without a wildcard, so a new kind must say there what it changes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StaticEvent {
    /// A method, class method or `initialize` added
    /// (`StaticHost::add_generated`).
    Method(MethodId),
    /// A field appended to a class (`StaticHost::add_generated_field`).
    Field(ClassId),
    /// A generated class method building an instance of `class`
    /// (`StaticHost::generated_new`): its inherited constructors.
    New(ClassId),
    /// A generated method's captures set
    /// (`StaticHost::set_generated_captures`): its body only.
    Captures(MethodId),
    /// The declaration-time checks of these classes run again
    /// (`StaticHost::recheck_classes`): the shareable promise reset and
    /// known again (the class rows' `Shareable` marker, rows 1 and 10).
    /// R0's witnesses (`ext_impls`, `class_ext_impls`) are not extended:
    /// only an extension's declaration records them (`Kept::sync` in
    /// quarz-lower asserts it).
    Rechecked(Vec<ClassId>),
    /// The deferred conformance of these classes checked
    /// (`Declarer::recheck_conformance`, which reads the world): they left
    /// `World::conformance_deferred`, so a round's safety net no longer
    /// passes over a missing implementation of theirs
    /// (`witness_net::errors`).
    Conformance(Vec<ClassId>),
}

/// `World::group_ext_memo`: the state it was made for (`std_use_version`,
/// the numbers of files and extensions) and each group's extensions.
type GroupExtMemo = (u64, usize, usize, HashMap<UnitGroup, Vec<ExtensionId>>);

/// `World::overriding_memo`: the state it was made for (`std_use_version`,
/// the numbers of files, classes, extensions and of the extensions'
/// includes), the top-level conformance extensions, and each class's
/// overriding ones.
type OverridingMemo = (
    (u64, usize, usize, usize, usize),
    Option<Vec<ExtensionId>>,
    HashMap<ClassId, Vec<ExtensionId>>,
    HashSet<ClassId>,
);

/// `World::group_memo_checked`: the state, and the (group, memo) pairs
/// checked in it.
type GroupMemoChecked = ((u64, usize, usize), HashSet<(UnitGroup, u8)>);

/// A file's use of the standard library (`World::file_std`): the modules
/// it `require`s, and those its text names and declares a name of
/// (`load::std_mentions`).
#[derive(Clone, Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct FileStd {
    pub required: Vec<String>,
    pub mentioned: Vec<String>,
    pub declared: Vec<String>,
}

/// A walk's key: the class, its arguments, the view's extensions, the
/// extensions active where its bounds' `is_subtype` walks (#917), and
/// whether it is the run-time table's bare walk (`bounds_met_in_walk`).
type AncestorsKey = (ClassId, Vec<Type>, Vec<ExtensionId>, Vec<ExtensionId>, bool);
type AncestorList = std::rc::Rc<Vec<(ClassId, Vec<Type>)>>;
/// An ordered walk's key (`ordered_sources`, #685): the class, its
/// arguments, the view's extensions, `assume`, `lexical`, and the
/// extensions active where its bounds' `is_subtype` walks, as
/// `AncestorsKey`'s fourth part, and whether it is the run-time table's
/// bare walk, as its fifth.
type OrderedKey = (
    ClassId,
    Vec<Type>,
    Vec<ExtensionId>,
    bool,
    bool,
    Vec<ExtensionId>,
    bool,
);
type OrderedList = std::rc::Rc<Vec<(ClassId, Vec<Type>, Option<ExtensionId>)>>;

/// A resolution order lent by `World::with_resolution`: the memo's kept
/// list with each entry's source, or a list of pairs.
#[derive(Clone, Copy)]
pub(crate) enum Resolved<'a> {
    Sourced(&'a [(ClassId, Vec<Type>, Option<ExtensionId>)]),
    Pairs(&'a [(ClassId, Vec<Type>)]),
}

impl<'a> Resolved<'a> {
    /// The classes, in order.
    pub(crate) fn ids(self) -> impl Iterator<Item = ClassId> + 'a {
        let (a, b) = match self {
            Resolved::Sourced(l) => (Some(l.iter().map(|e| e.0)), None),
            Resolved::Pairs(l) => (None, Some(l.iter().map(|e| e.0))),
        };
        a.into_iter().flatten().chain(b.into_iter().flatten())
    }

    /// The order as `resolution` gives it.
    pub(crate) fn to_vec(self) -> Vec<(ClassId, Vec<Type>)> {
        match self {
            Resolved::Sourced(l) => l.iter().map(|(k, a, _)| (*k, a.clone())).collect(),
            Resolved::Pairs(l) => l.to_vec(),
        }
    }
}
/// `AncestorsMemo::conformance`: the number of extensions, the active
/// set, and the active conformance extensions made for them.
type KeptConformance = (usize, Vec<ExtensionId>, Vec<ExtensionId>);

/// (Debug builds.) What the memo's guard (#917) did for one kind of walk.
#[derive(Debug)]
struct Guarded<K> {
    /// The keys a hit has been checked for since the method being checked
    /// began (`World::guard_new_method`).
    verified: std::cell::RefCell<rustc_hash::FxHashSet<K>>,
    /// Hits, hits checked, and the distinct keys hit, for
    /// `QUARZ_GUARD_STATS`.
    hits: std::cell::Cell<u64>,
    checked: std::cell::Cell<u64>,
    keys_hit: std::cell::RefCell<rustc_hash::FxHashSet<K>>,
}

impl<K> Default for Guarded<K> {
    fn default() -> Self {
        Guarded {
            verified: Default::default(),
            hits: Default::default(),
            checked: Default::default(),
            keys_hit: Default::default(),
        }
    }
}

/// A copy starts with nothing checked.
impl<K> Clone for Guarded<K> {
    fn clone(&self) -> Self {
        Guarded::default()
    }
}

/// `World::type_classes_guarded`; with `QUARZ_GUARD_STATS` naming a file,
/// a debug build appends its line (`walk=type_classes`) as the ancestor
/// walks' (`AncestorsMemo`'s drop).
/// Its second part: the class whose method `World::overrides` was last
/// asked about while the ancestors memo was off (declaration), where
/// no method's check re-arms the guard: a new class re-arms it (#1809).
#[derive(Clone, Debug, Default)]
struct TypeClassesGuard(
    Guarded<Vec<Option<ClassId>>>,
    std::cell::Cell<Option<ClassId>>,
);

impl Drop for TypeClassesGuard {
    fn drop(&mut self) {
        if !cfg!(debug_assertions) || self.0.hits.get() == 0 {
            return;
        }
        let Some(path) = std::env::var_os("QUARZ_GUARD_STATS") else {
            return;
        };
        let line = format!(
            "walk=type_classes hits={} checked={} keys_hit={} stored=1\n",
            self.0.hits.get(),
            self.0.checked.get(),
            self.0.keys_hit.get_mut().len()
        );
        use std::io::Write;
        if let Ok(mut f) = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
        {
            let _ = f.write_all(line.as_bytes());
        }
    }
}

impl<K: std::hash::Hash + Eq + Clone> Guarded<K> {
    /// A hit of `key`: whether it is to be made again and compared, its
    /// first in the method being checked.
    fn due(&self, key: &K) -> bool {
        self.hits.set(self.hits.get() + 1);
        if self.keys_hit.borrow().contains(key) {
            if self.verified.borrow().contains(key) {
                return false;
            }
        } else {
            self.keys_hit.borrow_mut().insert(key.clone());
        }
        self.verified.borrow_mut().insert(key.clone());
        self.checked.set(self.checked.get() + 1);
        true
    }
}

/// The views an ordered walk answers, by its `assume` and `lexical`
/// (`World::resolution`): the index of its guard's record and its name in
/// `QUARZ_GUARD_STATS`.
fn ordered_view(assume: bool, lexical: bool) -> usize {
    match (assume, lexical) {
        (false, true) => 0,
        (false, false) => 1,
        (true, _) => 2,
    }
}
const ORDERED_VIEWS: [&str; 3] = ["static", "runtime", "override"];

#[derive(Debug, Default)]
struct AncestorsMemo {
    on: bool,
    map: std::cell::RefCell<HashMap<AncestorsKey, AncestorList>>,
    /// The ordered walks (`ordered_sources`: the static, run-time and
    /// override views), kept as `map` is and with it (#685).
    ordered: std::cell::RefCell<HashMap<OrderedKey, OrderedList>>,
    /// (Debug builds.) The guard's record for `map`, and for `ordered` per
    /// view (`ordered_view`).
    guarded: Guarded<AncestorsKey>,
    ordered_guarded: [Guarded<OrderedKey>; 3],
    /// The key's fourth part, `World::conformance_extensions`, for the
    /// active set it was made under and the number of extensions then
    /// (#928): made again only when the active set changes, not on every
    /// walk. An extension's includes do not change while the memo is on
    /// (only the declarer adds them, with it off).
    conformance: std::cell::RefCell<Option<KeptConformance>>,
}

/// A copy of the world starts with nothing remembered.
impl Clone for AncestorsMemo {
    fn clone(&self) -> Self {
        AncestorsMemo {
            on: self.on,
            map: Default::default(),
            ordered: Default::default(),
            guarded: Default::default(),
            ordered_guarded: Default::default(),
            conformance: Default::default(),
        }
    }
}

/// With `QUARZ_GUARD_STATS` naming a file, a debug build appends to it
/// what the memo's guard did (#917), a line per kind of walk with a hit:
/// the plain walks (`ancestors_under`), then the ordered walks per view
/// (#685): hits, hits made again and compared, distinct keys hit, walks
/// stored.
impl Drop for AncestorsMemo {
    fn drop(&mut self) {
        if !cfg!(debug_assertions) {
            return;
        }
        let Some(path) = std::env::var_os("QUARZ_GUARD_STATS") else {
            return;
        };
        let mut lines = Vec::new();
        if self.guarded.hits.get() > 0 {
            lines.push(format!(
                "walk=plain hits={} checked={} keys_hit={} stored={}",
                self.guarded.hits.get(),
                self.guarded.checked.get(),
                self.guarded.keys_hit.get_mut().len(),
                self.map.get_mut().len()
            ));
        }
        for (i, g) in self.ordered_guarded.iter_mut().enumerate() {
            if g.hits.get() == 0 {
                continue;
            }
            let stored = self
                .ordered
                .get_mut()
                .keys()
                .filter(|k| ordered_view(k.3, k.4) == i)
                .count();
            lines.push(format!(
                "walk={} hits={} checked={} keys_hit={} stored={}",
                ORDERED_VIEWS[i],
                g.hits.get(),
                g.checked.get(),
                g.keys_hit.get_mut().len(),
                stored
            ));
        }
        if lines.is_empty() {
            return;
        }
        use std::io::Write;
        if let Ok(mut f) = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
        {
            for l in lines {
                let _ = writeln!(f, "{l}");
            }
        }
    }
}

/// The modules found for a module and its type arguments in one walk of
/// the ancestors.
type ModuleCache = HashMap<(ClassId, Vec<Type>), Vec<(ClassId, Vec<Type>)>>;

impl World {
    /// The cog whose native code a method of file `file` declared `native`
    /// is (#677): a cog whose manifest declares native code (`[native]`),
    /// its index, when `file` is one of its files; `None` for the
    /// prelude, the standard library's modules and every other file. The
    /// one place that tells a cog's native from a standard one: the
    /// declarer allows the `native def` by it, the lowering binds the
    /// method to the cog's entry by it (`RtMethod::ext`), and the
    /// compile-time runs refuse the method by it.
    pub fn native_cog(&self, file: u32) -> Option<u32> {
        // (A file of no group is not a movement's: the REPL's, a
        // script's.)
        self.file_groups.get(&file)?;
        let cog = match self.declaring_unit(file) {
            DeclaringUnit::Cog(i) => i,
            // (The application is cog 0 of a movement.)
            DeclaringUnit::App => 0,
            DeclaringUnit::Std => return None,
        };
        self.cogs
            .get(cog as usize)
            .filter(|c| c.native)
            .map(|_| cog)
    }

    /// The unit that declares file `file` (`DeclaringUnit`): the one
    /// function that tells them apart. File 0 (the prelude, and the root
    /// modules made for cogs, which no extension targets and no pair is
    /// keyed at) and the standard library's files are `Std`; a file of no
    /// group (the REPL's, a script's) or of the application's is `App`; a
    /// cog's file is that cog's. A program's extension makes include pairs
    /// by it (`overriding_modules`, #1914), the checker checks a pair only
    /// where it can be made, and a native's cog is found by it
    /// (`native_cog`).
    pub fn declaring_unit(&self, file: u32) -> DeclaringUnit {
        if file == 0 || self.std_files.contains(&file) {
            return DeclaringUnit::Std;
        }
        match self.file_groups.get(&file) {
            None | Some(UnitGroup::App) => DeclaringUnit::App,
            Some(UnitGroup::Cog(i)) => DeclaringUnit::Cog(*i),
            Some(UnitGroup::Std(_)) => DeclaringUnit::Std,
        }
    }

    pub fn new() -> World {
        World::default()
    }

    /// Take a file's documentation comments (docs/13-doc-comments.md).
    /// Adds a file's symbol literals (`Program::symbols`).
    pub fn add_symbol_literals(&mut self, symbols: &[String]) {
        self.symbol_literals.extend(symbols.iter().cloned());
    }

    pub fn add_docs(&mut self, docs: &[quarz_syntax::doc::Doc]) {
        if docs.is_empty() {
            return;
        }
        self.docs.extend(docs.iter().cloned());
        self.docs.sort_by_key(|d| d.line.start);
    }

    /// The documentation of the declaration that starts at `span`.
    pub fn doc_at(&self, span: Span) -> Option<&quarz_syntax::doc::Doc> {
        quarz_syntax::doc::doc_at(&self.docs, span.start)
    }

    pub fn class(&self, id: ClassId) -> &ClassInfo {
        &self.classes[id as usize]
    }

    pub fn class_mut(&mut self, id: ClassId) -> &mut ClassInfo {
        &mut self.classes[id as usize]
    }

    pub fn method(&self, id: MethodId) -> &MethodInfo {
        &self.methods[id as usize]
    }

    /// Whether method `m` is the standard library's own to code in file
    /// `from` (#1224): `__`-named and declared in the prelude or a
    /// standard module, `from` being neither. Decided by where the method
    /// is declared, never by the name alone: a program's or a cog's own
    /// `__` methods are theirs (docs/01 §3). A method the library
    /// generates into a program's class (`CommandLine`'s `__spec`, made
    /// by the program's `flag` statement) is declared where its
    /// `def_method` block is written, in the library (#1250). A call of
    /// one, or a reference to one, from such a file is refused.
    pub fn std_private(&self, m: MethodId, from: u32) -> bool {
        let std = |f: u32| f == 0 || self.std_files.contains(&f);
        let info = self.method(m);
        let declared = info
            .generated
            .as_ref()
            .and_then(|g| g.written_at)
            .map_or(info.file, |(_, file, _)| file);
        info.name.starts_with("__") && std(declared) && !std(from)
    }

    /// The span of the `static` statement that generated a method (docs/14
    /// §5): with `def_method`, or as an accessor of a `def_field`'s field
    /// (which has a baked default and the statement's span).
    pub fn generated_by(&self, id: MethodId) -> Option<Span> {
        let m = self.method(id);
        if let Some(g) = &m.generated {
            return Some(g.by.1);
        }
        if let Synth::FieldGet(f) | Synth::FieldSet(f) = &m.synth {
            let field = self.class(m.owner).fields.iter().find(|x| &x.name == f)?;
            if field.baked_default.is_some() && field.span == m.span {
                return Some(m.span);
            }
        }
        None
    }

    pub fn method_mut(&mut self, id: MethodId) -> &mut MethodInfo {
        &mut self.methods[id as usize]
    }

    pub fn add_class(&mut self, mut info: ClassInfo) -> ClassId {
        let id = self.classes.len() as ClassId;
        info.id = id;
        self.classes.push(info);
        id
    }

    pub fn add_method(&mut self, mut info: MethodInfo) -> MethodId {
        let id = self.methods.len() as MethodId;
        info.id = id;
        let owner = info.owner;
        let singleton = info.singleton;
        let name = info.name.clone();
        let ext = info.extension;
        self.methods.push(info);
        match ext {
            Some(ext) => {
                self.extensions[ext as usize]
                    .methods
                    .entry(name)
                    .or_default()
                    .push(id);
            }
            None => {
                let class = &mut self.classes[owner as usize];
                let table = if singleton {
                    &mut class.singleton_methods
                } else {
                    &mut class.methods
                };
                table.entry(name).or_default().push(id);
            }
        }
        id
    }

    /// Whether the `i`th type parameter of `cid` takes `Object` without
    /// admitting a wrong value: covariant (values only come out), with
    /// bounds `Object` meets, the class's parameters all being `Object`
    /// (docs/02 §6, §7: a class test or pattern without arguments narrows
    /// to such a class with `Object` arguments).
    pub fn param_admits_object(&self, cid: ClassId, i: usize) -> bool {
        let class = self.class(cid);
        let Some(p) = class.type_params.get(i) else {
            return false;
        };
        if p.variance != Variance::Covariant {
            return false;
        }
        let object = Type::class(self.builtin.object);
        let args: Vec<Type> = class.type_params.iter().map(|_| object.clone()).collect();
        let subst = self.class_subst(cid, &args);
        p.bounds.iter().all(|b| {
            let b = b.subst(&subst);
            !matches!(&b, Type::Class(bid, _) if *bid == self.builtin.shareable)
                && self.is_subtype(&object, &b)
        })
    }

    /// The type of a `T` that a test found to be a `bound` too: a type
    /// parameter bounded by both (still a `T`, with `bound`'s methods).
    pub fn narrowed_param(&mut self, base: TypeParamId, bound: &Type) -> Type {
        if let Some(id) = self.narrowed_by.get(&(base, bound.clone())) {
            return Type::Param(*id);
        }
        let id = self.next_type_param;
        self.next_type_param += 1;
        let name = format!(
            "{} & {}",
            self.type_param_names
                .get(&base)
                .cloned()
                .unwrap_or_default(),
            self.type_name(bound)
        );
        self.type_param_names.insert(id, name);
        self.narrowed_params
            .insert(id, vec![Type::Param(base), bound.clone()]);
        self.narrowed_by.insert((base, bound.clone()), id);
        Type::Param(id)
    }

    /// The type parameters class tests made (`T & C`), each with its
    /// bounds (the `T` and the `C`).
    pub fn narrowed_params(&self) -> impl Iterator<Item = (TypeParamId, &[Type])> {
        self.narrowed_params
            .iter()
            .map(|(id, b)| (*id, b.as_slice()))
    }

    /// A type parameter's name (`T`, or `T & C` for a narrowed one).
    pub fn type_param_name(&self, id: TypeParamId) -> String {
        self.type_param_names.get(&id).cloned().unwrap_or_default()
    }

    /// `t` with each narrowed type parameter (`T & C`) back to its `T`,
    /// for types that outlive the branch of the test (variables, inferred
    /// types).
    pub fn erase_narrowed(&self, t: &Type) -> Type {
        if self.narrowed_params.is_empty() {
            return t.clone();
        }
        match t {
            Type::Param(p) => match self.narrowed_params.get(p) {
                Some(bounds) => match bounds.first() {
                    Some(base) => self.erase_narrowed(base),
                    None => t.clone(),
                },
                None => t.clone(),
            },
            Type::Class(id, args) => {
                Type::Class(*id, args.iter().map(|a| self.erase_narrowed(a)).collect())
            }
            Type::ClassObject(id, args) => {
                Type::ClassObject(*id, args.iter().map(|a| self.erase_narrowed(a)).collect())
            }
            Type::TypeOf(t) => Type::type_of(self.erase_narrowed(t)),
            Type::Union(ms) => Type::union_of(ms.iter().map(|m| self.erase_narrowed(m)).collect()),
            Type::Tuple(ts) => Type::Tuple(ts.iter().map(|m| self.erase_narrowed(m)).collect()),
            Type::Proc(rc, ps, r, sh, kws) => Type::Proc(
                rc.as_ref().map(|t| Box::new(self.erase_narrowed(t))),
                ps.iter().map(|p| self.erase_narrowed(p)).collect(),
                Box::new(self.erase_narrowed(r)),
                *sh,
                ProcKw::map(kws, |t| self.erase_narrowed(t)),
            ),
            Type::Nothing | Type::Void | Type::Var(_) => t.clone(),
        }
    }

    /// The class a narrowed type parameter was found to be, if any.
    pub fn narrowed_class(&self, id: TypeParamId) -> Option<Type> {
        let bounds = self.narrowed_params.get(&id)?;
        bounds.iter().find_map(|b| match b {
            Type::Class(..) => Some(b.clone()),
            Type::Param(p) => self.narrowed_class(*p),
            _ => None,
        })
    }

    pub fn new_type_param(&mut self, name: &str, variance: Variance) -> TypeParamInfo {
        let id = self.next_type_param;
        self.next_type_param += 1;
        self.type_param_names.insert(id, name.to_string());
        TypeParamInfo {
            id,
            name: name.to_string(),
            variance,
            bounds: Vec::new(),
            lower: None,
        }
    }

    pub fn blank_class(
        name: String,
        kind: ClassKind,
        parent: Option<ClassId>,
        span: Span,
    ) -> ClassInfo {
        ClassInfo {
            id: 0,
            name,
            kind,
            type_params: Vec::new(),
            superclass: None,
            includes: Vec::new(),
            fields: Vec::new(),
            methods: HashMap::default(),
            singleton_methods: HashMap::default(),
            members: HashMap::default(),
            parent,
            lexical: parent,
            is_abstract: false,
            is_native: false,
            variants: Vec::new(),
            variant_of: None,
            extensions: Vec::new(),
            span,
            shareable: None,
            observable: None,
            auto_initialize: false,
            file: 0,
            usings: Vec::new(),
            cog: None,
        }
    }

    // ----- convenience types --------------------------------------------

    pub fn nil(&self) -> Type {
        Type::class(self.builtin.nil)
    }

    pub fn bool_(&self) -> Type {
        Type::class(self.builtin.bool_)
    }

    pub fn int(&self) -> Type {
        Type::class(self.builtin.int)
    }

    pub fn integer(&self) -> Type {
        Type::class(self.builtin.integer)
    }

    pub fn float(&self) -> Type {
        Type::class(self.builtin.float)
    }

    pub fn string(&self) -> Type {
        Type::class(self.builtin.string)
    }

    pub fn symbol(&self) -> Type {
        Type::class(self.builtin.symbol)
    }

    pub fn object(&self) -> Type {
        Type::class(self.builtin.object)
    }

    pub fn array_of(&self, t: Type) -> Type {
        Type::Class(self.builtin.array, vec![t])
    }

    pub fn hash_of(&self, k: Type, v: Type) -> Type {
        Type::Class(self.builtin.hash, vec![k, v])
    }

    pub fn nilable(&self, t: Type) -> Type {
        Type::union_of(vec![t, self.nil()])
    }

    pub fn is_nil_type(&self, t: &Type) -> bool {
        matches!(t, Type::Class(id, _) if *id == self.builtin.nil)
    }

    /// Whether `a` and `b` are the same type, `Void` being `Nil`.
    pub fn same_type(&self, a: &Type, b: &Type) -> bool {
        a == b || self.devoid(a) == self.devoid(b)
    }

    /// `t` with `Nil` for every `Void` in it.
    pub fn devoid(&self, t: &Type) -> Type {
        match t {
            Type::Void => self.nil(),
            Type::Nothing | Type::Param(_) | Type::Var(_) => t.clone(),
            Type::Class(id, args) => {
                Type::Class(*id, args.iter().map(|a| self.devoid(a)).collect())
            }
            Type::ClassObject(id, args) => {
                Type::ClassObject(*id, args.iter().map(|a| self.devoid(a)).collect())
            }
            Type::TypeOf(t) => Type::type_of(self.devoid(t)),
            Type::Union(ms) => Type::union_of(ms.iter().map(|m| self.devoid(m)).collect()),
            Type::Tuple(ts) => Type::Tuple(ts.iter().map(|m| self.devoid(m)).collect()),
            Type::Proc(rc, ps, r, sh, kws) => Type::Proc(
                rc.as_ref().map(|t| Box::new(self.devoid(t))),
                ps.iter().map(|p| self.devoid(p)).collect(),
                Box::new(self.devoid(r)),
                *sh,
                ProcKw::map(kws, |t| self.devoid(t)),
            ),
        }
    }

    /// `Nil` for `Void`: what a caller sees of a result, and how `Void`
    /// compares (`(A) -> Void` and `(A) -> Nil` are the same type).
    pub fn unvoid(&self, t: &Type) -> Type {
        match t {
            Type::Void => self.nil(),
            t => t.clone(),
        }
    }

    pub fn is_object(&self, t: &Type) -> bool {
        matches!(t, Type::Class(id, _) if *id == self.builtin.object)
    }

    // ----- names -----------------------------------------------------------

    /// A method's signature as diagnostics print it: `name(x: T, &b: P) -> R`.
    pub fn method_signature(&self, m: &MethodInfo) -> String {
        let mut parts: Vec<String> = m
            .params
            .iter()
            .map(|p| {
                let prefix = match p.kind {
                    ParamKind::Rest => "*",
                    ParamKind::KeywordRest => "**",
                    _ => "",
                };
                let default = if p.default.is_some() { " = ..." } else { "" };
                // `*values: T` is declared with the element type and
                // held as `Array[T]` (`**opts: T` as `Hash[Symbol, T]`).
                let ty = match (&p.kind, &p.ty) {
                    (ParamKind::Rest, Type::Class(_, args)) if args.len() == 1 => &args[0],
                    (ParamKind::KeywordRest, Type::Class(_, args)) if args.len() == 2 => &args[1],
                    _ => &p.ty,
                };
                format!("{prefix}{}: {}{default}", p.name, self.type_name(ty))
            })
            .collect();
        if let Some((name, t)) = &m.block {
            let name = if name == "&" { "" } else { name.as_str() };
            parts.push(format!("&{name}: {}", self.type_name(t)));
        }
        let ret = self.type_name(&m.ret);
        format!("{}({}) -> {}", m.name, parts.join(", "), ret)
    }

    pub fn type_name(&self, t: &Type) -> String {
        match t {
            Type::Nothing => "Nothing".to_string(),
            Type::Void => "Void".to_string(),
            Type::Class(id, args) => {
                let name = &self.class(*id).name;
                if args.is_empty() {
                    name.clone()
                } else {
                    format!(
                        "{name}[{}]",
                        args.iter()
                            .map(|a| self.type_name(a))
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                }
            }
            Type::ClassObject(id, args) => {
                format!("Type[{}]", self.type_name(&Type::Class(*id, args.clone())))
            }
            Type::TypeOf(t) => format!("Type[{}]", self.type_name(t)),
            Type::Union(ms) => {
                if ms.len() == 2 && self.is_nil_type(&ms[1]) {
                    return format!("{}?", self.type_name(&ms[0]));
                }
                if ms.len() == 2 && self.is_nil_type(&ms[0]) {
                    return format!("{}?", self.type_name(&ms[1]));
                }
                ms.iter()
                    .map(|m| self.type_name(m))
                    .collect::<Vec<_>>()
                    .join(" | ")
            }
            Type::Tuple(ts) => format!(
                "[{}]",
                ts.iter()
                    .map(|t| self.type_name(t))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Type::Proc(rc, ps, r, sh, kws) => format!(
                "{}{}({}) -> {}",
                if *sh { "shareable " } else { "" },
                rc.as_ref()
                    .map(|t| format!("{}.", self.type_name(t)))
                    .unwrap_or_default(),
                ps.iter()
                    .map(|t| self.type_name(t))
                    .chain((!kws.is_empty()).then(|| "*".to_string()))
                    // (An optional keyword, of a block's or a lambda's
                    // own type, shows its default as `_`.)
                    .chain(kws.iter().map(|k| format!(
                        "{}: {}{}",
                        k.name,
                        self.type_name(&k.ty),
                        if k.required { "" } else { " = _" }
                    )))
                    .collect::<Vec<_>>()
                    .join(", "),
                self.type_name(r)
            ),
            Type::Param(id) if *id == u32::MAX => "Self".to_string(),
            Type::Param(id) => self
                .type_param_names
                .get(id)
                .cloned()
                .unwrap_or_else(|| format!("T{id}")),
            Type::Var(v) => format!("?{v}"),
        }
    }

    // ----- hierarchy ----------------------------------------------------------

    /// Substitution map for a class's own type parameters.
    pub fn class_subst(&self, id: ClassId, args: &[Type]) -> HashMap<TypeParamId, Type> {
        let class = self.class(id);
        class
            .type_params
            .iter()
            .zip(args.iter().cloned())
            .map(|(p, a)| (p.id, a))
            .collect()
    }

    /// Whether `sub_id` is `sup_id` or inherits from / includes it
    /// (nominally, ignoring type arguments).
    /// The method to call for `methods`, what the checks of one call (or a
    /// compound assignment's operator) found, when they are overloads of
    /// one native of the name `name` the instruction sends (#1333's
    /// conflict (a)): every one of that name and a native, none an
    /// extension's, of one owner and one `native_key` that is not an
    /// overload's own (`quarz_ir::OVERLOAD_KEYS`), and no method of the
    /// name on the owner that is not such a native. (An extension of the
    /// owner defining the name is no matter: the native is called as a
    /// method, never by name, #1450; a check that chose the extension's
    /// method is not one of `methods`' natives.)
    /// The native tells the overloads apart from the values' classes or
    /// contents, which `quarz-cli`'s `builtins.rs` guards (#1339); the
    /// first found is the one named (the result check accepts the union
    /// of the overloads' results, `RtMethod::result_union`). `None` for
    /// anything else, which the checker refuses (#1450). The lowering calls it
    /// (#1333's conflict (a)) and #1344's rule reads "the same method" by
    /// it: two overloads of one native are one method there.
    pub fn one_native(&self, name: &str, methods: &[MethodId]) -> Option<MethodId> {
        let first = *methods.first()?;
        let f = self.method(first);
        // (Every method is of the name the instruction sends: a compound
        // assignment's node may record its writer's or its reader's,
        // #1415's review.)
        if methods.iter().any(|m| self.method(*m).name != name) {
            return None;
        }
        let key = f.native_key(self);
        // (An overload's own native, `quarz_ir::OVERLOAD_KEYS`.)
        if quarz_ir::OVERLOAD_KEYS
            .iter()
            .any(|(_, _, own)| *own == key)
        {
            return None;
        }
        let name = f.name.clone();
        let (owner, singleton) = (f.owner, f.singleton);
        let native_here = |m: MethodId| {
            let i = self.method(m);
            i.is_native
                && i.extension.is_none()
                && i.owner == owner
                && i.singleton == singleton
                && i.native_key(self) == key
        };
        if !methods.iter().all(|m| native_here(*m)) {
            return None;
        }
        let class = self.class(owner);
        let table = if singleton {
            &class.singleton_methods
        } else {
            &class.methods
        };
        let others_native = table
            .get(&name)
            .is_none_or(|ms| ms.iter().all(|m| native_here(*m)));
        others_native.then_some(first)
    }

    /// Whether one class may be both `c` and `d`, at the level of classes
    /// (whatever their type arguments): one is the other or inherits from
    /// it, or either is a module, which a class (or a subclass of the
    /// other) may include, an extension's `include` too. The class-level
    /// relation of a run-time class test (`World::may_be_of_class`) and
    /// of two class values (`may_equal`, #1380). Open-world toward "may"
    /// for a module: a module no class includes with the other still
    /// answers "may".
    pub fn classes_may_meet(&self, c: ClassId, d: ClassId) -> bool {
        self.class_is_a(c, d)
            || self.class_is_a(d, c)
            || self.class(c).kind == ClassKind::Module
            || self.class(d).kind == ClassKind::Module
    }

    pub fn class_is_a(&self, sub_id: ClassId, sup_id: ClassId) -> bool {
        if self.is_a_by_itself(sub_id).contains(&sup_id) {
            return true;
        }
        self.with_resolution(sub_id, &[], View::Static, |r| {
            r.ids().any(|id| id == sup_id)
        })
    }

    /// Whether a value of `a` and a value of `b` may be equal by the
    /// built-in `==` (`Value::eq` at run time, a native `==`): false means
    /// never (#1087, decided there with the cases below, derived from
    /// `Value::eq`). Symmetric. Types are taken as resolved (an inference
    /// variable left is unknown: true).
    ///
    /// True wherever it cannot tell (`eq_undecided`, on either side): a
    /// top, a type parameter, an inference variable, `Nothing` (error
    /// recovery), a module (some class may include it), a procedure, a
    /// class some subclass may be (`!has_no_subclass`: a subclass may
    /// define `==`, whichever side it is on, #1410, decided (a); so an
    /// unrelated class, or a `data` type, on the other side may still be
    /// found equal), a class whose `==` is its own (written in Quarz or an
    /// extension's, on either side: it decides).
    /// Otherwise:
    /// - numbers (`Int`, `Float`, `Integer`) are one class (#888);
    /// - a union, if some member of each may;
    /// - two tuples, of one length, element by element; a tuple and an
    ///   `Array[T]` (a tuple is an array at run time), if every element
    ///   may equal `T` (an empty tuple always);
    /// - two classes, if one is the other or inherits from it (single
    ///   inheritance: two unrelated classes have no common instance),
    ///   and then, for the same structural class (`data`, a variant), its
    ///   fields pairwise after substitution, and for two `Range`s their
    ///   bounds' types; `Array`, `Hash` and `Set` by their classes alone
    ///   (two empty ones are equal whatever their element types);
    /// - two class values, if their classes overlap, whatever the type
    ///   arguments (`Array[Int]` and `Array[String]` are one class
    ///   value); a class value and an instance, only an instance typed
    ///   `Type` (or a top).
    ///
    /// The approximation is toward true only: it never answers false for
    /// two values `==` can find equal, so a refusal it makes is never of
    /// a test that can be true. Not made exact (a module, a procedure):
    /// none is planned, since true only misses a refusal.
    pub fn may_equal(&self, a: &Type, b: &Type) -> bool {
        self.may_equal_at(a, b, 0)
    }

    fn may_equal_at(&self, a: &Type, b: &Type, depth: usize) -> bool {
        // (A recursive type, a `data` holding itself: unknown past here.)
        if depth > 16 {
            return true;
        }
        let nil = Type::Class(self.builtin.nil, Vec::new());
        let norm = |t: &Type| match t {
            Type::Void => nil.clone(),
            t => t.clone(),
        };
        let (a, b) = (norm(a), norm(b));
        // Every variant of `Type`, each side:
        // - `Nothing`, `Param`, `Var`, `Proc`: unknown, true;
        // - `Void`: as `Nil` (above);
        // - `Union`: some member of each;
        // - a class value, in any of its forms (`ClassObject`, `TypeOf`,
        //   an instance of `Type` or a subclass, `Meta::ClassDef`):
        //   `class_value`;
        // - `Tuple`: an array;
        // - `Class`: an instance.
        if self.eq_undecided(&a) || self.eq_undecided(&b) {
            return true;
        }
        let deeper = |x: &Type, y: &Type| self.may_equal_at(x, y, depth + 1);
        if let Type::Union(ms) = &a {
            return ms.iter().any(|m| deeper(m, &b));
        }
        if let Type::Union(ms) = &b {
            return ms.iter().any(|m| deeper(&a, m));
        }
        // Class values: equal only as one class (`Value::Class`), whatever
        // the type arguments. Two whose classes are both known overlap if
        // a class may be both (`classes_may_meet`: one inherits from the
        // other, or one is a module a subclass may include, #1380: a
        // `Type[M]` and a `Type[C]` hold `D < C` including `M`); one of an
        // unknown class (`Type[T]`, `Type[Object]`'s `Object` overlaps
        // all) may be any.
        match (self.class_value(&a), self.class_value(&b)) {
            (Some(x), Some(y)) => {
                return match (x, y) {
                    (Some(c), Some(d)) => self.classes_may_meet(c, d),
                    _ => true,
                };
            }
            // A class value and an instance of no class value's class (a
            // `Type`'s ancestors are tops or modules, taken above): never.
            (Some(_), None) | (None, Some(_)) => return false,
            (None, None) => {}
        }
        let array = self.builtin.array;
        match (&a, &b) {
            (Type::Tuple(xs), Type::Tuple(ys)) => {
                xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| deeper(x, y))
            }
            // A tuple is an array at run time. (Against another class only
            // by the class relation, whatever the arguments: an
            // over-approximation of "may be equal", which can only keep a
            // comparison the exact rule would drop.)
            (Type::Tuple(xs), Type::Class(c, args)) | (Type::Class(c, args), Type::Tuple(xs)) => {
                if *c == array {
                    let elem = args.first().cloned().unwrap_or(Type::Nothing);
                    xs.iter().all(|x| deeper(x, &elem))
                } else {
                    // (An ancestor of `Array` that is a class: may.)
                    self.class_is_a(array, *c)
                }
            }
            (Type::Class(c, xs), Type::Class(d, ys)) => {
                if self.numeric_class(*c) && self.numeric_class(*d) {
                    return true;
                }
                if !self.classes_may_meet(*c, *d) {
                    return false;
                }
                if *c == self.builtin.range && *d == self.builtin.range {
                    return match (xs.first(), ys.first()) {
                        (Some(x), Some(y)) => deeper(x, y),
                        _ => true,
                    };
                }
                let structural =
                    |k: ClassId| matches!(self.class(k).kind, ClassKind::Data | ClassKind::Variant);
                if c == d && structural(*c) {
                    let info = self.class(*c);
                    if info.type_params.len() != xs.len() || xs.len() != ys.len() {
                        return true;
                    }
                    let (sx, sy) = (self.class_subst(*c, xs), self.class_subst(*c, ys));
                    return info
                        .fields
                        .iter()
                        .all(|f| deeper(&f.ty.subst(&sx), &f.ty.subst(&sy)));
                }
                true
            }
            // Every other pair has been taken: unknowns, unions and class
            // values above; what is left of `Tuple` and `Class` here.
            // (`ClassObject` and `TypeOf` are class values; `Void` is `Nil`.)
            _ => true,
        }
    }

    /// For a type whose values are class values: `Some(Some(c))` when
    /// they are `c`'s or a subclass's, `Some(None)` when the class is not
    /// known (`Type[T]`, an inference variable's); `None` for any other
    /// type. The forms: `ClassObject` (a class written, `Type[Point]`),
    /// `TypeOf` (`Type[T]` of a parameter or a variable), and an instance
    /// type of `Type` or a subclass (`Meta::ClassDef[K]`, a `static`
    /// statement's `self`), whose first argument names the class.
    pub fn class_value(&self, t: &Type) -> Option<Option<ClassId>> {
        match t {
            Type::ClassObject(c, _) => Some(Some(*c)),
            Type::TypeOf(_) => Some(None),
            Type::Class(k, args) if self.class_is_a(*k, self.builtin.class_) => {
                Some(match args.first() {
                    Some(Type::Class(c, _)) => Some(*c),
                    _ => None,
                })
            }
            _ => None,
        }
    }

    /// Whether what `==` finds equal to a value of `t` (a type that is not
    /// a union) is unknown to the built-in rule: a top, a type parameter,
    /// an inference variable, `Nothing`, a procedure, a module, a class
    /// some subclass may be (#1410: a subclass may define `==`), a class
    /// whose `==` is its own. `may_equal` answers "may" for it, and a
    /// `===` test that is `==` narrows nothing by it
    /// (`Checker::case_eq_narrowing`, #1612). (A class value's own rule is
    /// `may_equal`'s, not this one: `class_value`.)
    pub fn eq_undecided(&self, t: &Type) -> bool {
        matches!(
            t,
            Type::Nothing | Type::Param(_) | Type::Var(_) | Type::Proc(..)
        ) || matches!(t, Type::Class(c, _) if *c == self.builtin.object
            || self.class(*c).kind == ClassKind::Module
            || (self.class(*c).kind == ClassKind::Class
                && !self.has_no_subclass(*c)
                // (A class value's own rule, `may_equal`'s.)
                && self.class_value(t).is_none())
            || self.own_eq(t))
    }

    /// Whether `t`'s `==` is its class's own: one written in Quarz or an
    /// extension's, not a native (a native `==` compares as `Value::eq`
    /// does, #1087).
    fn own_eq(&self, t: &Type) -> bool {
        self.lookup_methods(t, "==").first().is_some_and(|(m, _)| {
            let m = self.method(*m);
            !m.is_native || m.extension.is_some()
        })
    }

    /// The classes `c` is, `class_is_a(c, k)` for each and only these
    /// `k`: `c`, `Object` and its ancestors (`ancestors(c, &[])`, under
    /// the extensions active now). Each once.
    pub fn classes_it_is(&self, c: ClassId) -> Vec<ClassId> {
        let mut out: Vec<ClassId> = Vec::new();
        let ancestors = self.ancestors(c, &[]).into_iter().map(|(id, _)| id);
        for id in self.is_a_by_itself(c).into_iter().chain(ancestors) {
            if !out.contains(&id) {
                out.push(id);
            }
        }
        out
    }

    /// What every class `c` is whatever its ancestors (`class_is_a`,
    /// `classes_it_is`): itself and `Object`.
    fn is_a_by_itself(&self, c: ClassId) -> [ClassId; 2] {
        [c, self.builtin.object]
    }

    /// The method resolution order of class `id` with `args` (#536 step
    /// 2): the one computation of the relation. The class itself, the
    /// modules it includes (the last included first, each with what it
    /// includes), the modules extensions make it conform to (each
    /// extension's includes ordered alike, after the class's own, #523),
    /// then its superclass's; each with its type arguments in terms of
    /// `args`. A class's class side is the same order (its class methods
    /// and its modules'). `view` names which extensions' conformances are
    /// in it; every other ancestry question is a view of this.
    pub fn resolution(&self, id: ClassId, args: &[Type], view: View) -> Vec<(ClassId, Vec<Type>)> {
        self.with_resolution(id, args, view, |r| r.to_vec())
    }

    /// `resolution(id, args, view)` lent to `f`: the memo's kept list
    /// itself where the view keeps one, not a copy of it (#832 Q1), for a
    /// question that only reads it (membership: `class_is_a`,
    /// `instances_are_objects`). The one place a view is mapped to its
    /// walk; `resolution` is this, copied.
    pub(crate) fn with_resolution<R>(
        &self,
        id: ClassId,
        args: &[Type],
        view: View,
        f: impl FnOnce(Resolved<'_>) -> R,
    ) -> R {
        match view {
            View::Override => {
                let pairs = self.in_run_time_view(|| self.override_resolution(id, args));
                f(Resolved::Pairs(&pairs))
            }
            // (Membership's order: the top-level extensions' modules in the
            // walk, the scoped ones' after it: `find_override` walks it.)
            // (At no arguments, the run-time table: the one walk that takes
            // a conditional extension's bound as met for the bare class,
            // `bounds_met_in_walk`.)
            // (Its questions, a conditional extension's bounds among them,
            // in the run-time view: `in_run_time_view`, #1873.)
            View::Runtime => {
                let exts = self.all_conformance_extensions();
                let rows =
                    |w: &Self| w.ordered_kept(id, args, &exts, false, false, args.is_empty());
                let kept = self.in_run_time_view(|| rows(self));
                f(Resolved::Sourced(&kept))
            }
            // (The checker's order is the same with the extensions active
            // where it asks: a call resolves to what runs, `using` or not.)
            View::Static => f(Resolved::Sourced(&self.ordered_kept(
                id,
                args,
                &self.conformance_extensions(),
                false,
                true,
                false,
            ))),
            // (Lookup's set is the class's own: the top-level extensions
            // whose modules override for it, #1914.)
            View::Lookup => f(Resolved::Pairs(&self.ancestors_under(
                id,
                args,
                self.overriding_extensions_for(id),
            ))),
            View::Declared => f(Resolved::Pairs(&self.ancestors_under(id, args, Vec::new()))),
        }
    }

    /// `resolution(id, args, View::Static)` with each entry's source: the
    /// active scoped or conditional extension whose include put the module
    /// there, or `None` (the class, its own includes, its top-level
    /// extensions' modules, its superclasses'). Two modules of different
    /// active extensions on the same target, neither in the other's
    /// ancestry, give a call they both answer no order (#577).
    pub fn resolution_sources(
        &self,
        id: ClassId,
        args: &[Type],
    ) -> Vec<(ClassId, Vec<Type>, Option<ExtensionId>)> {
        let exts = self.conformance_extensions();
        let mut out = self.ordered_sources(id, args, &exts, false, true);
        self.credit_conditional(id, args, &exts, &mut out);
        out
    }

    /// `resolution_sources`' credit of a module only a top-level
    /// conditional extension brings (whose bound holds for the target's
    /// arguments here) to that extension: lexical only, as a scoped one's
    /// (#577). Apart from the plain static order, which needs none of it.
    fn credit_conditional(
        &self,
        c: ClassId,
        own: &[Type],
        exts: &[ExtensionId],
        out: &mut [(ClassId, Vec<Type>, Option<ExtensionId>)],
    ) {
        let top = self.walked_extensions(c, exts);
        // (A module only a top-level conditional extension brings is, as a
        // scoped one's, lexical only: its source is that extension, #577;
        // one the class's own includes or a top-level unconditional
        // extension bring keeps none, ordered as the class's own, #523.)
        let conditional = |e: &ExtensionId| self.extensions[*e as usize].is_conditional();
        if !top.iter().any(conditional) {
            return;
        }
        let plain: Vec<ExtensionId> = top.iter().copied().filter(|e| !conditional(e)).collect();
        let walked: Vec<ClassId> = self
            .ancestors_under(c, own, plain)
            .into_iter()
            .map(|(k, _)| k)
            .collect();
        // (One whose bound holds for the target's arguments here: an
        // extension that does not apply brings nothing.)
        let applying: Vec<ExtensionId> = top
            .iter()
            .copied()
            .filter(conditional)
            .filter(|e| {
                let ext = &self.extensions[*e as usize];
                out.iter()
                    .any(|(t, targs, _)| *t == ext.target && self.extension_bounds_hold(ext, targs))
            })
            .collect();
        if applying.is_empty() {
            return;
        }
        for entry in out.iter_mut() {
            let k = entry.0;
            if walked.contains(&k) {
                continue;
            }
            let found = applying.iter().copied().find(|e| {
                self.extensions[*e as usize]
                    .includes
                    .iter()
                    .any(|inc| match inc {
                        Type::Class(mid, margs) => {
                            *mid == k
                                || self
                                    .ancestors_under(*mid, margs, Vec::new())
                                    .iter()
                                    .any(|(a, _)| *a == k)
                        }
                        _ => false,
                    })
            });
            if found.is_some() {
                entry.2 = found;
            }
        }
    }

    /// The extensions whose conformances `view` takes. `View::Static`'s is
    /// the one read of the active set for conformance (`active_extension_ids`).
    pub fn view_extensions(&self, view: View) -> Vec<ExtensionId> {
        match view {
            View::Static => self.conformance_extensions(),
            View::Runtime | View::Override => self.all_conformance_extensions(),
            // (Lookup's set is per class, `overriding_extensions_for`: this
            // is every class's union.)
            View::Lookup => self.top_level_conformance_extensions(),
            View::Declared => Vec::new(),
        }
    }

    /// The static view (`View::Static`): the resolution order as the checker
    /// sees it where it asks, the extensions active there making the class
    /// conform (docs/01 §7, lexical): static subtyping and lookup on a
    /// value's static type.
    pub fn ancestors(&self, id: ClassId, args: &[Type]) -> Vec<(ClassId, Vec<Type>)> {
        self.resolution(id, args, View::Static)
    }

    /// `ancestors` with the conformances of extensions `exts`, remembered
    /// alike.
    fn ancestors_under(
        &self,
        id: ClassId,
        args: &[Type],
        exts: Vec<ExtensionId>,
    ) -> Vec<(ClassId, Vec<Type>)> {
        self.ancestors_under_as(id, args, exts, false)
    }

    /// `ancestors_under`, as the run-time table's bare walk when `bare`
    /// (`bounds_met_in_walk`): only the `View::Runtime` walk at no
    /// arguments passes it.
    fn ancestors_under_as(
        &self,
        id: ClassId,
        args: &[Type],
        exts: Vec<ExtensionId>,
        bare: bool,
    ) -> Vec<(ClassId, Vec<Type>)> {
        if !self.ancestors_memo.on {
            return self.ancestors_with(id, args, &exts, bare);
        }
        let undecided = args.iter().any(|t| t.has_vars());
        let key = (
            id,
            args.to_vec(),
            exts,
            self.memo_conformance_extensions(),
            bare,
        );
        let hit = self.ancestors_memo.map.borrow().get(&key).cloned();
        if let Some(found) = hit {
            if cfg!(debug_assertions) {
                self.guard_hit(&key, &found);
            }
            return found.as_ref().clone();
        }
        let before = self.walk_reads();
        let found = self.ancestors_with(id, args, &key.2, bare);
        if !self.may_remember(undecided, before) {
            return found;
        }
        self.ancestors_memo
            .map
            .borrow_mut()
            .insert(key, std::rc::Rc::new(found.clone()));
        found
    }

    /// What `may_remember` compares around a walk: the refusals of
    /// undecided bounds and the reads of the question's context so far.
    fn walk_reads(&self) -> (u64, u64) {
        (self.undecided_refusals.get(), self.context_reads.get())
    }

    /// Whether a walk just made may be remembered, given `walk_reads`
    /// before it and whether its arguments hold inference variables
    /// (`undecided`): the memo's one rule, for both kinds of walk.
    fn may_remember(&self, undecided: bool, (refusals, reads): (u64, u64)) -> bool {
        // (A walk that met a bound not known yet is not remembered: it
        // counts the refusal each time, and answers otherwise when made
        // as if the types were known, #519.)
        if undecided && (self.undecided_passes.get() || self.undecided_refusals.get() != refusals) {
            return false;
        }
        // Nor one that took an answer from the context of the question
        // (`context_reads`, #917): `Self`'s bound in a `static def`, an
        // assumption of an enclosing `is_subtype` or shareability
        // judgement. Its key does not hold that context.
        self.context_reads.get() == reads
    }

    /// `ordered_sources_walk`, remembered as `ancestors_under` remembers
    /// its walks, under the same rule (`may_remember`), so that every
    /// view of `resolution` is kept (#685): the static view, the run-time
    /// view and the override view, and `resolution_sources`.
    fn ordered_sources(
        &self,
        c: ClassId,
        own: &[Type],
        exts: &[ExtensionId],
        assume: bool,
        lexical: bool,
    ) -> Vec<(ClassId, Vec<Type>, Option<ExtensionId>)> {
        self.ordered_kept(c, own, exts, assume, lexical, false)
            .as_ref()
            .clone()
    }

    /// `ordered_sources` as the memo keeps it, shared rather than copied
    /// (`with_resolution`, #832 Q1); a walk the memo may not keep is
    /// wrapped as it is.
    fn ordered_kept(
        &self,
        c: ClassId,
        own: &[Type],
        exts: &[ExtensionId],
        assume: bool,
        lexical: bool,
        bare: bool,
    ) -> OrderedList {
        if !self.ancestors_memo.on {
            return std::rc::Rc::new(
                self.ordered_sources_walk(c, own, exts, assume, lexical, bare),
            );
        }
        let undecided = own.iter().any(|t| t.has_vars());
        let key = (
            c,
            own.to_vec(),
            exts.to_vec(),
            assume,
            lexical,
            self.memo_conformance_extensions(),
            bare,
        );
        let hit = self.ancestors_memo.ordered.borrow().get(&key).cloned();
        if let Some(found) = hit {
            if cfg!(debug_assertions) {
                self.guard_ordered_hit(&key, &found);
            }
            return found;
        }
        let before = self.walk_reads();
        let found = self.ordered_sources_walk(c, own, exts, assume, lexical, bare);
        let found = std::rc::Rc::new(found);
        if !self.may_remember(undecided, before) {
            return found;
        }
        self.ancestors_memo
            .ordered
            .borrow_mut()
            .insert(key, found.clone());
        found
    }

    /// `conformance_extensions`, kept for the active set while the memo is
    /// on (`AncestorsMemo::conformance`, #928).
    fn memo_conformance_extensions(&self) -> Vec<ExtensionId> {
        let memo = &self.ancestors_memo;
        if let Some((n, set, list)) = &*memo.conformance.borrow() {
            if *n == self.extensions.len() && *set == *self.active_extensions.borrow() {
                return list.clone();
            }
        }
        let list = self.conformance_extensions();
        *memo.conformance.borrow_mut() = Some((
            self.extensions.len(),
            self.active_extensions.borrow().clone(),
            list.clone(),
        ));
        list
    }

    /// The debug guard of the memo (#917): a stored walk is made again
    /// and compared, once per key in each method checked, so that an
    /// input the key misses shows as a panic, not as a stale answer.
    fn guard_hit(&self, key: &AncestorsKey, found: &AncestorList) {
        if !self.ancestors_memo.guarded.due(key) {
            return;
        }
        let again = self.made_again(|| self.ancestors_with(key.0, &key.1, &key.2, key.4));
        assert!(
            again == **found,
            "the ancestors memo answered otherwise than a walk made again (#917): {} {:?} under {:?} with {:?} active: kept {:?}, made again {:?}",
            self.class(key.0).name,
            key.1,
            key.2,
            key.3,
            found,
            again
        );
    }

    /// `guard_hit` for an ordered walk (#685): made again by
    /// `ordered_sources_walk` itself, not through the memo.
    fn guard_ordered_hit(&self, key: &OrderedKey, found: &OrderedList) {
        let (c, own, exts, assume, lexical, active, bare) = key;
        if !self.ancestors_memo.ordered_guarded[ordered_view(*assume, *lexical)].due(key) {
            return;
        }
        let again =
            self.made_again(|| self.ordered_sources_walk(*c, own, exts, *assume, *lexical, *bare));
        assert!(
            again == **found,
            "the ancestors memo answered otherwise than a walk made again (#685): {} {:?}, the {} view under {:?} with {:?} active: kept {:?}, made again {:?}",
            self.class(*c).name,
            own,
            ORDERED_VIEWS[ordered_view(*assume, *lexical)],
            exts,
            active,
            found,
            again
        );
    }

    /// A walk made again by the guard, with no effect a release build
    /// would not have: what it counts or says is put back. The walk made
    /// again may keep walks of its own through the memo; each passed the
    /// same test, so a release build would keep it too, at its first walk
    /// of that key. A debug build may only keep it sooner, and an entry
    /// kept sooner is checked at its own first hit.
    fn made_again<T>(&self, walk: impl FnOnce() -> T) -> T {
        let reads = self.context_reads.get();
        let refusals = self.undecided_refusals.get();
        let bound_refusals = self.undecided_bound_refusals.get();
        let bound = self.undecided_bound.borrow().clone();
        let seen = self.undecided_bound_seen.borrow().clone();
        let again = walk();
        self.context_reads.set(reads);
        self.undecided_refusals.set(refusals);
        self.undecided_bound_refusals.set(bound_refusals);
        *self.undecided_bound.borrow_mut() = bound;
        *self.undecided_bound_seen.borrow_mut() = seen;
        again
    }

    /// (Debug builds.) `overrides` is asked about a method of `owner`:
    /// during declaration (the ancestors memo off), where no method's
    /// check re-arms the guard of `replaceable_type_classes`, a method of
    /// another class than the last one's does (#1809).
    fn guard_type_classes_in(&self, owner: ClassId) {
        if cfg!(debug_assertions) && !self.ancestors_memo.on {
            let g = &self.type_classes_guarded;
            if g.1.get() != Some(owner) {
                g.1.set(Some(owner));
                g.0.verified.borrow_mut().clear();
            }
        }
    }

    /// A method's check begins (or ends): the debug guard checks each
    /// stored walk again on its first hit in it.
    pub fn guard_new_method(&self) {
        if cfg!(debug_assertions) {
            let memo = &self.ancestors_memo;
            memo.guarded.verified.borrow_mut().clear();
            for g in &memo.ordered_guarded {
                g.verified.borrow_mut().clear();
            }
            self.type_classes_guarded.0.verified.borrow_mut().clear();
            // (And the group memos' entries, checked again in this method:
            // a write after the first check that forgot to bump
            // `std_use_version` shows here, #942.)
            self.group_memo_checked.borrow_mut().1.clear();
        }
    }

    /// Remember `ancestors` from now on (`true`: the classes and their
    /// headers no longer change) or forget them (`false`).
    pub fn freeze_ancestors(&mut self, on: bool) {
        self.ancestors_memo.on = on;
        // (A new phase starts with the type-classes guard re-armed and no
        // class asked about: a declaration whose first class is the last
        // one's would otherwise trust what an earlier phase compared.)
        self.type_classes_guarded.1.set(None);
        self.type_classes_guarded.0.verified.get_mut().clear();
        self.ancestors_memo.map.get_mut().clear();
        self.ancestors_memo.ordered.get_mut().clear();
        *self.ancestors_memo.conformance.get_mut() = None;
    }

    /// The modules class `id` itself brings to its class side's dispatch
    /// order (not those its superclass brings already), in the lookup view
    /// (`View::Lookup`, `class_dispatch_order`): its own `include`s' and
    /// the top-level unconditional extensions' modules, whose class
    /// methods may take a superclass's place (#681).
    pub fn class_modules_included(&self, id: ClassId, args: &[Type]) -> Vec<(ClassId, Vec<Type>)> {
        Self::own_modules(self, id, self.resolution(id, args, View::Lookup))
    }

    /// Whether a run-time test "a value of class `c` is an `m`" is answered
    /// exactly by the membership table the run time reads
    /// (`RtClass::ancestors`, `resolution(c, [], View::Runtime)`, by the
    /// class alone) for every value of `c` whose type arguments are
    /// `args` (those its static type fixes; unfixed ones as `c`'s own
    /// parameters) (#515): the table's answer, the answer for every such
    /// instantiation (`View::Runtime` with `args`, bounds checked) and for
    /// some (`View::Override` with `args`, bounds assumed where an
    /// argument mentions a parameter) all agree. An approximation that
    /// errs toward refusing (the assumed bounds err toward pairing, #556
    /// makes them exact), never toward accepting.
    pub fn runtime_test_exact(&self, c: ClassId, args: &[Type], m: ClassId) -> bool {
        let has = |v: View, a: &[Type]| self.resolution(c, a, v).iter().any(|(k, _)| *k == m);
        let run = has(View::Runtime, &[]);
        let all = has(View::Runtime, args);
        let some = has(View::Override, args);
        run == all && all == some
    }

    /// Whether a conditional extension brings module `m`, directly or
    /// through what it includes: only then may a run-time test against `m`
    /// depend on type arguments (`runtime_test_exact`).
    pub fn conditionally_included(&self, m: ClassId) -> bool {
        // (What an include brings, with every extension's, conditional
        // ones' bounds assumed: an extension of a module it includes too.)
        let brings = |k: ClassId, ka: &[Type]| {
            k == m
                || self
                    .resolution(k, ka, View::Override)
                    .iter()
                    .any(|(a, _)| *a == m)
        };
        self.extensions.iter().any(|e| {
            e.is_conditional()
                && e.includes.iter().any(|inc| match inc {
                    Type::Class(k, ka) => brings(*k, ka),
                    _ => false,
                })
        })
    }

    /// Class `id`'s own type parameters, as arguments.
    pub fn own_args(&self, id: ClassId) -> Vec<Type> {
        self.class(id)
            .type_params
            .iter()
            .map(|p| Type::Param(p.id))
            .collect()
    }

    /// The declared view (`View::Declared`) of class `id` with its own
    /// parameters: what its own declarations give it.
    pub fn ancestors_with_no_extensions(&self, id: ClassId) -> Vec<(ClassId, Vec<Type>)> {
        self.resolution(id, &self.own_args(id), View::Declared)
    }

    /// The arguments `margs` (written in extension `ext`'s parameters) of a
    /// module the extension includes, in the parameters of class `frame`:
    /// the extension's target (a class: an extension of a module includes
    /// nothing, rule B) or a subclass of it.
    pub fn conformance_args(
        &self,
        ext: ExtensionId,
        margs: &[Type],
        frame: ClassId,
    ) -> Option<Vec<Type>> {
        let e = &self.extensions[ext as usize];
        let own: Vec<Type> = self
            .class(e.target)
            .type_params
            .iter()
            .map(|p| Type::Param(p.id))
            .collect();
        let esubst = self.extension_subst(e, &own);
        let in_target: Vec<Type> = margs.iter().map(|t| t.subst(&esubst)).collect();
        if frame == e.target {
            return Some(in_target);
        }
        let targs = self
            .ancestors_with_no_extensions(frame)
            .into_iter()
            .find(|(k, _)| *k == e.target)?
            .1;
        let tsubst = self.class_subst(e.target, &targs);
        Some(in_target.iter().map(|t| t.subst(&tsubst)).collect())
    }

    /// The class side of class `c` in lookup order: the class, the modules
    /// it brings itself (the last included first), its superclass, the
    /// modules that one brings, ... (`resolution` in the declared view: an
    /// extension's include brings witnesses, not class methods, #504). The
    /// one order class-side dispatch, the witnesses' lookup (#504) and the
    /// checker's questions about it go by; `RtClass::class_side` ships it.
    /// The class-side order of extension `ext`'s target in which its
    /// class-side witnesses are looked for (#669's decision (y)): the
    /// class's order with `ext` alone active (`resolution(.., View::Static)`
    /// under it; the prelude's always-active extensions are part of every
    /// order): the class's own class methods, its own includes, `ext`'s
    /// includes (the last written first, each with what it brings), then a
    /// superclass's with its includes. No other extension is in it, active
    /// where `ext` is declared or not: an extension completes its
    /// conformance itself, from its own methods, the modules it includes
    /// and the target's own side (R0, #635; D, #601), so another
    /// extension's module (a sibling's, ambiguous with `ext`'s, #577, or a
    /// superclass's scoped one) never supplies its witness. (A top-level
    /// unconditional extension's module, which the instance side's
    /// dispatch counts and the class side's does not, is #681.) The
    /// witness is the first that fits in this order with one filter, a
    /// method the requirement itself overrides being none (#680,
    /// `Declarer::check_extension_class_side`).
    ///
    /// The target is walked bare, and `ext`'s includes are in the order
    /// whatever its bounds: the order its witnesses are looked for in,
    /// recorded for the class and shipped (the class-side witness
    /// record), as the run-time table's bare walk takes them
    /// (`bounds_met_in_walk`, #1849). `View::Static`'s walk with the
    /// `bare` flag: the one reader outside `with_resolution` that sets
    /// it.
    pub fn class_side_with(&self, ext: ExtensionId) -> Vec<(ClassId, Vec<Type>)> {
        let target = self.extensions[ext as usize].target;
        self.with_active(vec![ext], || {
            (self
                .ordered_kept(
                    target,
                    &[],
                    &self.conformance_extensions(),
                    false,
                    true,
                    true,
                )
                .iter())
            .map(|(c, a, _)| (*c, a.clone()))
            .collect()
        })
    }

    /// What class `c` includes itself on its class side, along its chain
    /// (`View::Declared`): where its class-side conformances'
    /// requirements are asked of it, which extensions' includes count
    /// (rule B), and whether a module's class method goes by dispatch on
    /// it or by the recorded witness (`class_method_target`, #681).
    pub fn class_own_side(&self, c: ClassId) -> Vec<ClassId> {
        self.resolution(c, &[], View::Declared)
            .into_iter()
            .map(|(k, _)| k)
            .collect()
    }

    /// What a call on the class object `c` runs through (`View::Lookup`):
    /// its own includes and the modules of the top-level unconditional
    /// extensions, as the instance side's dispatch by name
    /// (`lookup_ancestors`). Shipped as `RtClass::class_side`. (#681.)
    pub fn class_dispatch_order(&self, c: ClassId) -> Vec<ClassId> {
        self.resolution(c, &[], View::Lookup)
            .into_iter()
            .map(|(k, _)| k)
            .collect()
    }

    /// The modules class `cur` (`c` or a superclass of it) brings to `c`'s
    /// class side, in lookup order: the entries after `cur` in `side`,
    /// `class_dispatch_order(c)` (computed once by the caller's walk), up
    /// to the next class.
    fn class_side_modules(&self, side: &[ClassId], c: ClassId, cur: ClassId) -> Vec<ClassId> {
        // (`cur` is `c` or a class up its chain, always in it: a missing
        // entry is an internal error, never an empty part.)
        let at = side.iter().position(|k| *k == cur).unwrap_or_else(|| {
            panic!(
                "internal error: `{}` is not on `{}`'s class side",
                self.class(cur).name,
                self.class(c).name
            )
        });
        side[at + 1..]
            .iter()
            .copied()
            .take_while(|k| self.class(*k).kind == ClassKind::Module)
            .collect()
    }

    /// The class of a superclass chain whose part of `side` holds `k`:
    /// `k` itself, or the class that brings module `k`. `side` is a
    /// class's `class_own_side` (an own include, or one an include
    /// brings) or its `class_dispatch_order` (also a top-level
    /// unconditional extension's module, #681).
    pub fn class_side_owner(&self, side: &[ClassId], k: ClassId) -> Option<ClassId> {
        let at = side.iter().position(|x| *x == k)?;
        side[..=at]
            .iter()
            .rev()
            .copied()
            .find(|x| self.class(*x).kind != ClassKind::Module)
    }

    /// Every conformance of class `c` to a module, with the module's
    /// arguments in `c`'s own parameters: its own includes (along the
    /// chain, with what they include; `None`), and each include of every
    /// extension whose target is one of `conformance_sources(c)`, with the
    /// modules it brings (`Some((extension, index of the include))`).
    /// The witness record (#536 step 3, S1): for every class `C` with
    /// values and every abstract instance requirement `r` of a module `M`
    /// it conforms to, the method that runs for `r` on `C`'s values, and
    /// the extension whose conformance it is (`None`: `C`'s own). The
    /// rules, each from the decision it comes from (S2 makes this the run
    /// time's rule):
    ///
    /// 1. **One conformance per module.** `C`'s own if it has `M` on its
    ///    own side (an own include, a superclass's, or a top-level
    ///    unconditional extension's module in its dispatch); else the
    ///    extension's whose target is nearest `C` up its chain. (D2 of
    ///    2026-11-12 and rule A, #636: for a module the class has itself,
    ///    the class's own conformance holds; an extension's method is then
    ///    an extension method, chosen statically.)
    /// 2. **Below the conformance's class**, in `C`'s dispatch by name
    ///    (`View::Lookup`: a top-level unconditional extension's modules
    ///    included, as rule 1's own side, #672), a method that the override
    ///    table pairs with `r` under `C`'s declaration view
    ///    (`World::overrides`, or `C`'s `include_overrides_of`) replaces the
    ///    witness. A method the table does not pair is no override, and the
    ///    witness runs; nor is an extension's own method, a witness only of
    ///    the conformance its extension makes (#665's decision (α)).
    ///    (Addendum (A)'s rule 1 with #606's decision (a); step 1's
    ///    decision (4): the witness is dispatched for the receiver.)
    /// 3. **`C`'s own conformance:** the first method in `C`'s dispatch by
    ///    name (`resolution(C, …, View::Lookup)`) that the override table
    ///    pairs with `r`, or that takes `r`'s calls by type, its result
    ///    included (a concrete method further up, the declarer's
    ///    `inherited_impls`); else none. (Step 1's relation; rule A: an
    ///    extension's own method is never it. A method taking the calls by
    ///    arity only is no witness: the arity-only last resort is dropped,
    ///    the decision of 2026-11-14 on #536.)
    /// 4. **An extension's conformance:** the extension's own method that
    ///    takes `r`'s calls by type, its result included; else the witness
    ///    R0 recorded for its target (`ext_impls`): the first in the order
    ///    a call on the target sees with the extension active
    ///    (`resolution(…, View::Static)`), of the target's own side and the
    ///    extension's modules. (R0, #635; #654, #658; addendum (A)'s rule 2:
    ///    the extension that makes the conformance supplies its method,
    ///    #529.)
    ///
    /// A witness that is a class's or module's method is resolved for a
    /// receiver below it as `find_override` resolves it (#654).
    pub fn witness_record(
        &self,
    ) -> Vec<(ClassId, MethodId, Option<MethodId>, Option<ExtensionId>)> {
        let n = self.classes.len() as ClassId;
        (0..n).flat_map(|c| self.witnesses_of(c)).collect()
    }

    /// The witness record's entries of class `c` (`witness_record`'s rules
    /// for one class; the record is their concatenation over the classes).
    /// A module or a file's top level has none.
    pub fn witnesses_of(
        &self,
        c: ClassId,
    ) -> Vec<(ClassId, MethodId, Option<MethodId>, Option<ExtensionId>)> {
        let mut out = Vec::new();
        {
            let kind = self.class(c).kind;
            if matches!(kind, ClassKind::Module | ClassKind::Main) {
                return out;
            }
            // (The class's dispatch by name: its own side and the modules
            // of the top-level unconditional extensions, which take part in
            // it, docs/01 §7. Every rule reads this one order, #672.)
            // (A class with no conformance has no entry: its dispatch is
            // not computed.)
            let conformances = self.conformances(c);
            if conformances.is_empty() {
                return out;
            }
            let lookup = self.resolution(c, &self.own_args(c), View::Lookup);
            // (The class's own include pairs, once per class, when a
            // requirement asks.)
            let class_pairs: std::cell::OnceCell<Vec<IncludeOverride>> = std::cell::OnceCell::new();
            for (src, m, margs) in self.chosen_conformances_in(conformances, &lookup) {
                let rsubst = self.class_subst(m, &margs);
                let reqs: Vec<MethodId> = self
                    .class(m)
                    .methods
                    .values()
                    .flatten()
                    .copied()
                    .filter(|&r| {
                        let rm = self.method(r);
                        rm.owner == m && rm.is_abstract && !rm.singleton
                    })
                    .collect();
                for r in reqs {
                    let rm = self.method(r);
                    let by_type = |i: MethodId, subst: &HashMap<TypeParamId, Type>| {
                        let im = self.method(i);
                        i != r
                            && !im.is_abstract
                            && !im.singleton
                            && im.name == rm.name
                            && self.takes_place_of(im, subst, rm, &rsubst)
                    };
                    // A class below the conformance's class (an extension's
                    // target, or the class including the module): its own
                    // method the override table says replaces the
                    // requirement runs first. (An extension's own method is
                    // a witness only of the conformance its extension
                    // makes, #665's decision (α): not here.)
                    let upto = match src {
                        Some((e, _)) => Some(self.extensions[e as usize].target),
                        None => lookup
                            .iter()
                            .find(|(k, _)| {
                                self.class(*k).includes.iter().any(|t| {
                                    matches!(t, Type::Class(i, _) if *i == m || self.ancestor_ids(*i).contains(&m))
                                })
                            })
                            .map(|(k, _)| *k),
                    };
                    // (Below the conformance's class, a method replaces the
                    // witness only if the override table pairs it with the
                    // requirement under the class's declaration view:
                    // addendum (A)'s rule 1 with #606's decision (a); the
                    // class's own includes count.)
                    // (The class's own pairs: a module it includes over the
                    // requirement, `include_overrides_of`, in its view.)
                    let paired_here: Vec<MethodId> = class_pairs
                        .get_or_init(|| self.include_overrides_of(c))
                        .iter()
                        .filter(|io| io.overridden == r)
                        .map(|io| io.by)
                        .collect();
                    let below = lookup
                        .iter()
                        .map(|(k, _)| *k)
                        .take_while(|k| Some(*k) != upto)
                        .find_map(|k| {
                            self.class(k).methods.get(&rm.name).and_then(|ids| {
                                ids.iter().copied().find(|&i| {
                                    let im = self.method(i);
                                    im.owner == k
                                        && !im.is_abstract
                                        && (self.overrides(i).contains(&r)
                                            || paired_here.contains(&i))
                                })
                            })
                        });
                    let w = below.or_else(|| match src {
                        Some((e, _)) => {
                            let ext = &self.extensions[e as usize];
                            let targs = lookup
                                .iter()
                                .find(|(k, _)| *k == ext.target)
                                .map(|(_, a)| a.clone())
                                .unwrap_or_default();
                            let esubst = self.extension_subst(ext, &targs);
                            ext.methods
                                .get(&rm.name)
                                .and_then(|ids| ids.iter().copied().find(|&i| by_type(i, &esubst)))
                                .or_else(|| {
                                    self.ext_impls
                                        .iter()
                                        .find(|(k, a, _)| *k == ext.target && *a == r)
                                        .map(|(_, _, i)| *i)
                                })
                        }
                        // (The class's own conformance: `own_witness`.)
                        None => self.own_witness_in(&lookup, r, &rsubst, &paired_here),
                    });
                    out.push((c, r, w, src.map(|(e, _)| e)));
                }
            }
        }
        out
    }

    /// The witness of requirement `r` (an abstract instance method of a
    /// module, or of an abstract superclass) for class `c`'s own conformance
    /// to its owner (the witness
    /// record's rule 3, which the declarer records, #536 step 3): the first
    /// method in `view`'s order of `c` that the override
    /// table pairs with `r` (`overrides`, or `c`'s own include pairs,
    /// `include_overrides_of`), or that takes `r`'s calls by type (a
    /// method's own type parameters standing for `r`'s), its result
    /// included, each seen with the class's own arguments for its owner
    /// (a concrete method further up: `B2#m` for `C2 < B2; include
    /// M2[Int]`). None: nothing implements it (a method taking the calls
    /// by arity only is no witness, the decision of 2026-11-14 on #536).
    /// Walked in the dispatch by name (`View::Lookup`, at the class's own
    /// arguments). Two uses: the record's witness for a module's
    /// requirement, which the run time calls (`recorded_witness`); and,
    /// for a requirement the run time answers by dispatch's walk (an
    /// abstract class's), only the wording of the error when the walk
    /// finds nothing (`Declarer::passed_over_text`), and rule A's
    /// refusal, read before the walk (more refusals, as on main); never
    /// an acceptance, which is the walk's (#1890).
    pub fn own_witness(&self, c: ClassId, r: MethodId) -> Option<MethodId> {
        let m = self.method(r).owner;
        let lookup = self.resolution(c, &self.own_args(c), View::Lookup);
        let margs = lookup
            .iter()
            .find(|(k, _)| *k == m)
            .map(|(_, a)| a.clone())
            .unwrap_or_default();
        let paired: Vec<MethodId> = self
            .include_overrides_of(c)
            .into_iter()
            .filter(|io| io.overridden == r)
            .map(|io| io.by)
            .collect();
        self.own_witness_in(&lookup, r, &self.class_subst(m, &margs), &paired)
    }

    /// `own_witness`'s method among those after `after` in `c`'s run-time
    /// order (`View::Runtime`): for the wording only, the method an
    /// abstract declaration at `after` hides (#1888's text).
    pub fn own_witness_after(&self, c: ClassId, r: MethodId, after: ClassId) -> Option<MethodId> {
        let m = self.method(r).owner;
        let order = self.resolution(c, &self.own_args(c), View::Runtime);
        let margs = order
            .iter()
            .find(|(k, _)| *k == m)
            .map(|(_, a)| a.clone())
            .unwrap_or_default();
        let paired: Vec<MethodId> = self
            .include_overrides_of(c)
            .into_iter()
            .filter(|io| io.overridden == r)
            .map(|io| io.by)
            .collect();
        let rest: Vec<(ClassId, Vec<Type>)> = order
            .into_iter()
            .skip_while(|(k, _)| *k != after)
            .skip(1)
            .collect();
        self.own_witness_in(&rest, r, &self.class_subst(m, &margs), &paired)
    }

    /// `own_witness` in `lookup`, `c`'s dispatch by name, with `rsubst`,
    /// the module's arguments there, and `paired`, the methods `c`'s own
    /// include pairs put over `r` (`include_overrides_of`).
    fn own_witness_in(
        &self,
        lookup: &[(ClassId, Vec<Type>)],
        r: MethodId,
        rsubst: &HashMap<TypeParamId, Type>,
        paired: &[MethodId],
    ) -> Option<MethodId> {
        let rm = self.method(r);
        lookup.iter().find_map(|(k, kargs)| {
            let ks = self.class_subst(*k, kargs);
            self.class(*k).methods.get(&rm.name).and_then(|ids| {
                ids.iter().copied().find(|&i| {
                    let im = self.method(i);
                    // (A method's own type parameters stand for the
                    // requirement's, in order, as an override's do,
                    // `Declarer::check_implementation`.)
                    let mut ks = ks.clone();
                    if im.type_params.len() == rm.type_params.len() {
                        for (p, q) in im.type_params.iter().zip(&rm.type_params) {
                            ks.insert(p.id, Type::Param(q.id));
                        }
                    }
                    im.owner == *k
                        && !im.is_abstract
                        && (self.overrides(i).contains(&r)
                            || paired.contains(&i)
                            || (i != r
                                && !im.singleton
                                && self.takes_place_of(im, &ks, rm, rsubst)))
                })
            })
        })
    }

    /// The conformance that holds for class `c`, one per module (the
    /// witness record's rule 1): `c`'s own if it has the module on its own
    /// side (D2, rule A), else the extension's whose target is nearest `c`
    /// up its dispatch by name (`View::Lookup`). An extension's own method
    /// is a witness only of the conformance it chooses (#665's decision
    /// (α)): a subclass conforming through its own extension (#517's
    /// per-class rule) takes that one, not its superclass's extension's.
    pub fn chosen_conformances(&self, c: ClassId) -> Vec<Conformance> {
        let conformances = self.conformances(c);
        if conformances.is_empty() {
            return conformances;
        }
        let lookup = self.resolution(c, &self.own_args(c), View::Lookup);
        self.chosen_conformances_in(conformances, &lookup)
    }

    /// `chosen_conformances` from `c`'s conformances and its dispatch by
    /// name (`View::Lookup`), already computed.
    fn chosen_conformances_in(
        &self,
        conformances: Vec<Conformance>,
        lookup: &[(ClassId, Vec<Type>)],
    ) -> Vec<Conformance> {
        let pos = |s: &Option<(ExtensionId, usize)>| match s {
            None => 0,
            Some((e, _)) => {
                let t = self.extensions[*e as usize].target;
                lookup
                    .iter()
                    .position(|(k, _)| *k == t)
                    .map_or(usize::MAX, |p| p + 1)
            }
        };
        let mut chosen: Vec<Conformance> = Vec::new();
        for (src, m, margs) in conformances {
            match chosen.iter().position(|(_, x, _)| *x == m) {
                Some(at) if pos(&src) < pos(&chosen[at].0) => chosen[at] = (src, m, margs),
                Some(_) => {}
                None => chosen.push((src, m, margs)),
            }
        }
        chosen
    }

    pub fn conformances(&self, c: ClassId) -> Vec<Conformance> {
        let mut out: Vec<Conformance> = self
            .ancestors_with_no_extensions(c)
            .into_iter()
            .filter(|(m, _)| self.class(*m).kind == ClassKind::Module)
            .map(|(m, a)| (None, m, a))
            .collect();
        let sources = self.class_own_side(c);
        for (k, e) in self.extensions.iter().enumerate() {
            if !sources.contains(&e.target) {
                continue;
            }
            for (i, t) in e.includes.iter().enumerate() {
                let Type::Class(m, a) = t else { continue };
                let Some(args) = self.conformance_args(k as ExtensionId, a, c) else {
                    continue;
                };
                for (x, xa) in self.ancestors(*m, &args) {
                    if self.class(x).kind == ClassKind::Module {
                        out.push((Some((k as ExtensionId, i)), x, xa));
                    }
                }
            }
        }
        out
    }

    /// How a message names extension `id`: by the module it is declared
    /// in, or as a top-level one.
    pub fn extension_label(&self, id: ExtensionId) -> String {
        let e = &self.extensions[id as usize];
        let target = &self.class(e.target).name;
        match e.module {
            Some(m) => format!("`extension {target}` in `{}`", self.class(m).name),
            None => format!("a top-level `extension {target}`"),
        }
    }

    fn own_modules(
        &self,
        id: ClassId,
        side: Vec<(ClassId, Vec<Type>)>,
    ) -> Vec<(ClassId, Vec<Type>)> {
        if self.class(id).kind == ClassKind::Module {
            return Vec::new();
        }
        side.into_iter()
            .skip(1)
            .take_while(|(c, _)| self.class(*c).kind == ClassKind::Module)
            .collect()
    }

    /// The extensions that add conformances, looked up once per walk.
    fn conformance_extensions(&self) -> Vec<ExtensionId> {
        self.active_extension_ids()
            .into_iter()
            .filter(|e| !self.extensions[*e as usize].includes.is_empty())
            .collect()
    }

    /// `ancestors`, with the conformances of `exts` only. As in Ruby,
    /// including a module that is already there (through a module
    /// included before, or the superclass chain with the same type
    /// arguments) does nothing, so it stays below what included it
    /// first; one included with other arguments (`Comparable[B]` below
    /// `A`'s `Comparable[A]`) comes first and replaces the superclass's.
    fn ancestors_with(
        &self,
        id: ClassId,
        args: &[Type],
        exts: &[ExtensionId],
        bare: bool,
    ) -> Vec<(ClassId, Vec<Type>)> {
        let mut out = Vec::new();
        let mut cache = HashMap::default();
        self.class_ancestors(id, args, exts, bare, &mut Vec::new(), &mut cache, &mut out);
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn class_ancestors(
        &self,
        id: ClassId,
        args: &[Type],
        exts: &[ExtensionId],
        bare: bool,
        chain: &mut Vec<ClassId>,
        cache: &mut ModuleCache,
        out: &mut Vec<(ClassId, Vec<Type>)>,
    ) {
        // A superclass cycle (an error) ends the walk.
        if chain.contains(&id) {
            return;
        }
        chain.push(id);
        let mut own = vec![(id, args.to_vec())];
        own.extend(self.modules_of(id, args, exts, bare, cache));
        let class = self.class(id);
        let mut sup = Vec::new();
        match class
            .superclass
            .as_ref()
            .map(|s| s.subst(&self.class_subst(id, args)))
        {
            Some(Type::Class(sid, sargs)) => {
                self.class_ancestors(sid, &sargs, exts, bare, chain, cache, &mut sup)
            }
            Some(_) => {}
            None => {
                if id != self.builtin.object && class.kind != ClassKind::Module {
                    self.class_ancestors(
                        self.builtin.object,
                        &[],
                        exts,
                        bare,
                        chain,
                        cache,
                        &mut sup,
                    )
                }
            }
        }
        own.retain(|e| !sup.contains(e));
        sup.retain(|(c, _)| !own.iter().any(|(o, _)| o == c));
        out.extend(own);
        out.extend(sup);
    }

    /// The modules of `id` in order (not `id` itself): each module it
    /// includes, in the order of the includes, goes in front of those
    /// before it, with the modules that one brings that are not there
    /// yet; then those active extensions make it conform to. Computed
    /// once per module and arguments in a walk (`cache`), so that a
    /// diamond of modules costs no more than a tree.
    fn modules_of(
        &self,
        id: ClassId,
        args: &[Type],
        exts: &[ExtensionId],
        bare: bool,
        cache: &mut ModuleCache,
    ) -> Vec<(ClassId, Vec<Type>)> {
        let key = (id, args.to_vec());
        if let Some(found) = cache.get(&key) {
            return found.clone();
        }
        // An include cycle (an error) ends here.
        cache.insert(key.clone(), Vec::new());
        let class = self.class(id);
        let subst = self.class_subst(id, args);
        let mut out: Vec<(ClassId, Vec<Type>)> = Vec::new();
        let has =
            |out: &[(ClassId, Vec<Type>)], m: ClassId| m == id || out.iter().any(|(c, _)| *c == m);
        for inc in &class.includes {
            if let Type::Class(mid, margs) = inc.subst(&subst) {
                if has(&out, mid) {
                    continue;
                }
                let mut brought = vec![(mid, margs.clone())];
                brought.extend(self.modules_of(mid, &margs, exts, bare, cache));
                brought.retain(|(c, _)| !has(&out, *c));
                brought.extend(out);
                out = brought;
            }
        }
        for ext_id in exts {
            let ext = &self.extensions[*ext_id as usize];
            if ext.target != id || !self.bounds_met_in_walk(ext, args, bare) {
                continue;
            }
            let esubst = self.extension_subst(ext, args);
            // (Its includes as a class's own: the last written first, each
            // with what it brings, after the class's own, #523.)
            let mut mine: Vec<(ClassId, Vec<Type>)> = Vec::new();
            for inc in &ext.includes {
                if let Type::Class(mid, margs) = inc.subst(&esubst) {
                    if has(&out, mid) || mine.iter().any(|(c, _)| *c == mid) {
                        continue;
                    }
                    let mut brought = vec![(mid, margs.clone())];
                    brought.extend(self.modules_of(mid, &margs, exts, bare, cache));
                    brought.retain(|(c, _)| !has(&out, *c) && !mine.iter().any(|(k, _)| k == c));
                    brought.extend(mine);
                    mine = brought;
                }
            }
            out.extend(mine);
        }
        cache.insert(key, out.clone());
        out
    }

    /// Whether a walk takes a conditional extension's bounds as met where
    /// it reaches the target at `args`: where they hold
    /// (`extension_bounds_hold`), and in the run-time table's bare walk
    /// (`bare`: `View::Runtime` at no arguments, `runtime_ancestors`, and
    /// the class-side witness order, `class_side_with`) also where the
    /// bare walk assumes them (`bare_walk_assumes`): some value of the
    /// class may be a member, so its row holds the module (#1849, #1838,
    /// decided 2026-12-15). No static view takes it: a bare generic class
    /// as a type stands for every instantiation, so `Type[G]` is no
    /// `Type[M]`, a type parameter bounded by `M` is not inferred as `G`,
    /// and the module's constants are not seen from the class's body; a
    /// subclass is seen as before.
    fn bounds_met_in_walk(&self, ext: &ExtensionInfo, args: &[Type], bare: bool) -> bool {
        self.extension_bounds_hold(ext, args) || (bare && Self::bare_walk_assumes(args))
    }

    /// Where the run-time table's bare walk takes a conditional
    /// extension's bounds as met although they do not hold: the target
    /// reached with no arguments (the bare class, #1849), or with
    /// arguments that mention a type parameter (#1838: every parameter
    /// there is the walked class's own, whose values the bare row
    /// stands for), so a generic subclass of the target, and a generic
    /// enum's variant, are members of the module at run time as the target
    /// is. `bounds_met_in_walk`'s second clause, and what
    /// `reached_by_assumption` asks of a class.
    ///
    /// An approximation that adds members: "mentions a parameter" is not
    /// "some instantiation meets the bound". `AX[T] < AG[Array[T]]` under
    /// `extension AG[T <: Int]` is a member though no `AX` value is: a row
    /// no typed call reaches, `is_a?` against the module refused for every
    /// `AX` subject (more refused), the class-level natives answering true
    /// (#1845). No value is typed by it: the checker's views do not take
    /// it, and a test that could reach the row for a value outside the
    /// bound is refused (`runtime_test_exact`). quarz#1847 makes it exact.
    fn bare_walk_assumes(args: &[Type]) -> bool {
        args.is_empty() || args.iter().any(|t| t.mentions_any_param())
    }

    /// The arguments at which the walk that makes class `c`'s run-time
    /// table (`runtime_ancestors`) meets extension `ext`'s target, and
    /// whether that walk took the extension's bounds as met there
    /// (`bounds_met_in_walk`, as the bare walk judges them). `None` where
    /// the walk does not meet the target (`c` is not below it, or is a
    /// module). `chain` is `runtime_ancestors(c)`, given by the caller
    /// that asks about several extensions of one class.
    fn walk_meets(
        &self,
        ext: &ExtensionInfo,
        chain: &[(ClassId, Vec<Type>)],
    ) -> Option<(Vec<Type>, bool)> {
        let (_, args) = chain.iter().find(|(k, _)| *k == ext.target)?;
        // (Judged as the walk judges, with every extension active,
        // `in_run_time_view`, #1873: an extension's include meeting the
        // bound counts whatever is active where this is asked.)
        let met = self.in_run_time_view(|| self.bounds_met_in_walk(ext, args, true));
        Some((args.clone(), met))
    }

    /// The conditional extensions that apply to class `c` at run time,
    /// sorted: those whose target the walk that makes `c`'s run-time
    /// table (`runtime_ancestors`) met at arguments where it took their
    /// bounds as met (`bounds_met_in_walk`: they hold, or the bare walk
    /// assumes them). Their own methods are the only conditional
    /// extensions' that dispatch for `c` (`RtClass::applied`, read by
    /// `RtWorld::find_override`, #1870); an unconditional extension
    /// applies to every class below its target. The judgement is the
    /// walk's own, at the arguments it reached the target with, so the
    /// table and the candidates cannot disagree; an extension that
    /// includes nothing is judged the same way (its target is in the
    /// chain whether or not it brings a module).
    ///
    /// An approximation where a bounded parameter of the extension stands
    /// at a variant parameter of the target (#1874; the maintainer's
    /// decision of 2026-12-17 for 0.1.0): the bounds are judged at the
    /// arguments the class gives the target (`D`), while a value of the
    /// class may be typed at other arguments variance allows. Exact at an
    /// invariant parameter, and at an `out` one whose bound names no
    /// parameter of the extension (the prelude's `extension
    /// Enumerable[T <: Int]; def sum`: an `A :> D` meets it only if `D`
    /// does). Fewer than exact otherwise: at an `in` parameter the exact
    /// rule makes every class below the target a member (`Nothing` meets
    /// every bound), and at an `out` one with an F-bound (`T <:
    /// Comparable[T]`, the prelude's `max`, `min`, `sort`) a class whose
    /// `D` fails it may meet it at a supertype (`Enumerable[SubK]`,
    /// `SubK < K`, `K` including `Comparable[K]`). Such a class runs, by
    /// dynamic dispatch, the module's or its own method, never the
    /// extension's, which so never gets a receiver outside its bounds; a
    /// call written where the static type meets the bound still chooses
    /// the extension's method statically, so the two can differ (a value
    /// typed `AG[Int]` holding an `AS < AG[Object]` under `abstract class
    /// AG[in T]`). Only the candidates carry it: an `include` in an
    /// extension with bounds is not supported outside the prelude (#1899),
    /// whose one (`extension Array[T <: Comparable[T]]`) is over a class
    /// that cannot be subclassed, so the row stays exact. #1909 makes it exact
    /// (`variant_witness`, plan in the issue).
    pub fn applied_conditional_extensions(&self, c: ClassId) -> Vec<ExtensionId> {
        if self.class(c).kind == ClassKind::Module {
            return Vec::new();
        }
        let chain = self.runtime_ancestors(c);
        (0..self.extensions.len() as ExtensionId)
            .filter(|&e| {
                let info = &self.extensions[e as usize];
                info.is_conditional() && self.walk_meets(info, &chain).is_some_and(|(_, met)| met)
            })
            .collect()
    }

    /// Whether the run-time table makes class `c` a member of what
    /// conditional extension `ext` includes by `bare_walk_assumes` alone:
    /// the extension applies to `c` (`applied_conditional_extensions`'s
    /// judgement, at the arguments the table's walk reaches the target
    /// with) and its bounds do not hold there. The target itself when the
    /// extension is conditional; a generic subclass at its own
    /// parameters; not `AS < AG[String]` (the extension does not apply)
    /// nor `AI < AG[Int]` (every value inside the bounds). The classes
    /// whose declarations #1838's check holds to the extension
    /// (`Declarer::check_conditional_reinclude`).
    pub fn reached_by_assumption(&self, ext: ExtensionId, c: ClassId) -> bool {
        if self.class(c).kind == ClassKind::Module {
            return false;
        }
        let info = &self.extensions[ext as usize];
        // (The bounds judged as the run-time walk judges them, with every
        // extension active, #1873.)
        self.walk_meets(info, &self.runtime_ancestors(c))
            .is_some_and(|(args, met)| {
                met && !self.in_run_time_view(|| self.extension_bounds_hold(info, &args))
            })
    }

    /// Whether a conditional extension (`extension Box[T <: Int]`) applies
    /// to its target with `args`, the arguments the class has at this
    /// point of a walk (a subclass's instantiation of it along the
    /// superclass chain, #516): every bound holds for its argument. With
    /// no arguments (a bare class) it applies only where its bounds hold
    /// at the class's own parameters (`own_args`), as this function
    /// judges them there (for every value of the class: the extension is
    /// not conditional); a conditional one does not (#1849): only the
    /// run-time table's bare walk takes it as met (`bounds_met_in_walk`).
    /// An approximation toward refusing: a bound every value meets but
    /// that does not follow here from the parameter's own bounds
    /// (`class R[T <: Int]` with `extension R[T <: Comparable[T]]`)
    /// counts as conditional, so the bare class is refused as `Type[M]`;
    /// nothing is accepted that the exact rule refuses (#1857).
    ///
    /// A bound against an argument not inferred yet (at any depth, or a
    /// bound naming one) is undecided (#519's decision (i), 2026-11-14):
    /// one that can never hold (`may_be_subtype`) fails; one that still
    /// can is counted as a refusal of a type not yet known
    /// (`refuse_undecided`, said in `undecided_bound`) and does not hold,
    /// so the conformance is refused on the spot, and an overloaded call
    /// that a candidate's conformance would decide is an error at the
    /// call (`Checker::resolve_pretyped`), never another overload. While
    /// such a call is tried again as if the types were known
    /// (`undecided_passes`), it holds where it still can.
    pub fn extension_bounds_hold(&self, ext: &ExtensionInfo, args: &[Type]) -> bool {
        if !ext.is_conditional() {
            return true;
        }
        if args.is_empty() {
            // (The bare class: the bounds asked of its own parameters,
            // which hold where they follow from the class's own bounds,
            // for every value of it.)
            let own = self.own_args(ext.target);
            return !own.is_empty() && self.extension_bounds_hold(ext, &own);
        }
        let subst = self.extension_subst(ext, args);
        ext.type_params.iter().all(|tp| match subst.get(&tp.id) {
            None => true,
            Some(t) => tp.bounds.iter().all(|b| {
                let b = b.subst(&subst);
                if !t.has_vars() && !b.has_vars() {
                    return self.is_subtype(t, &b);
                }
                if !self.may_be_subtype(t, &b) {
                    return false;
                }
                if !self.refuse_undecided() {
                    return true;
                }
                self.undecided_bound_refusals
                    .set(self.undecided_bound_refusals.get() + 1);
                let target = self.type_name(&Type::Class(ext.target, ext.target_args.clone()));
                let said = format!(
                    "`{target}`'s extension applies only where `{} <: {}`, which is not known for `{}` here; write the type argument (as `{}[...]`)",
                    self.type_param_name(tp.id),
                    self.type_name(&b),
                    self.type_name(t),
                    self.class(ext.target).name
                );
                *self.undecided_bound_seen.borrow_mut() = Some(said.clone());
                *self.undecided_bound.borrow_mut() = Some(said);
                false
            }),
        })
    }

    /// Whether `t` can still be a subtype of `b` once their inference
    /// variables are inferred (an argument not inferred yet, at any depth,
    /// or a bound naming one), approximated by two fills: `is_subtype`
    /// with every variable filled with `Nothing`, or with every variable
    /// filled with `Object` (the same fill on both sides). So
    /// `Bx[Array[?]]` may meet `T <: Array[Int]` (`Array` is covariant)
    /// and `Bx[Array[Array[?]]]` never can; a variable in an invariant
    /// position can only if a fill fits. (An approximation in the
    /// accepting direction, used only to tell a bound that can never hold
    /// from one not known yet, which `extension_bounds_hold` refuses, #519.)
    fn may_be_subtype(&self, t: &Type, b: &Type) -> bool {
        if !t.has_vars() && !b.has_vars() {
            return self.is_subtype(t, b);
        }
        let object = Type::class(self.builtin.object);
        self.is_subtype(&t.fill_vars(&Type::Nothing), &b.fill_vars(&Type::Nothing))
            || self.is_subtype(&t.fill_vars(&object), &b.fill_vars(&object))
    }

    /// Whether `m` (its types through `msubst`) takes `o`'s place: it
    /// takes every call `o` takes (`takes_calls_of`) and returns what `o`
    /// returns, `o`'s result through `osubst` (an implementation by type,
    /// its result included: R0's acceptance and witness, the witness
    /// record's, the class side's candidates, #656).
    pub fn takes_place_of(
        &self,
        m: &MethodInfo,
        msubst: &HashMap<TypeParamId, Type>,
        o: &MethodInfo,
        osubst: &HashMap<TypeParamId, Type>,
    ) -> bool {
        self.takes_calls_of(m, msubst, o, osubst)
            && self.is_subtype(&m.ret.subst(msubst), &o.ret.subst(osubst))
    }

    /// The classes of `ancestors(id, ..)`, in the same order, without
    /// their type arguments (for lookups by name).
    /// Whether `m` (its types through `msubst`) takes every call `o` (its
    /// types through `osubst`) takes: as many positional parameters or
    /// more (the others optional, and none but a `*rest` when `o` has a
    /// `**rest`, which would take a keyword a call of `o` passes into it,
    /// #1554), each at least as wide, the block of a
    /// type at least as wide, and every keyword call
    /// (`MethodInfo::keywords_accept`), each keyword at least as wide.
    pub fn takes_calls_of(
        &self,
        m: &MethodInfo,
        msubst: &HashMap<TypeParamId, Type>,
        o: &MethodInfo,
        osubst: &HashMap<TypeParamId, Type>,
    ) -> bool {
        let wider = |t: &Type, u: &Type| {
            let (t, u) = (t.subst(osubst), u.subst(msubst));
            t == u || self.is_subtype(&t, &u)
        };
        let (ps, qs) = (o.positional_params(), m.positional_params());
        let blocks = match (&o.block, &m.block) {
            (Some((_, b)), Some((_, c))) => wider(b, c),
            (None, None) => true,
            _ => false,
        };
        let keyword = |p: &ParamInfo, q: &ParamInfo| {
            p.kind == q.kind
                && (p.kind == ParamKind::KeywordRest
                    || (p.kind == ParamKind::KeywordOnly && p.name == q.name))
        };
        blocks
            && ps.len() <= qs.len()
            && ps
                .iter()
                .zip(&qs)
                .all(|(p, q)| p.kind == q.kind && wider(&p.ty, &q.ty))
            // (A positional parameter it adds has a default, and is not
            // beside the other's `**rest`: a caller may pass it by keyword,
            // which a call of `o` passes into that rest, #1554. A `*rest`
            // added is never passed by keyword.)
            && qs[ps.len()..].iter().all(|q| {
                q.kind == ParamKind::Rest
                    || (q.default.is_some()
                        && !o.params.iter().any(|p| p.kind == ParamKind::KeywordRest))
            })
            && m.keywords_accept(o)
            && o.params
                .iter()
                .filter(|p| matches!(p.kind, ParamKind::KeywordOnly | ParamKind::KeywordRest))
                .all(|p| {
                    m.params
                        .iter()
                        .find(|q| keyword(p, q))
                        .is_none_or(|q| wider(&p.ty, &q.ty))
                })
    }

    /// The overrides a class's include makes: a method of a module the
    /// class includes itself comes before its superclass's methods and
    /// overrides one whose calls it takes, both seen through the class's
    /// ancestors (`Comparable[A]#<` over a `B#<(other: A)`), as
    /// (class, overridden, overriding). The runtime dispatches by it
    /// (`Interp::find_override`) and the checker checks it.
    pub fn include_overrides(&self) -> Vec<(ClassId, MethodId, MethodId)> {
        self.include_overrides_from(0)
    }

    /// `include_overrides`' entries of the classes from `first` on (the
    /// classes after the prelude's, whose own entries a snapshot holds,
    /// #551).
    pub fn include_overrides_from(&self, first: ClassId) -> Vec<(ClassId, MethodId, MethodId)> {
        self.classes[first as usize..]
            .iter()
            .flat_map(|c| self.include_overrides_of(c.id))
            .map(|o| (o.class, o.overridden, o.by))
            .collect()
    }

    /// Whether what the prelude's classes and methods contribute to the
    /// runtime's tables (their rows, their override table entries, their
    /// include overrides and witnesses) is what the prelude alone gives
    /// (#551), the prelude being the world's first `classes` classes,
    /// `methods` methods and `extensions` extensions (by id, not by file:
    /// what is made rather than declared, a cog's root module, has file 0
    /// too): no extension after the prelude's (the program's, a cog's, a
    /// std module's, made or declared) targets a prelude class or module,
    /// and no method after the prelude's has a prelude owner. Those are
    /// the only ways a program reaches the prelude's entries: classes and
    /// modules are not reopened (docs/01), and a program's classes add
    /// entries of their own, keyed by them. Nor does generation give a
    /// prelude class a field (or anything else of its `RtClass` row):
    /// `def_field` and the other generating calls act on a
    /// `Meta::ClassDef`, which is only a `static` statement's `self` (or a
    /// class-end hook's argument), and `Declare::collect_body` makes
    /// statements of a class body outside the prelude only; no value
    /// becomes one otherwise (`check_testable` refuses `as`/`is_a?`
    /// `Meta::ClassDef[...]`), and an extension declares no `static def`
    /// (`check_extension_static`).
    /// Conservative, by design: it answers no for any such extension or
    /// method, even one that changes none of the prelude's entries, never
    /// yes for one that does; a no only costs the computation a yes saves.
    /// The programs it refuses in practice are those on rotor, whose
    /// extensions of prelude types (`<`, `<=`, `>`, `>=` on `Int`,
    /// `Float`, `String`, `Date`, ..., under `using`) change none of the
    /// prelude's share: the snapshot would give them the same tables
    /// (#551's estimate), so an exact rule would accept them. None is
    /// planned: it needs its own soundness argument (which extensions can
    /// reach a prelude row: an `include`, a conformance, an override), for
    /// a saving of about 1% of such a program's `check` (#551).
    pub fn prelude_unchanged(&self, classes: usize, methods: usize, extensions: usize) -> bool {
        let prelude = |c: ClassId| (c as usize) < classes;
        self.extensions[extensions.min(self.extensions.len())..]
            .iter()
            .all(|e| !prelude(e.target))
            && self.methods[methods.min(self.methods.len())..]
                .iter()
                .all(|m| !prelude(m.owner))
    }

    /// `include_overrides` for class `id`, each side with how it is seen
    /// from the class. A module's methods are its own and those of its
    /// always-active (prelude) extensions, which the runtime takes too
    /// (`Interp::find_override`). Asked under the class's declaration view
    /// (`declaration_view`, #606).
    pub fn include_overrides_of(&self, id: ClassId) -> Vec<IncludeOverride> {
        self.include_overrides_in(id, Side::Instance, PairView::RunTime)
    }

    /// The include pairs of class `id` on one side asked in `view`: the
    /// whole walk (the order, its sources, what the superclass brings, the
    /// bounds and signatures) under that view's active set, one
    /// `with_active`.
    pub(crate) fn include_overrides_in(
        &self,
        id: ClassId,
        side: Side,
        view: PairView,
    ) -> Vec<IncludeOverride> {
        self.with_active(self.pair_set(id, view), || {
            self.include_overrides_on(id, side, None)
        })
    }

    /// The active set of `view` for class `id`.
    fn pair_set(&self, id: ClassId, view: PairView) -> Vec<ExtensionId> {
        match view {
            PairView::RunTime => self.extensions.iter().map(|e| e.id).collect(),
            PairView::Declaration => self.declaration_view(id),
        }
    }

    /// The include pairs a declaration check holds class `id` to on one
    /// side: those of both views (`PairView`), each (overridden, by) once,
    /// the declaration view's first (#1873). Both, because the run-time
    /// table is global (a scoped extension anywhere may put a module in
    /// the class's row) while the static order is what a call written
    /// where the class is declared runs: a pair either view makes must
    /// meet the rules. An approximation that accepts more: a call site
    /// whose active set is neither (a `using` of one of two scoped
    /// extensions) has a third static order no pass checks, as main
    /// checked only the declaration view.
    pub(crate) fn include_overrides_checked(
        &self,
        id: ClassId,
        side: Side,
    ) -> Vec<IncludeOverride> {
        let mut out = self.include_overrides_in(id, side, PairView::Declaration);
        for io in self.include_overrides_in(id, side, PairView::RunTime) {
            if !out
                .iter()
                .any(|o| o.overridden == io.overridden && o.by == io.by)
            {
                out.push(io);
            }
        }
        out
    }

    /// The include pairs of class `id` on one side (#732): the methods of
    /// the modules the class includes itself (own includes, or a top-level
    /// unconditional extension's modules, `overriding_modules`; not a
    /// superclass's, which pairs them itself) that take the place of a
    /// method later in the side's order, each with how it is seen from the
    /// class; and a module's abstract method replaced by what implements
    /// it later. One walk for both sides; a side supplies its order, its
    /// method table and its exclusions (`Side`); the candidate set is the
    /// same on both (#733).
    ///
    /// Every test of the side in the body, in one list (nothing else
    /// differs):
    /// - **order:** `own_ancestors` (`View::Override`) on the instance
    ///   side, the dispatch order (`View::Lookup`, #681) on the class side,
    ///   and what the superclass brings (`inherited`) in the same view;
    ///   both sides' early gate `ext_includes` (a class whose only
    ///   includes are an extension's has pairs);
    /// - **table:** `methods` or `singleton_methods` (`table`, and
    ///   `replaced_before`'s side argument);
    /// - **exclusions:** on the class side, a candidate that is an
    ///   extension's, synthesized, or `new` (`excluded`), and a module's
    ///   class method that is an extension's (`mine`); on the instance
    ///   side, the module's always-active (prelude) extensions' methods
    ///   added to its own (`mine`);
    ///
    /// `partial`: where to put the pairs the walk tests that do not hold
    /// with the class's parameters as they are but would for some of
    /// their arguments (`replaces_for_some`, #602).
    fn include_overrides_on(
        &self,
        id: ClassId,
        side: Side,
        mut partial: Option<&mut Vec<PartialReplace>>,
    ) -> Vec<IncludeOverride> {
        let instance = side == Side::Instance;
        let mut out: Vec<IncludeOverride> = Vec::new();
        let c = self.class(id);
        // (Only a class or module with includes of its own, or one an
        // extension's include makes conform, has pairs: what its
        // superclass includes is the superclass's. A module too: its own
        // includes' pairs hold in every class including it, #536; it has
        // no superclass.)
        let ext_includes = self
            .extensions
            .iter()
            .any(|e| e.target == id && !e.includes.is_empty());
        // (Nor one below another unit's class whose extension by its own
        // unit includes modules: those override first here, #1914.)
        let first_here = self.first_overriding_here(id);
        if c.includes.is_empty() && !ext_includes && first_here.is_empty() {
            return out;
        }
        // (What the superclass brings, in the side's view: the instance
        // side's every conformance (`walked_ids`), the class side's
        // dispatch order, #681.)
        let inherited = match &c.superclass {
            Some(Type::Class(sup, _)) if instance => self.walked_ids(*sup),
            Some(Type::Class(sup, sargs)) => self
                .resolution(*sup, sargs, View::Lookup)
                .into_iter()
                .map(|(k, _)| k)
                .collect(),
            _ if c.kind == ClassKind::Module => Vec::new(),
            _ => return out,
        };
        // The side's order, from the class itself: the instance side's
        // `own_ancestors` (`View::Override`, with the conditional
        // extensions' modules, their bound assumed, docs/01 §7); the class
        // side's dispatch order (the top-level unconditional extensions'
        // modules with the own includes, #681).
        let own = self.own_args(id);
        // (The instance side's order is `View::Override`'s walk under the
        // pass's active set, `PairView`: not `own_ancestors`, which pins
        // the run-time view.)
        let order = if instance {
            self.override_resolution(id, &own)
        } else {
            self.resolution(id, &own, View::Lookup)
        };
        // (For `partial`: the extension whose include put each entry of
        // the instance side's order there, `None` for the class's own; the
        // same walk as `own_ancestors`'.)
        let sources: Vec<Option<ExtensionId>> = match (&partial, instance) {
            (Some(_), true) => {
                // (Under the pass's set, as `order`.)
                let walked =
                    self.ordered_sources(id, &own, &self.all_conformance_extensions(), true, false);
                // (The same walk as `order`'s: a misalignment would take
                // another extension's bound.)
                debug_assert!(
                    walked.iter().map(|x| x.0).eq(order.iter().map(|x| x.0)),
                    "ordered_sources lists the order own_ancestors gives"
                );
                walked.into_iter().map(|(_, _, e)| e).collect()
            }
            _ => Vec::new(),
        };
        // The candidate set, the same on both sides (#733): after a
        // module, every later entry outside the module's own ancestry (a
        // superclass, a module included before it, and the modules that
        // come through a superclass).
        let table = |k: ClassId| {
            let kc = self.class(k);
            if instance {
                &kc.methods
            } else {
                &kc.singleton_methods
            }
        };
        let names: rustc_hash::FxHashSet<&str> = order
            .iter()
            .flat_map(|(k, _)| table(*k).keys().map(|n| n.as_str()))
            .collect();
        // (Not one the superclass brings, which pairs there. One that
        // overrides first here, through an extension of another unit's
        // class above (#1914), is not in the superclass's walk, where it is
        // appended: `walked_extensions`.)
        let overriding = self.overriding_modules(id);
        let is_overriding = |k: ClassId| {
            self.class(k).kind == ClassKind::Module
                && !inherited.contains(&k)
                && overriding.contains(&k)
        };
        let candidates = |xpos: usize, x: ClassId| -> Vec<(ClassId, Vec<Type>)> {
            let x_own = self.walked_ids(x);
            order[xpos + 1..]
                .iter()
                .filter(|(k, _)| !x_own.contains(k))
                .cloned()
                .collect()
        };
        // (A candidate the side excludes: on the class side an extension's,
        // a synthesized one or `new`.)
        let excluded = |o: MethodId, s: ClassId| {
            let om = self.method(o);
            om.owner != s
                || (!instance
                    && (om.extension.is_some() || om.synth != Synth::None || om.name == "new"))
        };
        for (xpos, (x, xargs)) in order.iter().enumerate() {
            if !is_overriding(*x) {
                continue;
            }
            // The module's methods of such a name, and on the instance side
            // its always-active (prelude) extensions', each with how its
            // parameters are seen from the class.
            let mut mine: Vec<(MethodId, usize)> = Vec::new();
            let mut substs: Vec<HashMap<TypeParamId, Type>> = Vec::new();
            for (name, ids) in table(*x) {
                if names.contains(name.as_str()) {
                    for &mm in ids {
                        let m = self.method(mm);
                        if m.owner == *x && (instance || m.extension.is_none()) {
                            mine.push((mm, 0));
                        }
                    }
                }
            }
            if !mine.is_empty() {
                substs.push(self.class_subst(*x, xargs));
            }
            if instance {
                for e in self
                    .extensions
                    .iter()
                    .filter(|e| e.target == *x && e.always_active)
                {
                    let before = mine.len();
                    for (name, ids) in &e.methods {
                        if names.contains(name.as_str()) {
                            mine.extend(ids.iter().map(|mm| (*mm, substs.len())));
                        }
                    }
                    if mine.len() > before {
                        let mut esubst = HashMap::default();
                        for (ta, xa) in e.target_args.iter().zip(xargs) {
                            if let Type::Param(p) = ta {
                                esubst.insert(*p, xa.clone());
                            }
                        }
                        substs.push(esubst);
                    }
                }
            }
            if mine.is_empty() {
                continue;
            }
            let later = candidates(xpos, *x);
            for (mm, at) in mine {
                let msubst = &substs[at];
                let m = self.method(mm);
                // (A constructor's chain is no override: `initialize` and
                // `deinitialize` are the class's, run by `new` and `super`.)
                if m.is_abstract
                    || (!m.singleton && matches!(m.name.as_str(), "initialize" | "deinitialize"))
                {
                    continue;
                }
                for (s, sargs) in &later {
                    let Some(os) = table(*s).get(&m.name) else {
                        continue;
                    };
                    let base = self.class_subst(*s, sargs);
                    for &o in os {
                        let om = self.method(o);
                        if excluded(o, *s) {
                            continue;
                        }
                        // (Their type parameters as the overriding one's,
                        // in order, where they are as many; with another
                        // number of them, compared as they are, as the
                        // class's own methods' pairs are
                        // (`override_substs`, #1445).)
                        let mut ssubst = base.clone();
                        if om.type_params.len() == m.type_params.len() {
                            for (p, q) in om.type_params.iter().zip(&m.type_params) {
                                ssubst.insert(p.id, Type::Param(q.id));
                            }
                        }
                        // (Not when something before the module in the
                        // order, the class's own method first, replaces
                        // `o`: that runs.)
                        let replaces = self.replaces_seen(mm, msubst, o, &ssubst);
                        if !replaces {
                            if let Some(sink) = partial.as_deref_mut() {
                                if !out.iter().any(|e| e.overridden == o)
                                    && !self.replaced_before(&order[..xpos], o, !instance)
                                {
                                    let ext = sources.get(xpos).copied().flatten();
                                    if let Some(p) =
                                        self.unpaired_fault(id, mm, msubst, o, &ssubst, *x, ext)
                                    {
                                        sink.push(p);
                                    }
                                }
                            }
                        }
                        if replaces
                            && !out.iter().any(|e| e.overridden == o)
                            && !self.replaced_before(&order[..xpos], o, !instance)
                        {
                            out.push(IncludeOverride {
                                class: id,
                                overridden: o,
                                overridden_subst: ssubst,
                                by: mm,
                                by_subst: msubst.clone(),
                                module: *x,
                            });
                        }
                    }
                }
            }
        }
        // A module's abstract method is replaced by what implements it
        // later in the side's order (a superclass's, or a module's
        // included before it): the first that takes its calls (#536; the
        // runtime passes the abstract one over).
        // (Any module the class includes itself, whether it may override
        // or not: its abstract method is the class's to implement.)
        for (xpos, (x, xargs)) in order.iter().enumerate() {
            if self.class(*x).kind != ClassKind::Module || inherited.contains(x) {
                continue;
            }
            let asubst = self.class_subst(*x, xargs);
            let later = candidates(xpos, *x);
            for ids in table(*x).values() {
                for &am in ids {
                    let a = self.method(am);
                    // (Not when something before the module, the class's
                    // own method, implements it: that runs, and pairs with
                    // it as an override.)
                    if a.owner != *x
                        || !a.is_abstract
                        || out.iter().any(|e| e.overridden == am)
                        || self.replaced_before(&order[..xpos], am, !instance)
                    {
                        continue;
                    }
                    'later: for (s, sargs) in &later {
                        let Some(os) = table(*s).get(&a.name) else {
                            continue;
                        };
                        for &o in os {
                            let om = self.method(o);
                            if om.owner != *s || om.is_abstract {
                                continue;
                            }
                            // (In order where as many, as above, #1445.)
                            let mut ssubst = self.class_subst(*s, sargs);
                            if om.type_params.len() == a.type_params.len() {
                                for (p, q) in om.type_params.iter().zip(&a.type_params) {
                                    ssubst.insert(p.id, Type::Param(q.id));
                                }
                            }
                            if self.replaces_seen(o, &ssubst, am, &asubst) {
                                out.push(IncludeOverride {
                                    class: id,
                                    overridden: am,
                                    overridden_subst: asubst.clone(),
                                    by: o,
                                    by_subst: ssubst,
                                    module: *x,
                                });
                                break 'later;
                            }
                        }
                    }
                }
            }
        }
        out
    }

    /// The overrides a class's includes make on its class side: a module's
    /// class method comes after the class's own class methods and before
    /// its superclass's (docs/01 §6), and overrides a superclass's class
    /// method whose calls it takes, both seen through the class's
    /// ancestors, as (class, overridden, overriding). The runtime
    /// dispatches by it (`Interp::class_method_override`) and the checker
    /// checks it.
    pub fn class_include_overrides(&self) -> Vec<(ClassId, MethodId, MethodId)> {
        self.classes
            .iter()
            .flat_map(|c| self.class_include_overrides_of(c.id))
            .map(|o| (o.class, o.overridden, o.by))
            .collect()
    }

    /// `class_include_overrides` for class `id`, each side with how it is
    /// seen from the class (`module` is the included module, or the one it
    /// includes, that declares `by`). Asked under the class's declaration
    /// view (`declaration_view`, #606).
    pub fn class_include_overrides_of(&self, id: ClassId) -> Vec<IncludeOverride> {
        self.include_overrides_in(id, Side::Class, PairView::RunTime)
    }

    /// `class_is_a` in the run-time view (`View::Runtime`: every
    /// extension's conformance, whichever are active): for the lowering,
    /// which must not depend on where it runs (#554, #536 step 2).
    pub fn class_is_a_at_run_time(&self, sub_id: ClassId, sup_id: ClassId) -> bool {
        sub_id == sup_id
            || sup_id == self.builtin.object
            || self.with_resolution(sub_id, &[], View::Runtime, |r| {
                r.ids().any(|id| id == sup_id)
            })
    }

    /// `class_is_a` in the declared view (`View::Declared`): what `sub`'s
    /// own declarations make it, without any extension. #1418's decision 2
    /// of 2026-12-08 (a range bound typed by a type parameter whose bounds
    /// admit `nil` only through an extension is accepted) asks for this,
    /// which neither other view answers: `View::Static` counts an active
    /// top-level extension, `View::Runtime` every one. Its one reader is
    /// the range-bound walk (`param_may_hold`).
    pub fn class_is_a_declared(&self, sub_id: ClassId, sup_id: ClassId) -> bool {
        sub_id == sup_id
            || sup_id == self.builtin.object
            || self.with_resolution(sub_id, &[], View::Declared, |r| {
                r.ids().any(|id| id == sup_id)
            })
    }

    /// `ancestor_ids` in the run-time view (`class_is_a_at_run_time`).
    pub fn ancestor_ids_at_run_time(&self, id: ClassId) -> Vec<ClassId> {
        self.resolution(id, &[], View::Runtime)
            .into_iter()
            .map(|(c, _)| c)
            .collect()
    }

    pub fn ancestor_ids(&self, id: ClassId) -> Vec<ClassId> {
        self.ancestors(id, &[])
            .into_iter()
            .map(|(c, _)| c)
            .collect()
    }

    /// `b`'s own type parameters renamed onto `a`'s, in order (the
    /// methods have as many): the map `same_signature` compares `b`'s
    /// types through, and `hides` judges `b`'s calls through.
    pub fn method_type_param_rename(
        &self,
        a: &MethodInfo,
        b: &MethodInfo,
    ) -> HashMap<TypeParamId, Type> {
        b.type_params
            .iter()
            .zip(&a.type_params)
            .map(|(q, p)| (q.id, Type::Param(p.id)))
            .collect()
    }

    /// Whether `h`, found first for a call by name (a method of `self`, a
    /// cog's function), hides `g`, a function of the same name found after
    /// it (#1653, decided (a) and (A)): of the same signature (`same_signature`),
    /// and taking every call `g` takes, so that hiding `g` refuses no call
    /// it would have answered. The override path's composition, nothing
    /// computed here, as `constructor_fault`'s: `takes_calls_of` (the
    /// keywords `g` may be called without are optional in `h` too), then
    /// `override_fault_in` (a positional parameter's name, by which a call
    /// may pass it, and its default kept; own type parameters' bounds no
    /// narrower; parameter and block types at least as wide; a block
    /// optional where `g`'s is), then `keeps_yielded_block`; `g`'s types
    /// seen through `method_type_param_rename`. Its `Result` fault, the
    /// last it checks, does not count (#1653, decided (A)): a signature is
    /// the parameters, whatever the result types (docs/01 §3, "A method is
    /// defined once"), and a result says nothing of which calls `h` takes.
    /// A pair of one signature that is no hiding leaves both candidates.
    pub fn hides(&self, h: &MethodInfo, g: &MethodInfo) -> bool {
        if !self.same_signature(h, g) {
            return false;
        }
        let rename = self.method_type_param_rename(h, g);
        let none = HashMap::default();
        self.takes_calls_of(h, &none, g, &rename)
            && self
                .override_fault_in(h, g, &rename, &none)
                .is_none_or(|f| matches!(f, OverrideFault::Result { .. }))
            && !self.keeps_yielded_block(h, g)
    }

    /// Whether two methods have the same signature: parameters (kinds
    /// and types) and block, their own type parameters renamed in order.
    pub fn same_signature(&self, a: &MethodInfo, b: &MethodInfo) -> bool {
        if a.type_params.len() != b.type_params.len() {
            return false;
        }
        let rename = self.method_type_param_rename(a, b);
        let same = |t: &Type, u: &Type| self.same_type(t, &u.subst(&rename));
        a.type_params.iter().zip(&b.type_params).all(|(p, q)| {
            p.bounds.len() == q.bounds.len()
                && p.bounds.iter().zip(&q.bounds).all(|(x, y)| same(x, y))
        }) && match (&a.block, &b.block) {
            (Some((_, t)), Some((_, u))) => same(t, u),
            (None, None) => true,
            _ => false,
        } && a.block_optional == b.block_optional
            && a.params.len() == b.params.len()
            && {
                // A call binds keyword-only parameters by name, so their
                // names tell overloads apart and their order does not
                // (#1632): those compared as a set by name (one way, with
                // the counts: a method's keyword names are distinct), the
                // others in order.
                let kw = |p: &&ParamInfo| p.kind == ParamKind::KeywordOnly;
                let (ka, kb) = (a.params.iter().filter(kw), b.params.iter().filter(kw));
                a.params
                    .iter()
                    .filter(|p| !kw(p))
                    .zip(b.params.iter().filter(|q| !kw(q)))
                    .all(|(p, q)| p.kind == q.kind && same(&p.ty, &q.ty))
                    && ka.clone().count() == kb.clone().count()
                    && ka
                        .into_iter()
                        .all(|p| kb.clone().any(|q| q.name == p.name && same(&p.ty, &q.ty)))
            }
    }

    /// Whether a call of `mid` with an implicit receiver passes no `self`
    /// of the caller: a built-in `Kernel` function, a function an
    /// `extension Kernel` gives (`kernel_extension_function`, called on
    /// the `Kernel` module), or a top-level `def`, a function, which has no
    /// `self` (docs/01 §2).
    pub fn takes_no_self(&self, mid: MethodId) -> bool {
        let m = self.method(mid);
        (m.is_native && m.owner == self.builtin.kernel)
            || self.kernel_extension_function(mid)
            || self.class(m.owner).kind == ClassKind::Main
    }

    /// Whether `mid` is a function an `extension Kernel` gives (its
    /// `def self.name`), which a bare call finds where the extension is
    /// active (#885) and which runs with the `Kernel` module as its `self`,
    /// as `Kernel.name` does.
    pub fn kernel_extension_function(&self, mid: MethodId) -> bool {
        let m = self.method(mid);
        m.singleton && m.extension.is_some() && m.owner == self.builtin.kernel
    }

    /// The pseudo-class of `file`'s top-level methods.
    pub fn file_main(&self, file: u32) -> Option<ClassId> {
        self.file_mains.get(file as usize).copied().flatten()
    }

    /// The extensions of `class`'s `using`s (in its body; for a file's
    /// main pseudo-class, at the top level) in effect at `pos` in `file`:
    /// those written before it, a `using` being in effect from its
    /// statement to the end of the body (docs/01 §7). (Code of another
    /// file, a generated method's body, has them all.)
    fn usings_at(&self, class: ClassId, file: u32, pos: u32) -> Vec<ExtensionId> {
        let c = self.class(class);
        c.usings
            .iter()
            .filter(|(at, _)| c.file != file || *at < pos)
            .map(|(_, e)| *e)
            .collect()
    }

    /// The extensions active in code written at `pos` in `file`, in the
    /// body of `lexical` (a class or module; `None`: the top level): the
    /// `using`s before `pos` there, in the namespaces it is nested in and
    /// at the file's top level, its group's top-level extensions, and the
    /// extensions the modules it is in declare (`own_extensions`).
    pub fn extensions_active_at(
        &self,
        lexical: Option<ClassId>,
        file: u32,
        pos: u32,
    ) -> Vec<ExtensionId> {
        let mut active = Vec::new();
        let mut ns = lexical;
        while let Some(n) = ns {
            active.extend(self.usings_at(n, file, pos));
            ns = self.class(n).lexical;
        }
        active.extend(self.file_extensions(file, pos));
        active.extend(self.own_extensions(lexical));
        let mut seen = rustc_hash::FxHashSet::default();
        active.retain(|e| seen.insert(*e));
        active
    }

    /// The extensions a module declares are in effect inside its body
    /// (so they see each other for calls; two of one class reach each
    /// other, so a `super` in one taking the other's method is an error,
    /// #585): those of `class` and of the modules it is nested in.
    fn own_extensions(&self, class: Option<ClassId>) -> Vec<ExtensionId> {
        let mut out = Vec::new();
        let mut ns = class;
        while let Some(n) = ns {
            let c = self.class(n);
            out.extend(c.extensions.iter().copied());
            ns = c.lexical;
        }
        out
    }

    /// The extensions active at `pos` in `file` from its top level: its
    /// `using`s before `pos`, and its group's top-level extensions.
    pub fn file_extensions(&self, file: u32, pos: u32) -> Vec<ExtensionId> {
        let mut active = self
            .file_main(file)
            .map(|fm| self.usings_at(fm, file, pos))
            .unwrap_or_default();
        for e in self.group_extensions(file) {
            if !active.contains(&e) {
                active.push(e);
            }
        }
        active
    }

    /// The relation "extension `a` reaches `b`" over the extensions of
    /// `target` (#585): `b` is active where `a` is declared
    /// (`extensions_active_at`, a method-level `using` taking no part), so
    /// a `super` in `a`'s methods may take one of `b`'s. Each extension with
    /// those it reaches; one `extensions_active_at` per extension.
    pub fn reach_graph(&self, target: ClassId) -> Vec<(ExtensionId, Vec<ExtensionId>)> {
        let exts: Vec<ExtensionId> = self
            .extensions
            .iter()
            .filter(|e| e.target == target)
            .map(|e| e.id)
            .collect();
        exts.iter()
            .map(|&a| {
                let ea = &self.extensions[a as usize];
                let active: rustc_hash::FxHashSet<ExtensionId> = self
                    .extensions_active_at(ea.module, ea.file, ea.span.start)
                    .into_iter()
                    .collect();
                let reached = exts
                    .iter()
                    .copied()
                    .filter(|b| *b != a && active.contains(b))
                    .collect();
                (a, reached)
            })
            .collect()
    }

    /// The cycles of `graph` (`reach_graph`): each extension with its
    /// component, the extensions it reaches and that reach it back, directly
    /// or through others, itself included: no order between them (#585).
    /// Kosaraju's two passes, linear in the graph.
    pub fn reach_components(
        graph: &[(ExtensionId, Vec<ExtensionId>)],
    ) -> HashMap<ExtensionId, usize> {
        let index: HashMap<ExtensionId, usize> = graph
            .iter()
            .enumerate()
            .map(|(i, (k, _))| (*k, i))
            .collect();
        let n = graph.len();
        let fwd: Vec<Vec<usize>> = graph
            .iter()
            .map(|(_, next)| next.iter().filter_map(|y| index.get(y).copied()).collect())
            .collect();
        let mut rev: Vec<Vec<usize>> = vec![Vec::new(); n];
        for (i, next) in fwd.iter().enumerate() {
            for &j in next {
                rev[j].push(i);
            }
        }
        // (Finish order of a depth-first walk, iterative.)
        let mut done = vec![false; n];
        let mut order = Vec::with_capacity(n);
        for start in 0..n {
            if done[start] {
                continue;
            }
            done[start] = true;
            let mut stack = vec![(start, 0)];
            while let Some((v, i)) = stack.pop() {
                if i < fwd[v].len() {
                    stack.push((v, i + 1));
                    let w = fwd[v][i];
                    if !done[w] {
                        done[w] = true;
                        stack.push((w, 0));
                    }
                } else {
                    order.push(v);
                }
            }
        }
        // (The reversed graph, in reverse finish order: one component each.)
        let mut comp = vec![usize::MAX; n];
        let mut count = 0;
        for &start in order.iter().rev() {
            if comp[start] != usize::MAX {
                continue;
            }
            comp[start] = count;
            let mut stack = vec![start];
            while let Some(v) = stack.pop() {
                for &w in &rev[v] {
                    if comp[w] == usize::MAX {
                        comp[w] = count;
                        stack.push(w);
                    }
                }
            }
            count += 1;
        }
        graph
            .iter()
            .enumerate()
            .map(|(i, (k, _))| (*k, comp[i]))
            .collect()
    }

    /// The extensions active throughout `file`: those declared at the top
    /// level of its group's files, and of the standard library modules
    /// its group requires or names (`group_std_modules`, #936), as the
    /// prelude's are everywhere (`always_active`).
    pub fn group_extensions(&self, file: u32) -> Vec<ExtensionId> {
        let Some(group) = self.file_groups.get(&file) else {
            return Vec::new();
        };
        {
            let mut memo = self.group_ext_memo.borrow_mut();
            let state = (
                self.std_use_version,
                self.file_groups.len(),
                self.extensions.len(),
            );
            if (memo.0, memo.1, memo.2) != state {
                *memo = (state.0, state.1, state.2, HashMap::default());
            }
            if let Some(found) = memo.3.get(group) {
                let found = found.clone();
                drop(memo);
                if cfg!(debug_assertions) && self.group_memo_unchecked(*group, 1) {
                    assert_eq!(
                        found,
                        self.group_extensions_of(group, file),
                        "internal error: `group_ext_memo` is stale for {group:?}: a writer of `file_std`, `std_module_files`, `file_groups`, `extensions` or an extension's `group` did not bump `std_use_version`"
                    );
                }
                return found;
            }
        }
        let out = self.group_extensions_of(group, file);
        self.group_ext_memo
            .borrow_mut()
            .3
            .insert(*group, out.clone());
        out
    }

    /// `group_extensions`, made.
    fn group_extensions_of(&self, group: &UnitGroup, file: u32) -> Vec<ExtensionId> {
        let std: Vec<UnitGroup> = self
            .group_std_modules(file)
            .iter()
            .filter_map(|m| self.std_module_files.get(m))
            .map(|f| UnitGroup::Std(*f))
            .filter(|g| g != group)
            .collect();
        self.extensions
            .iter()
            .filter(|e| {
                e.group
                    .as_ref()
                    .is_some_and(|g| g == group || std.contains(g))
            })
            .map(|e| e.id)
            .collect()
    }

    /// (Debug builds.) Whether memo `which` (0: `group_std_memo`, 1:
    /// `group_ext_memo`) has not been checked for `group` in its current
    /// state since the method being checked began (`guard_new_method`,
    /// which re-arms it as it does the ancestors memo's guard); marks it
    /// checked.
    fn group_memo_unchecked(&self, group: UnitGroup, which: u8) -> bool {
        let state = (
            self.std_use_version,
            self.file_groups.len(),
            self.extensions.len(),
        );
        let mut checked = self.group_memo_checked.borrow_mut();
        if checked.0 != state {
            *checked = (state, HashSet::default());
        }
        checked.1.insert((group, which))
    }

    /// The standard library module whose top-level extension `e` is, by
    /// name.
    pub fn std_module_of_extension(&self, e: ExtensionId) -> Option<&str> {
        let Some(UnitGroup::Std(file)) = self.extensions[e as usize].group else {
            return None;
        };
        self.std_module_files
            .iter()
            .find(|(_, f)| **f == file)
            .map(|(m, _)| m.as_str())
    }

    /// Whether method `mid` is a function a standard library module's
    /// top-level `extension Kernel` gives: one of the built-ins' kind,
    /// hidden by a function of the program that `hides` it, not
    /// ambiguous beside one (#936).
    pub fn std_kernel_function(&self, mid: MethodId) -> bool {
        self.kernel_extension_function(mid)
            && self.method(mid).extension.is_some_and(|e| {
                matches!(self.extensions[e as usize].group, Some(UnitGroup::Std(_)))
            })
    }

    /// The standard library modules whose top-level extensions are active
    /// in `file`'s group: those one of its files `require`s, or names
    /// without declaring one of their names (`load::std_named`, the rule
    /// that loads a module without `require`), loaded; not those of a
    /// module they require in turn. A cog's, an application's, a script's
    /// and a standard module's own (#936). Sorted.
    pub fn group_std_modules(&self, file: u32) -> Vec<String> {
        let Some(group) = self.file_groups.get(&file) else {
            return Vec::new();
        };
        {
            let mut memo = self.group_std_memo.borrow_mut();
            let state = (self.std_use_version, self.file_groups.len());
            if (memo.0, memo.1) != state {
                *memo = (state.0, state.1, HashMap::default());
            }
            if let Some(found) = memo.2.get(group) {
                let found = found.clone();
                drop(memo);
                // (Debug builds: made again once per group and state, and
                // compared, so that a writer that forgets to bump
                // `std_use_version` shows, not a stale set.)
                if cfg!(debug_assertions) && self.group_memo_unchecked(*group, 0) {
                    assert_eq!(
                        found,
                        self.group_std_modules_of(group),
                        "internal error: `group_std_memo` is stale for {group:?}: a writer of `file_std`, `std_module_files` or `file_groups` did not bump `std_use_version`"
                    );
                }
                return found;
            }
        }
        let out = self.group_std_modules_of(group);
        self.group_std_memo
            .borrow_mut()
            .2
            .insert(*group, out.clone());
        out
    }

    /// `group_std_modules`, made.
    fn group_std_modules_of(&self, group: &UnitGroup) -> Vec<String> {
        let files: Vec<&FileStd> = self
            .file_groups
            .iter()
            .filter(|(_, g)| *g == group)
            .filter_map(|(f, _)| self.file_std.get(f))
            .collect();
        let scans: Vec<(Vec<&'static str>, Vec<&'static str>)> = files
            .iter()
            .map(|f| {
                let known = |names: &[String]| -> Vec<&'static str> {
                    crate::load::STD_MODULES
                        .iter()
                        .map(|(m, _)| *m)
                        .filter(|m| names.iter().any(|n| n == m))
                        .collect()
                };
                (known(&f.mentioned), known(&f.declared))
            })
            .collect();
        let mut out: Vec<String> = crate::load::std_named(scans.iter())
            .into_iter()
            .map(String::from)
            .chain(files.iter().flat_map(|f| f.required.iter().cloned()))
            .filter(|m| self.std_module_files.contains_key(m))
            .collect();
        out.sort();
        out.dedup();
        out
    }

    /// `f` asked in the run-time view: with every extension active,
    /// whatever is active where it is asked (#1873, decided 2026-12-16).
    /// The run-time tables (`View::Runtime`'s membership, `View::Override`'s
    /// order) and the declaration checks that speak for them judge a
    /// conditional extension's bounds here, so that a bound met through
    /// another extension's include (a scoped one's too) is met for the
    /// table whoever asks first: the lowering after a cold check, a warm
    /// run, an application lowering a library's class. The checks that
    /// type a call where it is written stay in the static view
    /// (`credit_conditional`, a call's requirement on a bare class).
    pub fn in_run_time_view<R>(&self, f: impl FnOnce() -> R) -> R {
        self.with_active(self.extensions.iter().map(|e| e.id).collect(), f)
    }

    /// `f` evaluated with `set` as the active extensions (`active_extensions`),
    /// the previous set restored after: a relation asked under a given view
    /// (a class's declaration view, `group_extensions`, #606).
    pub fn with_active<R>(&self, set: Vec<ExtensionId>, f: impl FnOnce() -> R) -> R {
        let saved = self.active_extensions.replace(set);
        let r = f();
        self.active_extensions.replace(saved);
        r
    }

    pub fn active_extension_ids(&self) -> Vec<ExtensionId> {
        let mut ids: Vec<ExtensionId> = self
            .extensions
            .iter()
            .filter(|e| e.always_active)
            .map(|e| e.id)
            .collect();
        for id in self.active_extensions.borrow().iter() {
            if !ids.contains(id) {
                ids.push(*id);
            }
        }
        ids
    }

    /// Map an extension's type parameters to the receiver's type arguments
    /// (`extension Array[T <: X]` applied to `Array[Int]` gives `T := Int`).
    pub fn extension_subst(
        &self,
        ext: &ExtensionInfo,
        args: &[Type],
    ) -> HashMap<TypeParamId, Type> {
        let mut map = HashMap::default();
        for (targ, arg) in ext.target_args.iter().zip(args.iter()) {
            if let Type::Param(pid) = targ {
                map.insert(*pid, arg.clone());
            }
        }
        map
    }

    /// Superclass chain for singleton method lookup (class methods are
    /// inherited; modules do not inherit).
    pub fn superclass_chain(&self, id: ClassId) -> Vec<ClassId> {
        let mut out = vec![id];
        let mut cur = id;
        while let Some(Type::Class(sid, _)) = &self.class(cur).superclass {
            if out.contains(sid) {
                break;
            }
            out.push(*sid);
            cur = *sid;
        }
        out
    }

    /// Whether a field of type `t` without a default may be left unassigned
    /// (nil): its type admits `nil` (`Object` does). A type parameter's
    /// never does, whatever its bounds (upper ones: `G[T <: Object?]` may
    /// be a `G[Int]`); `T?` does.
    pub fn field_may_stay_nil(&self, t: &Type) -> bool {
        match t {
            Type::Class(c, _) => *c == self.builtin.nil || *c == self.builtin.object,
            Type::Union(ms) => ms
                .iter()
                .any(|m| matches!(m, Type::Class(c, _) if *c == self.builtin.nil)),
            _ => false,
        }
    }

    /// Whether a class has fields that an `initialize` must assign (docs/01
    /// §3): every field of a data type or a variant; otherwise one without
    /// a default whose type does not admit `nil` (a type parameter's may
    /// not), its own or (`inherited`) its superclasses' too. Which
    /// `initialize` may make it goes by this, in the checker and at run
    /// time.
    pub fn has_fields_to_assign(&self, id: ClassId, inherited: bool) -> bool {
        if matches!(self.class(id).kind, ClassKind::Data | ClassKind::Variant) {
            return true;
        }
        let needs = |f: &FieldInfo| !f.has_default() && !self.field_may_stay_nil(&f.ty);
        if inherited {
            self.all_fields(id).iter().any(|(f, _)| needs(f))
        } else {
            self.class(id).fields.iter().any(needs)
        }
    }

    /// Fields of a class including inherited ones, superclass fields first.
    pub fn all_fields(&self, id: ClassId) -> Vec<(FieldInfo, HashMap<TypeParamId, Type>)> {
        let mut chain = self.superclass_chain(id);
        chain.reverse();
        let mut out = Vec::new();
        let mut subst: HashMap<TypeParamId, Type> = HashMap::default();
        // Walk from the root down, composing substitutions.
        let mut substs: Vec<HashMap<TypeParamId, Type>> = Vec::new();
        {
            // Compute, for each class in the chain (from `id` upward), the
            // substitution of its params in terms of `id`'s params.
            let mut cur = id;
            let mut cur_subst: HashMap<TypeParamId, Type> = HashMap::default();
            let mut per_class = vec![(cur, cur_subst.clone())];
            while let Some(sup) = &self.class(cur).superclass {
                if let Type::Class(sid, sargs) = sup.subst(&cur_subst) {
                    cur_subst = self.class_subst(sid, &sargs);
                    per_class.push((sid, cur_subst.clone()));
                    cur = sid;
                } else {
                    break;
                }
            }
            per_class.reverse();
            for (_, s) in per_class {
                substs.push(s);
            }
        }
        for (i, cid) in chain.iter().enumerate() {
            if let Some(s) = substs.get(i) {
                subst = s.clone();
            }
            for f in &self.class(*cid).fields {
                out.push((f.clone(), subst.clone()));
            }
        }
        out
    }

    /// The field initializers of class `id` (#890, docs/14 §5), its own,
    /// in declaration order: each method with the field it initializes,
    /// which every generated `initialize` of the class runs at its end.
    pub fn field_initializers(&self, id: ClassId) -> Vec<(MethodId, &str)> {
        let mut out: Vec<(MethodId, &str)> = self
            .class(id)
            .methods
            .values()
            .flatten()
            .filter_map(|&m| {
                let f = self.method(m).generated.as_ref()?.initializes.as_deref()?;
                Some((m, f))
            })
            .collect();
        out.sort_by_key(|(m, _)| *m);
        out
    }

    /// The procedure type of a `Quoted[P]` block parameter's type (docs/14
    /// §6): `P`, what its block literal is checked as; `None` for any
    /// other type.
    pub fn quoted_procedure<'t>(&self, t: &'t Type) -> Option<&'t Type> {
        match t {
            Type::Class(c, args) if *c == self.builtin.quoted && args.len() == 1 => Some(&args[0]),
            _ => None,
        }
    }

    pub fn field_index(&self, id: ClassId, name: &str) -> Option<usize> {
        self.all_fields(id).iter().position(|(f, _)| f.name == name)
    }

    pub fn find_field(
        &self,
        id: ClassId,
        name: &str,
    ) -> Option<(FieldInfo, HashMap<TypeParamId, Type>)> {
        self.all_fields(id)
            .into_iter()
            .find(|(f, _)| f.name == name)
    }

    // ----- subtyping ---------------------------------------------------------

    /// Whether `a[aargs]`, a `data` type, enum or variant, is Shareable by
    /// its fields (`class_shareable`, computed when declarations end:
    /// `ensure_shareable_known`) and its arguments.
    pub fn derived_shareable(&self, a: ClassId, aargs: &[Type]) -> bool {
        let class = self.class(a);
        matches!(
            class.kind,
            ClassKind::Data | ClassKind::Enum | ClassKind::Variant
        ) && class.shareable == Some(true)
            && (aargs.is_empty() || self.data_fields_shareable(a, aargs))
    }

    /// Whether a value of `t`, a field's type, is Shareable, as
    /// `is_shareable` says but from what is decided already (for
    /// subtyping): a `shareable` procedure type, a class value, a union
    /// or tuple of such, or a `Shareable` (a type parameter by its
    /// bounds).
    fn holds_shareable(&self, t: &Type) -> bool {
        match t {
            Type::Nothing | Type::Void | Type::ClassObject(..) | Type::TypeOf(_) => true,
            Type::Proc(_, _, _, shareable, _) => *shareable,
            Type::Union(ms) | Type::Tuple(ms) => ms.iter().all(|m| self.holds_shareable(m)),
            _ => self.is_subtype(t, &Type::class(self.builtin.shareable)),
        }
    }

    /// Whether the fields of `data` type, enum or variant `id`, with its
    /// type arguments `args` put in, are all `Shareable` (docs/03 §5): a
    /// `T` only inside a `shareable` procedure type, or a `Type[T]`, makes
    /// any argument fit. An instance met again while it is judged (a
    /// recursive type) counts as Shareable: its fields decide.
    pub fn data_fields_shareable(&self, id: ClassId, args: &[Type]) -> bool {
        let key = Type::Class(id, args.to_vec());
        if let Some(&known) = self.shareable_seen_known.borrow().get(&key) {
            return known;
        }
        let hit = self
            .shareable_instances_seen
            .borrow()
            .iter()
            .position(|t| *t == key);
        if let Some(at) = hit {
            self.shareable_seen_floor
                .set(self.shareable_seen_floor.get().min(at));
            // (`context_reads` 4.)
            self.context_reads.set(self.context_reads.get() + 1);
            return true;
        }
        // The class again with other arguments: by its arguments, as
        // `instance_shareable` does.
        if self
            .shareable_instances_seen
            .borrow()
            .iter()
            .any(|t| matches!(t, Type::Class(c, _) if *c == id))
        {
            // (`context_reads` 4.)
            self.context_reads.set(self.context_reads.get() + 1);
            let shareable = Type::class(self.builtin.shareable);
            return args.iter().all(|a| {
                if a.has_vars() {
                    !self.refuse_undecided()
                } else {
                    self.is_subtype(a, &shareable)
                }
            });
        }
        let at = self.shareable_instances_seen.borrow().len();
        self.shareable_instances_seen.borrow_mut().push(key.clone());
        let floor = self.shareable_seen_floor.replace(usize::MAX);
        let class = self.class(id);
        let mut by_args = self.class_subst(id, args);
        if let Some(e) = class.variant_of {
            by_args.extend(self.class_subst(e, args));
        }
        let fits = |t: &Type| {
            if t.has_vars() {
                !self.refuse_undecided()
            } else {
                self.holds_shareable(t)
            }
        };
        let mut ok = self
            .all_fields(id)
            .into_iter()
            .all(|(f, subst)| fits(&f.ty.subst(&subst).subst(&by_args)));
        if ok && class.kind == ClassKind::Enum {
            ok = class
                .variants
                .clone()
                .into_iter()
                .all(|v| self.data_fields_shareable(v, args));
        }
        self.shareable_instances_seen.borrow_mut().pop();
        // Definite unless it leaned on an instance further out (a negative
        // always is), and not for undecided arguments or ones mentioning
        // a type parameter (`Self`: the class asking).
        let leaned = self.shareable_seen_floor.get();
        if (!ok || leaned >= at) && !args.iter().any(|a| a.has_vars() || a.mentions_any_param()) {
            self.shareable_seen_known.borrow_mut().insert(key, ok);
        }
        self.shareable_seen_floor.set(floor.min(leaned));
        ok
    }

    /// Compute `class_shareable` for the `data` types and enums, which
    /// `derived_shareable` reads.
    pub fn ensure_shareable_known(&mut self, ids: &[ClassId]) {
        for &id in ids {
            if matches!(
                self.class(id).kind,
                ClassKind::Data | ClassKind::Enum | ClassKind::Variant
            ) {
                self.class_shareable(id);
            }
        }
    }

    /// `sub <: sup` for types without unresolved inference variables (a
    /// `Var` is only a subtype of itself).
    /// Whether `a[aargs]` seen as `b` keeps `b`'s Shareable promise: a
    /// type Shareable by its arguments (a built-in collection, a `data`
    /// type, an enum) is a Shareable `b` only when they are (docs/03): an
    /// `Array[() -> Int]` is no `Shareable`.
    /// Whether a Shareable check refuses a type only because it is not yet
    /// known (counted, for `Checker::resolve_pretyped`).
    pub fn refuse_undecided(&self) -> bool {
        if self.undecided_passes.get() {
            return false;
        }
        self.undecided_refusals
            .set(self.undecided_refusals.get() + 1);
        true
    }

    pub fn keeps_shareable(&self, a: ClassId, aargs: &[Type], b: ClassId) -> bool {
        if aargs.is_empty() || self.shareable_promise(b).is_none() {
            return true;
        }
        let by_args = |c: ClassId| {
            self.is_value_class(c)
                || matches!(
                    self.class(c).kind,
                    ClassKind::Data | ClassKind::Enum | ClassKind::Variant
                )
        };
        // (Seen as one that carries the arguments, `Array[T]` as
        // `Array[U]`, its own rules apply.)
        if !by_args(a) || by_args(b) {
            return true;
        }
        // A `data` type or an enum: by its fields with the arguments in.
        if !self.is_value_class(a) {
            return self.data_fields_shareable(a, aargs);
        }
        let shareable = Type::class(self.builtin.shareable);
        aargs.iter().all(|t| {
            if t.has_vars() {
                !self.refuse_undecided()
            } else {
                self.is_subtype(t, &shareable)
            }
        })
    }

    /// Whether `Type` includes the module `m` (one without type
    /// parameters, `Shareable`): then every class value is an `m`.
    pub fn type_includes(&self, m: ClassId) -> bool {
        m != self.builtin.class_
            && self.class(m).kind == ClassKind::Module
            && self.class(m).type_params.is_empty()
            && self
                .ancestors(self.builtin.class_, &[self.object()])
                .iter()
                .any(|(anc, _)| *anc == m)
    }

    pub fn is_subtype(&self, sub: &Type, sup: &Type) -> bool {
        if sub == sup || sub.is_nothing() {
            return true;
        }
        let depth = self.subtype_depth.get();
        if depth >= SUBTYPE_DEPTH {
            // (`context_reads` 3.)
            self.context_reads.set(self.context_reads.get() + 1);
            return false;
        }
        let key = (sub.clone(), sup.clone());
        if self.subtype_open.borrow().contains(&key) {
            // (`context_reads` 2.)
            self.context_reads.set(self.context_reads.get() + 1);
            return false;
        }
        self.subtype_open.borrow_mut().push(key);
        self.subtype_depth.set(depth + 1);
        let r = self.is_subtype_at(sub, sup);
        self.subtype_depth.set(depth);
        self.subtype_open.borrow_mut().pop();
        r
    }

    fn is_subtype_at(&self, sub: &Type, sup: &Type) -> bool {
        if sub == sup || sub.is_nothing() {
            return true;
        }
        if matches!(sub, Type::Void) || matches!(sup, Type::Void) {
            return self.is_subtype(&self.unvoid(sub), &self.unvoid(sup));
        }
        if self.is_object(sup) {
            return true;
        }
        match (sub, sup) {
            (Type::Union(ms), _) => ms.iter().all(|m| self.is_subtype(m, sup)),
            (_, Type::Union(ms)) => ms.iter().any(|m| self.is_subtype(sub, m)),
            (Type::Class(a, aargs), Type::Class(b, bargs)) => {
                if let Some(vargs) = self.variant_as_enum(*a, aargs, *b, bargs) {
                    return self.args_compatible(*b, &vargs, bargs)
                        && self.keeps_shareable(*a, &vargs, *b);
                }
                for (anc, anc_args) in self.ancestors(*a, aargs) {
                    if anc == *b {
                        return self.args_compatible(*b, &anc_args, bargs)
                            && self.keeps_shareable(*a, aargs, *b);
                    }
                }
                // A `data` type or enum Shareable by its fields is a
                // `Shareable` without including it (docs/03), given
                // Shareable arguments.
                *b == self.builtin.shareable && self.derived_shareable(*a, aargs)
            }
            // `Type[A] <: Type[B]` when `A <: B` (arguments included; the
            // run-time values carry none, `new` is typed only where the
            // class is written).
            (Type::ClassObject(..) | Type::TypeOf(_), Type::ClassObject(..) | Type::TypeOf(_)) => {
                match (sub.instance_of(), sup.instance_of()) {
                    (Some(a), Some(b)) => self.is_subtype(&a, &b),
                    _ => false,
                }
            }
            // A cog's root module as a value is a `Cog` (docs/10 §6).
            (Type::ClassObject(a, _), Type::Class(b, _))
                if *b == self.builtin.cog && self.class(*a).cog.is_some() =>
            {
                true
            }
            (Type::ClassObject(..) | Type::TypeOf(_), Type::Class(b, bargs))
                if *b == self.builtin.class_ =>
            {
                match (sub.instance_of(), bargs.first()) {
                    (Some(a), Some(arg)) => self.is_subtype(&a, arg),
                    _ => true,
                }
            }
            // A class value is a `Type`, so what `Type` includes it is
            // too: a `Shareable`.
            (Type::ClassObject(..) | Type::TypeOf(_), Type::Class(b, _))
                if self.type_includes(*b) =>
            {
                true
            }
            // `Meta::ClassDef[X]` is a `Type[X]`, a `Cog` a `Type[Object]`
            // (#744).
            (Type::Class(..), Type::ClassObject(..) | Type::TypeOf(_)) => {
                match (self.type_instance(sub), sup.instance_of()) {
                    (Some(a), Some(b)) => self.is_subtype(&a, &b),
                    _ => false,
                }
            }
            (Type::Tuple(xs), Type::Tuple(ys)) => {
                xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| self.is_subtype(x, y))
            }
            // What a tuple is against a class: `tuple_reading` (#1360).
            (Type::Tuple(xs), Type::Class(b, bargs)) => match self.tuple_reading(xs, *b, bargs) {
                TupleReading::Elementwise(ys) => xs
                    .iter()
                    .zip(&ys)
                    .all(|(x, y)| self.is_subtype(x, &Type::Class(*b, vec![y.clone()]))),
                TupleReading::AsArray(array) => self.is_subtype(&array, sup),
            },
            (Type::Proc(ra, ps, r, sa, ka), Type::Proc(rb, qs, s, sb, kb)) => {
                // A shareable procedure is a procedure; not the reverse.
                if *sb && !*sa {
                    return false;
                }
                // Keywords by name, contravariant (docs/02 §9).
                match ProcKw::accepts(ka, kb) {
                    Some(pairs) if pairs.iter().all(|(v, t)| self.is_subtype(t, v)) => {}
                    _ => return false,
                }
                // Receivers, like parameters, are contravariant.
                let recv_ok = match (ra, rb) {
                    (None, None) => true,
                    (Some(a), Some(b)) => self.is_subtype(b, a),
                    _ => false,
                };
                recv_ok
                    && ps.len() == qs.len()
                    && ps.iter().zip(qs).all(|(p, q)| self.is_subtype(q, p))
                    && self.is_subtype(r, s)
            }
            (Type::Proc(..), Type::Class(b, _)) => *b == self.builtin.proc_,
            // `U >: T`: what is a `T` is a `U`.
            (_, Type::Param(u))
                if self
                    .param_lower(*u)
                    .is_some_and(|l| self.is_subtype(sub, l)) =>
            {
                true
            }
            (Type::Param(p), _) => {
                let bounds = self.param_bounds(*p);
                bounds.iter().any(|b| self.is_subtype(b, sup))
            }
            _ => false,
        }
    }

    /// The lower bound of a method type parameter (`U >: T`).
    fn param_lower(&self, id: TypeParamId) -> Option<&Type> {
        self.lower_bounds.get(&id)
    }

    /// Whether a value of type parameter `id` may be `nil` or `false`:
    /// unless one of its bounds holds neither (`T <: Int`). A bound that
    /// names type parameters is not decided here (`Comparable[T]` may be
    /// what `Bool` includes), so it does not rule them out.
    ///
    /// A negative judgment: a bound rules `nil` out only when no extension
    /// anywhere makes `Nil` one (`may_be_of`, #1455's decision (n)).
    pub fn param_may_be_falsy(&self, id: TypeParamId) -> bool {
        !self
            .param_bound_holds(id, View::Runtime)
            .into_iter()
            .any(|(nil, bool_)| !nil && !bool_)
    }

    /// Whether a value of type parameter `id` may be `nil`, and whether it
    /// may be a `Bool`: unless one of its bounds holds no such value
    /// (`T <: Int` neither, `T <: Int?` no `Bool`). The halves of
    /// `param_may_be_falsy`, over the same bounds (#1393, #1418), read by
    /// the static view: what a range's bound reads (`may_be_nil`).
    ///
    /// An approximation that accepts more than the exact rule (decided
    /// 2026-12-08, #1418): a bound `Nil` meets only through an extension
    /// (`T <: Comparable[T]` beside `extension Nil; include
    /// Comparable[Nil]`) is read as holding no `nil`, so a range of `T`s is
    /// accepted there; a `nil` such a `T` is at run time is refused by
    /// `MakeRange`'s guard (`Interp::op_make_range` raises `TypeError`).
    /// Refusing it statically would leave no way to write a range of `T`s
    /// in such a program: the ways to handle `nil` first do not narrow a
    /// type parameter.
    pub fn param_may_hold(&self, id: TypeParamId) -> (bool, bool) {
        let holds = self.param_bound_holds(id, View::Declared);
        (
            holds.iter().all(|(nil, _)| *nil),
            holds.iter().all(|(_, bool_)| *bool_),
        )
    }

    /// For each bound of type parameter `id` (one naming no inference
    /// variable), whether it may hold `nil` and whether it may hold a `Bool`.
    /// A bound naming type parameters is read by class for `nil` and holds
    /// a `Bool` as far as it knows. The one walk `param_may_be_falsy` and
    /// `param_may_hold` read; `param_may_be_falsy` answers as before (a
    /// bound naming parameters never rules both out). `view` says whether
    /// an extension anywhere counts (`View::Runtime`, `may_be_of`) or only
    /// what `Nil`'s and `Bool`'s own declarations give them
    /// (`View::Declared`, `class_is_a_declared`).
    fn param_bound_holds(&self, id: TypeParamId, view: View) -> Vec<(bool, bool)> {
        self.param_bound_holds_in(id, view, &mut vec![id])
    }

    /// `param_bound_holds`, following a bound that is another type
    /// parameter (`U <: T`: `U` holds what `T` may), with the parameters
    /// on the way in `seen` (a cycle adds nothing).
    fn param_bound_holds_in(
        &self,
        id: TypeParamId,
        view: View,
        seen: &mut Vec<TypeParamId>,
    ) -> Vec<(bool, bool)> {
        let bounds: Vec<Type> = self
            .param_bounds(id)
            .into_iter()
            .filter(|b| !b.has_vars())
            .collect();
        bounds
            .iter()
            .map(|b| self.bound_holds(b, view, seen))
            .collect()
    }

    /// Whether `nil`, and a `Bool`, may be a value of bound `b`.
    fn bound_holds(&self, b: &Type, view: View, seen: &mut Vec<TypeParamId>) -> (bool, bool) {
        match b {
            // Another parameter: what it may hold, by its own bounds.
            Type::Param(q) => {
                if seen.contains(q) {
                    return (true, true);
                }
                seen.push(*q);
                let holds = self.param_bound_holds_in(*q, view, seen);
                seen.pop();
                (holds.iter().all(|(n, _)| *n), holds.iter().all(|(_, b)| *b))
            }
            // A union: what one of its members may.
            Type::Union(ms) => ms.iter().fold((false, false), |(n, bo), m| {
                let (mn, mb) = self.bound_holds(m, view, seen);
                (n || mn, bo || mb)
            }),
            // (Not decided by the subtype check when it names parameters:
            // `Comparable[T]` may be what `Bool` includes. By class, `nil`
            // is a value of the bound only when `Nil` is one of its class:
            // `Comparable[T]` holds no `nil`.)
            Type::Class(c, _) if b.mentions_any_param() => (
                match view {
                    View::Runtime => {
                        self.class_is_a(self.builtin.nil, *c)
                            || self.class_is_a_at_run_time(self.builtin.nil, *c)
                    }
                    _ => self.class_is_a_declared(self.builtin.nil, *c),
                },
                true,
            ),
            b if b.mentions_any_param() => (true, true),
            // (A negative judgment: a module holds them when an extension
            // anywhere makes `Nil` or `Bool` one, #1455's decision (n).)
            b if view == View::Runtime => (
                self.may_be_of(self.builtin.nil, b),
                self.may_be_of(self.builtin.bool_, b),
            ),
            // (The declarations alone: a class bound by what `Nil` and
            // `Bool` declare themselves to be, whatever its arguments.)
            Type::Class(c, _) => (
                self.class_is_a_declared(self.builtin.nil, *c),
                self.class_is_a_declared(self.builtin.bool_, *c),
            ),
            b => (
                self.is_subtype(&self.nil(), b),
                self.is_subtype(&self.bool_(), b),
            ),
        }
    }

    /// Whether a value of `class` may be of type `t` at run time, for a
    /// negative judgment (`&.`'s skip, a branch's truthiness, a bound's
    /// falsiness; an accepting judgment reads `is_subtype` alone): by the
    /// subtype check, or, for a module (or a union holding one), whether
    /// the run time's view makes the class one, `class_is_a_at_run_time`
    /// (every extension's include, what `RtClass::ancestors` ships; toward
    /// "may": a conditional extension for its class whatever the type
    /// arguments, a generic module whatever its arguments; #1455's
    /// decision (n)).
    pub fn may_be_of(&self, class: ClassId, t: &Type) -> bool {
        self.is_subtype(&Type::class(class), t)
            || match t {
                Type::Class(m, _) if self.class(*m).kind == ClassKind::Module => {
                    self.class_is_a_at_run_time(class, *m)
                }
                Type::Union(ms) => ms.iter().any(|x| self.may_be_of(class, x)),
                _ => false,
            }
    }

    /// The second disjunct of the one pairing rule (`replaces_seen`): the
    /// same signature, a type mentioning a method's own type parameter,
    /// `Self` or an inference variable matching any (`same_or_open`),
    /// with the same block presence and the keywords `o` takes. Only the
    /// rule reads it (#716); a reader asks `replaces_seen`, or the
    /// override table (`overrides`), not this.
    fn same_signature_by_type_params(&self, m: MethodId, o: MethodId) -> bool {
        let (m, om) = (self.method(m), self.method(o));
        let (ps, qs) = (om.positional_params(), m.positional_params());
        // (The shape first, cheap: the types only for a match.)
        if om.block.is_some() != m.block.is_some()
            || ps.len() != qs.len()
            || ps.iter().zip(&qs).any(|(p, q)| p.kind != q.kind)
        {
            return false;
        }
        let same = |p: &ParamInfo, q: &ParamInfo| self.same_or_open(om, &p.ty, m, &q.ty);
        let blocks = match (&om.block, &m.block) {
            (Some((_, b)), Some((_, c))) => self.same_or_open(om, b, m, c),
            (None, None) => true,
            _ => false,
        };
        blocks
            && ps.len() == qs.len()
            && ps
                .iter()
                .zip(&qs)
                .all(|(p, q)| p.kind == q.kind && same(p, q))
            // (Each keyword shared, the same.)
            && m.keywords_accept(om)
            && om
                .params
                .iter()
                .filter(|p| matches!(p.kind, ParamKind::KeywordOnly | ParamKind::KeywordRest))
                .all(|p| {
                    m.params
                        .iter()
                        .find(|q| {
                            q.kind == p.kind
                                && (p.kind == ParamKind::KeywordRest || q.name == p.name)
                        })
                        .is_none_or(|q| same(p, q))
                })
    }

    /// Whether `t` of `om` and `u` of `m` are the same type for the pairing
    /// rule's second disjunct: one that mentions its method's own type
    /// parameters, `Self` or an inference variable matches anything; any
    /// other is compared by `same_type`, the checker's type equality
    /// (#536 step 5). Where the two methods have another number of own
    /// type parameters, nothing ties one's to the other's, so a type
    /// mentioning them matches only by `same_type` (`Array[U]` is not
    /// `Int`; #1624, decided 2026-12-09).
    fn same_or_open(&self, om: &MethodInfo, t: &Type, m: &MethodInfo, u: &Type) -> bool {
        let own = om.type_params.len() == m.type_params.len();
        fn open_in(m: &MethodInfo, t: &Type, own: bool) -> bool {
            let open = |t: &Type| open_in(m, t, own);
            match t {
                Type::Param(p) => {
                    *p == crate::declare::SELF_PARAM
                        || (own && m.type_params.iter().any(|tp| tp.id == *p))
                }
                Type::Var(_) => true,
                Type::Class(_, args) | Type::ClassObject(_, args) => args.iter().any(&open),
                Type::Union(ts) | Type::Tuple(ts) => ts.iter().any(&open),
                Type::TypeOf(t) => open(t),
                Type::Proc(r, ps, ret, _, kws) => {
                    r.as_deref().is_some_and(&open)
                        || ps.iter().any(&open)
                        || open(ret)
                        || kws.iter().any(|k| open(&k.ty))
                }
                Type::Nothing | Type::Void => false,
            }
        }
        open_in(om, t, own) || open_in(m, u, own) || self.same_type(t, u)
    }

    /// The substitutions an override pair (`m` of `o`) is compared under
    /// (docs/01 §3): `o`'s own type parameters as `m`'s, in order, where
    /// they are as many (with another number of them, they are compared as
    /// they are: a caller may pick any); and where both sides' `Self` is
    /// one class (or class object) that may be inherited from, `Self`
    /// compared opaquely, bounded by the class: it is taken out of both,
    /// and the class and the bound are given. The one preparation every
    /// asker of `override_fault` and its report use (#1538's review).
    /// (Only where both sides' `Self` is the same type: a class method
    /// overriding an `Object`/`Type` method has the class value there,
    /// `Type[C]`, and its own `Self` the instance.)
    #[allow(clippy::type_complexity)]
    pub fn override_substs(
        &self,
        m: MethodId,
        o: MethodId,
        subst: &HashMap<TypeParamId, Type>,
        mine_subst: &HashMap<TypeParamId, Type>,
    ) -> (
        Option<(ClassId, Option<Type>)>,
        HashMap<TypeParamId, Type>,
        HashMap<TypeParamId, Type>,
    ) {
        use crate::declare::SELF_PARAM;
        let mut subst = subst.clone();
        let (om, mm) = (self.method(o), self.method(m));
        if om.type_params.len() == mm.type_params.len() {
            for (p, q) in om.type_params.iter().zip(&mm.type_params) {
                subst.entry(p.id).or_insert(Type::Param(q.id));
            }
        }
        let subst = &subst;
        let own_class = match (mine_subst.get(&SELF_PARAM), subst.get(&SELF_PARAM)) {
            (Some(Type::Class(c, a)), Some(Type::Class(d, b))) if c == d && a == b => Some(*c),
            (Some(Type::ClassObject(c, a)), Some(Type::ClassObject(d, b))) if c == d && a == b => {
                Some(*c)
            }
            _ => None,
        };
        match own_class.filter(|c| !self.has_no_subclass(*c)) {
            Some(c) => {
                let mut subst = subst.clone();
                let mut mine_subst = mine_subst.clone();
                let own = mine_subst.remove(&SELF_PARAM);
                subst.remove(&SELF_PARAM);
                let bound = own.map(|t| match t {
                    Type::ClassObject(c, args) => Type::Class(c, args),
                    t => t,
                });
                (Some((c, bound)), subst, mine_subst)
            }
            None => (None, subst.clone(), mine_subst.clone()),
        }
    }

    /// Whether `by` may keep a block that `replaced`, which it runs in the
    /// place of, only yields to (`&:`): a caller of `replaced` passes a
    /// block it trusts not to be kept (#1322, #1328). The one decision of
    /// the rule, for a pair of the dispatch (`Declarer::
    /// check_kept_block_pairs`) and a constructor pair
    /// (`constructor_fault`) alike.
    pub fn keeps_yielded_block(&self, by: &MethodInfo, replaced: &MethodInfo) -> bool {
        by.may_keep_block() && replaced.block.is_some() && !replaced.may_keep_block()
    }

    /// Whether `own`, the `initialize` a subclass builds itself with,
    /// takes what `new` passes for `init`, the one a class method's `new`
    /// was checked against (`None`: no `initialize`, taken as one with no
    /// parameters and no block), both seen from the subclass; and if not,
    /// why (#1600, decided (a1') and (i)). The override path's
    /// composition, nothing computed here: `takes_calls_of` (every call of
    /// `init` is one of `own`), then `override_fault_in` (the names a call
    /// may pass by keyword kept, the defaults kept, each parameter at
    /// least as wide), then `keeps_yielded_block`.
    ///
    /// Two leniencies of constructors, as views of `own` before the
    /// composition. A constructor is never an overload candidate beside
    /// the inherited one (`new` reaches the subclass's `initialize` alone),
    /// so the pairing's strictness, which keeps a call's meaning the same
    /// whichever of two methods runs, does not apply to them:
    /// - an optional block in `own` where `init` takes none: `new` passes
    ///   none, and `own` runs without it;
    /// - an added `**opts` where there is no `init` (#1067): `new` passes
    ///   no keyword.
    pub fn constructor_fault(
        &self,
        own: &MethodInfo,
        init: Option<&MethodInfo>,
    ) -> Option<ConstructorFault> {
        let mut theirs = match init {
            Some(p) => p.clone(),
            None => {
                let mut m = own.clone();
                m.params.clear();
                m.block = None;
                m.block_optional = false;
                m
            }
        };
        // (Both return what an `initialize` returns: `Void`.)
        theirs.ret = own.ret.clone();
        let mut mine = own.clone();
        if theirs.block.is_none() && mine.block_optional {
            mine.block = None;
            mine.block_optional = false;
        }
        if init.is_none() {
            mine.params.retain(|q| q.kind != ParamKind::KeywordRest);
        }
        let none = HashMap::default();
        if !self.takes_calls_of(&mine, &none, &theirs, &none) {
            return Some(ConstructorFault::Calls);
        }
        if let Some(f) = self.override_fault_in(&mine, &theirs, &none, &none) {
            return Some(ConstructorFault::Override(Box::new(f)));
        }
        if self.keeps_yielded_block(&mine, &theirs) {
            return Some(ConstructorFault::KeepsBlock);
        }
        None
    }

    /// Whether `m` is a valid override of `o`, their types seen through
    /// `subst` (`o`'s) and `mine_subst` (`m`'s), and if not, the first
    /// condition it fails (docs/01 §3): it keeps the names callers may
    /// pass by keyword, its type parameters take what `o`'s do, it keeps
    /// `o`'s defaults, takes `o`'s parameters each at least as wide and its
    /// block, and returns within `o`'s result. The one decision of the
    /// override pair (`Declarer::check_override_pair` reports it; a union
    /// table's entry taking a member's call asks it, #1507).
    pub fn override_fault(
        &mut self,
        m: MethodId,
        o: MethodId,
        subst: &HashMap<TypeParamId, Type>,
        mine_subst: &HashMap<TypeParamId, Type>,
    ) -> Option<OverrideFault> {
        let (own, subst, mine_subst) = self.override_substs(m, o, subst, mine_subst);
        let saved = match &own {
            Some((_, bound)) => Some(std::mem::replace(&mut self.self_bound, bound.clone())),
            None => None,
        };
        let (mi, oi) = (self.method(m).clone(), self.method(o).clone());
        let fault = self.override_fault_in(&mi, &oi, &subst, &mine_subst);
        if let Some(saved) = saved {
            self.self_bound = saved;
        }
        fault
    }

    pub(crate) fn override_fault_in(
        &self,
        m: &MethodInfo,
        om: &MethodInfo,
        subst: &HashMap<TypeParamId, Type>,
        mine_subst: &HashMap<TypeParamId, Type>,
    ) -> Option<OverrideFault> {
        let see = |t: &Type| {
            if mine_subst.is_empty() {
                t.clone()
            } else {
                t.subst(mine_subst)
            }
        };
        let keyword =
            |p: &ParamInfo| matches!(p.kind, ParamKind::KeywordOnly | ParamKind::KeywordRest);
        let same_keyword = |p: &ParamInfo, q: &ParamInfo| {
            p.kind == q.kind
                && match p.kind {
                    ParamKind::KeywordRest => true,
                    ParamKind::KeywordOnly => p.name == q.name,
                    _ => false,
                }
        };
        let pairs: Vec<(&ParamInfo, &ParamInfo)> = om
            .positional_params()
            .into_iter()
            .zip(m.positional_params())
            .chain(
                om.params
                    .iter()
                    .filter(|p| keyword(p))
                    .filter_map(|p| Some((p, m.params.iter().find(|q| same_keyword(p, q))?))),
            )
            .collect();
        // A parameter before `*` may be passed by keyword (`f(x: 3)`): an
        // override keeps its name. (An operator's may not: it takes no
        // keyword argument.)
        let named = !quarz_syntax::positional_only_name(&m.name);
        for (p, q) in om
            .positional_params()
            .into_iter()
            .zip(m.positional_params())
        {
            if named && p.kind == ParamKind::Positional && p.name != q.name {
                return Some(OverrideFault::Renamed {
                    from: p.name.clone(),
                    to: q.name.clone(),
                });
            }
        }
        // Its own type parameters take what the overridden method's do
        // (as its parameters, contravariantly): each bound at least as
        // wide, a lower bound at most as narrow.
        if om.type_params.len() == m.type_params.len() {
            for (p, q) in om.type_params.iter().zip(&m.type_params) {
                let theirs: Vec<Type> = p.bounds.iter().map(|b| b.subst(subst)).collect();
                // (A bound every type meets, `Object?`, narrows nothing.)
                let top = self.nilable(Type::class(self.builtin.object));
                let narrowed = q.bounds.iter().map(&see).find(|c| {
                    !self.is_subtype(&top, c)
                        && !theirs.iter().any(|b| b == c || self.is_subtype(b, c))
                });
                if let Some(bound) = narrowed {
                    return Some(OverrideFault::BoundNarrowed {
                        param: q.name.clone(),
                        bound,
                        theirs,
                    });
                }
                let lower_narrowed = q.lower.as_ref().map(&see).filter(|l| {
                    !p.lower
                        .as_ref()
                        .map(|pl| pl.subst(subst))
                        .is_some_and(|pl| pl == *l || self.is_subtype(l, &pl))
                });
                if let Some(lower) = lower_narrowed {
                    return Some(OverrideFault::LowerNarrowed {
                        param: q.name.clone(),
                        lower,
                    });
                }
            }
        }
        // A default is kept: a call through the method it overrides may
        // leave the argument out.
        for (p, q) in &pairs {
            if p.default.is_some() && q.default.is_none() {
                return Some(OverrideFault::DefaultDropped {
                    param: q.name.clone(),
                });
            }
        }
        for (p, q) in &pairs {
            let (theirs, mine) = (p.ty.subst(subst), see(&q.ty));
            if !self.is_subtype(&theirs, &mine) {
                // (Each side in its own terms where its method's own type
                // parameters are mentioned: `subst` gives the overridden
                // ones the overriding one's names, #1443.)
                let at = |m: &MethodInfo, t: &Type| -> Vec<(String, usize)> {
                    (m.type_params.iter().enumerate())
                        .filter(|(_, tp)| t.mentions_param(tp.id))
                        .map(|(i, tp)| (tp.name.clone(), i))
                        .collect()
                };
                let mut class_only = subst.clone();
                for tp in &om.type_params {
                    class_only.remove(&tp.id);
                }
                let theirs_own = p.ty.subst(&class_only);
                let (mine_at, theirs_at) = (at(m, &q.ty), at(om, &theirs_own));
                let own = (!mine_at.is_empty() || !theirs_at.is_empty()).then_some(ParamOwn {
                    theirs: theirs_own,
                    mine_at,
                    theirs_at,
                });
                return Some(OverrideFault::Param {
                    param: q.name.clone(),
                    mine,
                    theirs,
                    own,
                });
            }
        }
        if let (Some((_, theirs)), Some((_, mine))) = (&om.block, &m.block) {
            let theirs = theirs.subst(subst);
            let mine = see(mine);
            // (A block whose result is `Void` takes any: its result is
            // dropped, as where one is given.)
            let theirs = match (&theirs, &mine) {
                (Type::Proc(r, ps, _, sh, kws), Type::Proc(_, _, v, _, _)) if **v == Type::Void => {
                    Type::Proc(
                        r.clone(),
                        ps.clone(),
                        Box::new(Type::Void),
                        *sh,
                        kws.clone(),
                    )
                }
                _ => theirs,
            };
            if !self.is_subtype(&theirs, &mine) {
                return Some(OverrideFault::Block { mine, theirs });
            }
            if om.block_optional && !m.block_optional {
                return Some(OverrideFault::BlockRequired);
            }
        }
        let theirs = om.ret.subst(subst);
        let mine = see(&m.ret);
        if !self.is_subtype(&mine, &theirs) {
            return Some(OverrideFault::Result { mine, theirs });
        }
        None
    }

    /// Whether method `m` replaces method `o` at run time, `o` being
    /// declared in ancestor `a` with `aargs` as `m`'s owner sees it: the
    /// one pairing rule of the override relation (#536 step 1; docs/01 §3).
    /// Same name and side (the caller's lookup); `o`'s positional
    /// parameters, substituted, each at least as wide in `m` (of the same
    /// kind), `m`'s extra ones optional or rest; a block exactly when `o`
    /// has one, of a type at least as wide; every keyword call `o` takes
    /// (`MethodInfo::keywords_accept`), each shared keyword at least as
    /// wide; or the same signature
    /// (`same_signature_by_type_params`: a type mentioning a method's own
    /// type parameter, `Self` or an inference variable matches). Result
    /// types are not part of it: a pair is then checked as an override
    /// (`check_override_pair`).
    pub fn replaces(&self, m: MethodId, o: MethodId, a: ClassId, aargs: &[Type]) -> bool {
        self.replaces_seen(m, &HashMap::default(), o, &self.class_subst(a, aargs))
    }

    /// `replaces` with both sides' types seen through substitutions (a
    /// module's method in a class including it: `msubst` its arguments
    /// there; `osubst` the overridden one's owner's, with the method type
    /// parameters renamed by the caller): the widening rule
    /// (`takes_calls_of`) or the same signature
    /// (`same_signature_by_type_params`).
    pub fn replaces_seen(
        &self,
        m: MethodId,
        msubst: &HashMap<TypeParamId, Type>,
        o: MethodId,
        osubst: &HashMap<TypeParamId, Type>,
    ) -> bool {
        let (mi, oi) = (self.method(m), self.method(o));
        self.takes_calls_of(mi, msubst, oi, osubst) || self.same_signature_by_type_params(m, o)
    }

    /// #602: the pairs of class `id`'s override table (its own includes'
    /// on both sides, `include_overrides_on`; its own methods over its
    /// ancestors', `overridden_methods_in_with`) that do not hold with the
    /// class's type parameters as they are but would for some of their
    /// arguments: each an error at the include that brings it. Asked
    /// in both views, as the include pairs a declaration check holds the
    /// class to (`include_overrides_checked`, #1873), each pair once.
    pub fn partial_replacements(&self, id: ClassId) -> Vec<PartialReplace> {
        let mut out = self.partial_replacements_in(id, PairView::Declaration);
        for p in self.partial_replacements_in(id, PairView::RunTime) {
            if !out
                .iter()
                .any(|o| o.by == p.by && o.replaced == p.replaced && o.module == p.module)
            {
                out.push(p);
            }
        }
        out
    }

    /// `partial_replacements` in one view (`PairView`), the whole walk
    /// under its active set.
    fn partial_replacements_in(&self, id: ClassId, view: PairView) -> Vec<PartialReplace> {
        self.with_active(self.pair_set(id, view), || {
            let mut out = Vec::new();
            self.include_overrides_on(id, Side::Instance, Some(&mut out));
            self.include_overrides_on(id, Side::Class, Some(&mut out));
            let own = self.own_args(id);
            // (The override view's walk and its order, both under the
            // pass's set.)
            let walked =
                self.ordered_sources(id, &own, &self.all_conformance_extensions(), true, false);
            let ancs = self.override_resolution(id, &own);
            // (The same walk as `ancs`': a misalignment would take another
            // extension's bound.)
            debug_assert!(
                walked.iter().map(|x| x.0).eq(ancs.iter().map(|x| x.0)),
                "ordered_sources lists the order own_ancestors gives"
            );
            let sources: Vec<Option<ExtensionId>> = walked.into_iter().map(|(_, _, e)| e).collect();
            let ext_methods = self.extension_methods_by_target();
            let c = self.class(id);
            // (Both sides: its instance methods, and its class methods over
            // a superclass's or a module's class methods.)
            for ids in c.methods.values().chain(c.singleton_methods.values()) {
                for &m in ids {
                    let mi = self.method(m);
                    // (A constructor's chain is no override, as in
                    // `include_overrides_on`: `initialize` and
                    // `deinitialize` are the class's, run by `new` and
                    // `super`.)
                    let constructor =
                        !mi.singleton && matches!(mi.name.as_str(), "initialize" | "deinitialize");
                    if mi.owner == id && mi.extension.is_none() && !constructor {
                        self.overridden_methods_in_with(
                            mi,
                            &ancs,
                            &ext_methods,
                            Some((&mut out, &sources)),
                        );
                    }
                }
            }
            let mut seen = HashSet::default();
            out.retain(|p| seen.insert((p.by, p.replaced)));
            out
        })
    }

    /// A pair `replaces_seen` refused (`m` over `o`, `m` seen through
    /// `msubst`, `o` through `osubst`, as the caller asked `replaces_seen`,
    /// in class `class`, brought by `module`'s include) that is an error:
    /// with another number of own type parameters, one `m` would replace
    /// for some arguments of its own type parameters (`o`'s rigid) and,
    /// in a generic class, of the class's (`replaces_for_some` over both,
    /// #1445, decided 2026-12-09, (C); unsure refuses); else, in a generic
    /// class, one that would hold for some of its type arguments
    /// (`partial_replace`, #602).
    #[allow(clippy::too_many_arguments)]
    fn unpaired_fault(
        &self,
        class: ClassId,
        m: MethodId,
        msubst: &HashMap<TypeParamId, Type>,
        o: MethodId,
        osubst: &HashMap<TypeParamId, Type>,
        module: ClassId,
        extension: Option<ExtensionId>,
    ) -> Option<PartialReplace> {
        let (mi, oi) = (self.method(m), self.method(o));
        if mi.type_params.len() != oi.type_params.len() {
            if let Some(found) =
                self.replaces_for_some(class, m, msubst, o, osubst, extension, true)
            {
                let sure = found.is_some();
                let sigma = found.unwrap_or_default();
                // (Through the class's arguments too: #602's error, which
                // names them, where it finds the pair.)
                let class_bound =
                    (self.class(class).type_params.iter()).any(|tp| sigma.contains_key(&tp.id));
                if class_bound {
                    if let Some(p) =
                        self.partial_replace(class, m, msubst, o, osubst, module, extension)
                    {
                        return Some(p);
                    }
                }
                // (The class's parameters σ binds, then the method's own.)
                let with: Vec<(String, Type)> = (self.class(class).type_params.iter())
                    .chain(&mi.type_params)
                    .filter_map(|tp| sigma.get(&tp.id).map(|t| (tp.name.clone(), t.clone())))
                    .collect();
                return Some(PartialReplace {
                    class,
                    by: m,
                    replaced: o,
                    module,
                    extension,
                    replaces_for: None,
                    not_for: None,
                    other_count: Some((with, sure)),
                });
            }
        }
        if self.class(class).type_params.is_empty() {
            return None;
        }
        self.partial_replace(class, m, msubst, o, osubst, module, extension)
    }

    /// A pair `replaces_seen` refused (`m` over `o`, seen through `msubst`
    /// and `osubst`, in class `class`, brought by `module`'s include) as a
    /// `PartialReplace` when it would hold for some arguments of the
    /// class's type parameters (`replaces_for_some`).
    #[allow(clippy::too_many_arguments)]
    fn partial_replace(
        &self,
        class: ClassId,
        m: MethodId,
        msubst: &HashMap<TypeParamId, Type>,
        o: MethodId,
        osubst: &HashMap<TypeParamId, Type>,
        module: ClassId,
        extension: Option<ExtensionId>,
    ) -> Option<PartialReplace> {
        let found = self.replaces_for_some(class, m, msubst, o, osubst, extension, false)?;
        let own = self.own_args(class);
        let (replaces_for, not_for) = match found {
            Some(sigma) => {
                // (No admitted argument found for which it does not: for a
                // conditional extension's include it may hold for every one
                // its bound admits, which pairing under the bound would make
                // an override, #556; refused all the same, saying so.)
                let not = self.fails_for(class, m, msubst, o, osubst, extension, &sigma);
                (
                    Some(own.iter().map(|t| t.subst(&sigma)).collect()),
                    not.map(|s| own.iter().map(|t| t.subst(&s)).collect()),
                )
            }
            None => (None, None),
        };
        Some(PartialReplace {
            class,
            by: m,
            replaced: o,
            module,
            extension,
            replaces_for,
            not_for,
            other_count: None,
        })
    }

    /// #602: whether `m` would replace `o` (`replaces_seen`, both seen
    /// through their substitutions) for some arguments of class `class`'s
    /// type parameters within their bounds (and `extension`'s, for a pair
    /// a conditional extension's include brings), given that it does not
    /// with the parameters as they are. `Some(Some(σ))`: it does for σ,
    /// checked by `replaces_seen` and the bounds. `Some(None)`: perhaps,
    /// refused all the same (an approximation that may refuse a pair no
    /// admitted argument makes hold, never accept one some does: #556's
    /// exact "may hold" would decide it). `None`: no admitted argument
    /// makes it hold. With `own` (#1445, decided 2026-12-09, (C)), `m`'s
    /// own type parameters are solved for beside the class's, within their
    /// own bounds, and `o`'s are rigid: whether `m` takes every call of `o`
    /// for some arguments of its own.
    ///
    /// Why every pair some admitted σ makes hold ends in `Some(_)`. Each
    /// position `takes_calls_of` compares asks `t <: u`, `t` the replaced
    /// method's type and `u` the replacing one's (parameters, a block,
    /// keywords and `**`; a kind or count that differs, which no argument
    /// changes, ends in `None` first, as do two classes neither of which
    /// is the other's, a procedure's or tuple's count). σ is matched from
    /// the positions:
    /// - a parameter on the replacing side, `t <: T` (a lower bound): every
    ///   working `T` is above `t`, and `T := t` is the least, so if `t`
    ///   fails the bounds every working `T` does (a bound is an upper one):
    ///   exact, `None` when only such bindings fail the bounds and one of
    ///   them fails a declared bound that mentions no parameter (then no
    ///   choice works: a working `T` is above `t` and below that bound,
    ///   which would put `t` below it); else (every failing bound
    ///   mentions a parameter, F-bounded `U <: Box[U]` or `U <: T`, or
    ///   only the extension's fail) another choice may meet the bounds,
    ///   so the pair is `Some(None)` (unsure, refusing);
    /// - a parameter on the replaced side, `T <: u` (an upper bound): a
    ///   smaller `T` may meet a bound `u` does not; the bounds themselves
    ///   (the class's and the extension's) are tried in its place, and
    ///   else the pair is `Some(None)` (refusing more); `Nothing`, below
    ///   everything, would meet every upper constraint vacuously and is no
    ///   witness;
    /// - a parameter nested in a class's arguments, a tuple or a procedure
    ///   (invariant, covariant or contravariant there): `T := x` is one
    ///   solution among others, so a failure of the bounds is `Some(None)`
    ///   as for an upper bound;
    /// - anything else that mentions a parameter (a union, a parameter on
    ///   both sides, one bound to two types): `unsure`, and the pair is
    ///   `Some(None)` when every position that fails mentions a parameter.
    ///
    /// A σ `replaces_seen` refuses is no witness; the pair then goes by
    /// `unsure` as above. So `None` comes only from a position no argument
    /// changes, from no position depending on the parameters, or from a
    /// least solution (lower bounds alone) that fails the bounds.
    #[allow(clippy::too_many_arguments)]
    fn replaces_for_some(
        &self,
        class: ClassId,
        m: MethodId,
        msubst: &HashMap<TypeParamId, Type>,
        o: MethodId,
        osubst: &HashMap<TypeParamId, Type>,
        extension: Option<ExtensionId>,
        own: bool,
    ) -> Option<Option<HashMap<TypeParamId, Type>>> {
        let (mi, oi) = (self.method(m), self.method(o));
        // (With `own`, `m`'s own type parameters are solved for too, with
        // their own bounds; `o`'s stay rigid, #1445 (C).)
        let own_params = if own { &mi.type_params[..] } else { &[] };
        let params: Vec<TypeParamId> = (self.class(class).type_params.iter())
            .chain(own_params)
            .map(|tp| tp.id)
            .collect();
        if params.is_empty() {
            return None;
        }
        let meet = |sigma: &HashMap<TypeParamId, Type>| {
            self.class_args_meet_bounds(class, sigma, extension)
                && own_params.iter().all(|tp| match sigma.get(&tp.id) {
                    Some(t) => tp.bounds.iter().all(|b| {
                        let b = b.subst(sigma);
                        b.mentions_any_param() || self.is_subtype(t, &b)
                    }),
                    None => true,
                })
        };
        let (ps, qs) = (oi.positional_params(), mi.positional_params());
        // (What no argument changes: the counts and kinds, a block on one
        // side.)
        if ps.len() > qs.len()
            || ps.iter().zip(&qs).any(|(p, q)| p.kind != q.kind)
            || qs[ps.len()..]
                .iter()
                .any(|q| q.default.is_none() && q.kind != ParamKind::Rest)
            || oi.block.is_some() != mi.block.is_some()
        {
            return None;
        }
        // The positions `takes_calls_of` compares: the overridden one's
        // type, then the overriding one's (which must take it).
        let mut pairs: Vec<(Type, Type)> = ps
            .iter()
            .zip(&qs)
            .map(|(p, q)| (p.ty.subst(osubst), q.ty.subst(msubst)))
            .collect();
        if let (Some((_, b)), Some((_, c))) = (&oi.block, &mi.block) {
            pairs.push((b.subst(osubst), c.subst(msubst)));
        }
        let keyword = |p: &ParamInfo, q: &ParamInfo| {
            p.kind == q.kind
                && (p.kind == ParamKind::KeywordRest
                    || (p.kind == ParamKind::KeywordOnly && p.name == q.name))
        };
        for p in oi
            .params
            .iter()
            .filter(|p| matches!(p.kind, ParamKind::KeywordOnly | ParamKind::KeywordRest))
        {
            if let Some(q) = mi.params.iter().find(|q| keyword(p, q)) {
                pairs.push((p.ty.subst(osubst), q.ty.subst(msubst)));
            }
        }
        let mentions = |t: &Type| params.iter().any(|p| t.mentions_param(*p));
        if !pairs.iter().any(|(a, b)| mentions(a) || mentions(b)) {
            return None;
        }
        let mut found = Matched::default();
        for (a, b) in &pairs {
            self.match_params(a, b, &params, &mut found, Side602::Top);
        }
        // (A shape no argument changes: σ replaces parameters, never a
        // procedure's or a tuple's count of members, nor a class.)
        if found.never {
            return None;
        }
        let sigma = found.sigma;
        if !sigma.is_empty() {
            let (ms, os) = (compose(msubst, &sigma), compose(osubst, &sigma));
            if self.replaces_seen(m, &ms, o, &os) {
                if meet(&sigma) {
                    return Some(Some(sigma));
                }
                // σ holds but fails the bounds: a parameter bound from
                // above (or nested) may take a smaller argument that meets
                // them; the bounds themselves are tried in its place.
                let movable: Vec<TypeParamId> = sigma
                    .keys()
                    .copied()
                    .filter(|p| found.lower_only.get(p) != Some(&true))
                    .collect();
                if movable.is_empty() {
                    // (Lower bounds alone. A parameter `p` bound from
                    // below, `t <: p`, with a declared bound `B` that
                    // mentions no parameter and that `t` is not below,
                    // fails for every choice: a working `p` is above `t`
                    // and below `B`, which would put `t` below `B`. One
                    // such parameter rules the pair out: `None`, exact.
                    // Else (every failing bound mentions a parameter,
                    // F-bounded `U <: Box[U]` or `U <: T`, or only the
                    // extension's bounds fail) another choice may meet
                    // them: unsure, refusing (#1623's review). `t` never
                    // mentions a solvable parameter here (`bind` stores
                    // none such; a pair like `P[T]#f(x: T)` below
                    // `C[T]#f[U <: String](x: U)` is unsure through the
                    // fallback below); the test on it is defensive.)
                    let ruled_out = (self.class(class).type_params.iter())
                        .chain(own_params)
                        .any(|tp| {
                            sigma.get(&tp.id).is_some_and(|t| {
                                !params.iter().any(|p| t.mentions_param(*p))
                                    && tp
                                        .bounds
                                        .iter()
                                        .any(|b| !b.mentions_any_param() && !self.is_subtype(t, b))
                            })
                        });
                    return (!ruled_out).then_some(None);
                }
                let mut candidates = self.bound_candidates(class, extension);
                candidates.extend(
                    (own_params.iter().flat_map(|tp| tp.bounds.iter().cloned()))
                        .filter(|t| !t.mentions_any_param() && !t.is_nothing()),
                );
                for t in candidates {
                    let mut alt = sigma.clone();
                    for p in &movable {
                        alt.insert(*p, t.clone());
                    }
                    let (ms, os) = (compose(msubst, &alt), compose(osubst, &alt));
                    if meet(&alt) && self.replaces_seen(m, &ms, o, &os) {
                        return Some(Some(alt));
                    }
                }
                return Some(None);
            }
        }
        // (No σ that holds: the fallback, when every failing position
        // mentions a parameter.)
        let failing: Vec<&(Type, Type)> = pairs
            .iter()
            .filter(|(t, u)| !(t == u || self.is_subtype(t, u)))
            .collect();
        let unsure = found.unsure || !sigma.is_empty();
        (unsure && !failing.is_empty() && failing.iter().all(|(a, b)| mentions(a) || mentions(b)))
            .then_some(None)
    }

    /// The bounds of class `class`'s parameters and of `extension`'s, with
    /// no parameter in them: the arguments tried in place of a parameter
    /// bound from above (`replaces_for_some`) and in the error's example
    /// (`fails_for`). (`Nothing` is not among them: it meets every upper
    /// constraint vacuously.)
    fn bound_candidates(&self, class: ClassId, extension: Option<ExtensionId>) -> Vec<Type> {
        let mut out: Vec<Type> = self
            .class(class)
            .type_params
            .iter()
            .flat_map(|tp| tp.bounds.iter().cloned())
            .collect();
        if let Some(e) = extension {
            out.extend(
                self.extensions[e as usize]
                    .type_params
                    .iter()
                    .flat_map(|tp| tp.bounds.iter().cloned()),
            );
        }
        out.retain(|t| !t.mentions_any_param() && !t.is_nothing());
        out
    }

    /// `replaces_for_some`'s matching of a position `(a, b)`, `a` the
    /// replaced method's type and `b` the replacing one's: a class
    /// parameter of `params` on one side and a type without any on the
    /// other binds it (noting whether only from the replacing side, at
    /// the top: a lower bound); a class's arguments, a tuple's members and
    /// a procedure's parameters and result are matched in turn (nested);
    /// two tuples or procedures of different counts, or two classes
    /// neither of which is the other's, are `never`; anything else that
    /// mentions one (a union, a parameter bound twice) is `unsure`.
    fn match_params(
        &self,
        a: &Type,
        b: &Type,
        params: &[TypeParamId],
        found: &mut Matched,
        side: Side602,
    ) {
        let mentions = |t: &Type| params.iter().any(|p| t.mentions_param(*p));
        let bind = |p: TypeParamId, t: &Type, lower: bool, found: &mut Matched| {
            if mentions(t) {
                found.unsure = true;
                return;
            }
            let entry = found.lower_only.entry(p).or_insert(true);
            *entry &= lower;
            match found.sigma.get(&p) {
                Some(x) if x != t => found.unsure = true,
                Some(_) => {}
                None => {
                    found.sigma.insert(p, t.clone());
                }
            }
        };
        match (a, b) {
            // (The replacing side's parameter at the top: `a <: T`.)
            (t, Type::Param(p)) if params.contains(p) => bind(*p, t, side == Side602::Top, found),
            (Type::Param(p), t) if params.contains(p) => bind(*p, t, false, found),
            (Type::Class(c, xs), Type::Class(d, ys)) if c == d && xs.len() == ys.len() => {
                for (x, y) in xs.iter().zip(ys) {
                    self.match_params(x, y, params, found, Side602::Nested);
                }
            }
            // (Two classes neither of which is the other's: no argument
            // makes one a subtype of the other.)
            (Type::Class(c, _), Type::Class(d, _))
                if c != d
                    && !self.class_is_a_at_run_time(*c, *d)
                    && !self.class_is_a_at_run_time(*d, *c) =>
            {
                found.never = true;
            }
            (Type::Tuple(xs), Type::Tuple(ys)) => {
                if xs.len() != ys.len() {
                    found.never = true;
                    return;
                }
                for (x, y) in xs.iter().zip(ys) {
                    self.match_params(x, y, params, found, Side602::Nested);
                }
            }
            (Type::Proc(_, xs, r, _, _), Type::Proc(_, ys, s, _, _)) => {
                if xs.len() != ys.len() {
                    found.never = true;
                    return;
                }
                for (x, y) in xs.iter().zip(ys) {
                    self.match_params(x, y, params, found, Side602::Nested);
                }
                self.match_params(r, s, params, found, Side602::Nested);
            }
            _ => {
                if mentions(a) || mentions(b) {
                    found.unsure = true;
                }
            }
        }
    }

    /// Whether `sigma`'s arguments meet class `class`'s parameters' bounds
    /// (a parameter `sigma` leaves out taken as meeting them), and, for a
    /// conditional extension's include, the extension's bounds on the
    /// class's arguments so made.
    fn class_args_meet_bounds(
        &self,
        class: ClassId,
        sigma: &HashMap<TypeParamId, Type>,
        extension: Option<ExtensionId>,
    ) -> bool {
        let own_ok = self
            .class(class)
            .type_params
            .iter()
            .all(|tp| match sigma.get(&tp.id) {
                Some(t) => tp.bounds.iter().all(|b| {
                    let b = b.subst(sigma);
                    b.mentions_any_param() || self.is_subtype(t, &b)
                }),
                None => true,
            });
        own_ok
            && extension.is_none_or(|e| {
                let args: Vec<Type> = self
                    .own_args(class)
                    .iter()
                    .map(|t| t.subst(sigma))
                    .collect();
                args.iter().any(|t| t.mentions_any_param())
                    || self.in_run_time_view(|| {
                        self.extension_bounds_hold(&self.extensions[e as usize], &args)
                    })
            })
    }

    /// For the error of a pair holding for `sigma` (#602): arguments of
    /// the class's parameters within the bounds (the extension's too) for
    /// which it does not, if one is found among a few: `Object`, `Nil`,
    /// `Bool`, `String`, `Int`, `Float`, the parameters' bounds and the
    /// extension's, in place of each one `sigma` binds. A search for an
    /// example the error can show,
    /// not a decision: a miss changes only the wording, never whether the
    /// include is refused.
    #[allow(clippy::too_many_arguments)]
    fn fails_for(
        &self,
        class: ClassId,
        m: MethodId,
        msubst: &HashMap<TypeParamId, Type>,
        o: MethodId,
        osubst: &HashMap<TypeParamId, Type>,
        extension: Option<ExtensionId>,
        sigma: &HashMap<TypeParamId, Type>,
    ) -> Option<HashMap<TypeParamId, Type>> {
        let bi = &self.builtin;
        // (The candidates: the fixed few, then each parameter's bounds and
        // the extension's, whatever parameter they are written for.)
        let mut candidates: Vec<Type> = [bi.object, bi.nil, bi.bool_, bi.string, bi.int, bi.float]
            .into_iter()
            .map(Type::class)
            .collect();
        candidates.extend(self.bound_candidates(class, extension));
        for t in candidates {
            let alt: HashMap<TypeParamId, Type> = sigma.keys().map(|p| (*p, t.clone())).collect();
            let (ms, os) = (compose(msubst, &alt), compose(osubst, &alt));
            if self.class_args_meet_bounds(class, &alt, extension)
                && !self.replaces_seen(m, &ms, o, &os)
            {
                return Some(alt);
            }
        }
        None
    }

    /// Whether a method of one of `earlier` (ancestors before a module in a
    /// class's lookup order, on the instance or the class side) already
    /// replaces `o` there, by being it or by its own table entry: a later
    /// module's method then does not (#536: `M3` including `M1` puts its
    /// `k` in `M1.k`'s place before `M2`'s does).
    fn replaced_before(
        &self,
        earlier: &[(ClassId, Vec<Type>)],
        o: MethodId,
        singleton: bool,
    ) -> bool {
        let name = &self.method(o).name;
        earlier.iter().any(|(y, _)| {
            let yc = self.class(*y);
            let table = if singleton {
                &yc.singleton_methods
            } else {
                &yc.methods
            };
            table.get(name).is_some_and(|ids| {
                ids.iter().any(|&k| {
                    let km = self.method(k);
                    km.owner == *y && !km.is_abstract && (k == o || self.overrides(k).contains(&o))
                })
            })
        })
    }

    /// The override table's entry for method `m`: the methods of its
    /// owner's ancestors (with its own type parameters) it replaces
    /// (`replaces`). What `RtMethod::overrides` ships and every reader
    /// takes (#536 step 1). Asked under its owner's declaration view
    /// (`declaration_view`, #606), whatever is active where it is asked.
    pub fn overrides(&self, m: MethodId) -> Vec<MethodId> {
        let owner = self.method(m).owner;
        self.guard_type_classes_in(owner);
        self.with_active(self.declaration_view(owner), || self.overrides_here(m))
    }

    /// The entries of `overrides(m)`, the relation itself, that take part
    /// in dispatch: not an extension's own method, which is chosen
    /// statically where its extension is active (docs/01 §7). Why a
    /// second function beside `overrides` (approved by the maintainer,
    /// #552): `overrides` keeps the extension pairs because overload ties
    /// need them (a class's own method is chosen over an included
    /// module's extension method, docs/01 §9); the readers of `override`
    /// — `replaced_bodies`, the written check (`check_override_words`)
    /// and the generated one (`generated_override`) — need the entries
    /// that dispatch.
    pub fn dispatched_overrides(&self, m: MethodId) -> Vec<MethodId> {
        self.dispatched_of(self.overrides(m))
    }

    /// The methods of `Object` a module's instance method `m` would
    /// replace in an ordinary includer (#1533 (b-3), decided (A) by the
    /// maintainer, 2026-12-08): the module-level question the word
    /// `override` on the module's `def` answers, beside `overrides(m)`
    /// (a module has no superclass, so its own `overrides` never reaches
    /// `Object`). Not an entry of the override table, and read by no
    /// dispatch: which method runs is a fact per class, the include pairs
    /// (`include_overrides_of`, whose candidates end with `Object`), which
    /// leave out a scoped or conditional extension's modules
    /// (`overriding_modules`), so such a module's method replaces
    /// `Object`'s nowhere at run time. Both decide each pair by the same
    /// test, `replaces_seen`, the module's method seen here with its own
    /// parameters and there with the includer's arguments; they can differ
    /// only for a generic module whose method replaces `Object`'s at its
    /// parameters but not at some arguments (`to_s -> T` included as
    /// `M[Int]`), and that includer is refused by the include pairs'
    /// return check, as before this function. Empty for any other method.
    pub fn object_overrides(&self, m: MethodId) -> Vec<MethodId> {
        let mi = self.method(m);
        // (An abstract requirement replaces nothing: `Object`'s method
        // meets it, as the include pairs skip it.)
        if mi.singleton || mi.is_abstract || self.class(mi.owner).kind != ClassKind::Module {
            return Vec::new();
        }
        let object = [(self.builtin.object, Vec::new())];
        let mut out = self.overridden_methods_in_with(mi, &object, &HashMap::default(), None);
        out.retain(|&o| self.method(o).extension.is_none());
        out
    }

    /// The methods the word `override` on `m` answers for
    /// (`check_override_words`, `def_method(..., override: true)`):
    /// `dispatched_overrides(m)` and, for a module's instance method,
    /// `object_overrides(m)`.
    pub fn word_overrides(&self, m: MethodId) -> Vec<MethodId> {
        let mut out = self.dispatched_overrides(m);
        for o in self.object_overrides(m) {
            if !out.contains(&o) {
                out.push(o);
            }
        }
        out
    }

    /// `dispatched_overrides`'s filter, over `overrides(m)` a caller has
    /// asked already (`Declarer::check_override_words` asks it once per
    /// method and shares the answer with `check_override_returns`): the
    /// one filter, which `dispatched_overrides` is over `overrides(m)`.
    pub fn dispatched_of(&self, mut entries: Vec<MethodId>) -> Vec<MethodId> {
        entries.retain(|&o| self.method(o).extension.is_none());
        entries
    }

    /// Of the methods `m` replaces (`dispatched_overrides`),
    /// those that need `m` to say `override` (docs/01 §3, #552): a filter
    /// over that relation's entries, not a relation of its own. It keeps
    /// an entry that has a body (a native's counts) and that `m`'s owner
    /// reaches through its own declarations: an entry whose owner is a
    /// module only an extension's `include` brings (in `own_ancestors`,
    /// not in `ancestors_with_no_extensions`, the same class's two
    /// existing resolutions compared) is left out, since the class's
    /// author could not know of it. A class method's entries of the class
    /// object's own classes (`Type`, `Object`) are kept: no extension
    /// brings them. Empty for:
    /// - an extension's own method, which replaces nothing (docs/01 §7);
    /// - `initialize`, which the relation pairs with a superclass's
    ///   (`super` reaches it) but which is no override of it: it is
    ///   reached through `new`, never dispatched (docs/14 §5);
    /// - a `data` type's constructor, `with` and `to_h` (`Synth`), which
    ///   have no place for the word.
    ///
    /// An accessor `attr_*`, `data` or `def_field` makes is not exempt:
    /// one that replaces a body is refused (#552).
    pub fn replaced_bodies(&self, m: MethodId) -> Vec<MethodId> {
        self.replaced_bodies_of(m, self.word_overrides(m))
    }

    /// `replaced_bodies`'s filter, over `dispatched_overrides(m)` a caller
    /// has asked already: the one filter, which `replaced_bodies` is over
    /// `dispatched_overrides(m)`.
    pub fn replaced_bodies_of(&self, m: MethodId, dispatched: Vec<MethodId>) -> Vec<MethodId> {
        let info = self.method(m);
        let accessor = matches!(info.synth, Synth::FieldGet(_) | Synth::FieldSet(_));
        if info.extension.is_some()
            || info.name == "initialize"
            || (info.synth != Synth::None && !accessor)
        {
            return Vec::new();
        }
        let mut replaced = dispatched;
        if replaced.is_empty() {
            return replaced;
        }
        let declared: Vec<ClassId> = self
            .ancestors_with_no_extensions(info.owner)
            .into_iter()
            .map(|(c, _)| c)
            .collect();
        replaced.retain(|&o| {
            let oi = self.method(o);
            !oi.is_abstract
                && (declared.contains(&oi.owner) || self.class(oi.owner).kind != ClassKind::Module)
        });
        replaced
    }

    /// `word_overrides` in the declaration view of `m`'s owner
    /// (`PairView::Declaration`): `overrides_here` with the order walked
    /// under that view (`override_resolution`), not pinned to the run-time
    /// one as `own_ancestors` is. A written `override` must replace
    /// something in both views (#1873): the run-time table may hold a
    /// module only a scoped extension's include brings to the class,
    /// which a call written where the class is declared does not reach,
    /// so the word is refused there as on main.
    pub fn declaration_word_overrides(&self, m: MethodId) -> Vec<MethodId> {
        let owner = self.method(m).owner;
        let mut out = self.with_active(self.pair_set(owner, PairView::Declaration), || {
            let ancs = self.override_resolution(owner, &self.own_args(owner));
            self.dispatched_of(self.overrides_with(
                m,
                &ancs,
                &self.type_classes(),
                &self.extension_methods_by_target(),
            ))
        });
        for o in self.object_overrides(m) {
            if !out.contains(&o) {
                out.push(o);
            }
        }
        out
    }

    /// `overrides` under the extensions active now.
    fn overrides_here(&self, m: MethodId) -> Vec<MethodId> {
        let ancs = self.own_ancestors(self.method(m).owner);
        self.overrides_with(
            m,
            &ancs,
            &self.type_classes(),
            &self.extension_methods_by_target(),
        )
    }

    /// Class `c`'s ancestors with its own type parameters, then the
    /// modules its classes' conditional extensions include, their bounds
    /// assumed: what its methods may override (the override table and its
    /// check, `check_override_returns`).
    pub fn own_ancestors(&self, c: ClassId) -> Vec<(ClassId, Vec<Type>)> {
        self.resolution(c, &self.own_args(c), View::Override)
    }

    /// `View::Override` of class `id` with `args`.
    pub(crate) fn override_resolution(
        &self,
        id: ClassId,
        args: &[Type],
    ) -> Vec<(ClassId, Vec<Type>)> {
        self.override_under(id, args, &self.all_conformance_extensions())
    }

    /// The ancestors of class `id` the runtime looks methods up in
    /// (`RtClass::ancestors`): as `ancestors` with no arguments, with every
    /// extension's include (`all_conformance_extensions`), the same set the
    /// override table takes, so the two cannot disagree (#554). A
    /// conditional extension's module is in the target's row (the bare
    /// class: some value of it may be a member, `bounds_met_in_walk`,
    /// #1849); a subclass's by the arguments it gives the target.
    pub fn runtime_ancestors(&self, id: ClassId) -> Vec<(ClassId, Vec<Type>)> {
        self.resolution(id, &[], View::Runtime)
    }

    /// The extensions in the order `RtWorld::extensions` ships them (the
    /// ones active everywhere first, which take part in dispatch by
    /// name), the order `RtClass::applied` and `DispatchWorld` index.
    pub fn shipped_extension_order(&self) -> Vec<ExtensionId> {
        let ids = 0..self.extensions.len() as ExtensionId;
        let always = |e: &ExtensionId| self.extensions[*e as usize].always_active;
        ids.clone()
            .filter(always)
            .chain(ids.filter(|e| !always(e)))
            .collect()
    }

    /// Class `id`'s row as `RtClass::ancestors` ships it, the order
    /// dispatch walks: `runtime_ancestors` (every extension's include,
    /// whichever are active where the lowering runs, #554), and a
    /// non-generic `data` type or enum Shareable by its fields is a
    /// `Shareable` at run time too (docs/03). Read by the lowering
    /// (`rtworld::class_row`) and by the checker's dispatch walk
    /// (`DispatchWorld`), so the two cannot drift (#1890).
    pub fn shipped_row(&self, id: ClassId) -> Vec<ClassId> {
        let mut a: Vec<ClassId> = self
            .runtime_ancestors(id)
            .into_iter()
            .map(|(k, _)| k)
            .collect();
        let marker = self.builtin.shareable;
        if self.class(id).type_params.is_empty()
            && !a.contains(&marker)
            && self.derived_shareable(id, &[])
        {
            a.push(marker);
        }
        a
    }

    /// The modules of class `c`'s ancestry whose methods may override the
    /// class's or its ancestors' (docs/01 §7): those its own includes bring
    /// (a superclass's too) and those an unconditional extension at the top
    /// level includes, active everywhere in its cog or application. A
    /// scoped (module-body) or conditional extension's module is
    /// overridden by the class's own methods and includes, and overrides
    /// none of them (#504's rule, (e)).
    ///
    /// A top-level extension's modules override for `c` only where the unit
    /// that declares the extension declares its target or `c`
    /// (`declaring_unit`, #1914, the maintainer's decisions of 2026-12-17
    /// and 2026-12-18): a program's or a cog's extension of a class of
    /// another unit (`extension StandardError; include M` in the
    /// application) makes no pair on that unit's classes (`StandardError`,
    /// `ArgumentError`), and makes the pair on its own unit's classes below
    /// the target (the application's `MyErr < StandardError`), as docs/01
    /// §7 has it. Rows are not changed: the module is in every row below
    /// the target, for conformance and for a call typed by the module.
    pub fn overriding_modules(&self, c: ClassId) -> Vec<ClassId> {
        let top = self.overriding_extensions_for(c);
        let own: Vec<Type> = self
            .class(c)
            .type_params
            .iter()
            .map(|tp| Type::Param(tp.id))
            .collect();
        self.ancestors_under(c, &own, top)
            .into_iter()
            .map(|(a, _)| a)
            .filter(|a| self.class(*a).kind == ClassKind::Module)
            .collect()
    }

    /// Whether module `m` is brought by a top-level unconditional
    /// extension of another unit's class, so that it is appended, not
    /// looked up by name, on that unit's classes below the target
    /// (`walked_extensions`, #1917). `false` for a class.
    pub(crate) fn appended_somewhere(&self, m: ClassId) -> bool {
        if self.class(m).kind != ClassKind::Module {
            return false;
        }
        let unit = |f: u32| self.declaring_unit(f);
        self.top_level_conformance_extensions()
            .into_iter()
            .any(|e| {
                let x = &self.extensions[e as usize];
                unit(x.file) != unit(self.class(x.target).file)
                && x.includes.iter().any(|t| {
                    matches!(t, Type::Class(i, _) if *i == m || self.ancestor_ids(*i).contains(&m))
                })
            })
    }

    /// The modules whose methods run for class `c`'s instances by name
    /// where nothing before them answers: `overriding_modules(c)` and the
    /// modules of every top-level unconditional extension of an ancestor,
    /// those appended for `c` too (#1914); not a scoped or conditional
    /// extension's. What #1533 calls a module of the superclass's.
    pub(crate) fn running_modules(&self, c: ClassId) -> Vec<ClassId> {
        let own = self.own_args(c);
        self.ancestors_under(c, &own, self.top_level_conformance_extensions())
            .into_iter()
            .map(|(a, _)| a)
            .filter(|a| self.class(*a).kind == ClassKind::Module)
            .collect()
    }

    /// The modules that override for `id` and not for its superclass
    /// because an extension of another unit's class above it, by `id`'s
    /// unit, overrides from `id` on (`overriding_extensions_for`): `id` is
    /// the topmost class of the extension's unit below its target, where
    /// its pairs are keyed (#1914). Empty for every other class.
    pub(crate) fn first_overriding_here(&self, id: ClassId) -> Vec<ClassId> {
        let Some(Type::Class(sup, _)) = &self.class(id).superclass else {
            return Vec::new();
        };
        let unit = |k: ClassId| self.declaring_unit(self.class(k).file);
        if unit(*sup) == unit(id) {
            return Vec::new();
        }
        let above = self.ancestor_ids(*sup);
        let any = (self.top_level_conformance_extensions().into_iter()).any(|e| {
            let x = &self.extensions[e as usize];
            let eu = self.declaring_unit(x.file);
            eu == unit(id) && eu != unit(x.target) && above.contains(&x.target)
        });
        if !any {
            return Vec::new();
        }
        let theirs = self.overriding_modules(*sup);
        (self.overriding_modules(id).into_iter())
            .filter(|k| !theirs.contains(k))
            .collect()
    }

    /// The unconditional extensions at the top level of a cog or the
    /// application with includes: those whose modules may override the
    /// class's or its ancestors' methods (docs/01 §7), for the classes
    /// `overriding_extensions_for` keeps them for, and whose modules a
    /// lookup by name finds (`View::Lookup`).
    pub(crate) fn top_level_conformance_extensions(&self) -> Vec<ExtensionId> {
        let state = self.overriding_state();
        {
            let memo = self.overriding_memo.borrow();
            if memo.0 == state {
                if let Some(found) = &memo.1 {
                    return found.clone();
                }
            }
        }
        let out = self.top_level_conformance_extensions_of();
        let mut memo = self.overriding_memo.borrow_mut();
        if memo.0 != state {
            *memo = (state, None, HashMap::default(), HashSet::default());
        }
        memo.1 = Some(out.clone());
        out
    }

    /// The state `overriding_memo` is valid for: what its answers read
    /// that may grow (files, classes, extensions and their includes) and
    /// `std_use_version`. A class's superclass and file are set when its
    /// declaration is collected, before any walk; a debug build checks
    /// each entry against a remake once per state.
    fn overriding_state(&self) -> (u64, usize, usize, usize, usize) {
        (
            self.std_use_version,
            self.file_groups.len(),
            self.classes.len(),
            self.extensions.len(),
            self.extensions.iter().map(|e| e.includes.len()).sum(),
        )
    }

    /// `top_level_conformance_extensions`, made.
    fn top_level_conformance_extensions_of(&self) -> Vec<ExtensionId> {
        self.extensions
            .iter()
            .filter(|e| {
                // (At the top level of the application, no namespace; or
                // of a library cog, its root module, which holds its files'
                // top level, as `ExtensionInfo::group` has it.)
                !e.includes.is_empty()
                    && match e.module {
                        None => true,
                        Some(ns) => self.cogs.iter().any(|c| c.root == Some(ns)),
                    }
                    && !e.is_conditional()
            })
            .map(|e| e.id)
            .collect()
    }

    /// Of `top_level_conformance_extensions`, those whose modules override
    /// for class `c`: the unit that declares the extension declares its
    /// target, or `c` or a class between `c` and the target, from which
    /// `c` inherits the pairs (`declaring_unit`, #1914). A library never
    /// overrides a class from outside it and outside its own subclasses:
    /// not the standard library's, a dependency's, nor its users' own.
    pub(crate) fn overriding_extensions_for(&self, c: ClassId) -> Vec<ExtensionId> {
        let state = self.overriding_state();
        {
            let memo = self.overriding_memo.borrow();
            if memo.0 == state {
                if let Some(found) = memo.2.get(&c) {
                    let found = found.clone();
                    let unchecked = cfg!(debug_assertions) && !memo.3.contains(&c);
                    drop(memo);
                    if unchecked {
                        self.overriding_memo.borrow_mut().3.insert(c);
                        assert_eq!(
                            found,
                            self.overriding_extensions_for_of(c),
                            "internal error: `overriding_memo` is stale for class {c}"
                        );
                    }
                    return found;
                }
            }
        }
        let out = self.overriding_extensions_for_of(c);
        let mut memo = self.overriding_memo.borrow_mut();
        if memo.0 != state {
            *memo = (state, None, HashMap::default(), HashSet::default());
        }
        memo.2.insert(c, out.clone());
        out
    }

    /// `overriding_extensions_for`, made.
    fn overriding_extensions_for_of(&self, c: ClassId) -> Vec<ExtensionId> {
        let of_class = |k: ClassId| self.declaring_unit(self.class(k).file);
        let chain = self.superclass_chain(c);
        (self.top_level_conformance_extensions().into_iter())
            .filter(|&e| {
                let x = &self.extensions[e as usize];
                let eu = self.declaring_unit(x.file);
                eu == of_class(x.target)
                    || (chain.iter())
                        .take_while(|&&k| k != x.target)
                        .any(|&k| of_class(k) == eu)
            })
            .collect()
    }

    /// Whether namespace `ns` holds class `c`, at any depth (`c`'s
    /// `parent` chain reaches it).
    fn encloses(&self, ns: ClassId, c: ClassId) -> bool {
        let mut at = self.class(c).parent;
        while let Some(p) = at {
            if p == ns {
                return true;
            }
            at = self.class(p).parent;
        }
        false
    }

    /// The ancestors of class `id` a lookup by name may find methods in
    /// (`RtClass::lookup`): its own includes along the chain and the
    /// modules of unconditional top-level extensions, in resolution order;
    /// not the modules of scoped or conditional extensions, which are in
    /// `runtime_ancestors` (membership) but override nothing of the
    /// class's (docs/01 §7, `overriding_modules`).
    pub fn lookup_ancestors(&self, id: ClassId) -> Vec<ClassId> {
        self.resolution(id, &[], View::Lookup)
            .into_iter()
            .map(|(a, _)| a)
            .collect()
    }

    /// The instance method a value of class `cid` runs for `name`, called
    /// with `argc` positional arguments and no block, when it is the
    /// program's own: written or generated in a class or module, not a
    /// native. `None` when the runtime's lookup finds a native (the
    /// built-in one) or nothing. The lookup is the runtime's along
    /// `lookup_ancestors` (`RtClass::lookup`, `Interp::find_method`): the
    /// class's own table, the modules it includes, those an unconditional
    /// extension includes. An extension's own method is looked past, not
    /// stopped at: it is resolved statically where it is visible and
    /// takes no part in dispatch, nor in what keys compare by (docs/01
    /// §7). (The runtime's lookup also tries the prelude's extensions
    /// first; none of them defines `==`, `!=` or `hash`.) An abstract
    /// method found stands for the one implementing it for `cid`
    /// (`witnesses_of`). What a value is compared and hashed by
    /// (`key_methods`) and whether a field holds a `data` type in place
    /// (`quarz_lower::layout`) are decided by it.
    pub fn user_method(&self, cid: ClassId, name: &str, argc: usize) -> Option<MethodId> {
        match self.user_method_with(cid, name, argc, &[]) {
            Some(UserMethod::Declared(m)) => Some(m),
            _ => None,
        }
    }

    /// `user_method` as if each `(class, name)` of `added` were declared
    /// too: a method of the program's taking the call, in that class's own
    /// table. How a generation is judged before it is declared (#796).
    /// An approximation that errs toward `Added`: when the declared world
    /// has no method of the program's for the call, any supposed method
    /// in one of `cid`'s run-time ancestors (`runtime_ancestors`: its
    /// includes, every extension's included modules) counts, wherever
    /// the lookup would meet it. Once declared it may be found by the
    /// lookup, or as the witness of an abstract method found first (a
    /// module's requirement it implements), which this does not work out;
    /// so a generation is refused a little more than the exact rule
    /// would, never less.
    pub fn user_method_with(
        &self,
        cid: ClassId,
        name: &str,
        argc: usize,
        added: &[(ClassId, &str)],
    ) -> Option<UserMethod> {
        let fits = |m: &MethodInfo| {
            let (min, max) = m.positional_arity();
            !m.singleton && m.extension.is_none() && min <= argc && argc <= max && m.block.is_none()
        };
        let mut found = None;
        'outer: for anc in self.lookup_ancestors(cid) {
            // (A file's top-level `def`s are functions, docs/01 §1.)
            if self.class(anc).kind == ClassKind::Main {
                continue;
            }
            for id in self.class(anc).methods.get(name).into_iter().flatten() {
                if fits(self.method(*id)) {
                    found = Some(*id);
                    break 'outer;
                }
            }
            if added.contains(&(anc, name)) {
                return Some(UserMethod::Added);
            }
        }
        let supposed = || {
            !added.is_empty()
                && self
                    .runtime_ancestors(cid)
                    .iter()
                    .any(|(a, _)| added.contains(&(*a, name)))
        };
        let Some(mut m) = found else {
            return supposed().then_some(UserMethod::Added);
        };
        if self.method(m).is_abstract {
            if let Some(w) = self
                .witnesses_of(cid)
                .into_iter()
                .find(|(_, r, _, _)| *r == m)
                .and_then(|(_, _, w, _)| w)
            {
                m = w;
            }
        }
        let info = self.method(m);
        if !info.is_native && info.extension.is_none() && !info.is_abstract {
            Some(UserMethod::Declared(m))
        } else {
            supposed().then_some(UserMethod::Added)
        }
    }

    /// The `initialize` a `data` type's (or an enum variant's) `with`
    /// builds its value through when it is not the generated one: the
    /// body's own overload taking the fields in order, positionally, by
    /// name and by type (`same_type`), as docs/01 §4 says. `None`: the
    /// generated `initialize`, or none takes the fields (the declarer then
    /// generates no `with` for a type with an `initialize` of its own).
    /// What `with` runs at run time (`RtClass::with_init`, #536 step 6).
    pub fn with_initialize(&self, cid: ClassId) -> Option<MethodId> {
        let class = self.class(cid);
        if !matches!(class.kind, ClassKind::Data | ClassKind::Variant) {
            return None;
        }
        let fields = &class.fields;
        class.methods.get("initialize")?.iter().copied().find(|m| {
            let m = self.method(*m);
            m.synth != Synth::DataInit
                && m.params.len() == fields.len()
                && m.params.iter().zip(fields).all(|(p, f)| {
                    p.kind == ParamKind::Positional
                        && p.name == f.name
                        && self.same_type(&p.ty, &f.ty)
                })
        })
    }

    /// The class declaring field `name` of class `cid`: `cid` or the first
    /// up its superclass chain with the field among its own.
    pub fn field_declarer(&self, cid: ClassId, name: &str) -> ClassId {
        self.superclass_chain(cid)
            .into_iter()
            .find(|c| self.class(*c).fields.iter().any(|f| f.name == name))
            .unwrap_or(cid)
    }

    /// The first of `==`, `!=` and `hash` that a value of class `cid` would
    /// be compared or hashed by as one of the program's methods, with
    /// `added` supposed declared (`user_method_with`): what keeps a `data`
    /// type from being held in place (`quarz_lower::layout`, #809).
    pub fn compared_by(
        &self,
        cid: ClassId,
        added: &[(ClassId, &str)],
    ) -> Option<(&'static str, UserMethod)> {
        [("==", 1), ("!=", 1), ("hash", 0)]
            .into_iter()
            .find_map(|(n, argc)| self.user_method_with(cid, n, argc, added).map(|m| (n, m)))
    }

    /// The `==` and `hash` a value of class `cid` is compared and hashed
    /// by, where they are not the built-in ones (`user_method`).
    pub fn key_methods(&self, cid: ClassId) -> (Option<MethodId>, Option<MethodId>) {
        (
            self.user_method(cid, "==", 1),
            self.user_method(cid, "hash", 0),
        )
    }

    /// Every extension with includes, not the ones active where this is
    /// asked: conformance holds everywhere, and the override table must not
    /// depend on which file was checked last, or on a warm cache.
    pub fn all_conformance_extensions(&self) -> Vec<ExtensionId> {
        self.extensions
            .iter()
            .filter(|e| !e.includes.is_empty())
            .map(|e| e.id)
            .collect()
    }

    /// `View::Override`'s walk with `exts` found once: the runtime view, then
    /// the conditional extensions' modules with their bound assumed.
    fn override_under(
        &self,
        c: ClassId,
        own: &[Type],
        exts: &[ExtensionId],
    ) -> Vec<(ClassId, Vec<Type>)> {
        self.ordered_under(c, own, exts, true, false)
    }

    /// The order of `View::Runtime` and `View::Override`: dispatch's
    /// (`View::Lookup`'s), then every other extension's modules appended;
    /// `assume`: a conditional extension's bound taken as met where the
    /// arguments mention a parameter (the override table), else only where
    /// it holds (membership).
    /// Of `exts`, the top-level ones whose modules keep their place in
    /// class `c`'s walk (`ordered_under`): an unconditional one whose
    /// modules override for `c` (`overriding_extensions_for`, #1914: a
    /// program's or a library's extension of another unit's class keeps
    /// its place only for its own unit's classes below the target, and is
    /// appended, as a scoped one's, for the others), and a conditional one
    /// of the application, or of a library's own class (a library's
    /// conditional extension of another cog's class is appended, #1864).
    /// Every reader of the order (dispatch by name, the override table,
    /// the static view) takes it from here, so what a name runs at a class
    /// and what the pairs say are one answer.
    pub(crate) fn walked_extensions(&self, c: ClassId, exts: &[ExtensionId]) -> Vec<ExtensionId> {
        let overriding = self.overriding_extensions_for(c);
        let mut top: Vec<ExtensionId> = exts
            .iter()
            .copied()
            .filter(|e| {
                let ext = &self.extensions[*e as usize];
                if !ext.is_conditional() {
                    return overriding.contains(e);
                }
                ext.module.is_none_or(|ns| {
                    self.cogs.iter().any(|c| c.root == Some(ns)) && self.encloses(ns, ext.target)
                })
            })
            .collect();
        // (The unconditional ones first, their modules with the class's own
        // includes, in front of a conditional one's, whatever the order of
        // declaration; each kind in its own order, #523; #588.)
        top.sort_by_key(|e| self.extensions[*e as usize].is_conditional());
        top
    }

    /// The classes and modules in the walked part of `id`'s run-time and
    /// override order (`ordered_under` before the appended modules): what
    /// is already there at a superclass, or in a module's own ancestry,
    /// for the include tables. Asked under the active set of the pass
    /// that reads it (`PairView`, #1873): the run-time one for the table,
    /// so that a table built in the checker's process and one decoded from
    /// the cache are the same.
    fn walked_ids(&self, id: ClassId) -> Vec<ClassId> {
        let top = self.walked_extensions(id, &self.all_conformance_extensions());
        self.ancestors_under(id, &self.own_args(id), top)
            .into_iter()
            .map(|(c, _)| c)
            .collect()
    }

    fn ordered_under(
        &self,
        c: ClassId,
        own: &[Type],
        exts: &[ExtensionId],
        assume: bool,
        lexical: bool,
    ) -> Vec<(ClassId, Vec<Type>)> {
        self.ordered_sources(c, own, exts, assume, lexical)
            .into_iter()
            .map(|(k, a, _)| (k, a))
            .collect()
    }

    /// `ordered_under`, each entry with the extension whose include put it
    /// there after the walk (a scoped or conditional one; `None` for the
    /// walk itself: the class, its own includes, its top-level extensions'
    /// modules, its superclasses'). Made each time; `ordered_sources`
    /// remembers it.
    fn ordered_sources_walk(
        &self,
        c: ClassId,
        own: &[Type],
        exts: &[ExtensionId],
        assume: bool,
        lexical: bool,
        bare: bool,
    ) -> Vec<(ClassId, Vec<Type>, Option<ExtensionId>)> {
        // (The order is dispatch's, `View::Lookup`'s: the class's own
        // includes and the top-level unconditional extensions' modules; a
        // module another extension brings at a superclass does not count
        // as already there, so it does not move an own include down.)
        // (The top-level extensions, conditional ones too, whose bounds the
        // walk checks as the static view does: their modules keep their
        // place, so a call resolves statically as it runs, (e); the scoped
        // ones' modules are appended. The appending loop goes over every
        // extension, for the conditional modules `assume` adds.)
        let top = self.walked_extensions(c, exts);
        let rest: Vec<ExtensionId> = exts.to_vec();
        // (A top-level unconditional extension whose modules do not
        // override for `c` (another unit's class, #1914) is appended at the
        // end in every view, the static one too: a call typed by such a
        // class runs what it inherits, wherever the extension is visible.)
        let unplaced: Vec<ExtensionId> = (self.top_level_conformance_extensions().into_iter())
            .filter(|e| !top.contains(e))
            .collect();
        let mut out = self.ancestors_under_as(c, own, top, bare);
        let mut src: Vec<Option<ExtensionId>> = vec![None; out.len()];
        // (Then the modules of the other extensions, scoped or conditional,
        // which a class's own methods and includes override and which
        // override nothing of theirs (docs/01 §7): after everything else.
        // A conditional extension's where its bound holds, or with its
        // bound assumed wherever the arguments mention the class's own
        // parameters, not for concrete ones that fail it, `Box[String]`'s
        // (an approximation of "the bound holds for some instantiation"
        // that errs toward pairing, #556). Until no module is added: one
        // may include a module another extension targets.)
        let mut seen = 0;
        while seen < out.len() {
            let (a, args) = out[seen].clone();
            seen += 1;
            // (`lexical`: where the next active extension's modules go: after
            // the modules of the class part the target is in (the class's own
            // includes and its top-level extensions' modules, which override
            // any extension's, docs/01 §7; for a module target, those of the
            // class including it), before the next class up the chain; after
            // the earlier active extensions' (the first active extension's
            // in front).)
            let mut ext_end = seen;
            if lexical
                && rest
                    .iter()
                    .any(|e| self.extensions[*e as usize].target == a && !unplaced.contains(e))
            {
                while ext_end < out.len() && self.class(out[ext_end].0).kind == ClassKind::Module {
                    ext_end += 1;
                }
            }
            for e in &rest {
                let ext = &self.extensions[*e as usize];
                if ext.target != a {
                    continue;
                }
                let conditional = ext.is_conditional();
                if conditional
                    && !self.bounds_met_in_walk(ext, &args, bare)
                    && !(assume && args.iter().any(|t| t.mentions_any_param()))
                {
                    continue;
                }
                let esubst = self.extension_subst(ext, &args);
                let ext_start = ext_end;
                let lexical = lexical && !unplaced.contains(e);
                // (An unplaced extension's modules keep the order its walk
                // gives them, the last include first (docs/01 §7), as a
                // scoped one's do where it is active, #1917.)
                let includes: Vec<&Type> = if unplaced.contains(e) {
                    ext.includes.iter().rev().collect()
                } else {
                    ext.includes.iter().collect()
                };
                for inc in includes {
                    if let Type::Class(mid, margs) = inc.subst(&esubst) {
                        let mut brought = vec![(mid, margs.clone())];
                        brought.extend(
                            self.ancestors_under(mid, &margs, exts.to_vec())
                                .into_iter()
                                .skip(1),
                        );
                        // (`lexical`, the checker's view where a scoped
                        // extension is active: its modules right after its
                        // target (after earlier active extensions' ones),
                        // the last include first, as an own include's
                        // (docs/01 §7: they hide the superclass's methods
                        // there); still never moving a module already in
                        // the order.)
                        let mut at = ext_start;
                        for b in brought {
                            if !out.iter().any(|(x, _)| *x == b.0) {
                                if lexical {
                                    out.insert(at, b);
                                    src.insert(at, Some(*e));
                                    at += 1;
                                    ext_end += 1;
                                } else {
                                    out.push(b);
                                    src.push(Some(*e));
                                }
                            }
                        }
                    }
                }
            }
        }
        out.into_iter()
            .zip(src)
            .map(|((k, a), e)| (k, a, e))
            .collect()
    }

    /// The methods something takes the place of at run time, by id (#715):
    /// every method the override table `table` (`override_table`, both
    /// sides, extensions' methods included, a class method over the `Type`
    /// method it replaces) says another method overrides; every method an
    /// include pair puts another in place of (`include_overrides`,
    /// `class_include_overrides`); and every module class method an
    /// extension's witness replaces (`class_ext_impls`). A call of a
    /// method outside it runs that method whatever the receiver; an
    /// abstract method dispatches as well (`RtMethod::overridden`). An
    /// extension's method is never in it: it is bound statically
    /// (docs/01 §7), whatever replaces it in the table.
    pub fn overridden_methods(&self, table: &[Vec<MethodId>]) -> HashSet<MethodId> {
        self.overridden_methods_over(
            table,
            &self.include_overrides(),
            &self.class_include_overrides(),
        )
    }

    /// `overridden_methods` with the include pairs already made: `pairs`
    /// as `include_overrides` gives them, `class_pairs` as
    /// `class_include_overrides` does (the lowering keeps both across a
    /// static phase's rounds, #717).
    pub fn overridden_methods_over(
        &self,
        table: &[Vec<MethodId>],
        pairs: &[(ClassId, MethodId, MethodId)],
        class_pairs: &[(ClassId, MethodId, MethodId)],
    ) -> HashSet<MethodId> {
        self.dispatch_pairs_over(table, pairs, class_pairs)
            .into_iter()
            .map(|p| p.replaced)
            .collect()
    }

    /// The pairs a dynamic dispatch can put one method in the place of
    /// another by, as the run time ships them (`overridden_methods_over`
    /// is their replaced methods): the override table's (`table`, both
    /// sides; an extension's method is bound statically, docs/01 §7, so
    /// none is replaced), the include pairs of both sides (`pairs`,
    /// `class_pairs`, as `include_overrides` and
    /// `class_include_overrides` give them), and the class side's
    /// extension witnesses (`class_ext_impls`). The other road, an
    /// abstract method's dispatch, is the witness record's
    /// (`witness_record`). A reader that needs every pair takes them
    /// here (#1322), not from the sources.
    pub fn dispatch_pairs_over(
        &self,
        table: &[Vec<MethodId>],
        pairs: &[(ClassId, MethodId, MethodId)],
        class_pairs: &[(ClassId, MethodId, MethodId)],
    ) -> Vec<DispatchPair> {
        let mut out = Vec::new();
        for (by, replaced) in table.iter().enumerate() {
            for &o in replaced {
                if self.method(o).extension.is_none() {
                    out.push(DispatchPair {
                        by: by as MethodId,
                        replaced: o,
                        class: None,
                        ext: None,
                    });
                }
            }
        }
        for &(c, o, by) in pairs.iter().chain(class_pairs) {
            out.push(DispatchPair {
                by,
                replaced: o,
                class: Some(c),
                ext: None,
            });
        }
        for w in self.class_ext_impls.iter().filter(|w| w.by != w.method) {
            out.push(DispatchPair {
                by: w.by,
                replaced: w.method,
                class: Some(w.class),
                ext: Some(w.ext),
            });
        }
        out
    }

    /// The override table for every method (`overrides`), the classes that
    /// are `Type`s found once: what the lowering ships.
    pub fn override_table(&self) -> Vec<Vec<MethodId>> {
        self.override_table_from(0)
    }

    /// `override_table`'s entries for the methods from `first` on (the
    /// methods after the prelude's, whose entries a snapshot holds, #551).
    pub fn override_table_from(&self, first: MethodId) -> Vec<Vec<MethodId>> {
        let types = self.type_classes();
        let exts = self.extension_methods_by_target();
        // (Each owner's ancestors once, `own_ancestors`: the order
        // `overrides` takes, in the run-time view, #1873.)
        let mut ancs: HashMap<ClassId, Vec<(ClassId, Vec<Type>)>> = HashMap::default();
        (first..self.methods.len() as MethodId)
            .map(|m| {
                let owner = self.method(m).owner;
                let a = ancs
                    .entry(owner)
                    .or_insert_with(|| self.own_ancestors(owner));
                // (Under the owner's declaration view, as `overrides`.)
                self.with_active(self.declaration_view(owner), || {
                    self.overrides_with(m, a, &types, &exts)
                })
            })
            .collect()
    }

    /// The extensions active where class `c` is declared: those at the top
    /// level of its group's files (`group_extensions`). The view the
    /// override table and the include pairs are asked under (#606), the
    /// one the declarer checks a class's overrides with.
    pub fn declaration_view(&self, c: ClassId) -> Vec<ExtensionId> {
        self.group_extensions(self.class(c).file)
    }

    /// The classes of class objects whose methods a class method may
    /// replace: `Type` first, then its subclasses but `Cog`
    /// (`Meta::ClassDef`, a static def's `self`). Not `Cog`: its values
    /// are cog roots, whose class side never holds a class method of a
    /// `Cog` method's name (a root's include of such a module is refused,
    /// and an extension of a root includes nothing, #725, #730), so no
    /// class method takes a `Cog` method's place. The override table
    /// (`type_classes`) and the declarer's class-side check both read it.
    ///
    /// Kept between calls (#717: `World::overrides` asks for every method
    /// it is asked about), keyed by its whole input: each class's
    /// superclass, compared on every call. `class_is_a(k, Class)` reads
    /// only k's superclass chain because `Class` is a class, which no
    /// class includes ("only modules can be included",
    /// `Declarer::resolve_headers`), and an extension includes modules
    /// only. Nor can a class outside the prelude inherit from `Class` or
    /// `Type` ("cannot inherit from `Type`", there too). It also reads
    /// `builtin.class_` and `builtin.cog`, fixed once the prelude is
    /// declared (`Declarer`'s `Builtin`), and each class's ancestors
    /// (`ancestors(k, &[])`: its includes and the active extensions,
    /// which by the two rules never bring `Class`). A change of either
    /// rule makes the key incomplete; debug builds compute the result
    /// again and panic on a difference, on a key's first hit in each
    /// method checked (`guard_new_method`, as the ancestor walks', #917,
    /// #1809), and during declaration (the ancestors memo off) in each
    /// class whose methods `overrides` is asked about.
    pub(crate) fn replaceable_type_classes(&self) -> Vec<ClassId> {
        let key: Vec<Option<ClassId>> = self
            .classes
            .iter()
            .map(|c| match &c.superclass {
                Some(Type::Class(s, _)) => Some(*s),
                _ => None,
            })
            .collect();
        if let Some((k, ks)) = self.type_classes_memo.borrow().as_ref() {
            if *k == key {
                // (Made again and compared on its first hit in each
                // method checked, or in declaration each class
                // `overrides` asks about, #1809: on every hit it was most
                // of a debug build's check of a large program.)
                #[cfg(debug_assertions)]
                if self.type_classes_guarded.0.due(&key) {
                    assert_eq!(
                        *ks,
                        self.replaceable_type_classes_uncached(),
                        "internal error: `replaceable_type_classes` kept a stale result (#717)"
                    );
                }
                return ks.clone();
            }
        }
        let ks = self.replaceable_type_classes_uncached();
        *self.type_classes_memo.borrow_mut() = Some((key, ks.clone()));
        ks
    }

    /// `replaceable_type_classes`, computed.
    fn replaceable_type_classes_uncached(&self) -> Vec<ClassId> {
        let class_ = self.builtin.class_;
        let mut ks: Vec<ClassId> = self
            .classes
            .iter()
            .filter(|k| k.id == class_ || self.class_is_a(k.id, class_))
            .map(|k| k.id)
            .filter(|k| *k != self.builtin.cog)
            .collect();
        ks.sort_by_key(|k| *k != class_);
        ks
    }

    /// `replaceable_type_classes`, each with its ancestors in its own type
    /// parameter (the class, substituted for it per class method).
    #[allow(clippy::type_complexity)]
    fn type_classes(&self) -> Vec<(Option<TypeParamId>, Vec<(ClassId, Vec<Type>)>)> {
        self.replaceable_type_classes()
            .into_iter()
            .map(|id| {
                let k = self.class(id);
                let param = (k.type_params.len() == 1).then(|| k.type_params[0].id);
                let args: Vec<Type> = param.iter().map(|p| Type::Param(*p)).collect();
                (param, self.ancestors(id, &args))
            })
            .collect()
    }

    #[allow(clippy::type_complexity)]
    fn overrides_with(
        &self,
        m: MethodId,
        ancs: &[(ClassId, Vec<Type>)],
        type_classes: &[(Option<TypeParamId>, Vec<(ClassId, Vec<Type>)>)],
        ext_methods: &HashMap<(ClassId, &str), Vec<MethodId>>,
    ) -> Vec<MethodId> {
        let mi = self.method(m);
        // A top-level `def` is a function: it overrides nothing (docs/01 §1).
        if self.class(mi.owner).kind == ClassKind::Main {
            return Vec::new();
        }
        let own: Vec<Type> = self
            .class(mi.owner)
            .type_params
            .iter()
            .map(|tp| Type::Param(tp.id))
            .collect();
        let mut out = self.overridden_methods_in_with(mi, ancs, ext_methods, None);
        // A class method replaces, on its class object, the instance methods
        // of `Type` (and a subclass's, `Meta::ClassDef`'s, whose value a
        // static def's `self` is; and their ancestors) of the name it takes
        // the calls of, each seen with the class as its argument
        // (`Interp::class_side_override`).
        // (Only a name some class object's class has an instance method
        // of.)
        if mi.singleton
            && type_classes.iter().any(|(_, ancs)| {
                ancs.iter()
                    .any(|(anc, _)| self.class(*anc).methods.contains_key(&mi.name))
            })
        {
            let class_ty = Type::Class(mi.owner, own);
            // `Type` and `Meta::ClassDef` are paired with every class
            // method: every class object is a `Type`, and a static def's
            // `self` a `Meta::ClassDef` (`Cog` is not in `type_classes`).
            for (param, ancs) in type_classes {
                let subst: HashMap<TypeParamId, Type> =
                    param.iter().map(|p| (*p, class_ty.clone())).collect();
                for (anc, aargs) in ancs {
                    let Some(ids) = self.class(*anc).methods.get(&mi.name) else {
                        continue;
                    };
                    let aargs: Vec<Type> = aargs.iter().map(|t| t.subst(&subst)).collect();
                    for &o in ids {
                        // (`Meta::ClassDef#type` is never replaced: in
                        // static code `type` is always the reflection's,
                        // the class as a `Type[Self]`, which no class
                        // method can be for every subclass, #553.)
                        if *anc == self.builtin.meta_classdef && mi.name == "type" {
                            continue;
                        }
                        if !out.contains(&o)
                            && self.replaces_seen(
                                m,
                                &self.seen_from_owner(mi),
                                o,
                                &self.class_subst(*anc, &aargs),
                            )
                        {
                            out.push(o);
                        }
                    }
                }
            }
        }
        out
    }

    /// How method `m`'s types are seen from its owner, the class whose
    /// ancestors the override table pairs it over: an extension's own
    /// method is written in the extension's type parameters, mapped here
    /// to its target's own (`extension_subst`; `extension C[U]`'s `U` as
    /// `C`'s); any other method, and a non-generic extension's, as it is
    /// (#788: without it a generic extension's method paired with no
    /// method of a generic module it includes through its own parameter).
    fn seen_from_owner(&self, m: &MethodInfo) -> HashMap<TypeParamId, Type> {
        match m.extension {
            Some(e) => self.extension_subst(&self.extensions[e as usize], &self.own_args(m.owner)),
            None => HashMap::default(),
        }
    }

    /// The methods extensions give each class (any extension), by target
    /// and name.
    fn extension_methods_by_target(&self) -> HashMap<(ClassId, &str), Vec<MethodId>> {
        let mut map: HashMap<(ClassId, &str), Vec<MethodId>> = HashMap::default();
        for e in &self.extensions {
            for (name, ids) in &e.methods {
                map.entry((e.target, name.as_str()))
                    .or_default()
                    .extend(ids.iter().copied());
            }
        }
        map
    }

    /// `partial`: where to put the pairs that do not hold with the class's
    /// parameters as they are but would for some of their arguments
    /// (`replaces_for_some`, #602), with the extension whose include put
    /// each of `ancs` there (`ordered_sources`).
    fn overridden_methods_in_with(
        &self,
        m: &MethodInfo,
        ancs: &[(ClassId, Vec<Type>)],
        ext_methods: &HashMap<(ClassId, &str), Vec<MethodId>>,
        mut partial: Option<(&mut Vec<PartialReplace>, &[Option<ExtensionId>])>,
    ) -> Vec<MethodId> {
        let mut out = Vec::new();
        for (at, (anc, anc_args)) in ancs.iter().enumerate() {
            let anc = *anc;
            if anc == m.owner {
                continue;
            }
            let ac = self.class(anc);
            let table = if m.singleton {
                &ac.singleton_methods
            } else {
                &ac.methods
            };
            // (And the methods extensions give the ancestor, any extension:
            // the runtime replaces one by a subclass's own of the
            // signature wherever it is called from.)
            let ext_ids = ext_methods
                .get(&(anc, m.name.as_str()))
                .into_iter()
                .flatten()
                .copied()
                .filter(|&x| self.method(x).singleton == m.singleton);
            let ids: Vec<MethodId> = table
                .get(&m.name)
                .into_iter()
                .flatten()
                .copied()
                .chain(ext_ids)
                .collect();
            if ids.is_empty() {
                continue;
            }
            // (The ancestor's arguments, once per ancestor with a method of
            // the name.)
            let subst = self.class_subst(anc, anc_args);
            let mine = self.seen_from_owner(m);
            for pid in ids {
                if pid == m.id || out.contains(&pid) {
                    continue;
                }
                if self.replaces_seen(m.id, &mine, pid, &subst) {
                    out.push(pid);
                } else if let Some((sink, sources)) = partial.as_mut() {
                    let ext = sources.get(at).copied().flatten();
                    if let Some(p) =
                        self.unpaired_fault(m.owner, m.id, &mine, pid, &subst, anc, ext)
                    {
                        sink.push(p);
                    }
                }
            }
        }
        out
    }

    /// For a call's table (`Output::union_calls`) whose members are all
    /// class objects, which no class test tells apart (`Type[Kind] |
    /// Type[T]`): the class method all the methods found override, if any
    /// (`overridden_class_method`). A call of it dispatches on the
    /// receiver's class, so the receiver's own runs.
    pub fn class_object_base(&self, table: &[(Type, MethodId)]) -> Option<MethodId> {
        if table.is_empty()
            || !table
                .iter()
                .all(|(t, _)| matches!(t, Type::ClassObject(..) | Type::TypeOf(_)))
        {
            return None;
        }
        let mut methods: Vec<MethodId> = table.iter().map(|(_, k)| *k).collect();
        methods.sort_unstable();
        methods.dedup();
        if methods.len() < 2 {
            return None;
        }
        self.overridden_class_method(&methods)
            .or_else(|| self.included_class_object_base(table))
    }

    /// For class objects only (`Type[A] | Type[B]`): a class method (a
    /// class's, or a module's a class includes, docs/01 §6) that the
    /// run-time lookup from each member's class reaches as that member's
    /// method (`Interp::class_method_override`): `M.k` for `A.k` and `C.k`
    /// on two subclasses of a class that includes `M`, or for `A.k` and
    /// `M.k` itself on a subclass without its own.
    fn included_class_object_base(&self, table: &[(Type, MethodId)]) -> Option<MethodId> {
        let mut entries: Vec<(ClassId, MethodId)> = Vec::new();
        for (t, k) in table {
            // (A type parameter's class object, `Type[T]` with `T <: A`,
            // as `Type[A]`, whose value may be any class below `A` too: so
            // that the result does not depend on whether a check of the
            // call with class objects came first, #324.)
            let c = match t {
                Type::ClassObject(c, _) => *c,
                Type::TypeOf(inner) => match &**inner {
                    Type::Param(p) => self.class_bound(*p)?,
                    _ => return None,
                },
                _ => return None,
            };
            let i = self.method(*k);
            if i.extension.is_some() || !i.singleton {
                return None;
            }
            entries.push((c, *k));
        }
        let name = &self.method(entries[0].1).name;
        // Candidates in the first member's lookup order, the most derived
        // first.
        self.lookup_methods(&Type::ClassObject(entries[0].0, Vec::new()), name)
            .into_iter()
            .map(|(b, _)| b)
            .find(|&b| {
                let bi = self.method(b);
                // (Another module's method of the signature, which the
                // lookup may find too, is not on each class's side.)
                bi.extension.is_none()
                    && bi.singleton
                    && entries.iter().all(|&(c, k)| {
                        // (`b` on `c`'s class side, its owner a class of its
                        // chain or a module it includes itself, and what a
                        // call of it on `c` runs, `class_method_target`.)
                        let on_side = if self.class(bi.owner).kind == ClassKind::Module {
                            self.class_own_side(c).contains(&bi.owner)
                        } else {
                            self.superclass_chain(c).contains(&bi.owner)
                        };
                        self.same_signature(self.method(k), bi)
                            && on_side
                            && self.class_method_target(&|m| self.overrides(m), c, b) == k
                    })
            })
    }

    /// The class a type parameter's values are below, as a lookup on it
    /// finds its methods: its first bound that is a class (not a module),
    /// through the bounds of a parameter it is bounded by (a narrowed
    /// one's).
    fn class_bound(&self, p: TypeParamId) -> Option<ClassId> {
        let mut work = vec![p];
        let mut seen = Vec::new();
        while let Some(p) = work.pop() {
            if seen.contains(&p) {
                continue;
            }
            seen.push(p);
            let bounds = self.param_bounds(p);
            if let Some(c) = bounds.iter().find_map(|b| match b {
                Type::Class(c, _) if self.class(*c).kind != ClassKind::Module => Some(*c),
                _ => None,
            }) {
                return Some(c);
            }
            work.extend(bounds.iter().rev().filter_map(|b| match b {
                Type::Param(q) => Some(*q),
                _ => None,
            }));
        }
        None
    }

    /// What a call of method `b` on the class object `c` runs (#681,
    /// option (a)): the one answer the runtime ships
    /// (`RtWorld::class_override_rows`) and the checker reads. `b` itself
    /// when nothing takes its place. `overrides` is the override table
    /// (`World::overrides`, or `override_table` where the lowering has it).
    ///
    /// - A class method `b` (a module's or a class's):
    ///   - a module's that `c` does not include itself (`class_own_side`:
    ///     its conformance is an extension's, any, #681's (c)): the witness
    ///     recorded for the nearest class up `c`'s chain (`class_ext_impls`),
    ///     or, below that class, a class's own class method the override
    ///     table pairs with `b`, the lowest; an extension's own witness runs
    ///     as is, any other is resolved for `c` by the walk below. With no
    ///     record, `b`, unless a top-level unconditional extension put the
    ///     module on `c`'s dispatch order: then the walk;
    ///   - otherwise the class-side walk from `c` (`class_side_walk`) over
    ///     its dispatch order (`class_dispatch_order`, #681).
    /// - An instance method `b` (`Type`'s, `Object`'s, ... run on a class
    ///   object): a class method of `c`'s class side that is `b` or
    ///   overrides it (not abstract), the class's own first, then its
    ///   modules', then its superclass's; of a class's own, the lowest one
    ///   below it on the way that overrides what was reached.
    pub fn class_method_target(
        &self,
        overrides: &dyn Fn(MethodId) -> Vec<MethodId>,
        c: ClassId,
        b: MethodId,
    ) -> MethodId {
        let bi = self.method(b);
        let side = self.class_dispatch_order(c);
        let superclass = |k: ClassId| match &self.class(k).superclass {
            Some(Type::Class(s, _)) => Some(*s),
            _ => None,
        };
        if !bi.singleton {
            let accepts = |id: MethodId| {
                !self.method(id).is_abstract && (id == b || overrides(id).contains(&b))
            };
            let mut below: Vec<MethodId> = Vec::new();
            let mut cur = Some(c);
            while let Some(k) = cur {
                let class = self.class(k);
                if let Some(ids) = class.singleton_methods.get(&bi.name) {
                    if let Some(id) = ids.iter().copied().find(|id| accepts(*id)) {
                        let mut reached = vec![id];
                        let mut lowest = id;
                        for &l in below.iter().rev() {
                            if overrides(l).iter().any(|o| reached.contains(o)) {
                                reached.push(l);
                                lowest = l;
                            }
                        }
                        return lowest;
                    }
                    below.extend(ids.iter().copied().filter(|&id| self.method(id).owner == k));
                }
                for module in self.class_side_modules(&side, c, k) {
                    if let Some(ids) = self.class(module).singleton_methods.get(&bi.name) {
                        if let Some(id) = ids
                            .iter()
                            .copied()
                            .find(|&id| self.method(id).owner == module && accepts(id))
                        {
                            return id;
                        }
                    }
                }
                cur = superclass(k);
            }
            return b;
        }
        let own = self.class_own_side(c);
        if self.class(bi.owner).kind == ClassKind::Module && !own.contains(&bi.owner) {
            // `c` conforms to `b`'s module through an extension (top-level,
            // scoped or conditional, #681's (c)), or not at all: the witness
            // recorded for the nearest class up `c`'s chain.
            if let Some((k, by)) = self.class_witness_record(&own, b) {
                let at = own.iter().position(|x| *x == k).unwrap_or(0);
                // Below the class the witness is recorded for, a class's own
                // class method the override table pairs with `b` takes its
                // place, the lowest first, as the instance side's rule 2 (an
                // extension's own method takes no part in dispatch); it is
                // resolved for `c` as any witness.
                let below = own[..at]
                    .iter()
                    .filter(|k| self.class(**k).kind != ClassKind::Module)
                    .find_map(|k| {
                        self.class(*k)
                            .singleton_methods
                            .get(&bi.name)?
                            .iter()
                            .copied()
                            .find(|&id| {
                                let im = self.method(id);
                                im.owner == *k
                                    && !im.is_abstract
                                    && im.extension.is_none()
                                    && overrides(id).contains(&b)
                            })
                    });
                if let Some(by) = below {
                    return self.class_side_walk(overrides, &side, c, by);
                }
                // An extension's own witness runs as is; a class's is
                // resolved for `c` (a subclass's own class method, a module
                // its class includes over it).
                if self.method(by).extension.is_some() {
                    return by;
                }
                return self.class_side_walk(overrides, &side, c, by);
            }
            // No record: the module's own, unless a top-level unconditional
            // extension put the module on `c`'s dispatch order, where the
            // walk finds what runs.
            if !side.contains(&bi.owner) {
                return b;
            }
        }
        self.class_side_walk(overrides, &side, c, b)
    }

    /// The witness of module class method `b` recorded for the nearest
    /// class up a class's chain (`own`, its `class_own_side`;
    /// `class_ext_impls`, #504), with that class: what a call of `b` on the
    /// class starts from where it conforms through an extension
    /// (`class_method_target`), and what a `super` in a class method below
    /// it that takes its place reaches (the inherited-constructor walk).
    pub fn class_witness_record(
        &self,
        own: &[ClassId],
        b: MethodId,
    ) -> Option<(ClassId, MethodId)> {
        own.iter().find_map(|k| {
            self.class_ext_impls
                .iter()
                .find(|w| w.class == *k && w.method == b)
                .map(|w| (*k, w.by))
        })
    }

    /// `class_method_target`'s walk of class `c`'s class side for what
    /// replaces class method `b` (`b` itself when nothing does): each
    /// class's own class method of `b`'s name that `overrides` pairs with
    /// `b` (an abstract one passed over), then the include pairs
    /// (`class_include_overrides_of`), then the modules the class brings
    /// (`class_side_modules` over `side`, `class_dispatch_order(c)`, the
    /// last first); up to `b`'s owner, which stops it unless `b` is
    /// abstract.
    fn class_side_walk(
        &self,
        overrides: &dyn Fn(MethodId) -> Vec<MethodId>,
        side: &[ClassId],
        c: ClassId,
        b: MethodId,
    ) -> MethodId {
        let bi = self.method(b);
        let replaces = |id: MethodId| !self.method(id).is_abstract && overrides(id).contains(&b);
        let mut cur = Some(c);
        while let Some(k) = cur {
            if k == bi.owner && !bi.is_abstract {
                return b;
            }
            let class = self.class(k);
            if let Some(ids) = class.singleton_methods.get(&bi.name) {
                if let Some(id) = ids.iter().copied().find(|&id| replaces(id)) {
                    return id;
                }
            }
            if let Some(e) = self
                .class_include_overrides_of(k)
                .into_iter()
                .find(|e| e.overridden == b)
            {
                return e.by;
            }
            for module in self.class_side_modules(side, c, k) {
                if module == bi.owner {
                    if bi.is_abstract {
                        continue;
                    }
                    return b;
                }
                if let Some(ids) = self.class(module).singleton_methods.get(&bi.name) {
                    if let Some(id) = ids
                        .iter()
                        .copied()
                        .find(|&id| self.method(id).owner == module && replaces(id))
                    {
                        return id;
                    }
                }
            }
            cur = match &class.superclass {
                Some(Type::Class(s, _)) => Some(*s),
                _ => None,
            };
        }
        b
    }

    /// The class method that each of `methods` is or overrides (an
    /// ancestor's of the same signature; class methods, none an
    /// extension's), the most derived such one: `Kind.k` for `Kind.k` and
    /// `SubKind.k`, and for two siblings' overrides of it.
    pub fn overridden_class_method(&self, methods: &[MethodId]) -> Option<MethodId> {
        // (A class method, or a method of `Type` itself, which every class
        // object answers and a class method of its name and signature
        // overrides: `P.name` over `Type#name`, #562.)
        let class_ = self.builtin.class_;
        let plain = |k: MethodId| {
            let i = self.method(k);
            i.extension.is_none() && (i.singleton || i.owner == class_)
        };
        if !methods.iter().all(|&k| plain(k)) {
            return None;
        }
        let name = &self.method(methods[0]).name;
        let mut candidates: Vec<MethodId> = Vec::new();
        for &k in methods {
            let owner = self.method(k).owner;
            for (c, _) in self.lookup_methods(&Type::ClassObject(owner, Vec::new()), name) {
                if plain(c) && !candidates.contains(&c) {
                    candidates.push(c);
                }
            }
        }
        // (The override table, #536.)
        let overrides =
            |k: MethodId, base: MethodId| k == base || self.overrides(k).contains(&base);
        let bases: Vec<MethodId> = candidates
            .into_iter()
            .filter(|&b| methods.iter().all(|&k| overrides(k, b)))
            .collect();
        // The most derived (each base's owner is an ancestor of the others').
        bases.iter().copied().find(|&b| {
            bases
                .iter()
                .all(|&o| self.class_is_a(self.method(b).owner, self.method(o).owner))
        })
    }

    /// Every bound in type parameter `p`'s bound closure that is not itself
    /// a parameter: its bounds, and through each parameter bound (a
    /// narrowed `T & C`'s `T`, a chain `B <: A`) that one's, depth first,
    /// each parameter once. The one walk of the closure: its class-object
    /// bounds are `class_object_reading`'s, the others
    /// `param_instance_bounds` (#1753).
    pub fn bound_closure(&self, p: TypeParamId) -> Vec<Type> {
        fn walk(w: &World, q: TypeParamId, seen: &mut Vec<TypeParamId>, out: &mut Vec<Type>) {
            for b in w.param_bounds(q) {
                match b {
                    Type::Param(r) => {
                        if !seen.contains(&r) {
                            seen.push(r);
                            walk(w, r, seen, out);
                        }
                    }
                    b => out.push(b),
                }
            }
        }
        let mut out = Vec::new();
        walk(self, p, &mut vec![p], &mut out);
        out
    }

    /// The instance-side bounds of type parameter `p`: those of its bound
    /// closure (`bound_closure`) that are not class objects' types. Its
    /// lookup's instance side (`lookup_param_instance`) and the checker's
    /// extension and dispatch walks read them (#1753).
    pub fn param_instance_bounds(&self, p: TypeParamId) -> Vec<Type> {
        self.bound_closure(p)
            .into_iter()
            .filter(|b| !matches!(b, Type::ClassObject(..) | Type::TypeOf(_)))
            .collect()
    }

    /// The classes (not modules) a type parameter is bounded by, through
    /// narrowed ones.
    fn bound_classes(&self, id: TypeParamId, out: &mut Vec<ClassId>) {
        for b in self.param_instance_bounds(id) {
            if let Type::Class(c, _) = b {
                // (A `data` type, an enum or a variant orders its
                // ancestors as a class does, #1876's round three.)
                if !matches!(self.class(c).kind, ClassKind::Module | ClassKind::Main) {
                    out.push(c);
                }
            }
        }
    }

    /// The instance side of type parameter `p`'s lookup (plan
    /// param-lookup, rule L): the methods of the bounds of its closure
    /// (`param_instance_bounds`: declared, narrowed, through a bound that
    /// is a parameter), each method once; ordered by `most_derived_first`,
    /// declared bounds as narrowed ones; then `Object`'s. Where several
    /// bounds give one method, the substitution of the bound whose
    /// instantiation of the method's owner is a subtype of the others' (a
    /// narrowed `R < Q[Int]` over the declared `Q[Object]`, #1651): kept
    /// as a running minimum in the closure's order, each one strictly
    /// below the kept one replacing it, so where none is below the rest
    /// the result depends on that order (sound either way: a class has
    /// one instantiation of a module, #1876's review). A union bound (`Int?`, an alias
    /// of `Int | String`) gives no method: an approximation toward
    /// refusing (a method every member has is not found; plan
    /// param-lookup, R3; #1877 makes it exact). Never a class object's class side:
    /// that is `lookup_methods`' for a parameter read `As(...)` alone, so
    /// that a parameter reached through a bound (a narrowed one, `A &
    /// Type[Own]`) is not read as one again (#1691's review, the two
    /// holes).
    fn lookup_param_instance(
        &self,
        p: TypeParamId,
        name: &str,
    ) -> Vec<(MethodId, HashMap<TypeParamId, Type>)> {
        // (Each method once, with the owner's instantiation it was found
        // at: a narrowed `T`'s class and `T` itself, or two bounds, share
        // ancestors.)
        let mut at: Vec<(MethodId, HashMap<TypeParamId, Type>, Type)> = Vec::new();
        for b in self.param_instance_bounds(p) {
            if let Type::Class(bid, bargs) = &b {
                let mut found = Vec::new();
                self.lookup_instance_methods_at(*bid, bargs, name, &mut found);
                for (m, subst, inst) in found {
                    match at.iter_mut().find(|(k, _, _)| *k == m) {
                        None => at.push((m, subst, inst)),
                        Some(seen) => {
                            if self.is_subtype(&inst, &seen.2) && !self.is_subtype(&seen.2, &inst) {
                                (seen.1, seen.2) = (subst, inst);
                            }
                        }
                    }
                }
            }
        }
        let found: Vec<(MethodId, HashMap<TypeParamId, Type>)> =
            at.into_iter().map(|(m, s, _)| (m, s)).collect();
        let mut out = if found.is_empty() {
            found
        } else {
            self.most_derived_first(p, found)
        };
        // A value of any type is an object: `Object`'s methods, but once
        // (a class bound's ancestors have them already, and the same
        // method twice made a call ambiguous).
        let mut object = Vec::new();
        self.lookup_instance_methods(self.builtin.object, &[], name, &mut object);
        for found in object {
            if !out.iter().any(|(m, _)| *m == found.0) {
                out.push(found);
            }
        }
        out
    }

    /// A type parameter's methods, gathered from its bounds (declared or
    /// narrowed: `T & C`), ordered as the class of every value of it
    /// orders their owners
    /// (overrides before what they override): a class before its
    /// ancestors, a module before a class that does not include it (a
    /// value's class includes the module below that class); owners neither
    /// orders keep the order found (a stable topological sort). Then the
    /// ancestors of the most derived class among the bounds in its own
    /// order (a value's class orders them so: two modules it includes),
    /// after the others (modules a value's class includes below it).
    fn most_derived_first(
        &self,
        param: TypeParamId,
        mut found: Vec<(MethodId, HashMap<TypeParamId, Type>)>,
    ) -> Vec<(MethodId, HashMap<TypeParamId, Type>)> {
        let owner = |m: &(MethodId, HashMap<TypeParamId, Type>)| self.method(m.0).owner;
        let mut out = Vec::with_capacity(found.len());
        while !found.is_empty() {
            let i = (0..found.len())
                .find(|&i| {
                    !found
                        .iter()
                        .any(|y| self.owner_before(owner(y), owner(&found[i])))
                })
                .unwrap_or(0);
            out.push(found.remove(i));
        }
        if let Some(order) = self.derived_bound_ancestors(param) {
            out.sort_by_key(|m| order.iter().position(|x| *x == self.method(m.0).owner));
        }
        out
    }

    /// `most_derived_first`'s first order: whether every class below
    /// both `a` and `b` puts a method of `a` before one of `b`: `a` is
    /// below `b` (by the ancestors themselves: `class_is_a` has every
    /// module below `Object`, which may include one), or `a` is a module
    /// and `b` a class that does not include it (a value's class includes
    /// the module below that class).
    fn owner_before(&self, a: ClassId, b: ClassId) -> bool {
        let is_a = |a: ClassId, b: ClassId| a != b && self.ancestor_ids(a).contains(&b);
        is_a(a, b)
            || (self.class(a).kind == ClassKind::Module
                && self.class(b).kind != ClassKind::Module
                && !is_a(b, a))
    }

    /// `most_derived_first`'s second order: the ancestors of the most
    /// derived class among `param`'s bounds (through narrowed ones), if
    /// one is below the others: a value's class is below it, and orders
    /// those ancestors as it does, after the modules it includes below
    /// it.
    fn derived_bound_ancestors(&self, param: TypeParamId) -> Option<Vec<ClassId>> {
        let mut classes = Vec::new();
        self.bound_classes(param, &mut classes);
        let is_a = |a: ClassId, b: ClassId| a != b && self.ancestor_ids(a).contains(&b);
        let c = classes
            .iter()
            .copied()
            .find(|&c| classes.iter().all(|&x| c == x || is_a(c, x)))?;
        Some(self.ancestor_ids(c))
    }

    /// How `most_derived_first` orders a method of `a` against one of
    /// `b` for type parameter `param`, the order every value of it has
    /// (rule L, plan param-lookup): `Less` when `a`'s comes first, `None`
    /// when no order of the bounds fixes it (two modules no class bound
    /// includes, neither including the other): R1's tie, decided
    /// 2026-12-16 on #1651 (the order of the lookup itself, so a class
    /// bound that includes both, or an override below both, orders them).
    pub fn param_owner_order(
        &self,
        param: TypeParamId,
        a: ClassId,
        b: ClassId,
    ) -> Option<std::cmp::Ordering> {
        use std::cmp::Ordering;
        if a == b {
            return Some(Ordering::Equal);
        }
        if let Some(order) = self.derived_bound_ancestors(param) {
            let pos = |c: ClassId| order.iter().position(|x| *x == c);
            match (pos(a), pos(b)) {
                (Some(x), Some(y)) => return Some(x.cmp(&y)),
                // (A module the derived class does not include comes
                // first, as the sort's key `None` puts it.)
                (None, Some(_)) => return Some(Ordering::Less),
                (Some(_), None) => return Some(Ordering::Greater),
                (None, None) => {}
            }
        }
        if self.owner_before(a, b) {
            Some(Ordering::Less)
        } else if self.owner_before(b, a) {
            Some(Ordering::Greater)
        } else {
            None
        }
    }

    pub(crate) fn param_bounds(&self, id: TypeParamId) -> Vec<Type> {
        if let Some(bounds) = self.narrowed_params.get(&id) {
            return bounds.clone();
        }
        if id == u32::MAX {
            // (Per method checked: `context_reads` 1.)
            self.context_reads.set(self.context_reads.get() + 1);
            return self.self_bound.iter().cloned().collect();
        }
        for c in &self.classes {
            for p in &c.type_params {
                if p.id == id {
                    return p.bounds.clone();
                }
            }
        }
        for m in &self.methods {
            for p in &m.type_params {
                if p.id == id {
                    return p.bounds.clone();
                }
            }
        }
        for e in &self.extensions {
            for p in &e.type_params {
                if p.id == id {
                    return p.bounds.clone();
                }
            }
        }
        Vec::new()
    }

    /// Whether variant `v`'s fields mention its enum's `i`-th type
    /// parameter (the variant shares its enum's parameters): one they do
    /// not holds no value of it.
    pub fn variant_holds_param(&self, v: ClassId, i: usize) -> bool {
        let Some(p) = self.class(v).type_params.get(i) else {
            return false;
        };
        let id = p.id;
        self.all_fields(v)
            .iter()
            .any(|(f, _)| f.ty.mentions_param(id))
    }

    /// Variant `v` at `vargs` seen as its enum `e` at `eargs` (#1459,
    /// decided 2026-12-05, (a)): its arguments with each one for a
    /// parameter its fields do not mention replaced by the enum side's,
    /// since the variant holds no value of it; `is_subtype` and the
    /// checker's `coerce` then compare them as for any class. A bare `v`
    /// (no arguments) is so only when its fields mention none. Only for
    /// `e` itself: a type reached through the enum (a module it includes)
    /// is the ancestors' walk, as before. Only for an enum none of whose
    /// type parameters has a bound (decided 2026-12-05, (A)): a bound on a
    /// free parameter, or one relating it to a held one (`B <: A`), would
    /// otherwise make instances no bound check saw (#1500's reviews); a
    /// bounded enum is as on main. `None` when not that case.
    pub fn variant_as_enum(
        &self,
        v: ClassId,
        vargs: &[Type],
        e: ClassId,
        eargs: &[Type],
    ) -> Option<Vec<Type>> {
        if self.class(v).variant_of != Some(e) || eargs.len() != self.class(e).type_params.len() {
            return None;
        }
        if self
            .class(e)
            .type_params
            .iter()
            .any(|p| !p.bounds.is_empty())
        {
            return None;
        }
        if vargs.is_empty() {
            let all = (0..eargs.len()).all(|i| !self.variant_holds_param(v, i));
            return all.then(|| eargs.to_vec());
        }
        if vargs.len() != eargs.len() {
            return None;
        }
        Some(
            (0..eargs.len())
                .map(|i| {
                    if self.variant_holds_param(v, i) {
                        vargs[i].clone()
                    } else {
                        eargs[i].clone()
                    }
                })
                .collect(),
        )
    }

    /// Class arguments of different lengths, one side a generic class
    /// written without arguments (#1862, decided 2026-12-15, O1): an
    /// instantiation is a subtype of the bare class (`G[A] <: G`), which
    /// stands for "some `G`"; the bare class is a subtype of no
    /// instantiation, since a value typed bare `G` (a type parameter
    /// inferred from `Type[K]` given `G`) may hold any `G`. The first half
    /// stays: a pattern's variant narrowing, a variant receiver's binding,
    /// a written `Type[Span]`, and `id(G, G.new(1))` itself rest on it
    /// (the count on #1862). The payload-free variant's own rule is
    /// `variant_as_enum`, before this. `Checker::coerce` asks the same.
    pub fn bare_args_compatible(sub_args: &[Type], sup_args: &[Type]) -> bool {
        debug_assert!(sub_args.len() != sup_args.len());
        sup_args.is_empty()
    }

    fn args_compatible(&self, class: ClassId, sub_args: &[Type], sup_args: &[Type]) -> bool {
        if sub_args.len() != sup_args.len() {
            return Self::bare_args_compatible(sub_args, sup_args);
        }
        let params = &self.class(class).type_params;
        sub_args
            .iter()
            .zip(sup_args)
            .enumerate()
            .all(|(i, (a, b))| match params.get(i).map(|p| p.variance) {
                Some(Variance::Covariant) => self.is_subtype(a, b),
                Some(Variance::Contravariant) => self.is_subtype(b, a),
                _ => a == b || (self.is_subtype(a, b) && self.is_subtype(b, a)),
            })
    }

    /// What a tuple of members `xs` is against class `c` at arguments
    /// `args`, the one place that says it (#1360, decided 2026-12-02),
    /// which `is_subtype` and the checker's `coerce` both ask: against a
    /// `Comparable` of a tuple of its length, member by member (`[A, B]` a
    /// `Comparable[[C, D]]` when `A` is a `Comparable[C]` and `B` a
    /// `Comparable[D]`); against any other class (another `Comparable`
    /// included), the `Array` of its members' join (`tuple_element`), by
    /// `Array`'s own rule: `[Int, Int]` an `Enumerable[Int]` and a
    /// `Comparable[Array[Int]]`, `[Int, String]` no `Comparable` but of a
    /// tuple. A run-time test reads a tuple as the same `Array`
    /// (`World::classes_a_value_may_hold`, `split_by_type`).
    pub fn tuple_reading(&self, xs: &[Type], c: ClassId, args: &[Type]) -> TupleReading {
        match args {
            [Type::Tuple(ys)] if c == self.builtin.comparable && ys.len() == xs.len() => {
                TupleReading::Elementwise(ys.clone())
            }
            _ => TupleReading::AsArray(Type::Class(
                self.builtin.array,
                vec![self.tuple_element(xs)],
            )),
        }
    }

    /// What a run-time class test sees of a value of type `t` (#1358): a
    /// tuple as the `Array` of its members' join (`tuple_reading` against
    /// `Array`), a procedure as a `Proc`; any other type as itself. The
    /// one reading both a test's narrowing (`Checker::split_by_type`) and
    /// its testability (`World::classes_a_value_may_hold`) take.
    pub fn runtime_reading(&self, t: &Type) -> Type {
        match t {
            Type::Tuple(ts) => match self.tuple_reading(ts, self.builtin.array, &[]) {
                TupleReading::AsArray(array) => array,
                TupleReading::Elementwise(_) => unreachable!("a tuple against `Array`"),
            },
            Type::Proc(..) => Type::Class(self.builtin.proc_, Vec::new()),
            _ => t.clone(),
        }
    }

    /// Whether `c` is one of the numbers whose values compare and equal
    /// across classes at run time (`Int`, `Float`, `Integer`): their `==`
    /// and `<=>` natives serve every pair of them, told apart by the
    /// argument's class. The one definition `may_equal_at` (`1 == 1.0`
    /// may hold) and a tuple comparison's member pairs (#1365) read.
    pub fn numeric_class(&self, c: ClassId) -> bool {
        [self.builtin.int, self.builtin.float, self.builtin.integer].contains(&c)
    }

    /// The element type of a tuple used as an array: the join of its
    /// element types (`[Circle, Rect]` is an `Array[Shape]`).
    pub fn tuple_element(&self, ts: &[Type]) -> Type {
        ts.iter().fold(Type::Nothing, |acc, t| self.join(&acc, t))
    }

    /// Least upper bound used for joining branches: absorbs subtypes into
    /// supertypes, otherwise forms a union.
    pub fn join(&self, a: &Type, b: &Type) -> Type {
        if a.is_nothing() {
            return b.clone();
        }
        if b.is_nothing() {
            return a.clone();
        }
        if let Some(e) = self.common_enum(a, b) {
            return e;
        }
        if self.is_subtype(a, b) {
            return b.clone();
        }
        if self.is_subtype(b, a) {
            return a.clone();
        }
        self.simplify_union(Type::union_of(vec![a.clone(), b.clone()]))
    }

    /// Two distinct variants of one enum join to the enum, and a variant
    /// beside its enum to the enum, when the enum at one side's
    /// arguments holds both (`is_subtype` decides, as it does for two
    /// class types in [`World::join`]); otherwise nothing, and the union
    /// keeps both as they are (`R::A[Int] | R::B[String]`, #1452).
    fn common_enum(&self, a: &Type, b: &Type) -> Option<Type> {
        let (Type::Class(x, xargs), Type::Class(y, yargs)) = (a, b) else {
            return None;
        };
        if x == y {
            return None;
        }
        let ex = self.class(*x).variant_of;
        let ey = self.class(*y).variant_of;
        match (ex, ey) {
            // (A candidate is the enum at a side's arguments when they are
            // all of the enum's: a variant without fields carries none.)
            (Some(e1), Some(e2)) if e1 == e2 => [xargs, yargs]
                .into_iter()
                .filter(|args| args.len() == self.class(e1).type_params.len())
                .map(|args| Type::Class(e1, args.clone()))
                .find(|e| self.is_subtype(a, e) && self.is_subtype(b, e)),
            (Some(e1), None) if e1 == *y && self.is_subtype(a, b) => Some(b.clone()),
            (None, Some(e2)) if e2 == *x && self.is_subtype(b, a) => Some(a.clone()),
            _ => None,
        }
    }

    /// Remove union members subsumed by other members, and collapse
    /// variants of one enum into the enum.
    pub fn simplify_union(&self, t: Type) -> Type {
        let Type::Union(ms) = t else { return t };
        let mut ms = ms;
        // Collapse variants.
        let mut i = 0;
        while i < ms.len() {
            let mut merged = false;
            for j in (i + 1)..ms.len() {
                if let Some(e) = self.common_enum(&ms[i], &ms[j]) {
                    ms[i] = e;
                    ms.remove(j);
                    merged = true;
                    break;
                }
            }
            if !merged {
                i += 1;
            }
        }
        let mut kept: Vec<Type> = Vec::new();
        for m in &ms {
            if ms
                .iter()
                .any(|o| o != m && self.is_subtype(m, o) && !self.is_subtype(o, m))
            {
                continue;
            }
            if !kept.contains(m) {
                kept.push(m.clone());
            }
        }
        Type::union_of(kept)
    }

    // ----- method lookup --------------------------------------------------------

    /// The `initialize` overloads `new` resolves a call against for
    /// class `cid` (docs/01 §3, "Which `initialize` `new` takes"), with
    /// `instance` the class with its type arguments, each with its
    /// substitution as lookup gives it: the class's own (or inherited)
    /// ones, not `Object`'s, and only those that can assign the fields:
    /// a superclass's when no class below it has fields of its own to
    /// assign (a data type's or a variant's all are), a module's or an
    /// extension's when the class has none at all; and only the nearest
    /// owner's, since a class's own `initialize` hides its ancestors'
    /// (docs/01 §9). Empty when `new` takes no arguments. What the
    /// checker's `new` resolves against and what `Type#constructors`
    /// lists (docs/14 §4, #1045).
    pub fn constructors(
        &self,
        cid: ClassId,
        instance: &Type,
    ) -> Vec<(MethodId, HashMap<TypeParamId, Type>)> {
        let mut cands: Vec<_> = self
            .lookup_methods(instance, "initialize")
            .into_iter()
            .filter(|(m, _)| {
                let m = self.method(*m);
                !m.singleton && self.constructs(cid, m)
            })
            .collect();
        if let Some(nearest) = cands.first().map(|(m, _)| self.method(*m).owner) {
            cands.retain(|(m, _)| self.method(*m).owner == nearest);
        }
        cands
    }

    /// Whether `m`, an `initialize` found for `cid`, may make a `cid`:
    /// it can assign every field that needs it (`constructors`).
    fn constructs(&self, cid: ClassId, m: &MethodInfo) -> bool {
        let owner = self.class(m.owner);
        if m.extension.is_some() || owner.kind == ClassKind::Module {
            return !self.has_fields_to_assign(cid, true);
        }
        // The classes from `cid` up to the owner, the owner aside.
        !self
            .superclass_chain(cid)
            .into_iter()
            .take_while(|k| *k != m.owner)
            .any(|k| self.has_fields_to_assign(k, false))
    }

    /// Candidate methods for `recv.name`, in resolution order, each with the
    /// substitution of the owner's (or extension's) type parameters.
    pub fn lookup_methods(
        &self,
        recv: &Type,
        name: &str,
    ) -> Vec<(MethodId, HashMap<TypeParamId, Type>)> {
        let mut out = Vec::new();
        match recv {
            Type::Class(id, args) => {
                // `Meta::ClassDef[X]`: the class methods of `X` first, as
                // on a `Type[X]`; but not for `type`, always the
                // reflection's in static code, whatever class methods of
                // the name `X` has (#553).
                let reflection = *id == self.builtin.meta_classdef && name == "type";
                if let Some(instance) = self.class_object_instance(recv).filter(|_| !reflection) {
                    for found in self.lookup_methods(&Type::type_of(instance), name) {
                        if !out.iter().any(|(m, _)| *m == found.0) {
                            out.push(found);
                        }
                    }
                }
                let mut own = Vec::new();
                // A file's top-level object answers `Object`'s methods:
                // its class holds the file's top-level `def`s, which are
                // functions, not methods (docs/01 §1).
                if self.class(*id).kind == ClassKind::Main {
                    self.lookup_instance_methods(self.builtin.object, &[], name, &mut own);
                } else {
                    self.lookup_instance_methods(*id, args, name, &mut own);
                }
                // A value of a module type is an object too.
                if self.class(*id).kind == ClassKind::Module {
                    self.lookup_instance_methods(self.builtin.object, &[], name, &mut own);
                }
                for found in own {
                    if !out.iter().any(|(m, _)| *m == found.0) {
                        out.push(found);
                    }
                }
            }
            Type::ClassObject(id, args) => {
                let exts = self.active_extension_ids();
                // Each superclass's type arguments, for its class methods
                // (`E < G[Int]`: `G.mk(x: T)` takes an `Int` on `E`) and
                // its extensions'.
                let ancs = self.ancestors(*id, args);
                // (The modules only a top-level extension of another unit's
                // class brings, which override nothing for `id`
                // (`walked_extensions`, #1914): their class methods after
                // `Type`'s, so that `ArgumentError.name` is `Type#name` as
                // on any class object typed otherwise.)
                let unplaced: Vec<ExtensionId> = {
                    let mine = self.overriding_extensions_for(*id);
                    (self.top_level_conformance_extensions().into_iter())
                        .filter(|e| !mine.contains(e))
                        .collect()
                };
                let late: Vec<ClassId> = if unplaced.is_empty() {
                    Vec::new()
                } else {
                    (self.resolution_sources(*id, args).into_iter())
                        .filter(|(_, _, src)| src.is_some_and(|e| unplaced.contains(&e)))
                        .map(|(k, _, _)| k)
                        .collect()
                };
                let mut after_type: Vec<(MethodId, HashMap<TypeParamId, Type>)> = Vec::new();
                // The class side (docs/01 §6): each class's own class
                // methods, then those of the modules it includes, the last
                // first (each with what it includes), then the
                // superclass's.
                for (cid, cargs) in self.ancestors(*id, args) {
                    let class = self.class(cid);
                    if late.contains(&cid) {
                        if let Some(ids) = class.singleton_methods.get(name) {
                            let msubst = self.class_subst(cid, &cargs);
                            after_type.extend(ids.iter().map(|m| (*m, msubst.clone())));
                        }
                        continue;
                    }
                    // (An included module's, or the module's own when the
                    // receiver is one; an extension's class methods of a
                    // module are the module's own, not its includers'.)
                    if class.kind == ClassKind::Module {
                        for ext_id in &exts {
                            let ext = &self.extensions[*ext_id as usize];
                            if ext.target != cid || cid != *id {
                                continue;
                            }
                            if let Some(ids) = ext.methods.get(name) {
                                let esubst = self.extension_subst(ext, &cargs);
                                for m in ids.iter().filter(|m| self.method(**m).singleton) {
                                    out.push((*m, esubst.clone()));
                                }
                            }
                        }
                        if let Some(ids) = class.singleton_methods.get(name) {
                            let msubst = self.class_subst(cid, &cargs);
                            for m in ids {
                                out.push((*m, msubst.clone()));
                            }
                        }
                        continue;
                    }
                    let subst = if cid == *id {
                        self.class_subst(cid, args)
                    } else {
                        match ancs.iter().find(|(a, _)| *a == cid) {
                            Some((_, aargs)) => self.class_subst(cid, aargs),
                            None => HashMap::default(),
                        }
                    };
                    // An active extension's class methods (`def self.x`),
                    // before the class's own.
                    for ext_id in &exts {
                        let ext = &self.extensions[*ext_id as usize];
                        if ext.target != cid {
                            continue;
                        }
                        if let Some(ids) = ext.methods.get(name) {
                            // (The extension's own type parameters, for the
                            // class's arguments.)
                            let ext_args = ancs
                                .iter()
                                .find(|(a, _)| *a == cid)
                                .map_or(&[][..], |(_, a)| &a[..]);
                            let esubst = self.extension_subst(ext, ext_args);
                            for m in ids.iter().filter(|m| self.method(**m).singleton) {
                                out.push((*m, esubst.clone()));
                            }
                        }
                    }
                    if let Some(ids) = class.singleton_methods.get(name) {
                        for m in ids {
                            out.push((*m, subst.clone()));
                        }
                    }
                }
                // A cog's root module: `Cog`'s methods (its `name`, its
                // `version`), before `Type`'s (docs/10 §6).
                if self.class(*id).cog.is_some() {
                    let own = self.class(self.builtin.cog).methods.get(name);
                    out.extend(own.into_iter().flatten().map(|m| (*m, HashMap::default())));
                }
                // Class objects are objects too: `Type[T]`'s methods.
                let instance = Type::Class(*id, args.clone());
                self.lookup_instance_methods(self.builtin.class_, &[instance], name, &mut out);
                out.extend(after_type);
            }
            Type::TypeOf(t) => {
                // For `T <: Bound`, the bound's class methods (`Self` being
                // `T`), before `Type[T]`'s own, as for a class object and
                // at run time: a class bound's, and a module bound's `def
                // self.` methods, which every class `T` admits has (it
                // includes the module; through an extension, the module's
                // own run, #494), abstract ones too (#501). Several bounds
                // give each one's.
                if let Type::Param(p) = &**t {
                    // (Through a bound that is a parameter, its bounds:
                    // `[U <: M, T <: U]`; each parameter once.)
                    let mut bounds = Vec::new();
                    let mut work = vec![*p];
                    let mut seen = Vec::new();
                    while let Some(q) = work.pop() {
                        if seen.contains(&q) {
                            continue;
                        }
                        seen.push(q);
                        for b in self.param_bounds(q) {
                            match b {
                                Type::Param(r) => work.push(r),
                                b => bounds.push(b),
                            }
                        }
                    }
                    for b in bounds {
                        let Type::Class(bid, bargs) = &b else {
                            continue;
                        };
                        if self.class(*bid).kind == ClassKind::Module {
                            let on = Type::ClassObject(*bid, bargs.clone());
                            for found in self.lookup_methods(&on, name) {
                                let fm = self.method(found.0);
                                if fm.singleton
                                    && self.class(fm.owner).kind == ClassKind::Module
                                    && !out.iter().any(|(m, _)| *m == found.0)
                                {
                                    out.push(found);
                                }
                            }
                            continue;
                        }
                        // (Its class methods only: `Type[T]`'s own, which a
                        // class object's lookup ends with, are `T`'s below,
                        // `cast` giving a `T`, not the bound, #1091.)
                        for found in
                            self.lookup_methods(&Type::ClassObject(*bid, bargs.clone()), name)
                        {
                            if self.method(found.0).singleton
                                && !out.iter().any(|(m, _)| *m == found.0)
                            {
                                out.push(found);
                            }
                        }
                    }
                }
                let mut own = Vec::new();
                self.lookup_instance_methods(self.builtin.class_, &[(**t).clone()], name, &mut own);
                for found in own {
                    if !out.iter().any(|(m, _)| *m == found.0) {
                        out.push(found);
                    }
                }
            }
            Type::Tuple(ts) => {
                let elem = self.tuple_element(ts);
                self.lookup_instance_methods(self.builtin.array, &[elem], name, &mut out);
            }
            Type::Proc(..) => {
                self.lookup_instance_methods(self.builtin.proc_, &[], name, &mut out);
            }
            // One read as a class object's type, `As(Type[Foo])`: the
            // bound's methods (#1691, decided (a)), its class methods, an
            // active extension's, and `Class`'s; a name they lack, its
            // other bounds' (a class test narrowing it, `A & M`, as on a
            // written `Type[Foo]` after the same test). Any other,
            // `Unreadable` too: its instance side only (#1753).
            Type::Param(p) => match self.class_object_reading(recv) {
                ClassObjectReading::As(bound) => {
                    let found = self.lookup_methods(&bound, name);
                    if !found.is_empty() {
                        return found;
                    }
                    out = self.lookup_param_instance(*p, name);
                }
                _ => out = self.lookup_param_instance(*p, name),
            },
            Type::Void => return self.lookup_methods(&self.nil(), name),
            Type::Union(_) | Type::Nothing | Type::Var(_) => {}
        }
        out
    }

    fn lookup_instance_methods(
        &self,
        id: ClassId,
        args: &[Type],
        name: &str,
        out: &mut Vec<(MethodId, HashMap<TypeParamId, Type>)>,
    ) {
        let mut at = Vec::new();
        self.lookup_instance_methods_at(id, args, name, &mut at);
        out.extend(at.into_iter().map(|(m, s, _)| (m, s)));
    }

    /// `lookup_instance_methods`, each method with the instantiation of
    /// the ancestor it was found at (`R < Q[Int]`'s `Q[Int]` for a method
    /// of `Q` or of an extension of it).
    fn lookup_instance_methods_at(
        &self,
        id: ClassId,
        args: &[Type],
        name: &str,
        out: &mut Vec<(MethodId, HashMap<TypeParamId, Type>, Type)>,
    ) {
        let exts = self.active_extension_ids();
        for (anc, anc_args) in self.ancestors(id, args) {
            // Extensions on this ancestor take precedence over its own
            // methods (lexically scoped override).
            for ext_id in &exts {
                let ext = &self.extensions[*ext_id as usize];
                if ext.target != anc {
                    continue;
                }
                if let Some(ids) = ext.methods.get(name) {
                    let esubst = self.extension_subst(ext, &anc_args);
                    for m in ids.iter().filter(|m| !self.method(**m).singleton) {
                        out.push((*m, esubst.clone(), Type::Class(anc, anc_args.clone())));
                    }
                }
            }
            if let Some(ids) = self.class(anc).methods.get(name) {
                let subst = self.class_subst(anc, &anc_args);
                for m in ids {
                    out.push((*m, subst.clone(), Type::Class(anc, anc_args.clone())));
                }
            }
        }
    }

    /// The first name of a relative constant path, looked up from
    /// `scope` outwards (docs/01 §3): at each level, its own members, then
    /// its ancestors' (the superclass chain and included modules, in
    /// `World::ancestors` order), then, at a library cog's root, the
    /// cog's imports; last the top level (inside a library, without the
    /// application's names).
    ///
    /// `Ambiguous` where the first hit is an ancestor's member and an
    /// enclosing level's own member or a cog root's import, later in the
    /// walk, is another one (#1105): what is written nearest and what is
    /// inherited disagree, and the program writes the one it means in
    /// full. A class's own members, two ancestors (their order is the
    /// method resolution order), the same thing found both ways (through
    /// a constant aliasing it too) and the top level are never ambiguous.
    pub fn resolve_member(&self, scope: Option<ClassId>, name: &str) -> Lookup {
        let mut cur = scope;
        let mut in_library = false;
        // The ancestor's member found first: (it, the ancestor, the level).
        let mut inherited: Option<(Member, ClassId, ClassId)> = None;
        let lexical_after =
            |found: Member, inherited: &Option<(Member, ClassId, ClassId)>, from: Origin| {
                match inherited {
                    None => Lookup::Found(found),
                    // The same thing both ways (a constant naming the class the
                    // ancestor has, say): today's answer, the inherited one.
                    Some((m, _, _)) if self.through_alias(*m) == self.through_alias(found) => {
                        Lookup::Found(*m)
                    }
                    Some((m, through, at)) => Lookup::Ambiguous(Ambiguity {
                        name: name.to_string(),
                        scope,
                        inherited: *m,
                        through: *through,
                        at: *at,
                        lexical: found,
                        from,
                    }),
                }
            };
        while let Some(cid) = cur {
            if let Some(m) = self.class(cid).members.get(name) {
                return lexical_after(*m, &inherited, Origin::Member(cid));
            }
            if inherited.is_none() {
                // Members of ancestors (inherited constants).
                for anc in self.ancestor_ids(cid) {
                    if let Some(m) = self.class(anc).members.get(name) {
                        inherited = Some((*m, anc, cid));
                        break;
                    }
                }
            }
            if let Some(cog) = self.class(cid).cog {
                if let Some(root) = self.cogs[cog as usize].imports.get(name) {
                    return lexical_after(Member::Class(*root), &inherited, Origin::Import(cid));
                }
                in_library = true;
            }
            cur = self.class(cid).parent;
        }
        if let Some((m, _, _)) = inherited {
            return Lookup::Found(m);
        }
        if in_library && self.app_names.contains(name) {
            return Lookup::Unknown;
        }
        match self.top.get(name) {
            Some(m) => Lookup::Found(*m),
            None => Lookup::Unknown,
        }
    }

    /// The error for an ambiguous bare name (`Lookup::Ambiguous`, #1105):
    /// both things in full and where each comes from.
    pub fn ambiguity_message(&self, a: &Ambiguity) -> String {
        let full = |m: Member| match m {
            Member::Class(c) => format!("`{}`", self.class(c).name),
            Member::Const(c) => {
                let k = &self.consts[c as usize];
                match k.owner {
                    Some(o) => format!("`{}::{}`", self.class(o).name, k.name),
                    None => format!("`{}`", k.name),
                }
            }
            Member::Alias(id) => {
                let al = &self.aliases[id as usize];
                match al.owner {
                    Some(o) => format!("the type alias `{}::{}`", self.class(o).name, al.name),
                    None => format!("the type alias `{}`", al.name),
                }
            }
        };
        let kind = |c: ClassId| {
            if self.class(c).kind == ClassKind::Module {
                "module"
            } else {
                "class"
            }
        };
        let lexical = match a.from {
            Origin::Member(c) => format!(
                "a member of the enclosing {} `{}`",
                kind(c),
                self.class(c).name
            ),
            Origin::Import(root) => {
                let cog = self
                    .class(root)
                    .cog
                    .map(|i| self.cogs[i as usize].name.clone())
                    .unwrap_or_default();
                format!("a cog that `{cog}`'s manifest names")
            }
        };
        let through = self.class(a.through).name.clone();
        let inherited = if Some(a.at) != a.scope {
            format!(
                "from `{through}`, an ancestor of the enclosing {} `{}`",
                kind(a.at),
                self.class(a.at).name
            )
        } else if self.class(a.through).kind == ClassKind::Module {
            format!("from the included module `{through}`")
        } else {
            format!("inherited from `{through}`")
        };
        format!(
            "`{}` names two things here: {}, {lexical}, and {}, {inherited}; write the one you mean in full",
            a.name,
            full(a.lexical),
            full(a.inherited)
        )
    }

    /// The first name of an absolute path (`::X`) in `scope`: the top
    /// level as the code there sees it. Inside a library cog, the keys of
    /// its own manifest, then the top level without the application's
    /// names (its own declarations are `cog::X`); elsewhere, the top
    /// level. A cog's `::X` thus means what its own manifest says, whatever
    /// the application calls its cogs, and reaches a key or a standard
    /// class that a declaration of the cog hides (docs/10 §6).
    pub fn resolve_absolute(&self, scope: Option<ClassId>, name: &str) -> Option<Member> {
        let Some(root) = self.cog_root(scope) else {
            return self.top.get(name).copied();
        };
        if let Some(cog) = self.class(root).cog {
            if let Some(dep) = self.cogs[cog as usize].imports.get(name) {
                return Some(Member::Class(*dep));
            }
        }
        if self.app_names.contains(name) {
            return None;
        }
        self.top.get(name).copied()
    }

    /// The root module of the library cog that `scope` is in; `None` in
    /// the application, a script or the standard library.
    pub fn cog_root(&self, scope: Option<ClassId>) -> Option<ClassId> {
        let mut cur = scope;
        while let Some(cid) = cur {
            if self.class(cid).cog.is_some() {
                return Some(cid);
            }
            cur = self.class(cid).parent;
        }
        None
    }

    /// The first step of a `cog::` path (or `cog` itself, with no names):
    /// a member of the cog's root module, or of the top level in the
    /// application.
    pub fn resolve_cog_path_start(
        &self,
        scope: Option<ClassId>,
        path: &quarz_syntax::ast::ConstPath,
    ) -> Result<Member, String> {
        let root = self.cog_root(scope);
        let Some(first) = path.names.first() else {
            return match root {
                Some(root) => Ok(Member::Class(root)),
                None => Err(
                    "`cog` is the top level here (the application or a script), not a module"
                        .to_string(),
                ),
            };
        };
        // (A library's own declarations, then its manifest's keys.)
        let found = match root {
            Some(root) => self.class(root).members.get(first).copied().or_else(|| {
                let cog = self.class(root).cog?;
                self.cogs[cog as usize]
                    .imports
                    .get(first)
                    .map(|d| Member::Class(*d))
            }),
            None => self.top.get(first).copied(),
        };
        found.ok_or_else(|| match root {
            Some(root) => format!(
                "unknown constant `{first}` in `cog` ({})",
                self.class(root).name
            ),
            None => format!("unknown constant `{first}` at the top level"),
        })
    }

    /// A constant whose initializer is a constant path naming a class or
    /// module (`Short = Some::Long::Name`) stands for that class in
    /// constant paths and types; any other member is returned unchanged.
    /// For a `Meta::ClassDef[X]` (a static def's `self`, docs/14), the
    /// class it stands for: `X`; `None` for other types. Read by method
    /// lookup (`X`'s class methods first), `Self` in a class method called
    /// on it, and `new` on it (constructing `X`). Not for `Cog`, the other
    /// subclass of `Type`: a `Cog` is a `Type[Object]` (`type_instance`),
    /// but it stands for no class whose class methods, `Self` or `new` a
    /// call on it could take (a cog root is a module: its value would get
    /// `Object`'s, and `c.new` would check as `Object.new`, #744).
    /// The class a run-time test of a value of type `t` sees: its class,
    /// `Array` for a tuple, `Proc` for a procedure, `Class` for a class
    /// object (`Type[Foo]`, `Type[T]`: two of them a test cannot tell
    /// apart). `None` for a type no test reads at one class.
    pub fn test_class(&self, t: &Type) -> Option<ClassId> {
        let b = &self.builtin;
        match t {
            Type::Class(c, _) => Some(*c),
            Type::Tuple(_) => Some(b.array),
            Type::Proc(..) => Some(b.proc_),
            Type::ClassObject(..) | Type::TypeOf(_) => Some(b.class_),
            _ => None,
        }
    }

    /// The type a type parameter `p` is read at where its class is asked
    /// for (a union call's table, an interpolation's `to_s`, its class
    /// side, `class_object_reading`): its single bound, when a run-time
    /// test can tell that bound's class (`test_class`). `None` otherwise:
    /// no bound, or several, here or down a chain of single parameter
    /// bounds (approximations, #1645, #1657, #1753).
    pub fn param_bound(&self, p: TypeParamId) -> Option<Type> {
        // (A single bound that is itself a parameter is followed to its
        // own, `B <: A`, `A <: Q[Int]` read at `Q[Int]`, #1657; the
        // visited set stops a cycle the declaration check refuses.)
        let mut seen = vec![p];
        let mut at = p;
        loop {
            match self.param_bounds(at).as_slice() {
                [Type::Param(q)] if !seen.contains(q) => {
                    seen.push(*q);
                    at = *q;
                }
                [b] if self.test_class(b).is_some() => return Some(b.clone()),
                _ => return None,
            }
        }
    }

    /// `t` as the class side and the run-time tables read it, the one
    /// reading of "a type parameter whose values are class objects"
    /// (#1691, decided (a); #1753, decided 2026-12-12). Of the class
    /// objects' types (`Type[Foo]`, `Type[U]`) in the parameter's bound
    /// closure (`bound_closure`, narrowed bounds included):
    /// - none: `No`;
    /// - one below every other by `is_subtype`, the least: `As(it)`, the
    ///   parameter read exactly as that type written: its lookup
    ///   (`lookup_methods`), `Self` in a class method found so (its
    ///   instances), and the call's, `!`'s, interpolation's and `&:name`'s
    ///   tables. A narrowed `A & Type[Own]` reads as `Type[Own]`, a
    ///   `Type[Foo] & Shareable` as `Type[Foo]`; other bounds do not count;
    /// - several and no least one: `Unreadable`, its instance side alone,
    ///   no class-side method. An approximation that refuses more: a
    ///   `Type[U]` narrowed by a class unrelated to `U`, two modules'
    ///   class objects, a generic class's at different arguments (their
    ///   meet would read them, left until a program needs it, #1753).
    pub fn class_object_reading(&self, t: &Type) -> ClassObjectReading {
        let Type::Param(p) = t else {
            return ClassObjectReading::No;
        };
        let objects: Vec<Type> = self
            .bound_closure(*p)
            .into_iter()
            .filter(|b| matches!(b, Type::ClassObject(..) | Type::TypeOf(_)))
            .collect();
        if objects.is_empty() {
            return ClassObjectReading::No;
        }
        match objects
            .iter()
            .find(|t| objects.iter().all(|b| self.is_subtype(t, b)))
        {
            // (A bound that mentions `Self` is refused at the declaration
            // of a method an override may replace, #1761: one that is
            // left, a `data` type's, runs no override; through it only
            // `Type`'s own methods are found, `Self` there having no
            // class side of its own.)
            Some(least) => ClassObjectReading::As(least.clone()),
            None => ClassObjectReading::Unreadable,
        }
    }

    /// Walk `t` at polarity `pol` (1 covariant, -1 contravariant, 0 both),
    /// calling `report` for each of `params` met where its declared
    /// variance does not allow it: an argument of a class takes the
    /// class's parameter's variance (`out` keeps the polarity, `in` flips
    /// it, an unmarked one makes it 0), a procedure's parameters and
    /// receiver flip it, `Type[T]` keeps it. The checker's variance check
    /// of a class's `out`/`in` parameters (`Declarer::check_variance`)
    /// and where `Self` may appear (`self_occurs_contravariantly`) read it.
    pub fn variance_walk(
        &self,
        t: &Type,
        pol: i8,
        params: &[(TypeParamId, Variance, String)],
        report: &mut dyn FnMut(&str, i8),
    ) {
        match t {
            Type::Param(p) => {
                if let Some((_, v, name)) = params.iter().find(|(id, _, _)| id == p) {
                    let ok = match v {
                        Variance::Covariant => pol > 0,
                        Variance::Contravariant => pol < 0,
                        Variance::Invariant => true,
                    };
                    if !ok {
                        report(name, pol);
                    }
                }
            }
            Type::Class(c, args) | Type::ClassObject(c, args) => {
                let cps = &self.class(*c).type_params;
                for (i, a) in args.iter().enumerate() {
                    let v = cps.get(i).map_or(Variance::Invariant, |p| p.variance);
                    let pol = match v {
                        Variance::Covariant => pol,
                        Variance::Contravariant => -pol,
                        Variance::Invariant => 0,
                    };
                    self.variance_walk(a, pol, params, report);
                }
            }
            Type::Union(ms) | Type::Tuple(ms) => {
                for m in ms {
                    self.variance_walk(m, pol, params, report);
                }
            }
            // `Type[T]` is covariant in `T`.
            Type::TypeOf(t) => self.variance_walk(t, pol, params, report),
            Type::Proc(recv, ps, r, _, kws) => {
                if let Some(recv) = recv {
                    self.variance_walk(recv, -pol, params, report);
                }
                for p in ps.iter().chain(kws.iter().map(|k| &k.ty)) {
                    self.variance_walk(p, -pol, params, report);
                }
                self.variance_walk(r, pol, params, report);
            }
            _ => {}
        }
    }

    /// Whether `Self` occurs in `t` at polarity `pol` other than
    /// covariantly: the one rule of where `Self` may appear in an
    /// overridable method's signature, "`Self` occurs only covariantly"
    /// (#1765 (b), #1767 (a), decided 2026-12-12). A caller meets the
    /// signature with `Self` read as the receiver's static class, while
    /// an override runs with a narrower `Self`: where a value goes in to
    /// it, the override would receive its parent's. Over resolved types
    /// (an alias expanded), by `variance_walk` with `Self` as an `out`
    /// parameter: a parameter's and the block's type are asked at -1,
    /// the result at 1, a type parameter's bound at 0 (anywhere, #1761
    /// (C)), a field a generated writer sets at -1.
    pub fn self_occurs_contravariantly(&self, t: &Type, pol: i8) -> bool {
        let params = [(
            crate::declare::SELF_PARAM,
            Variance::Covariant,
            "Self".to_string(),
        )];
        let mut found = false;
        self.variance_walk(t, pol, &params, &mut |_, _| found = true);
        found
    }

    pub fn class_object_instance(&self, t: &Type) -> Option<Type> {
        match t {
            Type::Class(id, _) if *id == self.builtin.meta_classdef => self.type_instance(t),
            _ => None,
        }
    }

    /// For an instance type of a subclass of `Type` (`Meta::ClassDef[X]`,
    /// `Cog`), the argument of its `Type` ancestor: what its values are
    /// class objects of (`X`; `Object` for `Cog < Type[Object]`). `None`
    /// for other types. The subtyping relation reads it
    /// (`is_subtype`, `Checker::coerce`): such a value is a `Type[that]`.
    pub fn type_instance(&self, t: &Type) -> Option<Type> {
        let Type::Class(id, args) = t else {
            return None;
        };
        if *id == self.builtin.class_ || !self.class_is_a(*id, self.builtin.class_) {
            return None;
        }
        self.ancestors(*id, args)
            .into_iter()
            .find(|(a, _)| *a == self.builtin.class_)
            .and_then(|(_, aa)| aa.first().cloned())
    }

    /// Whether a `static` statement in `file` may run a `static def`
    /// declared in `callee_file` (docs/14 §2): one of the standard
    /// library, of a cog the file's cog depends on (transitively), or, in
    /// a script, of a file loaded before it. `Err` says where the callee
    /// is.
    pub fn static_callee_allowed(&self, file: u32, callee_file: u32) -> Result<(), StageRefusal> {
        let group = |f: u32| self.file_groups.get(&f).cloned();
        let callee = group(callee_file);
        if callee_file == 0 || matches!(callee, Some(UnitGroup::Std(_))) {
            return Ok(());
        }
        match (group(file), callee) {
            (Some(UnitGroup::Cog(a)), Some(UnitGroup::Cog(b))) if a == b => Err(StageRefusal::Cog),
            (Some(UnitGroup::Cog(a)), Some(UnitGroup::Cog(b))) => {
                if self.cog_depends_on(a, b) {
                    Ok(())
                } else {
                    Err(StageRefusal::OtherCog(self.cogs[b as usize].name.clone()))
                }
            }
            // The application depends on every cog of its movement.
            (Some(UnitGroup::App), Some(UnitGroup::Cog(_))) => Ok(()),
            (_, Some(UnitGroup::App)) if !self.cogs.is_empty() => Err(StageRefusal::App),
            // A script: the files it (transitively) requires are loaded
            // before it.
            _ => {
                if callee_file < file {
                    Ok(())
                } else {
                    Err(StageRefusal::File)
                }
            }
        }
    }

    /// How a member generated by the statement at `span` names it, when
    /// that statement is an `inherited` hook's (`StaticStmt::hook`,
    /// written nowhere, its span the class's): "`Base.inherited` (run for
    /// `Post`)"; `None` for a statement written in a class body, which is
    /// named by its source line.
    pub fn hook_statement_label(&self, span: Span) -> Option<String> {
        let s = self
            .static_stmts
            .iter()
            .find(|s| s.span == span && s.hook.is_some())?;
        let hook = self.method(s.hook?);
        Some(format!(
            "{}.inherited (run for {})",
            self.class(hook.owner).name,
            self.class(s.class).name
        ))
    }

    /// Whether cog `a` imports cog `b`, directly or through its imports.
    fn cog_depends_on(&self, a: u32, b: u32) -> bool {
        let index_of_root = |root: ClassId| {
            self.cogs
                .iter()
                .position(|c| c.root == Some(root))
                .map(|i| i as u32)
        };
        let mut seen = vec![false; self.cogs.len()];
        let mut work = vec![a];
        while let Some(c) = work.pop() {
            if c as usize >= seen.len() || seen[c as usize] {
                continue;
            }
            seen[c as usize] = true;
            for root in self.cogs[c as usize].imports.values() {
                if let Some(i) = index_of_root(*root) {
                    if i == b {
                        return true;
                    }
                    work.push(i);
                }
            }
        }
        false
    }

    pub fn through_alias(&self, member: Member) -> Member {
        let mut member = member;
        // A chain of aliases is followed a few steps (a cycle is not
        // followed at all: its initializer fails when it runs).
        for _ in 0..16 {
            let Member::Const(id) = member else {
                return member;
            };
            match self.const_alias_step(id) {
                Some(next) => member = next,
                None => return member,
            }
        }
        member
    }

    fn const_alias_step(&self, id: ConstId) -> Option<Member> {
        let info = &self.consts[id as usize];
        let quarz_syntax::ast::ExprKind::Const(path) = &info.value.as_ref()?.kind else {
            return None;
        };
        let mut member = if path.cog {
            self.resolve_cog_path_start(info.owner, path).ok()?
        } else if path.absolute {
            self.resolve_absolute(info.owner, path.names.first()?)?
        } else {
            // (An ambiguous name: no alias step; the checker reports it
            // at the constant's value.)
            self.resolve_member(info.owner, path.names.first()?)
                .found()?
        };
        for name in path.names.get(1..).unwrap_or_default() {
            let Member::Class(cid) = self.through_alias_shallow(member) else {
                return None;
            };
            member = self.class(cid).members.get(name).copied().or_else(|| {
                self.ancestor_ids(cid)
                    .into_iter()
                    .find_map(|anc| self.class(anc).members.get(name).copied())
            })?;
        }
        match member {
            Member::Class(_) => Some(member),
            Member::Const(c) if c != id => Some(member),
            _ => None,
        }
    }

    /// One step of `through_alias`, for the prefixes of an alias's own path.
    fn through_alias_shallow(&self, member: Member) -> Member {
        match member {
            Member::Const(id) => self.const_alias_step(id).unwrap_or(member),
            _ => member,
        }
    }

    /// The standard library's classes and modules called `name` (a full
    /// name, `JSON::Serializable`), declared by the prelude or a std
    /// module's file, never a program's or a cog's class of that name
    /// (#1333): what the tables of std names (`quarz_ir::STD_METHOD_IDS`,
    /// `JSON_STD_CLASSES`) are resolved over.
    pub fn std_classes(&self, name: &str) -> Vec<ClassId> {
        (self.classes.iter())
            .filter(|c| c.name == name && (c.file == 0 || self.std_files.contains(&c.file)))
            .map(|c| c.id)
            .collect()
    }

    /// The file of the std module `module` (`json`; `prelude` is file 0),
    /// if the program loads it: where the tables of std names
    /// (`quarz_ir::STD_METHOD_IDS`, `JSON_STD_CLASSES`) find their
    /// classes, so that a class the table misnames is an error once its
    /// module is loaded, never read as "not loaded".
    pub fn std_module_file(&self, module: &str) -> Option<u32> {
        match module {
            "prelude" => Some(0),
            _ => self.std_module_files.get(module).copied(),
        }
    }

    /// The standard library's one class or module called `name`
    /// (`std_classes`), if its module is loaded.
    pub fn std_class(&self, name: &str) -> Option<ClassId> {
        match self.std_classes(name).as_slice() {
            [c] => Some(*c),
            _ => None,
        }
    }

    /// What `JSON.generate` does with a value of class `c` without asking
    /// it (#1333): the class of `quarz_ir::JSON_STD_CLASSES` it is (or is
    /// below, for an entry whose subclasses and variants count) with the
    /// table's outcome; a cog's `native class` refused (`Value::Native`);
    /// `None` for any other class, whose values are objects the generator
    /// writes by `to_json` when the class conforms
    /// (`json_serializable_classes`), else as an object. The one rule
    /// `natives/json.rs` follows (by the value's kind, and by
    /// `RtWorld::json_native_classes` for the objects), checked against it
    /// under `QUARZ_VERIFY`.
    pub fn json_written_as(&self, c: ClassId) -> Option<(ClassId, quarz_ir::JsonWrite)> {
        if self.class(c).is_native {
            return Some((c, quarz_ir::JsonWrite::Refused));
        }
        (quarz_ir::JSON_STD_CLASSES.iter()).find_map(|&(module, name, write, below)| {
            let file = self.std_module_file(module)?;
            let k = (self.std_classes(name).into_iter()).find(|&k| self.class(k).file == file)?;
            (c == k || below && self.class_is_a(c, k)).then_some((k, write))
        })
    }

    /// The witness the run time dispatches `JSON::Serializable#to_json` to
    /// for every value of class `c`, when there is one (#1333): the witness
    /// record's entry for `c` (`witnesses_of`), unless the conformance it
    /// comes from is a conditional extension's whose bounds do not hold for
    /// every value of `c` (`extension_bounds_hold` over `c`'s own
    /// instantiation of the extension's target, `ancestors`): the row is
    /// by class, and the run time cannot test the bound (#1340).
    pub fn json_witness(&self, c: ClassId) -> Option<MethodId> {
        let ser = self.std_class("JSON::Serializable")?;
        let req = *self.class(ser).methods.get("to_json")?.first()?;
        let (_, _, wit, ext) = self.witnesses_of(c).into_iter().find(|e| e.1 == req)?;
        let wit = wit?;
        let exts = [ext, self.method(wit).extension];
        for e in exts.into_iter().flatten() {
            let e = &self.extensions[e as usize];
            let args = (self.ancestors(c, &self.own_args(c)).into_iter())
                .find(|(k, _)| *k == e.target)
                .map(|(_, a)| a)?;
            if !self.in_run_time_view(|| self.extension_bounds_hold(e, &args)) {
                return None;
            }
        }
        Some(wit)
    }

    /// Whether a range test against a range of `t` (a class or module
    /// type) compares a value of `t`'s class whatever the test's site
    /// (#1601): a range test is a run-time cast of the subject to `t`
    /// before `<=>(other: t)`, exact only where a test of a value of any
    /// type (`Object`) against `t` tells exactly, the question
    /// `Checker::check_testable` reports from (`untestable`: no type
    /// arguments the run time does not see, no promise of `Shareable`, no
    /// conditional extension's module). A type parameter is not exact.
    pub fn compares_exactly(&self, t: &Type) -> bool {
        self.untestable(&self.object(), t, false, &[]).is_none()
    }

    /// What a run-time range test compares a value with before it sends a
    /// `<=>` of the program's (`RtWorld::compares_with`, #1413): each
    /// class (not a module) that is `Comparable[T]` at run time
    /// (`resolution` in `View::Override`: every extension's include, a
    /// conditional extension's with its bound assumed, as the run time
    /// cannot see the type arguments it is conditional on), with the
    /// classes a value of its `T` is of: `T`'s class or module (tested by
    /// run-time membership), each member of a union, a type parameter's
    /// first bound. A class may have several rows. A `T` that is none of
    /// these (a parameter with no bound, a tuple) gives no row, and the
    /// run time's reader stops there with an internal error. Sorted.
    ///
    /// Each row says whether it is exact (#1601): the run time tests the
    /// value's class only (an object carries its class; `RtType::Elems` is
    /// for the built-in collections), so a value of the row's class is one
    /// the bound's `<=>` takes only where `compares_exactly` says a class
    /// test tells, and the row is not a type parameter's bound (a value of
    /// the bound's class need not be the parameter). A value of an exact
    /// row is compared; one of an inexact row only raises a `TypeError`.
    pub fn compares_with(&self) -> Vec<(ClassId, ClassId, bool)> {
        (self.classes.iter())
            .flat_map(|c| {
                self.compares_with_of(c.id)
                    .into_iter()
                    .map(move |(k, exact)| (c.id, k, exact))
            })
            .collect()
    }

    /// Class `c`'s entry of `compares_with` (for the classes a `static`
    /// statement's generation rebuilt, `Kept::sync`).
    /// Sorted, a class once: exact when some row of it is (the rows are
    /// alternatives). Empty for a class that is not `Comparable`.
    pub fn compares_with_of(&self, c: ClassId) -> Vec<(ClassId, bool)> {
        let info = self.class(c);
        if matches!(info.kind, ClassKind::Module | ClassKind::Main) {
            return Vec::new();
        }
        let cmp = self.builtin.comparable;
        let Some((_, args)) = self
            .resolution(c, &self.own_args(c), View::Override)
            .into_iter()
            .find(|(m, _)| *m == cmp)
        else {
            return Vec::new();
        };
        let mut rows = Vec::new();
        if let Some(t) = args.first() {
            self.compared_classes(info, t, true, &mut rows);
        }
        rows.sort_unstable();
        let mut out: Vec<(ClassId, bool)> = Vec::new();
        for (k, exact) in rows {
            match out.last_mut() {
                Some(last) if last.0 == k => last.1 |= exact,
                _ => out.push((k, exact)),
            }
        }
        out
    }

    /// The classes and modules a value of `t` is of, for `compares_with_of`
    /// (`t` in class `info`'s parameters): a class or module itself, each
    /// member of a union, a type parameter's first bound.
    ///
    /// Several bounds (`T <: A & B`): only the first is a row, an inexact
    /// one as every row from a parameter is, so a value that is an `A`
    /// raises (#1601). `exact`: whether `t` is no type parameter's bound.
    fn compared_classes(
        &self,
        info: &ClassInfo,
        t: &Type,
        exact: bool,
        out: &mut Vec<(ClassId, bool)>,
    ) {
        match t {
            Type::Class(k, _) => out.push((*k, exact && self.compares_exactly(t))),
            Type::Union(ms) => {
                for m in ms {
                    self.compared_classes(info, m, exact, out);
                }
            }
            Type::Param(p) => {
                let bound = (info.type_params.iter())
                    .find(|q| q.id == *p)
                    .and_then(|q| q.bounds.first());
                if let Some(b) = bound {
                    self.compared_classes(info, b, false, out);
                }
            }
            _ => {}
        }
    }

    /// The classes whose objects `JSON.generate` writes by their
    /// `to_json` (#1333, decided 2026-12-01): those a run-time test "is a
    /// `JSON::Serializable`" answers yes for exactly, every value of the
    /// class whatever its type arguments (`class_is_a_at_run_time` and
    /// `runtime_test_exact` over the class's own parameters, the
    /// computation `check_testable` makes), whose witness is the same for
    /// every value too (`json_witness`), and whose values the generator
    /// does not write or refuse by itself whatever they include
    /// (`json_written_as`: the built-in values, `JSON::Value`). A class conforming
    /// only through a conditional extension is not one: the run time sees
    /// the class, not the arguments its bound needs. Empty when the `json`
    /// library is not loaded. The lowering ships it
    /// (`RtWorld::json_serializable`); the checker's `to_json` warnings
    /// read it.
    pub fn json_serializable_classes(&self) -> Vec<ClassId> {
        (self.classes.iter())
            .map(|c| c.id)
            .filter(|&c| self.json_serializable(c))
            .collect()
    }

    /// Whether class `c` is one of `json_serializable_classes` (for the
    /// classes a `static` statement's generation rebuilt, `Kept::sync`).
    pub fn json_serializable(&self, c: ClassId) -> bool {
        let Some(ser) = self.std_class("JSON::Serializable") else {
            return false;
        };
        !matches!(self.class(c).kind, ClassKind::Module | ClassKind::Main)
            && self.class_is_a_at_run_time(c, ser)
            && self.runtime_test_exact(c, &self.own_args(c), ser)
            && self.json_witness(c).is_some()
            && !matches!(
                self.json_written_as(c),
                Some((
                    _,
                    quarz_ir::JsonWrite::Itself | quarz_ir::JsonWrite::Refused
                ))
            )
    }

    /// The top-level class or module called `name`, if any.
    pub fn top_class(&self, name: &str) -> Option<ClassId> {
        match self.top.get(name).copied() {
            Some(Member::Class(id)) => Some(id),
            _ => None,
        }
    }

    pub fn member_in(&self, scope: Option<ClassId>, name: &str) -> Option<Member> {
        match scope {
            Some(cid) => self.class(cid).members.get(name).copied(),
            None => self.top.get(name).copied(),
        }
    }

    /// The `deinitialize` instances of `id` run when released: the first
    /// in its ancestors (a module's too).
    pub fn deinitializer(&self, id: ClassId) -> Option<MethodId> {
        let args: Vec<Type> = self
            .class(id)
            .type_params
            .iter()
            .map(|p| Type::Param(p.id))
            .collect();
        self.ancestors(id, &args).into_iter().find_map(|(a, _)| {
            self.class(a)
                .methods
                .get("deinitialize")
                .and_then(|ms| ms.iter().copied().find(|m| !self.method(*m).singleton))
        })
    }

    pub fn is_exception_class(&self, id: ClassId) -> bool {
        self.class_is_a(id, self.builtin.exception)
    }

    /// Whether a cog's native code may raise class `id` with a message
    /// alone (#677, docs/15): a concrete, non-generic exception class
    /// whose classes up to the nearest built-in one (the prelude's or the
    /// standard library's) declare no `initialize` and add no field, so
    /// that the runtime's construction (`Interp::make_exception`) runs no
    /// Quarz code, leaves no field unset, and makes no instance its class
    /// could not have (an abstract class has none; a generic one's would
    /// carry no type arguments). Only a class body declares either: a
    /// module and an extension can declare neither an `initialize` nor a
    /// field, so the superclass chain is all there is to walk
    /// (`RtClass::raisable_by_native`).
    pub fn raisable_by_native(&self, id: ClassId) -> bool {
        if !self.is_exception_class(id)
            || self.class(id).is_abstract
            || self.class_takes_type_args(id)
        {
            return false;
        }
        let builtin = |c: ClassId| {
            let f = self.class(c).file;
            f == 0 || self.std_files.contains(&f)
        };
        let mut c = id;
        while !builtin(c) {
            if self.class(c).methods.contains_key("initialize") {
                return false;
            }
            match &self.class(c).superclass {
                Some(Type::Class(s, _)) => c = *s,
                _ => return false,
            }
        }
        self.all_fields(id).len() == self.all_fields(c).len()
    }

    /// Whether class `id` has type parameters: its own (a generic class,
    /// module or `data` type), or, for a variant, its enum's. Its class
    /// value then carries no type arguments at run time
    /// (`RtClass::generic`, which `Type#cast?` reads, #944).
    pub fn class_takes_type_args(&self, id: ClassId) -> bool {
        let class = self.class(id);
        !class.type_params.is_empty()
            || class
                .variant_of
                .is_some_and(|e| !self.class(e).type_params.is_empty())
    }

    /// Whether every value of class `id` (its subclasses' included) is an
    /// object, one allocation of a header and fields: a `data` type, an
    /// enum or a variant, an exception, or a class all of whose
    /// ancestors are `Object`, modules, exceptions or classes declared
    /// outside the prelude. Not `Object` itself, nor a module or a
    /// built-in class (their values may be numbers, strings, arrays...).
    /// Compiled code relies on it to read such a value's allocation
    /// without a tag test (`RtClass::objects`).
    pub fn instances_are_objects(&self, id: ClassId) -> bool {
        let class = self.class(id);
        // A native class's values hold the cog's data (`Value::Native`),
        // with no object header (docs/15).
        if class.is_native {
            return false;
        }
        match class.kind {
            ClassKind::Data | ClassKind::Enum | ClassKind::Variant => true,
            ClassKind::Class => {
                id != self.builtin.object
                    && self.with_resolution(id, &[], View::Static, |r| {
                        r.ids().all(|a| {
                            let ac = self.class(a);
                            a == self.builtin.object
                                || ac.kind == ClassKind::Module
                                || self.is_exception_class(a)
                                || (ac.file != 0 && ac.kind == ClassKind::Class)
                        })
                    })
            }
            ClassKind::Module | ClassKind::Main => false,
        }
    }

    /// Whether a value of type `t` is immutable for the `!` rule (docs/01,
    /// assignment): `x.foo!` rebinds `x` only then (a `foo!` of its own
    /// is called as any method). The built-in immutable types (docs/03
    /// §2), tuples, class objects, and a class whose values are objects (`data`, enums,
    /// exceptions, the program's classes) with no `var` field, judged on
    /// the class named (a subclass that adds one does not change it); a
    /// union when every member is, a type parameter when a bound is.
    /// Not Shareable's notion: a field may hold a mutable object here.
    pub fn bang_immutable(&self, t: &Type) -> bool {
        match t {
            Type::Class(id, _) => self.immutable_class(*id),
            // A class object (`Type[T]`, `T` a class or a parameter) holds no
            // state to change.
            Type::Tuple(_) | Type::ClassObject(..) | Type::TypeOf(_) => true,
            Type::Union(ms) => ms.iter().all(|m| self.bang_immutable(m)),
            Type::Param(p) => self.param_bounds(*p).iter().any(|b| self.bang_immutable(b)),
            _ => false,
        }
    }

    /// `bang_immutable` for the values of class `id`.
    fn immutable_class(&self, id: ClassId) -> bool {
        let b = &self.builtin;
        [
            b.nil, b.bool_, b.int, b.integer, b.float, b.string, b.symbol, b.array, b.hash, b.set,
            b.range, b.regexp, b.bytes, b.class_,
        ]
        .contains(&id)
            || self.instances_are_objects(id) && self.all_fields(id).iter().all(|(f, _)| !f.mutable)
    }

    /// Whether values of the type may be shared between tasks.
    pub fn is_shareable(&mut self, t: &Type) -> bool {
        match t {
            Type::Nothing | Type::Void => true,
            Type::Class(id, args) => {
                let id = *id;
                if !self.class_shareable(id) {
                    return false;
                }
                // A handle's type arguments are no values (docs/14 §5).
                if id == self.builtin.meta_field_ref || id == self.builtin.meta_method {
                    return true;
                }
                if args.is_empty() {
                    return true;
                }
                // The built-in containers (and a `Quoted`, as its
                // procedure type) hold what their arguments say.
                if self.is_value_class(id) || id == self.builtin.quoted {
                    return args.clone().iter().all(|a| self.is_shareable(a));
                }
                match self.class(id).kind {
                    // A `data` type or an enum holds its fields, with the
                    // arguments put in (docs/03 §5): `ModelOps[T]` whose
                    // only `T` is in a `shareable` procedure type is
                    // Shareable whatever `T` is.
                    ClassKind::Data | ClassKind::Enum | ClassKind::Variant => {
                        self.instance_shareable(id, args)
                    }
                    // A class that promises Shareable keeps the promise for
                    // every argument: its fields were checked for any
                    // (`shareable_violation`).
                    ClassKind::Class | ClassKind::Main => true,
                    // A module's includers need not have (a `data` type
                    // including `Shareable` too is Shareable by its
                    // fields): by its arguments.
                    ClassKind::Module => args.clone().iter().all(|a| self.is_shareable(a)),
                }
            }
            Type::ClassObject(_, _) | Type::TypeOf(_) => true,
            Type::Union(ms) | Type::Tuple(ms) => ms.clone().iter().all(|m| self.is_shareable(m)),
            Type::Proc(_, _, _, shareable, _) => *shareable,
            // `Self`: as shareable as the class it stands for.
            Type::Param(p) if *p == u32::MAX => match self.self_bound.clone() {
                Some(b) => self.is_shareable(&b),
                None => false,
            },
            // A parameter is Shareable when a bound makes every type it
            // admits Shareable: `Shareable` itself, a class or module that
            // promises it (its descendants and includers must keep the
            // promise: `check_shareable_promise`), or a `data` type or
            // enum, which nothing extends, that is Shareable; another
            // parameter, by its own bounds.
            Type::Param(p) => {
                if self.shareable_assumed.contains(p) {
                    return true;
                }
                if self.shareable_params.contains(p) {
                    return false;
                }
                let bounds = self.param_bounds(*p);
                self.shareable_params.push(*p);
                let r = bounds.iter().any(|b| match b {
                    Type::Class(id, args) => {
                        let id = *id;
                        if id == self.builtin.shareable {
                            return true;
                        }
                        // A bound no class can extend (`has_no_subclass`:
                        // a `data` type, a variant, a value class,
                        // `Integer`, a std class with a native `self.new`),
                        // so a `T` there is the bound itself; or an enum,
                        // whose variants share its shareability (#1783).
                        let closed =
                            self.class(id).kind == ClassKind::Enum || self.has_no_subclass(id);
                        if self.shareable_promise(id).is_some() || closed {
                            self.shareable_assumed.push(*p);
                            let r = self.is_shareable(&Type::Class(id, args.clone()));
                            self.shareable_assumed.pop();
                            r
                        } else {
                            false
                        }
                    }
                    // (A parameter met again, through cyclic bounds, is
                    // not taken as Shareable.)
                    // (Its own arm guards against a cycle.)
                    Type::Param(_) => self.is_shareable(b),
                    _ => false,
                });
                self.shareable_params.pop();
                r
            }
            Type::Var(_) => true,
        }
    }

    /// Whether the fields of `data` type, enum or variant `id` are
    /// Shareable with its type arguments `args` put in (an enum's, its
    /// variants'). An instance met again while it is judged (a recursive
    /// type) counts as Shareable: its fields decide.
    fn instance_shareable(&mut self, id: ClassId, args: &[Type]) -> bool {
        let key = Type::Class(id, args.to_vec());
        if let Some(&known) = self.shareable_instance_known.get(&key) {
            return known;
        }
        if let Some(at) = self.shareable_instances.iter().position(|t| *t == key) {
            // (An assumption, as `class_shareable`'s for a class it is
            // deciding: not kept if that one turns out not Shareable.)
            if !self.shareable_pending.is_empty() {
                self.shareable_tentative = true;
            }
            self.shareable_instance_floor = self.shareable_instance_floor.min(at);
            return true;
        }
        // The class again with other arguments (`data N[T] = (n:
        // N[Array[T]]?, v: T)`, whose instances grow): by its arguments,
        // which holds whenever they are Shareable, and ends.
        if self
            .shareable_instances
            .iter()
            .any(|t| matches!(t, Type::Class(c, _) if *c == id))
        {
            return args.to_vec().iter().all(|a| self.is_shareable(a));
        }
        let at = self.shareable_instances.len();
        // (A positive answer leaning on a class being decided, an
        // assumption, is not definite: `shareable_tentative`.)
        let tentative = std::mem::take(&mut self.shareable_tentative);
        self.shareable_instances.push(key.clone());
        let floor = std::mem::replace(&mut self.shareable_instance_floor, usize::MAX);
        let provisional_from = self.shareable_provisional.len();
        let class = self.class(id);
        let mut by_args = self.class_subst(id, args);
        if let Some(e) = class.variant_of {
            by_args.extend(self.class_subst(e, args));
        }
        let variants = if class.kind == ClassKind::Enum {
            class.variants.clone()
        } else {
            Vec::new()
        };
        let mut ok = true;
        for (f, subst) in self.all_fields(id) {
            let ty = f.ty.subst(&subst).subst(&by_args);
            if !self.is_shareable(&ty) {
                ok = false;
                break;
            }
        }
        if ok {
            for v in variants {
                if !self.instance_shareable(v, args) {
                    ok = false;
                    break;
                }
            }
        }
        self.shareable_instances.pop();
        // What was decided Shareable meanwhile may have leaned on this
        // instance: not, if it is not (as `class_shareable` does).
        if !ok {
            self.shareable_provisional.truncate(provisional_from);
        }
        // Definite unless it leaned on an instance further out: a negative
        // always is (assumptions only add positives).
        let leaned = self.shareable_instance_floor;
        let assumed = self.shareable_tentative;
        self.shareable_tentative = tentative || assumed;
        // (Not for arguments mentioning a type parameter, `Self`
        // included: the answer depends on where it is asked, the
        // parameter's bounds and what is assumed of it.)
        if (!ok || (leaned >= at && !assumed)) && !args.iter().any(|a| a.mentions_any_param()) {
            self.shareable_instance_known.insert(key, ok);
        }
        self.shareable_instance_floor = floor.min(leaned);
        ok
    }

    /// Whether no class can inherit from `id` (a `data` type, an enum
    /// variant, a built-in value class, a class that declares a native
    /// `self.new` of its own, which `Declarer::refuse_native_new_superclasses`
    /// refuses to inherit from, #1620, #1631): there `Self` is the class
    /// itself (docs/01 §3). (Not an enum: its variants are its
    /// subclasses. Nor `Type`, a value class by its representation, which
    /// the prelude's `Cog` and `Meta::ClassDef` subclass, #1778.) Read
    /// once the class members are declared: before,
    /// `declares_native_new` does not see the `self.new`.
    pub fn has_no_subclass(&self, id: ClassId) -> bool {
        matches!(self.class(id).kind, ClassKind::Data | ClassKind::Variant)
            || (self.is_value_class(id) && id != self.builtin.class_)
            || id == self.builtin.integer
            || self.declares_native_new(id)
    }

    /// Whether class `id` is never made by a plain construct (#535): a
    /// class whose values the runtime builds, or that declares a native
    /// `self.new`, or a subclass of one (`TCPSocket < IO`, a user's
    /// `class MyR < Random`: their objects need the runtime's state too),
    /// is not (a built-in value, `is_value_class`; a class
    /// object; `Proc`, `Integer`; the prelude's `IO`, `File`,
    /// `Channel::Selector`, `Process::Child`, `Bytes::Secret` (#1342); and
    /// any class with a native
    /// `self.new`: a module's `new` reaching `Array` built "an Array that is
    /// not one", reaching `Random` a `Random` without its state, the
    /// probes behind that arm). The one rule the checker's refusal of
    /// `new`, the inherited-constructor rule and the runtime's guard
    /// (`RtClass::built_by_runtime`) read; written `new` on such a class
    /// resolves to its own `self.new` where it has one.
    pub fn built_by_runtime(&self, id: ClassId) -> bool {
        self.superclass_chain(id)
            .into_iter()
            .any(|c| self.built_by_runtime_itself(c))
    }

    /// `built_by_runtime` for class `id` itself, not its superclasses.
    fn built_by_runtime_itself(&self, id: ClassId) -> bool {
        let b = &self.builtin;
        let class = self.class(id);
        let runtime_made = [b.proc_, b.integer].contains(&id)
            || (class.file == 0
                && [
                    "IO",
                    "File",
                    "Channel::Selector",
                    "Process::Child",
                    "Bytes::Secret",
                ]
                .contains(&class.name.as_str()));
        // (And a class whose `self.new` is native: its values are the
        // runtime's, `Array`, `Random`, ...)
        self.is_value_class(id)
            || self.class_is_a(id, b.class_)
            || runtime_made
            || self.declares_native_new(id)
    }

    /// Whether class `id` itself declares a native `self.new` (`Array`,
    /// `Random`, ...): its values are the runtime's. One part of
    /// `built_by_runtime_itself`, factored out (not a variant of it) for
    /// the refusal to inherit from such a class (#1417, #1620), whose `new`
    /// would make the superclass's object.
    pub fn declares_native_new(&self, id: ClassId) -> bool {
        self.class(id)
            .singleton_methods
            .get("new")
            .is_some_and(|ids| {
                ids.iter().any(|&m| {
                    let mi = self.method(m);
                    mi.owner == id && mi.is_native
                })
            })
    }

    /// Whether the runtime's `==` and `hash` on a value of type `t` run
    /// no code of the program, at any depth (#927): a built-in value class
    /// (`is_value_class`) whose type arguments are such types; a `data`
    /// type, an enum or an enum variant compared and hashed by the
    /// built-in ones (`key_methods` finds no `==` nor `hash` of the
    /// program's: its own, an included module's, one an unconditional
    /// extension's module brings, the witness of an abstract one; an
    /// extension's own method takes no part, docs/01 §7) whose fields
    /// (with the type's arguments; every variant's, for an enum) are
    /// such types; a tuple or union of such types. The runtime compares
    /// such a value field by field in Rust (`quarz-vm`'s `Value` `Eq` and
    /// `Hash`, which ask `keys::of`, built from `key_methods`, for each
    /// object met; `Interp::values_equal`'s lookup of `==` finds only
    /// `Object#==` for it). A type met again inside itself (a recursive
    /// `data`) holds when the rest does: every answer is a conjunction.
    ///
    /// An approximation for the other types, which it refuses (the safe
    /// direction: the caller copies): a class or module (a subclass may
    /// define `==`, even where this one compares by identity), a type
    /// parameter or inference variable, a procedure, a class object. A
    /// generic `data` type's argument that no field uses is still asked.
    ///
    /// Not `Checker::equality_trusted`, which answers another question
    /// (whether a value compares with the built-in `==`, for narrowing):
    /// it looks at the outer class only (an `Array[Key]` is trusted,
    /// though its `==` runs `Key#==`) and does not ask about `hash`.
    pub fn equality_runs_no_user_code(&self, t: &Type) -> bool {
        self.equality_runs_no_user_code_in(t, &mut Vec::new())
    }

    fn equality_runs_no_user_code_in(&self, t: &Type, seen: &mut Vec<Type>) -> bool {
        match t {
            Type::Nothing => true,
            Type::Union(ms) | Type::Tuple(ms) => ms
                .iter()
                .all(|m| self.equality_runs_no_user_code_in(m, seen)),
            Type::Class(id, args) => {
                if !args
                    .iter()
                    .all(|a| self.equality_runs_no_user_code_in(a, seen))
                {
                    return false;
                }
                if self.is_value_class(*id) {
                    return true;
                }
                let class = self.class(*id);
                if !matches!(
                    class.kind,
                    ClassKind::Data | ClassKind::Enum | ClassKind::Variant
                ) {
                    return false;
                }
                if seen.contains(t) {
                    return true;
                }
                seen.push(t.clone());
                if self.key_methods(*id) != (None, None) {
                    return false;
                }
                let mut by_args = self.class_subst(*id, args);
                if let Some(e) = class.variant_of {
                    by_args.extend(self.class_subst(e, args));
                }
                let fields_ok = self.all_fields(*id).into_iter().all(|(f, subst)| {
                    let ty = f.ty.subst(&subst).subst(&by_args);
                    self.equality_runs_no_user_code_in(&ty, seen)
                });
                fields_ok
                    && (class.kind != ClassKind::Enum
                        || class.variants.clone().into_iter().all(|v| {
                            self.equality_runs_no_user_code_in(&Type::Class(v, args.clone()), seen)
                        }))
            }
            _ => false,
        }
    }

    /// Whether native `method`, called on a receiver of type `recv` with
    /// arguments of types `args` (`None`: not known, or not a positional
    /// argument), runs no code of the program: it calls nothing by name
    /// (`quarz_ir::shake::native_calls`, the one record of what a native
    /// calls), or only `==` and `hash`, on the elements or keys of an
    /// `Array`, `Set` or `Hash` (its first type argument) and on its first
    /// argument, all of whose own run none (`equality_runs_no_user_code`).
    /// The natives calling only `==` and `hash` (`Array#delete`, `Hash#put`
    /// and `#delete`, `Set#add` and `#delete`) compare or hash their first
    /// argument against the elements or keys and nothing else (`Hash#put`'s
    /// second is stored, never compared or hashed); the argument's type is
    /// the call's, not the parameter's (`Set#delete` takes any `Object`).
    /// What lets the lowering update a field or a captured local in place
    /// (`Inst::OwnedCall`), which leaves the place empty while the native
    /// runs (#927). A native's block is not asked about: a call with one
    /// is never owned.
    pub fn owned_native(&self, method: MethodId, recv: &Type, args: &[Option<&Type>]) -> bool {
        let m = self.method(method);
        if !m.is_native {
            return false;
        }
        let calls = quarz_ir::shake::native_calls(&m.native_key(self));
        if calls.is_empty() {
            return true;
        }
        if !calls.iter().all(|n| matches!(*n, "==" | "hash")) {
            return false;
        }
        let b = &self.builtin;
        let elements = match recv {
            Type::Class(c, targs) if [b.array, b.set, b.hash].contains(c) => targs
                .first()
                .is_some_and(|t| self.equality_runs_no_user_code(t)),
            _ => false,
        };
        elements
            && args
                .first()
                .copied()
                .flatten()
                .is_some_and(|t| self.equality_runs_no_user_code(t))
    }

    /// The built-in classes whose values are the runtime's own (no user
    /// fields, no `deinitialize`): what they hold is their type
    /// arguments.
    pub fn is_value_class(&self, id: ClassId) -> bool {
        let b = &self.builtin;
        [
            b.nil,
            b.bool_,
            b.int,
            b.float,
            b.string,
            b.symbol,
            b.array,
            b.hash,
            b.set,
            b.range,
            b.regexp,
            b.class_,
            b.task,
            b.channel,
            b.atom,
            b.scope,
            b.duration,
            b.bytes,
            b.time,
            b.array_builder,
            b.bytes_builder,
            b.hash_builder,
            b.string_builder,
            b.set_builder,
            b.match_data,
            b.bytes_match_data,
        ]
        .contains(&id)
    }

    /// Whether releasing a value of the type may be observed: it may hold
    /// an IO handle (closed when released) or an object whose class
    /// defines `deinitialize`. A local variable of such a type lives to
    /// the end of its scope instead of its last use. Every class and
    /// module type may (a subclass may define `deinitialize` or hold a
    /// socket; subclasses are not looked at, as for Shareable), and so
    /// may a procedure (what it captured), an enumerator and a type
    /// parameter; the built-in value classes hold what their type
    /// arguments say, and a `data` type or enum what its fields do.
    pub fn release_observable(&mut self, t: &Type) -> bool {
        match t {
            Type::Nothing
            | Type::Void
            | Type::ClassObject(_, _)
            | Type::TypeOf(_)
            | Type::Var(_) => false,
            Type::Class(id, args) => {
                let id = *id;
                let own = if self.is_value_class(id) {
                    false
                } else {
                    match self.class(id).kind {
                        ClassKind::Data | ClassKind::Enum | ClassKind::Variant => {
                            self.data_observable(id)
                        }
                        ClassKind::Class | ClassKind::Module | ClassKind::Main => true,
                    }
                };
                own || args.clone().iter().any(|a| self.release_observable(a))
            }
            Type::Union(ms) | Type::Tuple(ms) => {
                ms.clone().iter().any(|m| self.release_observable(m))
            }
            Type::Proc(..) | Type::Param(_) => true,
        }
    }

    /// Whether the fields of a `data` type, enum (any variant) or variant
    /// may hold something released observably, its own type parameters
    /// aside (`release_observable` looks at the arguments).
    fn data_observable(&mut self, id: ClassId) -> bool {
        if let Some(o) = self.class(id).observable {
            return o;
        }
        // A type it holds holds it again: not on that account.
        if self.observable_pending.contains(&id) {
            self.observable_tentative = true;
            return false;
        }
        self.observable_pending.push(id);
        let class = self.class(id);
        let enum_params = class.variant_of.map(|e| self.class(e).type_params.clone());
        let erase: HashMap<TypeParamId, Type> = class
            .type_params
            .iter()
            .chain(enum_params.iter().flatten())
            .map(|p| (p.id, Type::Nothing))
            .collect();
        let mut result = false;
        for (f, subst) in self.all_fields(id) {
            let ty = f.ty.subst(&subst).subst(&erase);
            if self.release_observable(&ty) {
                result = true;
                break;
            }
        }
        if !result && self.class(id).kind == ClassKind::Enum {
            for v in self.class(id).variants.clone() {
                if self.data_observable(v) {
                    result = true;
                    break;
                }
            }
        }
        self.observable_pending.pop();
        // A negative answer that assumed an enclosing type's is kept only
        // once the outermost is done.
        if result || self.observable_pending.is_empty() || !self.observable_tentative {
            self.class_mut(id).observable = Some(result);
        }
        if self.observable_pending.is_empty() {
            self.observable_tentative = false;
        }
        result
    }

    /// Whether values of class `id` (with any Shareable type arguments)
    /// may be shared. A `data` type, enum or variant is when its fields
    /// allow it (an enum: all its variants); a class or module only when
    /// it promises so with `include Shareable` (itself or an ancestor),
    /// which `declare` holds every class to where it is defined, so that
    /// a value of a Shareable type is Shareable whatever subclass it is
    /// of. (Deriving it from the fields of a class would make it depend
    /// on subclasses defined anywhere in the program.)
    fn class_shareable(&mut self, id: ClassId) -> bool {
        if let Some(s) = self.class(id).shareable {
            return s;
        }
        // A `Quoted[P]` is as shareable as `P` (docs/14 §6): a block given
        // for a `shareable` procedure type captures shareable values only,
        // which its `captures` (an `Array[Object]`) then hold.
        if id == self.builtin.quoted {
            return true;
        }
        // A type it holds holds it again: Shareable on that account, but a
        // positive answer that assumed an enclosing type's is kept only
        // once the outermost is done (as `data_observable`'s negative
        // ones): `data A = (b: B?, c: Counter)` with `data B = (a: A?)`
        // must not leave `B` Shareable.
        if self.shareable_pending.contains(&id) {
            self.shareable_tentative = true;
            return true;
        }
        // Decided Shareable already in this outermost run (each class once
        // per run: without this, mutually recursive types take time
        // exponential in their number).
        if self.shareable_provisional.contains(&id) {
            // (Itself an assumption until the outermost is decided: what
            // leans on it is not definite either, `instance_shareable`.)
            self.shareable_tentative = true;
            return true;
        }
        self.shareable_pending.push(id);
        let provisional_from = self.shareable_provisional.len();
        let result = match self.class(id).kind {
            ClassKind::Module => self.shareable_promise(id).is_some(),
            ClassKind::Class => {
                self.shareable_promise(id).is_some() && self.shareable_violation(id).is_none()
            }
            ClassKind::Data | ClassKind::Enum | ClassKind::Variant | ClassKind::Main => {
                self.shareable_violation(id).is_none()
            }
        };
        self.shareable_pending.pop();
        // What was decided Shareable while this one was being decided may
        // have leaned on it: not, if it is not (decided again when next
        // asked, with this answer known). A caller may drop a negative
        // answer (a parameter's other bound), so the outermost's answer
        // alone does not tell.
        if !result {
            self.shareable_provisional.truncate(provisional_from);
        }
        if !result || self.shareable_pending.is_empty() || !self.shareable_tentative {
            self.class_mut(id).shareable = Some(result);
        } else {
            self.shareable_provisional.push(id);
        }
        if self.shareable_pending.is_empty() {
            // The provisional positives hold if the outermost does: a type
            // it holds that is not Shareable makes it not Shareable either.
            for c in std::mem::take(&mut self.shareable_provisional) {
                if result {
                    self.class_mut(c).shareable = Some(true);
                }
            }
            self.shareable_tentative = false;
        }
        result
    }

    /// The class or module whose `include Shareable` class `id` inherits
    /// (`id` itself when it includes it directly), if any: `id` and all
    /// its descendants must then be Shareable.
    pub fn shareable_promise(&self, id: ClassId) -> Option<ClassId> {
        let marker = self.builtin.shareable;
        if id == marker {
            return Some(marker);
        }
        let ids: Vec<ClassId> = self
            .ancestors_with(id, &[], &[], false)
            .into_iter()
            .map(|(c, _)| c)
            .collect();
        if !ids.contains(&marker) {
            return None;
        }
        ids.into_iter().find(|&a| {
            self.class(a)
                .includes
                .iter()
                .any(|i| matches!(i, Type::Class(c, _) if *c == marker))
        })
    }

    /// Why the values of class `id` could not be shared, judging by what
    /// it holds (`None` when they could): its own type parameters count
    /// as Shareable, since a use of the class checks its type arguments.
    pub fn shareable_violation(&mut self, id: ClassId) -> Option<String> {
        self.shareable_violation_at(id, None)
    }

    /// `shareable_violation`, with the class's type parameters judged by
    /// `args` (#1833): an extension that includes a module promising
    /// `Shareable` gives its target's arguments in its own parameters
    /// (`ExtensionInfo::target_args`), so the promise holds for every
    /// value the extension makes a value of the module, and a parameter
    /// in a field's type must be Shareable by the extension's bounds, as
    /// by the class's own for a class's own include. The one check of
    /// both.
    pub fn shareable_violation_at(&mut self, id: ClassId, args: Option<&[Type]>) -> Option<String> {
        let ids: Vec<ClassId> = self
            .ancestors_with(id, &[], &[], false)
            .into_iter()
            .map(|(c, _)| c)
            .collect();
        let marked = ids.iter().any(|&a| {
            self.class(a).kind == ClassKind::Module && self.class(a).name == "Unshareable"
        });
        if marked {
            return Some("it is Unshareable".to_string());
        }
        // A variant's fields may also use its enum's parameters.
        let class = self.class(id);
        let enum_params = class.variant_of.map(|e| self.class(e).type_params.clone());
        let erase: HashMap<TypeParamId, Type> = class
            .type_params
            .iter()
            .chain(enum_params.iter().flatten())
            .map(|p| (p.id, Type::Nothing))
            .collect();
        // A class that promises Shareable keeps the promise for every
        // instance, whatever its arguments: a parameter in a field's type
        // must be Shareable by its bounds (docs/03). (A `data` type or an
        // enum is Shareable by its arguments instead, as a collection.)
        // (So does a `data` type or an enum that takes the promise from a
        // module: the module's methods see its values as the module's
        // type, which carries no arguments.)
        let marker = self.builtin.shareable;
        let promised = args.is_some()
            || match self.shareable_promise(id) {
                Some(via) => {
                    class.kind == ClassKind::Class
                        || (via != marker && self.class(via).kind == ClassKind::Module)
                }
                None => false,
            };
        // (What each own parameter is judged by: the argument an
        // extension gives it, else itself, by its bounds.)
        let judged: HashMap<TypeParamId, Type> = (class.type_params.iter().enumerate())
            .map(|(i, p)| {
                let a = args.and_then(|a| a.get(i).cloned());
                (p.id, a.unwrap_or(Type::Param(p.id)))
            })
            .collect();
        let own: Vec<TypeParamId> = class
            .type_params
            .iter()
            .chain(enum_params.iter().flatten())
            .map(|p| p.id)
            .collect();
        for (f, subst) in self.all_fields(id) {
            if f.mutable {
                return Some(format!("its field `@{}` is `var`", f.name));
            }
            let ty = f.ty.subst(&subst);
            if promised {
                for &p in &own {
                    // (Only where the argument can make the field's value
                    // non-Shareable: not in a `Type[T]` or a shareable
                    // procedure's type.)
                    let unshareable = Type::proc_(None, Vec::new(), Box::new(Type::Nothing), false);
                    let witness: HashMap<TypeParamId, Type> =
                        [(p, unshareable)].into_iter().collect();
                    let arg = judged.get(&p).cloned().unwrap_or(Type::Param(p));
                    if ty.mentions_param(p)
                        && !self.is_shareable(&ty.subst(&witness).subst(&erase))
                        && !self.is_shareable(&arg)
                    {
                        // (Named as the extension names it: each name in
                        // its head declares a parameter, docs/01.)
                        let name = match &arg {
                            Type::Param(q) => self.type_param_name(*q),
                            _ => self.type_param_name(p),
                        };
                        // (An extension's parameter cannot take the bound
                        // and keep the include outside the prelude, #1899:
                        // the advice is then the class's own parameter.)
                        if args.is_some() && !self.unsupported_bounded_include {
                            let own_name = self.type_param_name(p);
                            return Some(format!(
                                "its parameter `{name}` may be a non-Shareable type (its field `@{}` holds one): give the class's own parameter the bound (`{own_name} <: Shareable`) and include the module in the class (an `include` in an extension with bounds is not supported yet, #1899)",
                                f.name
                            ));
                        }
                        return Some(format!(
                            "its parameter `{name}` may be a non-Shareable type (its field `@{}` holds one): bound it `{name} <: Shareable`",
                            f.name
                        ));
                    }
                }
            }
            let ty = ty.subst(&erase);
            if !self.is_shareable(&ty) {
                return Some(format!(
                    "its field `@{}` has the non-shareable type {}",
                    f.name,
                    self.type_name(&ty)
                ));
            }
        }
        if self.class(id).kind == ClassKind::Enum {
            for v in self.class(id).variants.clone() {
                // (By what the enum's parameters are judged by: a variant's
                // parameter that its superclass passes on takes the enum's
                // argument.)
                let vargs: Option<Vec<Type>> = args.map(|a| {
                    let sup = match &self.class(v).superclass {
                        Some(Type::Class(_, s)) => s.clone(),
                        _ => Vec::new(),
                    };
                    (self.class(v).type_params.iter())
                        .map(|q| {
                            sup.iter()
                                .position(|t| *t == Type::Param(q.id))
                                .and_then(|j| a.get(j).cloned())
                                .unwrap_or(Type::Param(q.id))
                        })
                        .collect()
                });
                if let Some(why) = self.shareable_violation_at(v, vargs.as_deref()) {
                    return Some(format!(
                        "its variant `{}`: {why}",
                        self.class(v).short_name()
                    ));
                }
            }
        }
        None
    }
}

/// `quarz_ir::may_dispatch_to`'s view of the declared world (#536).
impl quarz_ir::DispatchView for World {
    fn method_name(&self, m: MethodId) -> &str {
        &self.method(m).name
    }
    fn method_owner(&self, m: MethodId) -> ClassId {
        self.method(m).owner
    }
    fn method_singleton(&self, m: MethodId) -> bool {
        self.method(m).singleton
    }
    fn method_abstract(&self, m: MethodId) -> bool {
        self.method(m).is_abstract
    }
    fn class_is_module(&self, c: ClassId) -> bool {
        self.class(c).kind == ClassKind::Module
    }
    fn class_is_a_at_run_time(&self, sub: ClassId, sup: ClassId) -> bool {
        World::class_is_a_at_run_time(self, sub, sup)
    }
    fn class_count(&self) -> usize {
        self.classes.len()
    }
    fn object_class(&self) -> ClassId {
        self.builtin.object
    }
    fn type_class(&self) -> ClassId {
        self.builtin.class_
    }
    fn class_is_main(&self, c: ClassId) -> bool {
        self.class(c).kind == ClassKind::Main
    }
    fn extension_brings(&self, module: ClassId) -> bool {
        self.extensions.iter().any(|e| {
            e.includes.iter().any(|t| match t {
                Type::Class(i, _) => self.class_is_a_at_run_time(*i, module),
                _ => false,
            })
        })
    }
    fn table_overrides(&self, o: MethodId, m: MethodId) -> bool {
        self.overrides(o).contains(&m)
    }
}

/// What `World::match_params` found over a pair's positions (#602): σ,
/// whether each parameter was bound from the replacing side only at the
/// top (a lower bound, whose least solution decides), and whether a
/// position is undecided (`unsure`) or never holds (`never`).
#[derive(Default)]
struct Matched {
    sigma: HashMap<TypeParamId, Type>,
    lower_only: HashMap<TypeParamId, bool>,
    unsure: bool,
    never: bool,
}

/// Where `World::match_params` is: a position's top, or nested in a
/// class's arguments, a tuple or a procedure.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Side602 {
    Top,
    Nested,
}

/// `s` with `sigma` applied to its types, and `sigma`'s own entries for
/// the parameters `s` does not map (#602's `replaces_for_some`).
fn compose(
    s: &HashMap<TypeParamId, Type>,
    sigma: &HashMap<TypeParamId, Type>,
) -> HashMap<TypeParamId, Type> {
    let mut out: HashMap<TypeParamId, Type> = s.iter().map(|(k, v)| (*k, v.subst(sigma))).collect();
    for (k, v) in sigma {
        out.entry(*k).or_insert_with(|| v.clone());
    }
    out
}

#[cfg(test)]
mod std_group_tests {
    use super::*;

    fn file_std(required: &[&str], mentioned: &[&str], declared: &[&str]) -> FileStd {
        let v = |xs: &[&str]| xs.iter().map(|s| s.to_string()).collect();
        FileStd {
            required: v(required),
            mentioned: v(mentioned),
            declared: v(declared),
        }
    }

    /// Which standard modules' top-level extensions a group has active
    /// (#936): those one of its files requires, or names without its
    /// group declaring one of their names; loaded ones only; not those a
    /// required module requires in turn; a standard module's own alike.
    #[test]
    fn a_groups_standard_modules_are_its_files_requires_and_names() {
        let mut w = World::default();
        for (m, f) in [("decimal", 20), ("http", 21), ("uri", 22), ("json", 23)] {
            w.std_module_files.insert(m.to_string(), f);
        }
        let groups = [
            (1, UnitGroup::App, file_std(&["http"], &["decimal"], &[])),
            (2, UnitGroup::App, file_std(&[], &[], &[])),
            (3, UnitGroup::Cog(0), file_std(&["json"], &[], &[])),
            (4, UnitGroup::Cog(1), file_std(&[], &["decimal"], &[])),
            (5, UnitGroup::Cog(1), file_std(&[], &[], &["decimal"])),
            (6, UnitGroup::Cog(2), file_std(&[], &["digest"], &[])),
            (21, UnitGroup::Std(21), file_std(&["json"], &["uri"], &[])),
        ];
        for (f, g, s) in groups {
            w.file_groups.insert(f, g);
            w.file_std.insert(f, s);
        }
        // Another file of the group names `decimal`, and `http` is
        // required; `http`'s own `json` and `uri` are not the group's.
        assert_eq!(w.group_std_modules(2), vec!["decimal", "http"]);
        assert_eq!(w.group_std_modules(3), vec!["json"]);
        // Named in one file, a name of it declared in another.
        assert!(w.group_std_modules(4).is_empty());
        // Named, but not loaded.
        assert!(w.group_std_modules(6).is_empty());
        // A standard module's own requires and names.
        assert_eq!(w.group_std_modules(21), vec!["json", "uri"]);
        // The prelude has no group.
        assert!(w.group_std_modules(0).is_empty());
    }

    /// The debug guard of the group memos (#942): a write that forgets to
    /// bump `std_use_version` after an entry was checked is caught when the
    /// next method is checked (`guard_new_method` re-arms it), not left as
    /// a stale set.
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "`group_std_memo` is stale")]
    fn a_write_without_the_bump_is_caught_after_the_next_method() {
        let mut w = World::default();
        w.std_module_files.insert("json".to_string(), 23);
        w.file_groups.insert(1, UnitGroup::App);
        w.file_std.insert(1, file_std(&[], &[], &[]));
        assert!(w.group_std_modules(1).is_empty());
        assert!(w.group_std_modules(1).is_empty());
        // (No `std_use_version += 1`.)
        w.file_std.insert(1, file_std(&["json"], &[], &[]));
        w.guard_new_method();
        w.group_std_modules(1);
    }

    /// The debug guard of `replaceable_type_classes`' memo (#717, #1809):
    /// a stale entry is caught once `guard_new_method` re-arms the guard.
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "`replaceable_type_classes` kept a stale result")]
    fn a_stale_type_classes_entry_is_caught_after_the_next_method() {
        let w = World::default();
        let fresh = w.replaceable_type_classes();
        // Hit, and checked: its first in this method.
        assert_eq!(w.replaceable_type_classes(), fresh);
        // Made stale under the same key.
        let key = w.type_classes_memo.borrow().as_ref().unwrap().0.clone();
        let stale: Vec<ClassId> = fresh.iter().copied().chain([ClassId::MAX]).collect();
        *w.type_classes_memo.borrow_mut() = Some((key, stale));
        w.guard_new_method();
        w.replaceable_type_classes();
    }

    /// The same guard compares a hit on its first in each method checked
    /// only, not on every hit (#1809: that was most of a debug build's
    /// check of a large program).
    #[test]
    #[cfg(debug_assertions)]
    fn a_type_classes_hit_is_compared_once_per_method() {
        let w = World::default();
        w.replaceable_type_classes();
        for _ in 0..3 {
            w.replaceable_type_classes();
        }
        let g = &w.type_classes_guarded.0;
        assert_eq!((g.hits.get(), g.checked.get()), (3, 1));
        w.guard_new_method();
        w.replaceable_type_classes();
        w.replaceable_type_classes();
        assert_eq!((g.hits.get(), g.checked.get()), (5, 2));
    }

    /// During declaration (the ancestors memo off), the same guard is
    /// re-armed by a method of another class (`overrides`, #1809): a
    /// stale entry is caught at its first hit in the next class, not
    /// left until the first method is checked.
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "`replaceable_type_classes` kept a stale result")]
    fn a_stale_type_classes_entry_is_caught_in_the_next_class_declared() {
        let w = World::default();
        w.guard_type_classes_in(1);
        let fresh = w.replaceable_type_classes();
        assert_eq!(w.replaceable_type_classes(), fresh);
        let key = w.type_classes_memo.borrow().as_ref().unwrap().0.clone();
        let stale: Vec<ClassId> = fresh.iter().copied().chain([ClassId::MAX]).collect();
        *w.type_classes_memo.borrow_mut() = Some((key, stale.clone()));
        // Within the same class, not compared again.
        w.guard_type_classes_in(1);
        assert_eq!(w.replaceable_type_classes(), stale);
        w.guard_type_classes_in(2);
        w.replaceable_type_classes();
    }

    /// A new phase (`freeze_ancestors`, as a REPL unit's declaration or a
    /// recheck starts) re-arms the guard, even when its first class is
    /// the one the last phase asked about.
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "`replaceable_type_classes` kept a stale result")]
    fn a_stale_type_classes_entry_is_caught_in_the_next_declaration() {
        let mut w = World::default();
        w.guard_type_classes_in(1);
        let fresh = w.replaceable_type_classes();
        assert_eq!(w.replaceable_type_classes(), fresh);
        let key = w.type_classes_memo.borrow().as_ref().unwrap().0.clone();
        let stale: Vec<ClassId> = fresh.iter().copied().chain([ClassId::MAX]).collect();
        *w.type_classes_memo.borrow_mut() = Some((key, stale));
        w.freeze_ancestors(true);
        w.freeze_ancestors(false);
        w.guard_type_classes_in(1);
        w.replaceable_type_classes();
    }

    /// The same, counted: a class's hits compare once, a new class's once
    /// more; a class asked about again in a row does not re-arm it.
    #[test]
    #[cfg(debug_assertions)]
    fn a_type_classes_hit_is_compared_once_per_class_declared() {
        let w = World::default();
        w.guard_type_classes_in(1);
        w.replaceable_type_classes();
        for _ in 0..3 {
            w.guard_type_classes_in(1);
            w.replaceable_type_classes();
        }
        let g = &w.type_classes_guarded.0;
        assert_eq!((g.hits.get(), g.checked.get()), (3, 1));
        w.guard_type_classes_in(2);
        w.replaceable_type_classes();
        w.replaceable_type_classes();
        assert_eq!((g.hits.get(), g.checked.get()), (5, 2));
    }
}

impl World {
    /// The condition an override pair failed, in a few words: the note of
    /// a union table's refusal (#1507), where the pair is no declared
    /// override (`Declarer::check_override_pair` words the declared one).
    /// " (`T` is its second type parameter)", or nothing.
    pub fn place_note(at: &[(String, usize)]) -> String {
        if at.is_empty() {
            String::new()
        } else {
            format!(" ({})", type_param_place(at))
        }
    }

    pub fn override_fault_text(&self, fault: &OverrideFault) -> String {
        match fault {
            OverrideFault::Renamed { from, to } => {
                format!("it names `{to}` the parameter callers may pass as `{from}:`")
            }
            OverrideFault::BoundNarrowed { param, bound, .. } => format!(
                "it bounds its type parameter `{param}` by {}",
                self.type_name(bound)
            ),
            OverrideFault::LowerNarrowed { param, lower } => format!(
                "it gives its type parameter `{param}` the lower bound {}",
                self.type_name(lower)
            ),
            OverrideFault::DefaultDropped { param } => {
                format!("it has no default for `{param}`")
            }
            OverrideFault::Param {
                param,
                mine,
                theirs,
                own: None,
            } => format!(
                "it takes {} for `{param}`, where {} is given",
                self.type_name(mine),
                self.type_name(theirs)
            ),
            OverrideFault::Param {
                param,
                mine,
                own: Some(own),
                ..
            } => {
                // (Commas, not parentheses: the note's own parenthesis
                // follows.)
                let side = |ty: &Type, at: &[(String, usize)]| -> String {
                    let name = self.type_name(ty);
                    match at {
                        [] => name,
                        [(p, i)] if *p == name => {
                            format!("{name}, its {} type parameter", ordinal(*i))
                        }
                        at => format!("{name}, {}", type_params_being(at)),
                    }
                };
                let mine_note = if own.mine_at.is_empty() {
                    String::new()
                } else {
                    format!(", {}", type_params_being(&own.mine_at))
                };
                format!(
                    "it takes {} for `{param}`{mine_note}, where the other takes {}",
                    self.type_name(mine),
                    side(&own.theirs, &own.theirs_at),
                )
            }
            OverrideFault::Block { mine, theirs } => format!(
                "it takes a block of type {}, where one of type {} is given",
                self.type_name(mine),
                self.type_name(theirs)
            ),
            OverrideFault::BlockRequired => {
                "it requires a block, which may be left out".to_string()
            }
            OverrideFault::Result { mine, theirs } => format!(
                "it returns {}, where {} is expected",
                self.type_name(mine),
                self.type_name(theirs)
            ),
        }
    }
}

/// An override's parameter fault where a method's own type parameters
/// are mentioned (#1443): the overridden parameter's type in its own
/// declaration's terms (`theirs`; the class's arguments substituted, its
/// method's own type parameters not), and the own type parameters each
/// side's type mentions with their positions (from 0), the overriding
/// side's (`mine_at`) and the overridden side's (`theirs_at`).
#[derive(Clone, Debug, PartialEq)]
pub struct ParamOwn {
    pub theirs: Type,
    pub mine_at: Vec<(String, usize)>,
    pub theirs_at: Vec<(String, usize)>,
}

/// `i`'s place, from 0, in words: "first", "second", ...
pub fn ordinal(i: usize) -> String {
    const ORD: [&str; 10] = [
        "first", "second", "third", "fourth", "fifth", "sixth", "seventh", "eighth", "ninth",
        "tenth",
    ];
    ORD.get(i)
        .map_or(format!("number {}", i + 1), |s| s.to_string())
}

/// The places of type parameters among their method's, in words:
/// "`T` is its second type parameter, `U` its first".
pub fn type_param_place(at: &[(String, usize)]) -> String {
    (at.iter().enumerate())
        .map(|(k, (n, i))| {
            if k == 0 {
                format!("`{n}` is its {} type parameter", ordinal(*i))
            } else {
                format!("`{n}` its {}", ordinal(*i))
            }
        })
        .collect::<Vec<_>>()
        .join(", ")
}

/// The same as a participle clause, for a text that goes on after it:
/// "U being its first type parameter, V its second".
pub fn type_params_being(at: &[(String, usize)]) -> String {
    (at.iter().enumerate())
        .map(|(k, (n, i))| {
            if k == 0 {
                format!("{n} being its {} type parameter", ordinal(*i))
            } else {
                format!("{n} its {}", ordinal(*i))
            }
        })
        .collect::<Vec<_>>()
        .join(", ")
}

/// Why an `initialize` does not take what an inherited `new` passes
/// (`World::constructor_fault`).
#[derive(Clone, Debug)]
pub enum ConstructorFault {
    /// A call of the other is not one of it (`World::takes_calls_of`).
    Calls,
    /// An override's condition (`World::override_fault_in`).
    Override(Box<OverrideFault>),
    /// It keeps a block the other only yields to
    /// (`World::keeps_yielded_block`, #1328).
    KeepsBlock,
}

/// The first condition of a valid override pair a method fails
/// (`World::override_fault`, docs/01 §3).
#[derive(Clone, Debug)]
pub enum OverrideFault {
    /// A parameter callers may pass by keyword, renamed.
    Renamed { from: String, to: String },
    /// A type parameter bounded more narrowly.
    BoundNarrowed {
        param: String,
        bound: Type,
        theirs: Vec<Type>,
    },
    /// A type parameter given a lower bound that admits less.
    LowerNarrowed { param: String, lower: Type },
    /// A default dropped.
    DefaultDropped { param: String },
    /// A parameter that does not take what the other's callers pass.
    Param {
        param: String,
        mine: Type,
        theirs: Type,
        /// Where either side mentions its method's own type parameters:
        /// each side in its own declaration's terms (#1443).
        own: Option<ParamOwn>,
    },
    /// A block that does not take the other's callers' block.
    Block { mine: Type, theirs: Type },
    /// A block required where the other's may be left out.
    BlockRequired,
    /// A result not within the other's.
    Result { mine: Type, theirs: Type },
}

/// How a type is read as a class object (`World::class_object_reading`).
#[derive(Clone, Debug, PartialEq)]
pub enum ClassObjectReading {
    /// Not a type parameter whose values are class objects.
    No,
    /// A type parameter read as this class object's type.
    As(Type),
    /// A type parameter whose values are class objects, which no single
    /// class object's type reads (#1753).
    Unreadable,
}

impl ClassObjectReading {
    /// The type a run-time table reads member `t` as: the class object's
    /// type for `As`, `t` itself otherwise.
    pub fn or(self, t: &Type) -> Type {
        match self {
            ClassObjectReading::As(b) => b,
            _ => t.clone(),
        }
    }
}
