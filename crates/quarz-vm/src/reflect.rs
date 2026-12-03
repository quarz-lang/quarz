//! What the compile-time reflection natives (`Type#fields` and friends,
//! docs/14) read: the checker's declarations, which the compiler hands
//! the interpreter it runs `static` statements with. A running program
//! has none (the natives are compile-time only), and a compiled program
//! embeds nothing for them.

use quarz_ir::{ClassId, FuncId, MethodId};

use crate::interp::Interp;
use crate::value::Value;

/// A declared type as `Meta::TypeRef` shows it (docs/14 §4): a class with
/// its type arguments, a union, a class's type parameter (its class and
/// name), or another type by its text.
#[derive(Clone, Debug, PartialEq)]
pub enum ReflectType {
    Of(ClassId, Vec<ReflectType>),
    Union(Vec<ReflectType>),
    Param(ClassId, String),
    Other(String),
}

/// A field as `Meta::Field` shows it: the declared type's class (type
/// arguments erased, `Object` for a type parameter or a union), and the
/// declared type in full.
#[derive(Debug, PartialEq)]
pub struct ReflectField {
    pub name: String,
    pub ty: ClassId,
    pub mutable: bool,
    pub default: bool,
    pub ty_ref: ReflectType,
}

/// How a parameter is passed, as `Meta::ParamKind`'s variants are
/// declared: `Required`, `Optional`, `Rest`, `Keyword`, `Block`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum ReflectKind {
    Required,
    Optional,
    Rest,
    Keyword,
    Block,
}

#[derive(Debug, PartialEq)]
pub struct ReflectParam {
    pub name: String,
    pub ty: ClassId,
    pub kind: ReflectKind,
    pub ty_ref: ReflectType,
    /// Whether a call may leave the parameter out (`Meta::Param#default`,
    /// #1060): one with a default, a rest parameter, an optional block.
    pub default: bool,
}

/// A method's signature as `Meta::MethodSig` shows it.
#[derive(Debug, PartialEq)]
pub struct ReflectMethod {
    pub name: String,
    pub params: Vec<ReflectParam>,
    pub ret: ClassId,
    pub is_static: bool,
    pub ret_ref: ReflectType,
}

pub trait Reflect {
    /// The class's fields, its own and inherited, in declaration order.
    fn fields(&self, class: ClassId) -> Vec<ReflectField>;
    /// The class's instance methods, its own and inherited, in
    /// declaration order (an overriding method once).
    fn methods(&self, class: ClassId) -> Vec<ReflectMethod>;
    /// The signatures `new` takes for the class (`World::constructors`,
    /// docs/14 §4): each `initialize` overload, its parameters as the class
    /// has them, returning the class; none when `new` takes no arguments.
    fn constructors(&self, class: ClassId) -> Vec<ReflectMethod>;
    /// `Meta::ClassDef#def_method` (docs/14 §5): a method to generate,
    /// recorded for the compiler, or why it cannot be (the message of
    /// the exception raised at the call). Its result is the generation's
    /// position among the statement's (for the method's handle).
    fn generate(&self, interp: &Interp, request: GenRequest) -> Result<usize, String>;
    /// `Meta::ClassDef#def_field`: a field to generate, with its default.
    fn def_field(&self, interp: &Interp, request: FieldRequest) -> Result<(), String>;
    /// `Meta::ClassDef#doc`: the documentation of the next generation.
    fn doc(&self, text: String);
    /// A handle `field_ref`/`method_ref` made (docs/14 §5), checked when
    /// the statement has run whether or not a generated method captures it.
    fn made_handle(&self, interp: &Interp, handle: &Value) -> Result<(), String>;
    /// Entering (`true`) or leaving a `static(...)` run inside a
    /// compile-time run (docs/14 §8).
    fn static_scope(&self, enter: bool);
    /// Why reflecting on `class` here is an error, if it is: inside a
    /// `static(...)` run, a class whose `static` statements (or an
    /// ancestor's) have not all run, whose members the value would see
    /// otherwise than the program's (docs/14 §8).
    fn reflect_refusal(&self, class: ClassId) -> Option<String>;
    /// The methods named `name` this statement has generated so far
    /// (`def_method`, `def_class_method`, a `def_field`'s reader and
    /// writer), each as its class, whether it is a class method, and its
    /// number of positional parameters (`None` for the keyword form): the
    /// runner's own record of the generation, which the next round lowers. A run's dispatch reads it to refuse a call
    /// one of them would have answered (#967).
    fn generated_named(&self, name: &str) -> Vec<(ClassId, bool, Option<usize>)>;
    /// `Meta::ClassDef#statement_values` (docs/14 §5) at the call node
    /// `site`: why the key cannot be named so, if it cannot (another
    /// type than it was made with, or from a class-end hook).
    fn statement_values(&self, class: ClassId, key: &str, site: i64) -> Result<(), String>;
    /// `Meta::StatementValues#add`.
    fn add_statement_value(&self, class: ClassId, key: &str, value: Value) -> Result<(), String>;
    /// `Meta::StatementValues#values`: what was added so far, in order.
    fn statement_value_list(&self, class: ClassId, key: &str) -> Vec<Value>;
    /// `Meta::ClassDef#at_class_end`: a hook to run after the class's
    /// last statement (the first under its key).
    fn at_class_end(&self, class: ClassId, key: &str, hook: Value) -> Result<(), String>;
    /// A `new` reached `class` with no `initialize` recorded for what it
    /// passes for `init` (`RtClass::inherited_inits`): why, if the check
    /// refused that pair (#870). The run then stops and its statement did
    /// not run, whatever the run rescues; `None` leaves the internal
    /// error.
    fn refused_construction(&self, class: ClassId, init: Option<MethodId>) -> Option<String>;
    /// Records that the run reached a call the checker refused
    /// (`CallKind::Refused`, #1333): the run then stops, whatever it
    /// rescues, and its statement reports nothing more (the checker
    /// reported the call). True in a compile-time run.
    fn refused_call(&self, name: &str) -> bool;
}

/// A field `def_field` asks for: its type is a class (without type
/// parameters), its default a value made at compile time.
pub struct FieldRequest {
    pub class: ClassId,
    pub name: String,
    pub ty: ClassId,
    pub default: Value,
    pub mutable: bool,
    pub reader: bool,
    pub writer: bool,
    /// `nullable: true`: the field is a `ty?`.
    pub nullable: bool,
}

/// A method `def_method` asks for: the block lifted to it, with the
/// values it captured (`captures`: frame depth above the block's own,
/// slot, value; see `natives::concurrency::captured_slots`).
pub struct GenRequest {
    pub class: ClassId,
    pub name: String,
    /// The parameters' names (as many as the block takes).
    pub params: Vec<String>,
    pub singleton: bool,
    /// `public`, `private` or `protected`.
    pub visibility: String,
    pub func: FuncId,
    pub captures: Vec<(u32, u32, Value)>,
    /// `keywords:` (`Meta::Keyword` values): the method's keyword
    /// parameters, the block taking the hash of those a call passed.
    pub keywords: Option<Vec<KeywordRequest>>,
    /// `def_initialize`: an `initialize` overload (`name` is
    /// `initialize`).
    pub initialize: bool,
    /// Called in a generic method: the classes its carried type
    /// parameters stand for (`quarz_ir::TYPE_ARG_VALUES`).
    pub type_args: Vec<ClassId>,
    /// `override: true`: the method must override an inherited one of
    /// its name (docs/14 §5).
    pub override_: bool,
    /// A block given to `def_field`: the initializer of that field (#890),
    /// a method of no parameter whose result the class's generated
    /// `initialize`s assign to it.
    pub initializes: Option<String>,
}

/// A `Meta::Keyword`: name, type (a class), required, nullable, and the
/// type in full when it was given one (`type_ref`).
pub struct KeywordRequest {
    pub name: String,
    pub ty: ClassId,
    pub required: bool,
    pub nullable: bool,
    pub ty_ref: Option<ReflectType>,
}
