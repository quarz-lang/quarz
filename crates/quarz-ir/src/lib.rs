//! QIR: the intermediate representation that the VM interprets and the
//! compiler translates to machine code, plus the run-time metadata
//! (`RtWorld`) that both need about classes, methods and constants.
//!
//! A function is a register machine: numbered registers hold values, basic
//! blocks end in a terminator, and each block may name a handler block
//! that receives control when an instruction raises (or, for `ensure`,
//! when any non-local flow passes through). Local variables captured by
//! blocks live in heap frames (`FrameGet`/`FrameSet`); all other locals
//! are registers.

use serde::{Deserialize, Serialize};
/// The maps of the run-time tables use a fast hasher: a program builds
/// them at every start.
pub type HashMap<K, V> = rustc_hash::FxHashMap<K, V>;

/// A map written in key order: the order a hash map iterates in depends
/// on how it was filled, and the embedded module should be the same
/// bytes for the same program.
fn sorted<K, V, S>(map: &HashMap<K, V>, s: S) -> Result<S::Ok, S::Error>
where
    K: Ord + Serialize,
    V: Serialize,
    S: serde::Serializer,
{
    s.collect_map(map.iter().collect::<std::collections::BTreeMap<_, _>>())
}

pub type FuncId = u32;
pub type Reg = u32;
pub type BlockId = u32;
pub type ClassId = u32;
pub type MethodId = u32;
pub type ConstId = u32;

/// A lowered program: metadata plus every function.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Module {
    pub world: RtWorld,
    #[serde(with = "dropped")]
    pub functions: Vec<Function>,
    /// Compilation units in execution order (dependencies first).
    pub units: Vec<Unit>,
    /// The lowering's warnings, by file and span (start, end): a builder's
    /// conversion that is its last use (#1576). Not part of the image.
    #[serde(skip)]
    pub warnings: Vec<(u32, u32, u32)>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Unit {
    pub file: u32,
    pub name: String,
    pub main_class: ClassId,
    /// The function running the unit's top-level statements.
    pub body: FuncId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum FuncKind {
    /// A method body; the runtime binds the parameters.
    Method(MethodId),
    /// A block or lambda body.
    Block,
    /// A file's top-level statements.
    TopLevel,
    /// A REPL input: runs in the persistent REPL frame.
    Repl,
    /// A constant initializer or a field default; `self` is the owner.
    Init,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Function {
    /// Display name for backtraces and dumps (`Class#method`, `block in …`).
    pub name: String,
    pub kind: FuncKind,
    pub file: u32,
    pub nregs: u32,
    /// Slots of the heap frame allocated per call (0 = the call shares its
    /// creator's frame and needs none of its own).
    pub frame_size: u32,
    /// The parameters a block body declares, in binding order (methods
    /// are bound from their `RtMethod` instead).
    pub param_kinds: Vec<RtParamKind>,
    /// The names of a block body's keyword-only parameters, in order (a
    /// call binds keyword arguments by name, docs/02 §9).
    #[serde(default)]
    pub kw_names: Vec<String>,
    /// `Proc#arity` of a block body.
    pub arity: i32,
    pub consts: Vec<Constant>,
    pub blocks: Vec<Block>,
    /// Where instructions copied in from inlined callees came from: a
    /// line `INLINE_LINE_FLAG | i` refers to `inlined[i]`.
    #[serde(default)]
    pub inlined: Vec<InlineOrigin>,
    /// For a block given to `Task.blocking`: the slots of the frame it
    /// is made in (its closure's frame) that the call may move rather
    /// than copy, the caller reading them no more (`live::blocking_takes`,
    /// #478).
    #[serde(default)]
    pub takes: Vec<u32>,
    /// For a task's block or a shareable procedure: whether its body,
    /// and the blocks inside it, leave its creator's `self` and method
    /// block unused (the checker's `Output::proc_uses`). The copy made to
    /// run elsewhere then keeps neither (#706).
    #[serde(default)]
    pub unused: Unused,
    /// A block whose `self` is the receiver given at each call (a block
    /// with a receiver, one given to `instance_exec`), never its
    /// creator's: what it, or a block inside it, reads as `self` is not
    /// what `unused` speaks of (`verify`).
    #[serde(default)]
    pub self_given: bool,
    /// The scopes of its registers, in the order they end: an inner one
    /// before the one around it, the function's own last
    /// (`quarz-lower`'s `scope`). Empty once `regshare` renumbered the
    /// registers they name.
    #[serde(default)]
    pub scopes: Vec<Scope>,
    /// Where the lowering copied an `ensure` body for a `return`, a
    /// `break` or a `next` that leaves it (`EnsureEntry`), for the
    /// verifier's check right after lowering; emptied after it (no pass
    /// keeps the block numbers up).
    #[serde(default)]
    pub ensure_entries: Vec<EnsureEntry>,
}

/// An `ensure` body copied for a jump out of the code it covers
/// (`Function::ensure_entries`): docs/03 §4 has what the jump releases of
/// that code gone before the body runs.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnsureEntry {
    /// The block the copy starts in.
    pub block: BlockId,
    /// The registers made in the covered code, `from..to`.
    pub from: Reg,
    pub to: Reg,
    /// Those of them that live on: the variables of the scopes around
    /// the `ensure`, the value the jump carries.
    pub keep: Vec<Reg>,
}

/// A scope of a function's registers (`Function::scopes`): the function's
/// own, or a pass of a block lowered in place.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Scope {
    /// The registers made while it was open, `from..to`: its own and those
    /// of the scopes inside it.
    pub from: Reg,
    pub to: Reg,
    /// Its variables that live to its end, as the lowering releases them
    /// on a normal end (no order is specified, #2060). A register out of
    /// the range may hold one: a copy propagated, a frame's slot demoted.
    pub vars: Vec<Reg>,
    /// Those of `vars` that are another owner's registers (for the
    /// verifier alone, `quarz-lower`'s `verify::watched`; nothing a
    /// program compiles to reads it): the register a propagated copy's
    /// value stays in, where every `Release` of the copy went with the
    /// copy because the source still held the value after it
    /// (`quarz-lower`'s `scope::after_copies`). Empty where the QIR
    /// verifier is off (a release build).
    #[serde(default)]
    pub lent: Vec<Reg>,
    /// Those of `vars` that are this scope's only because a propagated
    /// copy of one of its variables was removed (for the verifier alone,
    /// as `lent`: `quarz-lower`'s `verify::released_at_exits`), each with
    /// a place such a copy stood: the register, the block, and the index
    /// there of the instruction that follows the place (the block's
    /// length, at its end). Before the place the register is what it was
    /// before the pass, a temporary (#2140). The places are those of the
    /// function as copy propagation leaves it, where the rule reads them
    /// at once; the passes after it do not keep them in step, and nothing
    /// reads them there. Empty where the QIR verifier is off.
    #[serde(default)]
    pub renamed: Vec<(Reg, BlockId, u32)>,
}

/// `Function::unused`: what of its creator a block's body never reads.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Unused {
    pub self_val: bool,
    pub method_block: bool,
}

/// A function without its body (`Function::split`): what the runtime
/// keeps of every function, and all a compiled program carries of one.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FuncInfo {
    pub name: String,
    pub kind: FuncKind,
    pub file: u32,
    pub nregs: u32,
    pub frame_size: u32,
    pub param_kinds: Vec<RtParamKind>,
    /// Whether every parameter is positional, fewer than 64 of them: the
    /// shape a block call binds by moving its arguments as they are
    /// (`Interp::call_block_kw`, `block_caller`). Set by `split` from
    /// `param_kinds`, never changed after.
    #[serde(default)]
    pub positional_only: bool,
    #[serde(default)]
    pub kw_names: Vec<String>,
    pub arity: i32,
    pub consts: Vec<Constant>,
    pub inlined: Vec<InlineOrigin>,
    /// What its body does with frames.
    pub facts: FrameFacts,
}

/// What the body of a function does with frames, which the runtime
/// looks at to know what a spawned block reads.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct FrameFacts {
    /// The frame slots (depth, slot) it reads or writes, in order.
    pub uses: Vec<(u32, u32)>,
    /// The functions of the blocks it creates.
    pub blocks: Vec<FuncId>,
    /// `Function::takes`.
    #[serde(default)]
    pub takes: Vec<u32>,
    /// `Function::unused`.
    #[serde(default)]
    pub unused: Unused,
}

/// The bit that marks a line number as an index into `Function::inlined`.
pub const INLINE_LINE_FLAG: u32 = 1 << 31;

/// The line of a compiled function's frame while what it released at its
/// end runs its `deinitialize`: the call is over, as in the interpreter,
/// which runs them once the activation is gone, and a backtrace does not
/// list the frame (#2329).
pub const ENDED_LINE: u32 = INLINE_LINE_FLAG - 1;

/// An instruction's origin in an inlined callee: the callee, its line
/// there, and the line of the call it replaced (for backtraces, which
/// show both frames).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct InlineOrigin {
    pub callee: FuncId,
    pub line: u32,
    pub call_line: u32,
}

impl Function {
    pub fn new(name: String, kind: FuncKind, file: u32) -> Function {
        Function {
            name,
            kind,
            file,
            nregs: 0,
            frame_size: 0,
            param_kinds: Vec::new(),
            kw_names: Vec::new(),
            arity: 0,
            consts: Vec::new(),
            blocks: Vec::new(),
            inlined: Vec::new(),
            takes: Vec::new(),
            unused: Unused::default(),
            self_given: false,
            scopes: Vec::new(),
            ensure_entries: Vec::new(),
        }
    }

    /// What its body does with frames.
    pub fn frame_facts(&self) -> FrameFacts {
        let mut facts = FrameFacts::default();
        for inst in self.blocks.iter().flat_map(|b| &b.insts) {
            match inst {
                Inst::FrameGet { depth, slot, .. }
                | Inst::FrameSet { depth, slot, .. }
                | Inst::OwnedCall {
                    recv: VarLoc::Frame { depth, slot },
                    ..
                } => facts.uses.push((*depth, *slot)),
                Inst::MakeBlock { func, .. } => facts.blocks.push(*func),
                // (No wildcard: a new instruction that names a frame, or
                // makes a closure of it, is added above, and `demote` in
                // `quarz-lower` rewrites it; the verifier and `demote`'s
                // own check read frames through this function.)
                Inst::OwnedCall { .. }
                | Inst::LoadConst { .. }
                | Inst::Move { .. }
                | Inst::Take { .. }
                | Inst::SelfRef { .. }
                | Inst::Arg { .. }
                | Inst::HasArg { .. }
                | Inst::BlockParam { .. }
                | Inst::FieldGet { .. }
                | Inst::FieldTake { .. }
                | Inst::FieldSet { .. }
                | Inst::FieldGetByName { .. }
                | Inst::ConstGet { .. }
                | Inst::ClassRef { .. }
                | Inst::VariantSingleton { .. }
                | Inst::Call { .. }
                | Inst::IsNil { .. }
                | Inst::BinOp { .. }
                | Inst::Not { .. }
                | Inst::CaseEq { .. }
                | Inst::Equal { .. }
                | Inst::ClassIsA { .. }
                | Inst::ClassIs { .. }
                | Inst::IsA { .. }
                | Inst::As { .. }
                | Inst::MethodRef { .. }
                | Inst::SymbolProc { .. }
                | Inst::MakeArray { .. }
                | Inst::MakeHash { .. }
                | Inst::MakeRange { .. }
                | Inst::MakeRegexp { .. }
                | Inst::Interpolate { .. }
                | Inst::ToSym { .. }
                | Inst::IsArray { .. }
                | Inst::IsHash { .. }
                | Inst::IsObject { .. }
                | Inst::ToArray { .. }
                | Inst::Len { .. }
                | Inst::ArrayGet { .. }
                | Inst::ArraySlice { .. }
                | Inst::ArrayGetReg { .. }
                | Inst::ArrayNewWords { .. }
                | Inst::ArrayPushWord { .. }
                | Inst::ArrayIndex { .. }
                | Inst::BytesIndex { .. }
                | Inst::ArrayWords { .. }
                | Inst::ArrayGetWord { .. }
                | Inst::ArraySliceReg { .. }
                | Inst::ArrayPush { .. }
                | Inst::ClearRegs { .. }
                | Inst::Release { .. }
                | Inst::ObjectFields { .. }
                | Inst::HashGetSym { .. }
                | Inst::HashRest { .. }
                | Inst::CatchException { .. }
                | Inst::CatchAny { .. }
                | Inst::Rescuing { .. }
                | Inst::MarkUsable { .. }
                | Inst::NoMatch { .. } => {}
            }
        }
        facts.uses.sort_unstable();
        facts.uses.dedup();
        facts.blocks.sort_unstable();
        facts.blocks.dedup();
        facts
    }

    /// Its body apart.
    pub fn split(self) -> (FuncInfo, Vec<Block>) {
        let mut facts = self.frame_facts();
        facts.takes = self.takes;
        facts.unused = self.unused;
        let positional_only = self.param_kinds.len() < 64
            && self
                .param_kinds
                .iter()
                .all(|k| matches!(k, RtParamKind::Positional));
        let info = FuncInfo {
            name: self.name,
            kind: self.kind,
            file: self.file,
            nregs: self.nregs,
            frame_size: self.frame_size,
            param_kinds: self.param_kinds,
            positional_only,
            kw_names: self.kw_names,
            arity: self.arity,
            consts: self.consts,
            inlined: self.inlined,
            facts,
        };
        (info, self.blocks)
    }
}

/// The name a `**hash` argument is passed under among a call's keywords,
/// in its place (`Interp::bind_params`): no parameter has it, so only
/// `**kw` takes its entries (docs/01 §9).
pub const KW_SPLAT: &str = "**";

/// The keyword the lowering passes `Meta::ClassDef#def_field` and
/// `#field_ref`, their call's node (docs/14 §5): no parameter has it.
pub const FIELD_REF_SITE: &str = "__site";

/// The keyword under which a call of `JSON.decode[T]` passes `T`'s
/// descriptor (`quarz_types::json_decode`), a string constant.
pub const JSON_DECODE_TYPE: &str = "__decode_type";

/// What a descriptor of `JSON.decode[T]` starts with
/// (`quarz_types::json_decode::PREFIX`, the same): the tree shake keeps
/// the `data` classes one names (`dC:...` nodes).
pub const JSON_TYPE_PREFIX: &str = "\u{1}json-type:";

/// The keyword the lowering passes `Meta::ClassDef#def_method`,
/// `#def_class_method` and `#def_initialize` called in a generic method:
/// the values of its `Type[T]` parameters, the classes its type
/// parameters stand for in this run (docs/14 §5,
/// `Lowerer::carried_type_params`). No parameter has it.
pub const TYPE_ARG_VALUES: &str = "__type_args";

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Constant {
    Nil,
    Bool(bool),
    Int(i64),
    /// An integer that does not fit in 64 bits: its digits and base.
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
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Block {
    pub insts: Vec<Inst>,
    /// Source line of each instruction (parallel to `insts`).
    pub lines: Vec<u32>,
    pub term: Term,
    pub term_line: u32,
    pub handler: Option<Handler>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Handler {
    pub block: BlockId,
    pub kind: HandlerKind,
}

/// The handler a flow other than an exception (`break`, `return`,
/// `exit`) leaving `b` goes to: the first `Ensure` along its chain of
/// handlers, past the `Rescue`s (whose own handlers cover them), or none.
pub fn flow_handler(blocks: &[Block], b: &Block) -> Option<BlockId> {
    let mut h = b.handler;
    // (A chain is never longer than the blocks.)
    for _ in 0..=blocks.len() {
        let hd = h?;
        if hd.kind == HandlerKind::Ensure {
            return Some(hd.block);
        }
        h = blocks[hd.block as usize].handler;
    }
    None
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum HandlerKind {
    /// Receives raised exceptions only.
    Rescue,
    /// Receives every non-local flow (exceptions, `break`, `return`,
    /// `exit`) so that `ensure` can run before it continues.
    Ensure,
}

/// Where a variable lives when a call needs to move its value out
/// (`x = x.push(v)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum VarLoc {
    Reg(Reg),
    Frame {
        depth: u32,
        slot: u32,
    },
    /// A field of the object in `obj` (`@items = @items.push(x)`).
    Field {
        obj: Reg,
        index: u32,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum CallKind {
    /// A statically resolved method (dispatched on the receiver's class
    /// for overrides).
    Method(MethodId),
    /// A call of a program the checker accepted with no method recorded
    /// for it, named for the message: a missing entry, never looked up
    /// by name. Reaching one is an internal error, a compiler bug (#1333).
    Missing(String),
    /// A call the checker refused (an error reported, no method chosen for
    /// it), named for the messages: never made. Only a compile-time run of
    /// a refused program reaches one, which stops there; anywhere else it
    /// is an internal error (#1333).
    Refused(String),
    /// A call on a path the checker's records show is never reached (its
    /// receiver typed `Nothing`, `&.` on `Nil`, or inside such a call),
    /// named for the message: never made. Reaching one is an internal
    /// error, a compiler bug (#1333, #1391).
    Dead(String),
    /// `Class.new(...)`.
    Construct {
        class: ClassId,
        init: Option<MethodId>,
    },
    /// `new` on the receiver in a class method (`def self.build = new`):
    /// the receiver is a class object, `class` or a subclass of it, and
    /// the instance is of that class, built with its `initialize` (`init`
    /// when it is `class` itself).
    ConstructRecv {
        class: ClassId,
        init: Option<MethodId>,
    },
    /// Calling a procedure value (the receiver).
    ProcCall,
    /// `yield`: calls the enclosing method's block.
    Yield,
    /// `recv.instance_exec(args, k: v, &b)` with keyword arguments: runs
    /// the block (`block`) with `self` = the receiver, passing it the
    /// arguments and keywords (docs/01 §9).
    InstanceExec,
    /// `super`: the superclass method, on `self`.
    Super(MethodId),
    /// A function: this method, never looked up again on the receiver
    /// (a built-in `Kernel` function called on the implicit receiver,
    /// which no method of the receiver's class takes over).
    Function(MethodId),
    /// `raise(...)`.
    Raise,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ArrayItem {
    pub reg: Reg,
    pub splat: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum HashItem {
    Pair(Reg, Reg),
    Splat(Reg),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum StrPiece {
    /// A constant string (index into the pool).
    Lit(u32),
    /// A value converted with `to_s`.
    Val(Reg),
}

/// The natives that call the block they are given only during the call
/// and keep no reference to it once they return (#1233): compiled code
/// makes the block's closure in its own frame for a call of one
/// (`gen.rs`, `qz_op_make_block_at`), and checks when the call returns
/// that nothing kept it (`qz_op_end_stack_block`, which aborts the
/// program otherwise, in every build). Each was read for it:
/// - `Task.uncancellable` calls the block once, inside
///   `Interp::uncancellable`;
/// - `Task::Local#with` calls it once, between binding and unbinding;
/// - `Atom#update` calls it in its compare-and-set loop
///   (`repeated_block`, dropped when it returns), sharing the block's
///   result, never the block.
///
/// The checker counts a literal block given to one as kept within its
/// call (`Output::block_kept_within_call`, #1292).
///
/// A native added here must neither store its block, nor hand it to a
/// task, a registry or a value that outlives the call.
pub const BLOCK_ONLY_DURING_CALL: &[&str] =
    &["Task.uncancellable", "Task::Local#with", "Atom#update"];

/// Native overloads served by natives of their own (#1339): a native's
/// key is its owner and name (`MethodInfo::native_key`), shared by every
/// overload of the name, unless its first parameter's name is listed here
/// with the key of its own. The checker chose the overload from the
/// static types, and the native it reaches serves that overload only,
/// never telling them apart by the value's class (`String#%` given an
/// `Array` typed `Object` formats it as one value).
pub const OVERLOAD_KEYS: &[(&str, &str, &str)] = &[("String#%", "arg", "String#%:one")];

/// Natives serving overloads of one name whose parameters a class test of
/// the arguments does not tell apart, but the native does from what the
/// values hold, never from the static type (#1339). `quarz-cli`'s
/// `builtins.rs` fails for a shared native that is neither here nor in
/// `OVERLOAD_KEYS`, and for overloads differing by a block or keywords,
/// which the native sees, it needs neither.
///
/// - `rand(range: Range[Int])` and `rand(range: Range[Float])`: a range's
///   endpoints are the `Int`s or `Float`s its type says, so the native
///   reads their class.
pub const OVERLOADS_TOLD_BY_VALUES: &[&str] = &["Kernel#rand", "Random#rand", "Random.rand"];

/// The standard library's natives declared with an anonymous block (`&:`),
/// each read and found to keep no reference to its block beyond its call
/// (#1299): it
/// stores it in no value, receiver, error, registry or task that outlives
/// the call, and hands it only to code that keeps none either. The
/// checker trusts a `&:` native not to keep its block
/// (`MethodInfo::may_keep_block`), and refuses `&:` on any native not
/// listed here, a cog's included (#1323); a test (`quarz-cli`'s `builtins.rs`,
/// over the methods the checker declares) fails
/// for a native declared `&:` that is not here, and for one here that is
/// not declared so. `BLOCK_ONLY_DURING_CALL` (below, the stricter list
/// compiled code's stack closures need) is a subset.
///
/// A native added here is read for every road first: a store, a task
/// (`spawn_task`), a lazy value it returns (an `Enumerator` is made from
/// the receiver, method name and arguments, never the block), an error,
/// and every function it hands the block to.
pub const KEEPS_NO_BLOCK: &[&str] = &[
    // Iterators over the receiver's elements (or a counter, a channel, a
    // directory, a file's lines, `loop`): the block is called through
    // `repeated_block` or `each_value`, both bound to the call; without a
    // block the native returns an `Enumerator` of the receiver, the
    // method's name and its arguments, which holds no block.
    "Array#each",
    "Array#reverse_each",
    "Array::Builder#each_with_index",
    "Array#each_index",
    "Array::Builder#each",
    "Bytes#each",
    "Bytes#each_byte",
    "Channel#each",
    "Dir.each_child",
    "Enumerable#each_with_index_pairs",
    "File.each_line",
    "File.foreach",
    "Float#step",
    "Hash#each",
    "Hash#each_key",
    "Hash#each_pair",
    "Hash#each_value",
    "Hash::Builder#each",
    "Hash::Builder#each_key",
    "Hash::Builder#each_pair",
    "Hash::Builder#each_value",
    "IO#each_line",
    "Int#downto",
    "Int#step",
    "Int#times",
    "Int#upto",
    "Kernel#loop",
    "Range#each",
    "Range#reverse_each",
    "Range#step",
    "Set#each",
    "Set::Builder#each",
    "String#each_byte",
    "String#each_char",
    "String#each_grapheme",
    "String#each_line",
    "String#upto",
    // An enumerator's iteration: the block is handed, by id, to the
    // method the enumerator was made from (`Interp::send_by_id`,
    // `STD_METHOD_IDS`, #1333): one of the natives above or a method
    // `Enumerable` declares `&:` (`each`, `each_with_index_pairs`,
    // `each_slice`, `each_cons`), dispatched as a typed call is, so only
    // an override of it runs, which may not name its block (#1322); a
    // class's own overload of the name is never reached.
    "Enumerator#each",
    "Enumerator#with_index",
    // Searching and ordering: the block is called during the call (once,
    // or through `repeated_block` in a search or a sort) and its results
    // compared; nothing of it is kept.
    "Array#bsearch",
    "Array#fetch",
    "Array#index",
    "Array#rindex",
    "Array::Builder#sort!",
    "Array::Builder#sort_by!",
    "Enumerable#max",
    "Enumerable#min",
    "Enumerable#sort",
    "Hash#fetch",
    "Hash::Builder#fetch",
    // Text rewriting and scanning: the block is called per match through
    // `repeated_block` (`scan` clones the block's value into a local,
    // dropped at the return).
    "Bytes#gsub",
    "Bytes#scan",
    "Bytes#sub",
    "String#gsub",
    "String#scan",
    "String#sub",
    // Builders: the block is called once with a fresh builder, whose
    // contents are the result; the builder never holds the block.
    "Array.build",
    "Bytes.build",
    "Hash.build",
    "Set.build",
    "String.build",
    // Collections and builders filled or filtered by the block: it is
    // called per element through `repeated_block`, and its results, not
    // the block, are stored (in the receiver for the `!` forms).
    "Array#map",
    "Array#select",
    "Array.new",
    "Array::Builder#delete_if",
    "Array::Builder#keep_if",
    "Array::Builder#map!",
    "Array::Builder#reject!",
    "Array::Builder#select!",
    "Hash#merge",
    "Hash#reject",
    "Hash#select",
    "Hash#transform_keys",
    "Hash#transform_values",
    "Hash#update",
    "Hash::Builder#delete_if",
    "Hash::Builder#keep_if",
    "Hash::Builder#merge!",
    "Hash::Builder#reject!",
    "Hash::Builder#select!",
    "Hash::Builder#transform_values!",
    "Hash::Builder#update",
    "Set::Builder#delete_if",
    "Set::Builder#keep_if",
    "Set::Builder#reject!",
    "Set::Builder#select!",
    "Set#reject",
    "Set#select",
    // A resource or a receiver for the block's run: called once
    // (`call_block`, `call_block_on`), the resource closed or the
    // directory restored after it.
    "Dir.chdir",
    "File.open",
    "Object#instance_exec",
    "UNIXSocket.open",
    // Concurrency: the block runs during the call, in the calling task
    // (`Channel.select`'s handler blocks are named, and the selector lets
    // them go when the select is over); `Task.timeout` runs it in a task
    // of its own whose coroutine alone holds it, and waits that task out,
    // timed out or not, before it returns.
    "Atom#update",
    "Channel.select",
    "Channel.select_loop",
    "Task.__contain",
    "Task.scope",
    "Task.timeout",
    "Task.uncancellable",
    "Task::Local#with",
];

/// What the run time calls by method id where it used to call by name
/// (#1333): for each key, the standard library's method `(the std module
/// declaring it, owner, name, whether it takes a block)` it stands for. A maker of an `Enumerator`
/// (`Array#each` without a block, `Enumerable#each_slice(n)`, ...) iterates
/// its source by that method's id, dispatched as a typed call is
/// (`Interp::resolve_dynamic`), never by name: a class's own overload of
/// the name, which the checker did not choose, is never reached. The
/// lowering resolves each entry once over the standard library's own
/// declarations (`quarz_lower::rtworld::std_method_ids`): exactly one
/// method, or the lowering fails naming the key; none at all only for an
/// entry of a std module the program does not load (no class of the
/// owner's name in the standard library), which is absent; and ships the
/// ids (`RtWorld::std_method_ids`). `Enumerator#next`/`#rewind` and
/// `Enumerable#each` (the requirement natives iterate an `Enumerable`
/// through) are here for the same reason.
pub const STD_METHOD_IDS: &[(&str, &str, &str, &str, bool)] = &[
    // The makers of an `Enumerator`: the method it iterates.
    ("Array#each", "prelude", "Array", "each", true),
    ("Range#each", "prelude", "Range", "each", true),
    ("Range#step", "prelude", "Range", "step", true),
    ("Int#times", "prelude", "Int", "times", true),
    ("Int#upto", "prelude", "Int", "upto", true),
    ("Int#downto", "prelude", "Int", "downto", true),
    ("Int#step", "prelude", "Int", "step", true),
    ("String#each_char", "prelude", "String", "each_char", true),
    ("Enumerable#to_enum", "prelude", "Enumerable", "each", true),
    ("Enumerable#map", "prelude", "Enumerable", "each", true),
    (
        "Enumerable#each_with_index",
        "prelude",
        "Enumerable",
        "each_with_index_pairs",
        true,
    ),
    (
        "Enumerable#each_slice",
        "prelude",
        "Enumerable",
        "each_slice",
        true,
    ),
    (
        "Enumerable#each_cons",
        "prelude",
        "Enumerable",
        "each_cons",
        true,
    ),
    // What the run time calls on an `Enumerable` or an `Enumerator`.
    ("Enumerable#each", "prelude", "Enumerable", "each", true),
    ("Enumerator#next", "prelude", "Enumerator", "next", false),
    (
        "Enumerator#rewind",
        "prelude",
        "Enumerator",
        "rewind",
        false,
    ),
    // What the run time calls on an object or a value of a module (#1333,
    // PR 2): `Object`'s methods an override replaces, `Comparable`'s
    // requirement, and a date's order and successor over a date range.
    ("Object#==", "prelude", "Object", "==", false),
    ("Object#===", "prelude", "Object", "===", false),
    ("Object#to_s", "prelude", "Object", "to_s", false),
    ("Object#inspect", "prelude", "Object", "inspect", false),
    ("Comparable#<=>", "prelude", "Comparable", "<=>", false),
    ("Date#<=>", "prelude", "Date", "<=>", false),
    ("Date#succ", "prelude", "Date", "succ", false),
    // What `JSON.generate` calls (#1333, PR 2b): an object's `to_json`
    // when its class conforms to `JSON::Serializable`, and a `Decimal`'s
    // own text, which it writes itself (`JSON_STD_CLASSES`).
    (
        "JSON::Serializable#to_json",
        "json",
        "JSON::Serializable",
        "to_json",
        false,
    ),
    ("Decimal#to_s", "decimal", "Decimal", "to_s", false),
];

/// What `JSON.generate` does with a value of a standard-library class it
/// does not ask (#1333, decided 2026-12-01).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum JsonWrite {
    /// Written by the generator itself, whatever the class includes.
    Itself,
    /// Written by the generator itself, unless the object's class conforms
    /// to `JSON::Serializable` (`RtWorld::json_serializable`): then its
    /// `to_json`.
    ItselfUnlessSerializable,
    /// Refused: `JSON::GeneratorError`, whatever the class includes.
    Refused,
}

/// The standard library's classes `JSON.generate` writes or refuses by
/// itself (#1333): `(the std module declaring it, its name, what the
/// generator does, whether its subclasses and variants count too)`. The
/// values of the built-in classes are the runtime's own, never objects
/// (`Interp::class_of`'s other arms): the generator writes or refuses them
/// by their kind, and never consults `JSON::Serializable` for them. `Date`
/// and `Decimal` are objects it writes itself unless their class includes
/// the module; `JSON::Value` (its variants) is the document, always
/// written as it is. The one list: the lowering resolves it over the
/// standard library's own declarations and ships the ids
/// (`RtWorld::json_native_classes`), `natives/json.rs` reads them (and,
/// under `QUARZ_VERIFY`, checks every value it writes or refuses that is
/// not an object against this table), and the checker reads it
/// (`World::json_written_as`) for the set and its warnings. A cog's
/// `native class` is refused too (`Value::Native`), known by its
/// declaration.
pub const JSON_STD_CLASSES: &[(&str, &str, JsonWrite, bool)] = {
    use JsonWrite::*;
    &[
        ("prelude", "Nil", Itself, false),
        ("prelude", "Bool", Itself, false),
        ("prelude", "Int", Itself, false),
        ("prelude", "Integer", Itself, false),
        ("prelude", "Float", Itself, false),
        ("prelude", "String", Itself, false),
        ("prelude", "Symbol", Itself, false),
        ("prelude", "Array", Itself, false),
        ("prelude", "Hash", Itself, false),
        ("prelude", "Set", Itself, false),
        ("prelude", "Range", Itself, false),
        ("prelude", "Regexp", Itself, false),
        ("prelude", "Type", Itself, false),
        ("prelude", "Cog", Itself, false),
        ("prelude", "Duration", Itself, false),
        ("prelude", "Bytes", Itself, false),
        ("prelude", "Time", Itself, false),
        ("prelude", "MatchData", Refused, false),
        ("prelude", "Bytes::MatchData", Refused, false),
        ("prelude", "Proc", Refused, false),
        ("prelude", "Array::Builder", Refused, false),
        ("prelude", "Hash::Builder", Refused, false),
        ("prelude", "Set::Builder", Refused, false),
        ("prelude", "String::Builder", Refused, false),
        ("prelude", "Bytes::Builder", Refused, false),
        ("prelude", "Channel", Refused, false),
        ("prelude", "Channel::Selector", Refused, false),
        ("prelude", "Task", Refused, false),
        ("prelude", "Task::Scope", Refused, false),
        ("prelude", "Atom", Refused, false),
        ("prelude", "Enumerator", Refused, false),
        ("prelude", "IO", Refused, false),
        ("prelude", "File", Refused, false),
        ("prelude", "Random", Refused, false),
        ("prelude", "Bytes::Secret", Refused, false),
        ("prelude", "Process::Child", Refused, false),
        ("socket", "TCPSocket", Refused, false),
        ("socket", "TCPServer", Refused, false),
        ("socket", "UDPSocket", Refused, false),
        ("socket", "UNIXSocket", Refused, false),
        ("socket", "UNIXServer", Refused, false),
        ("tls", "TLSSocket", Refused, false),
        ("crypto", "Crypto::RSA::PrivateKey", Refused, false),
        ("crypto", "Crypto::AES::GCM", Refused, false),
        ("prelude", "Date", ItselfUnlessSerializable, false),
        ("decimal", "Decimal", ItselfUnlessSerializable, true),
        ("json", "JSON::Value", Itself, true),
    ]
};

/// Operators of `Int` and `Float` with an inline implementation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum FastOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
    Cmp,
    /// `Int`'s bit operators (#1283), last so that the numbers of the
    /// others, which compiled code passes to the runtime, stay. Only
    /// compiled code does them inline, on unboxed `Int`s; the interpreter
    /// calls the natives for them (`interp::int_binop`), as the oracle.
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
}

impl FastOp {
    const ALL: [FastOp; 17] = [
        FastOp::Add,
        FastOp::Sub,
        FastOp::Mul,
        FastOp::Div,
        FastOp::Mod,
        FastOp::Lt,
        FastOp::Le,
        FastOp::Gt,
        FastOp::Ge,
        FastOp::Eq,
        FastOp::Ne,
        FastOp::Cmp,
        FastOp::BitAnd,
        FastOp::BitOr,
        FastOp::BitXor,
        FastOp::Shl,
        FastOp::Shr,
    ];

    /// Its number, as compiled code passes it to the runtime.
    pub fn index(self) -> u32 {
        Self::ALL.iter().position(|o| *o == self).unwrap_or(0) as u32
    }

    pub fn from_index(i: u32) -> FastOp {
        Self::ALL.get(i as usize).copied().unwrap_or(FastOp::Add)
    }

    pub fn from_name(name: &str) -> Option<FastOp> {
        Some(match name {
            "+" => FastOp::Add,
            "-" => FastOp::Sub,
            "*" => FastOp::Mul,
            "/" => FastOp::Div,
            "%" => FastOp::Mod,
            "<" => FastOp::Lt,
            "<=" => FastOp::Le,
            ">" => FastOp::Gt,
            ">=" => FastOp::Ge,
            "==" => FastOp::Eq,
            "!=" => FastOp::Ne,
            "<=>" => FastOp::Cmp,
            "&" => FastOp::BitAnd,
            "|" => FastOp::BitOr,
            "^" => FastOp::BitXor,
            "<<" => FastOp::Shl,
            ">>" => FastOp::Shr,
            _ => return None,
        })
    }

    pub fn name(self) -> &'static str {
        match self {
            FastOp::Add => "+",
            FastOp::Sub => "-",
            FastOp::Mul => "*",
            FastOp::Div => "/",
            FastOp::Mod => "%",
            FastOp::Lt => "<",
            FastOp::Le => "<=",
            FastOp::Gt => ">",
            FastOp::Ge => ">=",
            FastOp::Eq => "==",
            FastOp::Ne => "!=",
            FastOp::Cmp => "<=>",
            FastOp::BitAnd => "&",
            FastOp::BitOr => "|",
            FastOp::BitXor => "^",
            FastOp::Shl => "<<",
            FastOp::Shr => ">>",
        }
    }
}

/// A type as far as the runtime can test it (`is_a?`, `as`, rescue).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum RtType {
    Nothing,
    Class(ClassId),
    /// A built-in collection of the class whose elements are of these
    /// types (`Array[String]`: one, `Hash[K, V]`: two), for `as`/`is_a?`
    /// with type arguments.
    Elems(ClassId, Vec<RtType>),
    /// A class value (`Type[Object]`).
    ClassObject,
    /// A class value that is the class or a subclass of it, or includes
    /// it (`Type[Model]`, for `as`/`is_a?`).
    ClassOf(ClassId),
    Union(Vec<RtType>),
    /// An array of this many elements, of these types.
    Tuple(Vec<RtType>),
    Proc,
    Any,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Inst {
    LoadConst {
        dst: Reg,
        idx: u32,
    },
    Move {
        dst: Reg,
        src: Reg,
    },
    /// A `Move` that is `src`'s last read (`live::mark_moves`): the value
    /// is moved out, `src` left nil. Only the final pass of lowering
    /// writes it.
    Take {
        dst: Reg,
        src: Reg,
    },
    SelfRef {
        dst: Reg,
    },
    /// Bound parameter `index` (`nil` when absent).
    Arg {
        dst: Reg,
        index: u32,
    },
    /// Whether parameter `index` was passed (for defaults).
    HasArg {
        dst: Reg,
        index: u32,
    },
    /// The block of the enclosing method (`nil` when none).
    BlockParam {
        dst: Reg,
    },
    /// Slot `slot` of the frame `depth` frames up (0: the function's
    /// own, or its closure's for a block without one). An instruction
    /// naming a frame (this, `FrameSet`, `VarLoc::Frame`) is read by
    /// `Function::frame_facts`, whose match lists every instruction: a
    /// new form goes there and into `quarz-lower`'s `demote` (#1285).
    FrameGet {
        dst: Reg,
        depth: u32,
        slot: u32,
        /// The checker types the variable read here so that releasing its
        /// value cannot be observed (`Output::plain_reads`), which the
        /// inliner reads (#1247).
        plain: bool,
    },
    FrameSet {
        depth: u32,
        slot: u32,
        src: Reg,
    },
    FieldGet {
        dst: Reg,
        obj: Reg,
        index: u32,
        /// The object's class when statically known (`u32::MAX` otherwise),
        /// for the field's declared type.
        class: ClassId,
        /// The checker types the field read here so that releasing its
        /// value cannot be observed (`Output::plain_reads`), which the
        /// inliner reads (#1247).
        plain: bool,
    },
    /// A `FieldGet` that moves the field's value out instead of copying it
    /// when `obj`, read for the last time here, holds the object's only
    /// reference (the runtime's uniqueness test, `take_unique`), leaving
    /// nil in the field, which nothing reads again: `obj` is dead and was
    /// the only holder, and the object goes when `obj` is next written or
    /// cleared, as after a `FieldGet` (#704). A `FieldGet` otherwise.
    /// Where: `live::field_take_allowed`, which the QIR verifier checks.
    FieldTake {
        dst: Reg,
        obj: Reg,
        index: u32,
        class: ClassId,
    },
    FieldSet {
        obj: Reg,
        index: u32,
        src: Reg,
        class: ClassId,
    },
    /// A field looked up by name on an object of unknown class (hash
    /// patterns); `found` tells whether the field exists.
    FieldGetByName {
        dst: Reg,
        found: Reg,
        obj: Reg,
        name: u32,
    },
    ConstGet {
        dst: Reg,
        id: ConstId,
    },
    ClassRef {
        dst: Reg,
        class: ClassId,
    },
    VariantSingleton {
        dst: Reg,
        class: ClassId,
    },
    Call {
        dst: Reg,
        kind: CallKind,
        /// `None` means `self`.
        recv: Option<Reg>,
        args: Vec<Reg>,
        /// `args` is one register holding an array of the arguments.
        splat: bool,
        /// Keyword arguments: symbol constant and value.
        kw: Vec<(u32, Reg)>,
        /// A hash whose symbol keys are passed as keyword arguments
        /// (`**opts`).
        kw_splat: Option<Reg>,
        block: Option<Reg>,
        /// Whether `block` is the block written at this call, which the
        /// lowering made for it, rather than one passed on (`&blk`, `&p`,
        /// `super`'s implicit block). Only such a call ends with a `break`
        /// out of its block (docs/01 §5 and §9, #1237): a `break` out of a
        /// block passed on goes past every call it was passed to, up to
        /// the call it was written at. The verifier checks it
        /// (`verify::own_blocks`).
        #[serde(default)]
        own_block: bool,
        /// The registers the call reads for the last time, moved into
        /// it rather than copied (`live::mark_moves`): bit `i` for
        /// `args[i]` (`i` < `MOVED_ARGS`), `MOVED_RECV` for `recv`.
        #[serde(default)]
        moved: u64,
        /// The keyword arguments it reads for the last time, moved into
        /// it rather than copied (`live::mark_moves`): bit `i` for
        /// `kw[i]` (`i` < `MOVED_KWARGS`; the rest are copied, as a `kw_splat` hash
        /// is). The callee's parameters then hold the only reference
        /// (#1180).
        #[serde(default)]
        kw_moved: u64,
        /// For a `CallKind::Method`, the classes the receiver's static
        /// type says it is an instance of (one, or a union's members),
        /// when each is a class: the receiver is then of one of them or a
        /// subclass, which bounds the overrides a run may reach
        /// (`shake::Ref::Bounded`, docs/14 §7). `None` (a module type, a
        /// type parameter, `self` or a call made by a pass): any.
        #[serde(default)]
        recv_classes: Option<Box<[ClassId]>>,
        /// For a `CallKind::Method` on a class value, the classes the
        /// receiver's static type says it is the class object of
        /// (`Type[C]`, or a union of such): the receiver is then `C`
        /// or a subclass of it (for a module, a class including it), which
        /// bounds what a compile-time run may reach to the class methods
        /// such a class object runs (`RtWorld::class_override_rows`,
        /// `shake::Ref::ClassSide`, docs/14 §8, #1173). Kept apart from
        /// `recv_classes`, which says "an instance of". `None` (an
        /// instance type, a type parameter's class object, a union with
        /// other members, a call made by a pass): unbounded, as by name.
        #[serde(default)]
        recv_class_objects: Option<Box<[ClassId]>>,
        /// A `CallKind::Method` (or a `Super`) on the function's `self` as
        /// its method has it (an implicit or `self.` call in the method's
        /// body, or in a block whose `self` is the method's): a run of the method
        /// reached through a call on a bounded receiver
        /// (`shake::Ref::Bounded`) has that receiver here, with its bound
        /// (docs/14 §7). A pass that copies the call into another
        /// function (inlining) clears it.
        #[serde(default)]
        on_self: bool,
    },
    /// `x = x.meth(args)`: the receiver is moved out of its variable so a
    /// uniquely referenced collection is updated in place; the result is
    /// stored back.
    OwnedCall {
        dst: Reg,
        method: MethodId,
        recv: VarLoc,
        args: Vec<Reg>,
        kw: Vec<(u32, Reg)>,
        /// The result is not stored in `dst`, where a second reference
        /// would keep the collection shared and make its next update copy
        /// it: nothing reads `dst` after (`live::mark_moves`), or the next
        /// instruction moves the result there from the receiver's
        /// register (`live::own_dying_receivers`).
        #[serde(default)]
        unused: bool,
        /// The arguments it reads for the last time, bit `i` for
        /// argument `i` (the first `MOVED_ARGS`), as `Call::moved` without the
        /// receiver's bit (the receiver always moves in): they move into
        /// the call (#1028). Only `live::mark_moves` (and
        /// `own_dying_receivers`, from the call it replaces) writes it.
        #[serde(default)]
        moved: u64,
        /// Its keyword arguments read for the last time, as
        /// `Call::kw_moved` (#1180).
        #[serde(default)]
        kw_moved: u64,
    },
    IsNil {
        dst: Reg,
        src: Reg,
    },
    /// Arithmetic/comparison with an inline path for numbers, falling back
    /// to the method.
    BinOp {
        dst: Reg,
        op: FastOp,
        lhs: Reg,
        rhs: Reg,
        /// The method to call when the inline path does not apply (the
        /// operands are not numbers, or an `Int` operation overflows): the
        /// checker's for the operands' types, or, for an operation the
        /// lowering makes on `Int`s itself (a range loop's counter),
        /// `Int`'s (`Lowerer::int_op`). Always one: a by-name fallback is
        /// gone (#1333).
        method: MethodId,
    },
    Not {
        dst: Reg,
        src: Reg,
    },
    /// `pattern === value`.
    CaseEq {
        dst: Reg,
        pattern: Reg,
        value: Reg,
    },
    /// `a == b` honouring user-defined equality.
    Equal {
        dst: Reg,
        a: Reg,
        b: Reg,
    },
    /// Whether the value's class is (a subclass of) `class`.
    ClassIsA {
        dst: Reg,
        src: Reg,
        class: ClassId,
    },
    /// `dst` = whether `src` is an object of exactly `class`.
    ClassIs {
        dst: Reg,
        src: Reg,
        class: ClassId,
    },
    IsA {
        dst: Reg,
        src: Reg,
        ty: RtType,
    },
    /// `as` / `as?`: the value itself, `nil` (optional) or a TypeError.
    As {
        dst: Reg,
        src: Reg,
        ty: RtType,
        optional: bool,
        /// Type name for the error message.
        name: String,
    },
    MakeBlock {
        dst: Reg,
        func: FuncId,
        destructure: Option<u32>,
        is_lambda: bool,
    },
    /// `recv.:name`: a procedure calling `method` on `recv` as a call of
    /// it dispatches (by signature; the method the checker resolved, or a
    /// method handle's, docs/14 §5), or, without one, `name` found by
    /// name and arity. `function`: a reference that names a function
    /// with no `self` (#1980: a top-level `def`, a built-in `Kernel`
    /// function): the procedure calls `method` itself, not looked up on
    /// a receiver, as `CallKind::Function` does, and does not use
    /// `recv`, which holds `nil` for `.:name` and the module object for
    /// `Kernel.:name`, `Key.:name` and `cog.:name`. (Not one an
    /// `extension Kernel` gives: a method of the `Kernel` module, which
    /// `recv` holds, without the mark.)
    MethodRef {
        dst: Reg,
        recv: Reg,
        name: u32,
        method: Option<MethodId>,
        #[serde(default)]
        function: bool,
    },
    /// `&:name`
    /// `&:name`: a procedure calling `name` on its argument; `method`
    /// is the one the checker resolved for the block's parameter type
    /// (an extension method visible there is only reachable this way).
    /// With `discard`, the procedure gives nil instead of the call's value
    /// (given to a block whose result is `Void`). With `among` (the checks
    /// of a block, once per type, found different methods), the method of
    /// the first type the argument is (docs/05 §9), a TypeError if none.
    SymbolProc {
        dst: Reg,
        name: u32,
        method: Option<MethodId>,
        discard: bool,
        among: Vec<(RtType, MethodId)>,
    },
    MakeArray {
        dst: Reg,
        items: Vec<ArrayItem>,
    },
    MakeHash {
        dst: Reg,
        items: Vec<HashItem>,
    },
    MakeRange {
        dst: Reg,
        lo: Option<Reg>,
        hi: Option<Reg>,
        exclusive: bool,
    },
    MakeRegexp {
        dst: Reg,
        source: Reg,
        flags: String,
    },
    /// String interpolation; with `into`, appended to that register's
    /// `String::Builder` (no string is made), `dst` getting the builder
    /// (`b << "..."`).
    Interpolate {
        dst: Reg,
        parts: Vec<StrPiece>,
        #[serde(default)]
        into: Option<Reg>,
    },
    /// Intern a string as a symbol.
    ToSym {
        dst: Reg,
        src: Reg,
    },
    /// Whether the value is an Array.
    IsArray {
        dst: Reg,
        src: Reg,
    },
    IsHash {
        dst: Reg,
        src: Reg,
    },
    IsObject {
        dst: Reg,
        src: Reg,
    },
    /// The value as an array: itself when it is one, else `[value]`.
    ToArray {
        dst: Reg,
        src: Reg,
    },
    /// Length of an array as an Int: compiled code reads its operand as
    /// an array (a hash's size is `Hash#size`, #926).
    Len {
        dst: Reg,
        src: Reg,
    },
    /// Element `index` of an array (negative counts from the end; `nil`
    /// when out of range).
    ArrayGet {
        dst: Reg,
        arr: Reg,
        index: i32,
    },
    /// `arr[from .. len - drop_last]` as a new array (empty when the range
    /// is inverted).
    ArraySlice {
        dst: Reg,
        arr: Reg,
        from: u32,
        drop_last: u32,
    },
    /// Element at a run-time index (an Int register; `nil` when out of
    /// range).
    ArrayGetReg {
        dst: Reg,
        arr: Reg,
        index: Reg,
        /// Compiled code reads the element without counting a reference:
        /// `arr` keeps it alive wherever `dst` is (see
        /// `quarz-lower`'s `borrow`). The interpreter copies it.
        #[serde(default)]
        borrow: bool,
        /// The checker types every element an object (`RtClass::objects`:
        /// a `data` type, an enum, an exception, or a class of the
        /// program): compiled code takes the element's allocation with no
        /// tag test.
        #[serde(default)]
        objects: bool,
        /// As `ArrayIndex`'s: releasing the element cannot be observed.
        #[serde(default)]
        plain: bool,
    },
    /// A new empty array storing `Int`s (or `Float`s with `float`) as
    /// machine words, with room for `capacity` (an Int register) of them:
    /// the array a loop over an `Array[Int]` builds (`map`, `select`).
    ArrayNewWords {
        dst: Reg,
        capacity: Reg,
        float: bool,
    },
    /// Append the Int (or Float) in `src` to an array `ArrayNewWords`
    /// made, which nothing else refers to.
    ArrayPushWord {
        arr: Reg,
        src: Reg,
        float: bool,
    },
    /// `arr[index]`, `Array#[]` with an Int: from the end when negative,
    /// `IndexError` when out of range. `word`: the checker types `arr`
    /// `Array[Int]` (`Some(false)`) or `Array[Float]` (`Some(true)`), so
    /// the element is that number. `plain`: the checker types the element
    /// so that releasing it cannot be observed (`Output::plain_reads`,
    /// `World::release_observable`), which the inliner reads (#1247).
    ArrayIndex {
        dst: Reg,
        arr: Reg,
        index: Reg,
        word: Option<bool>,
        plain: bool,
    },
    /// `bytes[index]`, `Bytes#[]` with an Int (`method`): the byte, an
    /// `Int`, for an index in `0...size`; anything else (a negative or
    /// out-of-range index) calls `method`, which counts from the end or
    /// raises as it does (#972). (A receiver typed `Bytes` is always a
    /// `Bytes` value: `Bytes::Secret` is a class of its own.)
    /// The result is always an `Int`, never a counted value.
    BytesIndex {
        dst: Reg,
        bytes: Reg,
        index: Reg,
        method: MethodId,
    },
    /// An array the checker types `Array[Int]` (or `Array[Float]` with
    /// `float`), with its elements stored as machine words: `arr` itself
    /// when they are, else a copy that stores them so. Before a loop
    /// that reads it with `ArrayGetWord`.
    ArrayWords {
        dst: Reg,
        arr: Reg,
        float: bool,
    },
    /// Element `index` of an array that `ArrayWords` made, which must be
    /// in range: the Int (or Float) itself, with no check.
    ArrayGetWord {
        dst: Reg,
        arr: Reg,
        index: Reg,
        float: bool,
    },
    /// `arr[from..to]` with run-time Int bounds (clamped).
    ArraySliceReg {
        dst: Reg,
        arr: Reg,
        from: Reg,
        to: Reg,
    },
    /// Append `src` to the array in `arr`, in place when nothing else
    /// refers to it (building a result inside an inlined loop).
    ArrayPush {
        arr: Reg,
        src: Reg,
    },
    /// Set the registers `from..to` to nil (the fresh state of a block
    /// body or an inlined callee entered again, releasing what the
    /// previous pass left in them).
    ClearRegs {
        from: Reg,
        to: Reg,
    },
    /// The end of the scope of a variable whose release may be observed
    /// (an IO handle, an object with `deinitialize`): it lives to here,
    /// not its last use, and is released here (`src` left nil), then the
    /// `deinitialize` of what was released runs.
    Release {
        src: Reg,
    },
    /// The fields of an object as an array.
    ObjectFields {
        dst: Reg,
        src: Reg,
    },
    /// Hash lookup by symbol constant; `found` tells whether the key
    /// exists.
    HashGetSym {
        dst: Reg,
        found: Reg,
        hash: Reg,
        key: u32,
    },
    /// A hash without the given symbol keys.
    HashRest {
        dst: Reg,
        hash: Reg,
        keys: Vec<u32>,
    },
    /// The exception caught by this handler block.
    CatchException {
        dst: Reg,
    },
    /// The flow (exception or other) caught by this `ensure` handler.
    CatchAny {
        dst: Reg,
    },
    /// Start (`enter`) or end handling the exception `src` holds (one
    /// caught by `CatchException`, or the flow of `CatchAny` when it is
    /// one): while a `rescue` clause or an `ensure` clause an exception
    /// passes through runs, it is Ruby's `$!`, the cause of the exceptions
    /// raised meanwhile. Ending it ends those handled since, left by jumps.
    Rescuing {
        src: Reg,
        enter: bool,
    },
    /// In `initialize`: the object `obj` is usable from here on (every
    /// field it requires is assigned), so an `initialize` failing later
    /// leaves it to be finalized as any object (docs/03 §4).
    MarkUsable {
        obj: Reg,
    },
    /// Raise NoMatchingPatternError for the value.
    NoMatch {
        src: Reg,
        /// `value => pattern` ("does not match") vs `case/in` ("no pattern
        /// matched").
        is_assert: bool,
    },
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum Term {
    Jump(BlockId),
    /// Branch on truthiness.
    Branch {
        cond: Reg,
        then: BlockId,
        els: BlockId,
    },
    /// Return normally from the function.
    Return(Reg),
    /// Raise the exception value.
    Raise(Reg),
    /// `break` out of the block (returns from the function with the
    /// break status).
    BreakOut(Reg),
    /// `return` inside a block: unwinds to the enclosing method.
    ReturnOut(Reg),
    /// Continue the flow caught by `CatchAny`.
    Resume(Reg),
    #[default]
    Unreachable,
}

/// The bit of `Inst::Call::moved` for the receiver; the bits below it are
/// the first `MOVED_ARGS` positional arguments'.
pub const MOVED_RECV: u64 = 1 << 63;
/// How many positional arguments `Inst::Call::moved` has bits for. One
/// past them is copied into the call, and its register keeps the value.
pub const MOVED_ARGS: usize = 63;
/// The same of the keyword arguments (`Inst::Call::kw_moved`).
pub const MOVED_KWARGS: usize = 64;

/// The registers an instruction reads or writes: a few, kept inline.
pub type Regs = smallvec::SmallVec<Reg, 4>;

impl Inst {
    /// The registers an instruction may write.
    pub fn defs(&self) -> Regs {
        match self {
            Inst::LoadConst { dst, .. }
            | Inst::Move { dst, .. }
            | Inst::Take { dst, .. }
            | Inst::SelfRef { dst }
            | Inst::Arg { dst, .. }
            | Inst::HasArg { dst, .. }
            | Inst::BlockParam { dst }
            | Inst::FrameGet { dst, .. }
            | Inst::FieldGet { dst, .. }
            | Inst::FieldTake { dst, .. }
            | Inst::ConstGet { dst, .. }
            | Inst::ClassRef { dst, .. }
            | Inst::VariantSingleton { dst, .. }
            | Inst::Call { dst, .. }
            | Inst::IsNil { dst, .. }
            | Inst::BinOp { dst, .. }
            | Inst::Not { dst, .. }
            | Inst::CaseEq { dst, .. }
            | Inst::Equal { dst, .. }
            | Inst::ClassIsA { dst, .. }
            | Inst::ClassIs { dst, .. }
            | Inst::IsA { dst, .. }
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
            | Inst::IsArray { dst, .. }
            | Inst::IsHash { dst, .. }
            | Inst::IsObject { dst, .. }
            | Inst::ToArray { dst, .. }
            | Inst::Len { dst, .. }
            | Inst::ArrayGet { dst, .. }
            | Inst::ArrayGetReg { dst, .. }
            | Inst::ArrayWords { dst, .. }
            | Inst::ArrayGetWord { dst, .. }
            | Inst::ArrayIndex { dst, .. }
            | Inst::BytesIndex { dst, .. }
            | Inst::ArrayNewWords { dst, .. }
            | Inst::ArraySlice { dst, .. }
            | Inst::ArraySliceReg { dst, .. }
            | Inst::ObjectFields { dst, .. }
            | Inst::HashRest { dst, .. }
            | Inst::CatchException { dst }
            | Inst::CatchAny { dst } => smallvec::SmallVec::from([*dst]),
            Inst::ClearRegs { from, to } => (*from..*to).collect(),
            Inst::Release { src } => smallvec::SmallVec::from([*src]),
            Inst::FieldGetByName { dst, found, .. } | Inst::HashGetSym { dst, found, .. } => {
                smallvec::SmallVec::from([*dst, *found])
            }
            Inst::OwnedCall { dst, recv, .. } => match recv {
                VarLoc::Reg(r) => smallvec::SmallVec::from([*dst, *r]),
                _ => smallvec::SmallVec::from([*dst]),
            },
            Inst::FrameSet { .. }
            | Inst::FieldSet { .. }
            | Inst::ArrayPush { .. }
            | Inst::ArrayPushWord { .. }
            | Inst::Rescuing { .. }
            | Inst::MarkUsable { .. }
            | Inst::NoMatch { .. } => smallvec::SmallVec::from([]),
        }
    }

    /// Replace the registers the instruction reads (the same positions
    /// `uses` lists, plus the location of an `OwnedCall`).
    pub fn map_uses(&mut self, f: &mut dyn FnMut(Reg) -> Reg) {
        match self {
            Inst::LoadConst { .. }
            | Inst::SelfRef { .. }
            | Inst::Arg { .. }
            | Inst::HasArg { .. }
            | Inst::BlockParam { .. }
            | Inst::FrameGet { .. }
            | Inst::ConstGet { .. }
            | Inst::ClassRef { .. }
            | Inst::VariantSingleton { .. }
            | Inst::MakeBlock { .. }
            | Inst::SymbolProc { .. }
            | Inst::CatchException { .. }
            | Inst::CatchAny { .. }
            | Inst::ClearRegs { .. } => {}
            Inst::Move { src, .. }
            | Inst::Take { src, .. }
            | Inst::Release { src }
            | Inst::Not { src, .. }
            | Inst::IsNil { src, .. }
            | Inst::FrameSet { src, .. }
            | Inst::ToSym { src, .. }
            | Inst::IsArray { src, .. }
            | Inst::IsHash { src, .. }
            | Inst::IsObject { src, .. }
            | Inst::ToArray { src, .. }
            | Inst::Len { src, .. }
            | Inst::ObjectFields { src, .. }
            | Inst::ClassIsA { src, .. }
            | Inst::ClassIs { src, .. }
            | Inst::IsA { src, .. }
            | Inst::As { src, .. }
            | Inst::Rescuing { src, .. }
            | Inst::MarkUsable { obj: src }
            | Inst::NoMatch { src, .. } => *src = f(*src),
            Inst::FieldGet { obj, .. }
            | Inst::FieldTake { obj, .. }
            | Inst::FieldGetByName { obj, .. } => *obj = f(*obj),
            Inst::FieldSet { obj, src, .. } => {
                *obj = f(*obj);
                *src = f(*src);
            }
            Inst::Call {
                recv,
                args,
                kw,
                kw_splat,
                block,
                ..
            } => {
                if let Some(r) = recv {
                    *r = f(*r);
                }
                for a in args.iter_mut() {
                    *a = f(*a);
                }
                for (_, r) in kw.iter_mut() {
                    *r = f(*r);
                }
                if let Some(r) = kw_splat {
                    *r = f(*r);
                }
                if let Some(r) = block {
                    *r = f(*r);
                }
            }
            Inst::OwnedCall { recv, args, kw, .. } => {
                match recv {
                    VarLoc::Reg(r) => *r = f(*r),
                    VarLoc::Field { obj, .. } => *obj = f(*obj),
                    VarLoc::Frame { .. } => {}
                }
                for a in args.iter_mut() {
                    *a = f(*a);
                }
                for (_, r) in kw.iter_mut() {
                    *r = f(*r);
                }
            }
            Inst::BinOp { lhs, rhs, .. } => {
                *lhs = f(*lhs);
                *rhs = f(*rhs);
            }
            Inst::CaseEq { pattern, value, .. } => {
                *pattern = f(*pattern);
                *value = f(*value);
            }
            Inst::Equal { a, b, .. } => {
                *a = f(*a);
                *b = f(*b);
            }
            Inst::MethodRef { recv, .. } => *recv = f(*recv),
            Inst::MakeArray { items, .. } => {
                for i in items.iter_mut() {
                    i.reg = f(i.reg);
                }
            }
            Inst::MakeHash { items, .. } => {
                for i in items.iter_mut() {
                    match i {
                        HashItem::Pair(k, v) => {
                            *k = f(*k);
                            *v = f(*v);
                        }
                        HashItem::Splat(r) => *r = f(*r),
                    }
                }
            }
            Inst::MakeRange { lo, hi, .. } => {
                if let Some(r) = lo {
                    *r = f(*r);
                }
                if let Some(r) = hi {
                    *r = f(*r);
                }
            }
            Inst::MakeRegexp { source, .. } => *source = f(*source),
            Inst::Interpolate { parts, into, .. } => {
                for p in parts.iter_mut() {
                    if let StrPiece::Val(r) = p {
                        *r = f(*r);
                    }
                }
                if let Some(b) = into {
                    *b = f(*b);
                }
            }
            Inst::ArrayGet { arr, .. } | Inst::ArraySlice { arr, .. } => *arr = f(*arr),
            Inst::ArrayWords { arr, .. } => *arr = f(*arr),
            Inst::ArrayNewWords { capacity, .. } => *capacity = f(*capacity),
            Inst::ArrayPushWord { arr, src, .. } => {
                *arr = f(*arr);
                *src = f(*src);
            }
            Inst::ArrayGetWord { arr, index, .. } | Inst::ArrayIndex { arr, index, .. } => {
                *arr = f(*arr);
                *index = f(*index);
            }
            Inst::BytesIndex { bytes, index, .. } => {
                *bytes = f(*bytes);
                *index = f(*index);
            }
            Inst::ArrayGetReg { arr, index, .. } => {
                *arr = f(*arr);
                *index = f(*index);
            }
            Inst::ArraySliceReg { arr, from, to, .. } => {
                *arr = f(*arr);
                *from = f(*from);
                *to = f(*to);
            }
            Inst::ArrayPush { arr, src } => {
                *arr = f(*arr);
                *src = f(*src);
            }
            Inst::HashGetSym { hash, .. } | Inst::HashRest { hash, .. } => *hash = f(*hash),
        }
    }

    /// The registers an instruction reads.
    pub fn uses(&self) -> Regs {
        match self {
            Inst::LoadConst { .. }
            | Inst::SelfRef { .. }
            | Inst::Arg { .. }
            | Inst::HasArg { .. }
            | Inst::BlockParam { .. }
            | Inst::FrameGet { .. }
            | Inst::ConstGet { .. }
            | Inst::ClassRef { .. }
            | Inst::VariantSingleton { .. }
            | Inst::MakeBlock { .. }
            | Inst::SymbolProc { .. }
            | Inst::CatchException { .. }
            | Inst::CatchAny { .. }
            | Inst::ClearRegs { .. } => smallvec::SmallVec::from([]),
            Inst::Move { src, .. }
            | Inst::Take { src, .. }
            | Inst::Release { src }
            | Inst::Not { src, .. }
            | Inst::IsNil { src, .. }
            | Inst::FrameSet { src, .. }
            | Inst::ToSym { src, .. }
            | Inst::IsArray { src, .. }
            | Inst::IsHash { src, .. }
            | Inst::IsObject { src, .. }
            | Inst::ToArray { src, .. }
            | Inst::Len { src, .. }
            | Inst::ObjectFields { src, .. }
            | Inst::ClassIsA { src, .. }
            | Inst::ClassIs { src, .. }
            | Inst::IsA { src, .. }
            | Inst::As { src, .. }
            | Inst::Rescuing { src, .. }
            | Inst::MarkUsable { obj: src }
            | Inst::NoMatch { src, .. } => smallvec::SmallVec::from([*src]),
            Inst::FieldGet { obj, .. }
            | Inst::FieldTake { obj, .. }
            | Inst::FieldGetByName { obj, .. } => smallvec::SmallVec::from([*obj]),
            Inst::FieldSet { obj, src, .. } => smallvec::SmallVec::from([*obj, *src]),
            Inst::Call {
                recv,
                args,
                kw,
                kw_splat,
                block,
                ..
            } => {
                let mut v: Regs = recv.iter().copied().collect();
                v.extend(args.iter().copied());
                v.extend(kw.iter().map(|(_, r)| *r));
                v.extend(kw_splat.iter().copied());
                v.extend(block.iter().copied());
                v
            }
            Inst::OwnedCall { recv, args, kw, .. } => {
                let mut v: Regs = match recv {
                    VarLoc::Reg(r) => smallvec::SmallVec::from([*r]),
                    VarLoc::Field { obj, .. } => smallvec::SmallVec::from([*obj]),
                    VarLoc::Frame { .. } => smallvec::SmallVec::from([]),
                };
                v.extend(args.iter().copied());
                v.extend(kw.iter().map(|(_, r)| *r));
                v
            }
            Inst::BinOp { lhs, rhs, .. } => smallvec::SmallVec::from([*lhs, *rhs]),
            Inst::CaseEq { pattern, value, .. } => smallvec::SmallVec::from([*pattern, *value]),
            Inst::Equal { a, b, .. } => smallvec::SmallVec::from([*a, *b]),
            Inst::MethodRef { recv, .. } => smallvec::SmallVec::from([*recv]),
            Inst::MakeArray { items, .. } => items.iter().map(|i| i.reg).collect(),
            Inst::MakeHash { items, .. } => items
                .iter()
                .flat_map(|i| -> Regs {
                    match i {
                        HashItem::Pair(k, v) => smallvec::SmallVec::from([*k, *v]),
                        HashItem::Splat(r) => smallvec::SmallVec::from([*r]),
                    }
                })
                .collect(),
            Inst::MakeRange { lo, hi, .. } => lo.iter().chain(hi.iter()).copied().collect(),
            Inst::MakeRegexp { source, .. } => smallvec::SmallVec::from([*source]),
            Inst::Interpolate { parts, into, .. } => parts
                .iter()
                .filter_map(|p| match p {
                    StrPiece::Val(r) => Some(*r),
                    StrPiece::Lit(_) => None,
                })
                .chain(*into)
                .collect(),
            Inst::ArrayGet { arr, .. } | Inst::ArraySlice { arr, .. } => {
                smallvec::SmallVec::from([*arr])
            }
            Inst::ArrayGetReg { arr, index, .. }
            | Inst::ArrayGetWord { arr, index, .. }
            | Inst::ArrayIndex { arr, index, .. } => smallvec::SmallVec::from([*arr, *index]),
            Inst::BytesIndex { bytes, index, .. } => smallvec::SmallVec::from([*bytes, *index]),
            Inst::ArrayWords { arr, .. } => smallvec::SmallVec::from([*arr]),
            Inst::ArrayNewWords { capacity, .. } => smallvec::SmallVec::from([*capacity]),
            Inst::ArrayPushWord { arr, src, .. } => smallvec::SmallVec::from([*arr, *src]),
            Inst::ArraySliceReg { arr, from, to, .. } => {
                smallvec::SmallVec::from([*arr, *from, *to])
            }
            Inst::ArrayPush { arr, src } => smallvec::SmallVec::from([*arr, *src]),
            Inst::HashGetSym { hash, .. } | Inst::HashRest { hash, .. } => {
                smallvec::SmallVec::from([*hash])
            }
        }
    }
}

impl Term {
    /// Replace the register the terminator reads.
    pub fn map_uses(&mut self, f: &mut dyn FnMut(Reg) -> Reg) {
        match self {
            Term::Branch { cond, .. } => *cond = f(*cond),
            Term::Return(r)
            | Term::Raise(r)
            | Term::BreakOut(r)
            | Term::ReturnOut(r)
            | Term::Resume(r) => *r = f(*r),
            Term::Jump(_) | Term::Unreachable => {}
        }
    }

    /// The register a terminator reads, if any.
    pub fn uses(&self) -> Option<Reg> {
        match self {
            Term::Branch { cond, .. } => Some(*cond),
            Term::Return(r)
            | Term::Raise(r)
            | Term::BreakOut(r)
            | Term::ReturnOut(r)
            | Term::Resume(r) => Some(*r),
            Term::Jump(_) | Term::Unreachable => None,
        }
    }
}

// ----- run-time metadata ------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum RtClassKind {
    Class,
    Module,
    Data,
    Enum,
    Variant,
    Main,
}

/// A field as the program declares it. `slot` is where it starts in the
/// object's physical fields; a `flat` field is a data value stored in
/// place (its data class's physical fields follow from `slot`).
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct RtIvar {
    pub name: String,
    pub ty: Option<String>,
    pub slot: u32,
    pub flat: Option<ClassId>,
    pub default: Option<FuncId>,
    /// The default's value when compiled code may place it in a new
    /// object without running `default` (#1000): where the rule for what
    /// a default may be evaluated at a construction holds (the lowering's
    /// `default_at_call`, the one a `data` construction uses, #940) and
    /// the value is a constant (`rtworld::literal_constant`: nil, a
    /// boolean, a number, a symbol). The rest of that rule's set (a
    /// string, an array or hash literal) is not shipped here: each
    /// construction must make a new value, which running `default` does;
    /// a value placed from here would be one constant shared by every
    /// object.
    #[serde(default)]
    pub literal: Option<Constant>,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct RtField {
    pub name: String,
    /// The default value's initializer (run with `self` = the new object).
    pub default: Option<FuncId>,
    /// The declared type's name (`None` for a type parameter).
    pub ty: Option<String>,
    /// The classes the declared type is made of, itself first, when it is
    /// a class type every node of which is a class, through unions and
    /// tuples (`Array[Int]`: `Array`, `Int`); empty when any node is not
    /// (a procedure at any depth, a class object, a type parameter),
    /// `rtworld::field_classes`. For `live::takeable_field` (#704):
    /// resolved ids, which a program cannot make name another class as it
    /// could a name.
    #[serde(default)]
    pub classes: Vec<ClassId>,
}

/// How an object stores a physical field: a value (two words), or,
/// for a field declared `Int`, `Float` or `Bool`, the machine word of
/// the number or boolean. What a word cannot hold (nil before the field
/// is assigned, a big integer) is marked in it and kept aside (see
/// `quarz_vm::value::Object`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum FieldKind {
    Value,
    Int,
    Float,
    Bool,
}

/// The size of a value in an object or a register (`quarz_vm` checks
/// it).
pub const VALUE_BYTES: u32 = 16;

impl FieldKind {
    pub fn of(ty: Option<&str>) -> FieldKind {
        match ty {
            Some("Int") => FieldKind::Int,
            Some("Float") => FieldKind::Float,
            Some("Bool") => FieldKind::Bool,
            _ => FieldKind::Value,
        }
    }

    pub fn bytes(self) -> u32 {
        match self {
            FieldKind::Value => VALUE_BYTES,
            _ => 8,
        }
    }
}

/// Where an object of a class keeps its physical fields, after its
/// header: each field's kind and byte offset, then, when some field is a
/// machine word, the word that points at what those words cannot hold.
/// The interpreter and compiled code agree through this one function; a
/// subclass's fields extend its superclass's, so they start the same.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldSlots {
    pub kinds: Vec<FieldKind>,
    pub offsets: Vec<u32>,
    /// The offset of the word for what is kept aside, if any.
    pub aside: Option<u32>,
    /// The bytes of it all.
    pub size: u32,
}

pub fn field_slots(fields: &[RtField]) -> FieldSlots {
    let kinds: Vec<FieldKind> = fields
        .iter()
        .map(|f| FieldKind::of(f.ty.as_deref()))
        .collect();
    let mut offsets = Vec::with_capacity(kinds.len());
    let mut size = 0;
    for k in &kinds {
        offsets.push(size);
        size += k.bytes();
    }
    let aside = kinds.iter().any(|k| *k != FieldKind::Value).then(|| {
        size += 8;
        size - 8
    });
    FieldSlots {
        kinds,
        offsets,
        aside,
        size,
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct RtClass {
    pub name: String,
    pub kind: RtClassKind,
    pub superclass: Option<ClassId>,
    /// The conditional extensions (`RtExtension::conditional`) that
    /// apply to the class, as indices into `RtWorld::extensions`, sorted:
    /// those whose target the walk that makes `ancestors` met at
    /// arguments where it took their bounds as met
    /// (`World::applied_conditional_extensions`, #1870). Only these
    /// extensions' own methods are `find_override`'s candidates for the
    /// class; an unconditional extension applies to every class below
    /// its target and has no entry.
    pub applied: Vec<u32>,
    /// Membership: every class and module the class's values are (its
    /// superclasses, its own includes, and every extension's include,
    /// scoped and conditional ones too: `World::runtime_ancestors`), in
    /// resolution order, starting with the class itself. For `is_a?`,
    /// conformance through a module type, and the walks that take the
    /// override table's pairs (`Interp::find_override`); never for a
    /// lookup by name, which `lookup` serves.
    pub ancestors: Vec<ClassId>,
    /// Dispatch by name: the classes and modules whose methods a lookup by
    /// name may find (`World::lookup_ancestors`): `ancestors` without the
    /// modules of scoped or conditional extensions, which override none
    /// of the class's or its ancestors' methods (docs/01 §7). For
    /// `deinitialize` (`deinitializer`); nothing else is looked up by
    /// name at run time (#1333).
    pub lookup: Vec<ClassId>,
    /// The physical fields, in layout order (inherited first): a data
    /// value held by value contributes its own physical fields.
    pub fields: Vec<RtField>,
    /// The declared fields, with where each lives.
    #[serde(default)]
    pub ivars: Vec<RtIvar>,
    /// The `initialize` this class is built with where a class method it
    /// inherits calls `new` passing what the first element's parameters
    /// take (`None`: nothing): the checker's choice among its overloads
    /// (`Output::inherited_inits`; `None`: none runs), for every such
    /// method (#536 step 6).
    pub inherited_inits: Vec<(Option<MethodId>, Option<MethodId>)>,
    /// For a `data` type or an enum variant, the body's `initialize` its
    /// `with` builds through (`World::with_initialize`; `None`: the
    /// generated one).
    pub with_init: Option<MethodId>,
    /// Methods declared by the class, by name (overloads in declaration
    /// order).
    #[serde(serialize_with = "sorted")]
    pub methods: HashMap<String, Vec<MethodId>>,
    /// `def self.` methods, by name.
    #[serde(serialize_with = "sorted")]
    pub singleton_methods: HashMap<String, Vec<MethodId>>,
    /// Class-side dispatch: the classes and modules whose `def self.`
    /// methods are this class's class methods, in lookup order (the class,
    /// the modules it brings itself, its superclass, the modules that one
    /// brings, ...), with the modules of the top-level unconditional
    /// extensions after the class's own (`World::class_dispatch_order`,
    /// `View::Lookup`, the instance side's lookup order; #681). The key set
    /// of `RtWorld::class_override_rows` reads it (`in_class_override_rows`).
    pub class_side: Vec<ClassId>,
    /// Whether this class's values are made by the runtime, not by `new`
    /// (`World::built_by_runtime`, #535).
    #[serde(default)]
    pub built_by_runtime: bool,
    /// Whether a cog's native code may raise it with a message alone
    /// (`World::raisable_by_native`, #677).
    #[serde(default)]
    pub raisable_by_native: bool,
    /// Nested classes by short name.
    #[serde(serialize_with = "sorted")]
    pub members: HashMap<String, ClassId>,
    pub variants: Vec<ClassId>,
    pub variant_of: Option<ClassId>,
    /// Instances compare and hash structurally (data, variants).
    pub structural: bool,
    /// The `==` and `hash` its instances are compared and hashed by as
    /// hash keys and set members, where they are the program's own and not
    /// the built-in ones (`World::key_methods`, #813).
    pub key_methods: (Option<MethodId>, Option<MethodId>),
    pub is_exception: bool,
    /// `abstract class`: never instantiated.
    #[serde(default)]
    pub is_abstract: bool,
    /// The class has type parameters (a generic class, module or `data`
    /// type, or a variant of a generic enum): its class value carries no
    /// type arguments, so `Type#cast?` cannot check a value against it
    /// (`World::class_takes_type_args`, #944).
    #[serde(default)]
    pub generic: bool,
    /// Every value of the class is an object (`World::instances_are_objects`).
    #[serde(default)]
    pub objects: bool,
    pub file: u32,
    /// A library cog's root module: the cog's `[cog] name` and `version`,
    /// what `Cog#name` and `Cog#version` give.
    #[serde(default)]
    pub cog: Option<(String, String)>,
}

impl RtClass {
    pub fn short_name(&self) -> &str {
        self.name.rsplit("::").next().unwrap_or(&self.name)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum RtParamKind {
    Positional,
    Rest,
    KeywordOnly,
    KeywordRest,
    Block,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct RtParam {
    pub name: String,
    pub kind: RtParamKind,
    pub has_default: bool,
    /// The parameter's machine kind: `Int`, `Float`, `Bool` or `Nil` where
    /// it is declared of that built-in class (`rtworld::rt_kind`, which
    /// lists the readers), `None` otherwise. Read as a kind only
    /// (`verify`, `live`, the AOT's `unbox`, the inliner's
    /// `scalar_param`); no signature is compared at
    /// run time (#536 step 5).
    pub ty: Option<String>,
    /// A native's default when it is a literal: a call that names a later
    /// parameter by keyword passes it in its place (`Time.utc(2024, hour:
    /// 5)`), the native reading its arguments by position.
    #[serde(default)]
    pub default: Option<Constant>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum RtSynth {
    None,
    FieldGet(u32),
    FieldSet(u32),
    DataInit,
    DataWith,
    DataToH,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct RtMethod {
    /// The positional shape (`RtMethod::shape_of`): two methods of one
    /// shape other than `NO_SHAPE` take the same positional arguments and
    /// block, nothing else, so a call laid out for one can run the other's
    /// body as is (#561).
    #[serde(default = "no_shape")]
    pub shape: u32,
    pub name: String,
    pub owner: ClassId,
    pub singleton: bool,
    pub params: Vec<RtParam>,
    pub has_block: bool,
    pub func: Option<FuncId>,
    /// `Type#name` / `Type.name` for natives.
    pub native_key: Option<String>,
    pub synth: RtSynth,
    pub is_abstract: bool,
    pub is_extension: bool,
    /// Another method of the owner has the same name.
    pub overloaded: bool,
    /// Something may run in this method's place at run time, so a call of
    /// it dispatches on the receiver: a method the override table says
    /// another overrides, one an include pair replaces, a module's class
    /// method an extension's witness replaces (`World::overridden_methods`,
    /// #715), or an abstract method. Never an extension's method, which is
    /// bound statically (docs/01 §7). #536 step 4 reads it through one
    /// dispatch predicate.
    pub overridden: bool,
    pub fast_op: Option<FastOp>,
    pub file: u32,
    /// The declared result's class as `Meta::MethodSig#result` shows it
    /// (`rtworld::erase`): what `Meta::MethodRef#result` gives (#1011).
    #[serde(default)]
    pub result: ClassId,
    /// The declared return type's name, when known.
    #[serde(default)]
    pub ret: Option<String>,
    /// The override table's entry (`World::overrides`, the one pairing
    /// rule `World::replaces`, #536): every method of an ancestor (or of an
    /// extension of one) this one replaces at run time, and for a class
    /// method the `Type` methods it replaces on its class object. The
    /// single source every reader takes (the interpreter's dispatch,
    /// devirtualization, the checker); with `RtWorld::include_overrides`
    /// for a module's method in a class including it (and, on the class
    /// side, `RtWorld::class_override_rows`).
    #[serde(default)]
    pub overrides: Vec<MethodId>,
    /// For a native: the classes in its result and block types, whose
    /// instances (or those of their descendants) it may make and hand
    /// out (see `shake`).
    #[serde(default)]
    pub makes: Vec<ClassId>,
    /// A method `def_method` generated with `keywords:` (docs/14 §5):
    /// its body takes one argument, the hash of the keywords a call
    /// passed (`Interp::bind_params`), not its parameters one by one.
    #[serde(default)]
    pub keyword_hash: bool,
    /// For a native, the run-time test of its declared result
    /// (`testable::rt_type`: the class alone), which the interpreter
    /// checks what the native returns against under `QUARZ_VERIFY`
    /// (`Interp::check_native_result`, #1187). Approximations, each
    /// accepting more than the declared type: a generic class's
    /// elements are not tested, a type parameter admits anything,
    /// `Self` is the owner (anything, for a module's or `Object`'s), a
    /// class value any class value, a tuple its arity, a procedure any.
    /// `None` for a method that is not a native.
    #[serde(default)]
    pub result_test: Option<RtType>,
    /// For a native whose function serves other overloads of its name
    /// too (it finds its overload from the arguments, which no entry
    /// knows): the union of their `result_test`s, which its results are
    /// checked against: an approximation that accepts more.
    #[serde(default)]
    pub result_union: Option<RtType>,
    /// For a native of one overload whose declared result is `Self` or a
    /// union with `Self` (#1190): the test of the result's other members
    /// (`Nothing` when there are none). An entry that has the receiver
    /// checks the result against it, and `Self` as the receiver's class
    /// (the class a class-side native's receiver is), exactly; the
    /// owner-based `result_test` stays for what has no receiver.
    #[serde(default)]
    pub result_self: Option<RtType>,
    /// For a cog's native (#677): its cog, an index into
    /// `RtWorld::native_cogs`, whose module's entry of `native_key` it
    /// runs. Never bound to a standard native.
    #[serde(default)]
    pub ext: Option<u32>,
    /// Whether every parameter is positional (no keyword-only one, no
    /// splat): a call passing exactly its parameters positionally binds
    /// them as they are (`native_ext`'s binder, #1203). The block is not
    /// among `params` (`has_block`), so a method taking one is as
    /// positional as its other parameters make it.
    #[serde(default)]
    pub positional_only: bool,
}

/// The shape of a method with a parameter other than a positional one.
pub const NO_SHAPE: u32 = u32::MAX;

fn no_shape() -> u32 {
    NO_SHAPE
}

/// How a call resolved to a method finds what runs (#536 step 4,
/// `RtMethod::dispatch`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Dispatch {
    /// Nothing may run in its place: the method itself.
    Static,
    /// An instance method something may replace: resolved on the
    /// receiver's class (a virtual slot).
    Virtual,
    /// A class method something may replace: resolved on the class object
    /// it is called on.
    ClassSide,
}

impl RtMethod {
    /// How a call resolved to this method finds what runs (#536 step 4):
    /// the one predicate every site reads, from `overridden` (the
    /// override table's, `World::overridden_methods`, and abstract
    /// methods) and the side. An extension's method is never `overridden`
    /// (`rtworld::fill` asserts it), so it is `Static`. Whether a static
    /// target has a body to call directly (`native_key`, `synth`, `func`)
    /// is the call site's question, not this one's.
    pub fn dispatch(&self) -> Dispatch {
        debug_assert!(!(self.overridden && self.is_extension), "{}", self.name);
        match (self.overridden, self.singleton) {
            (false, _) => Dispatch::Static,
            (true, false) => Dispatch::Virtual,
            (true, true) => Dispatch::ClassSide,
        }
    }

    /// A method's positional shape: its number of parameters and whether
    /// it takes a block, when every parameter is positional; `NO_SHAPE`
    /// otherwise (a rest, keywords).
    pub fn shape_of(params: &[RtParam], has_block: bool) -> u32 {
        if params.iter().all(|p| p.kind == RtParamKind::Positional) && params.len() < (1 << 30) {
            ((params.len() as u32) << 1) | u32::from(has_block)
        } else {
            NO_SHAPE
        }
    }

    /// Whether this method's body can run a call laid out for `other`'s:
    /// the same shape, positional only (`shape_of`).
    pub fn same_shape(&self, other: &RtMethod) -> bool {
        self.shape != NO_SHAPE && self.shape == other.shape
    }

    /// The parameters given by position (and `*rest`), in order.
    pub fn positional_params(&self) -> impl Iterator<Item = &RtParam> {
        self.params
            .iter()
            .filter(|p| matches!(p.kind, RtParamKind::Positional | RtParamKind::Rest))
    }

    pub fn positional_arity(&self) -> (usize, usize) {
        let mut min = 0;
        let mut max = 0;
        for p in &self.params {
            match p.kind {
                RtParamKind::Positional => {
                    max += 1;
                    if !p.has_default {
                        min += 1;
                    }
                }
                RtParamKind::Rest => max = usize::MAX,
                _ => {}
            }
        }
        (min, max)
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct RtConst {
    pub name: String,
    pub owner: Option<ClassId>,
    pub init: Option<FuncId>,
    pub file: u32,
}

/// Methods added to a class by an extension (always-active ones first).
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct RtExtension {
    pub target: ClassId,
    /// The extension's module, when it has one (`Meta::MethodRef#extension`).
    #[serde(default)]
    pub module: Option<ClassId>,
    #[serde(serialize_with = "sorted")]
    pub methods: HashMap<String, Vec<MethodId>>,
    /// Active everywhere (the prelude's): its methods take part in
    /// dispatch by name. Any other applies only where it is visible (by
    /// `using`, or a top-level one in its program or cog), which the
    /// checker resolves statically.
    pub always_active: bool,
    /// The modules the extension makes its target conform to: their
    /// methods dispatch to the extension's wherever the value goes, for
    /// a class the extension applies to (`RtWorld::extension_applies`).
    pub includes: Vec<ClassId>,
    /// Whether a type parameter of the extension has a bound
    /// (`extension Box[T <: Int]`): it applies only to the classes whose
    /// `RtClass::applied` lists it.
    pub conditional: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct RtBuiltin {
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
    pub class_: ClassId,
    /// `Cog`: the class of a cog's root module as a value (docs/10 §6).
    #[serde(default)]
    pub cog: ClassId,
    pub task: ClassId,
    pub channel: ClassId,
    pub atom: ClassId,
    pub scope: ClassId,
    pub duration: ClassId,
    pub bytes: ClassId,
    pub time: ClassId,
    pub array_builder: ClassId,
    pub hash_builder: ClassId,
    pub string_builder: ClassId,
    pub set_builder: ClassId,
    pub bytes_builder: ClassId,
    pub match_data: ClassId,
    pub bytes_match_data: ClassId,
    pub standard_error: ClassId,
    /// `Comparable` and `Enumerable`, whose requirements the gated sends
    /// dispatch (`Interp::send_requirement`, #599).
    #[serde(default)]
    pub comparable: ClassId,
    #[serde(default)]
    pub enumerable: ClassId,
}

/// A cog that brings native code (`RtWorld::native_cogs`, #677).
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct RtNativeCog {
    pub name: String,
    /// Its `native def`s: the method and its key (`Owner#name`).
    pub methods: Vec<(MethodId, String)>,
    /// Its `native class`es (ABI 1.1): the class, its full name, and
    /// whether it is declared `Shareable` (checked against the module's
    /// class list both ways).
    #[serde(default)]
    pub classes: Vec<(ClassId, String, bool)>,
}

#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct RtWorld {
    /// Whether the natives' `RtMethod::result_test`s are shipped (#1187):
    /// always by the lowering; a compiled program keeps them only when
    /// built by a `quarz` that checks the facts (`quarz_vm::verify`), as
    /// its other checks, and is not checked otherwise.
    #[serde(default)]
    pub native_results: bool,
    /// The cogs that bring native code (#677): what `RtMethod::ext`
    /// indexes. Each has its name and its declared natives (method and
    /// key), shipped by the lowering before `shake` (which keeps method
    /// ids), so that the runtime checks the cog's module against every
    /// declaration and binds each method to its entry without scanning
    /// `methods` (which a built program decodes lazily).
    #[serde(default)]
    pub native_cogs: Vec<RtNativeCog>,
    pub classes: Vec<RtClass>,
    #[serde(with = "dropped")]
    pub methods: Vec<RtMethod>,
    pub consts: Vec<RtConst>,
    pub extensions: Vec<RtExtension>,
    /// The checker's witness record (`World::witness_record`, #536 step
    /// 3): (class, abstract module method, its witness), the witness as
    /// recorded, before its resolution for the receiver. Sorted. Every
    /// abstract key of `override_rows` reads it (`build_witness_rows`); a
    /// key it lacks is an internal error.
    #[serde(default)]
    pub witness_record: Vec<(ClassId, MethodId, Option<MethodId>)>,
    /// In a compile-time round only (`rtworld::fill`): the classes whose
    /// conformance waits for their `static` statements
    /// (`World::conformance_deferred`, docs/14 §5), which may still lack
    /// an implementation a statement is to generate (#801). An abstract
    /// method reached on one is an error at the statement, not a violated
    /// fact. Empty in a program's final tables.
    #[serde(default)]
    pub deferred_conformance: Vec<ClassId>,
    /// (class, module method, what runs): for an abstract method, the
    /// record's witness resolved for the class (`witness_record`); for one
    /// with a body, `find_override`; for every key `in_witness_rows`
    /// admits, the method itself when nothing replaces it
    /// (`build_witness_rows`). Sorted. The runtime reads it for those
    /// keys; a key without a row is an internal error.
    #[serde(default)]
    pub override_rows: Vec<(ClassId, MethodId, MethodId)>,
    /// (class, abstract module method, its witness for a call by name):
    /// the record's witness for every abstract key of `override_rows`, as
    /// `override_rows` resolves it. Sorted.
    #[serde(default)]
    pub witness_rows: Vec<(ClassId, MethodId, Option<MethodId>)>,
    /// (class object, method, what a call of the method on it runs):
    /// `World::class_method_target` for every key `in_class_override_rows`
    /// admits, the method itself when nothing replaces it. Built by the
    /// lowering (`quarz_lower::rtworld`), never from this world's tables,
    /// and only filtered by `shake` (#681's option (a)). Sorted. The
    /// runtime reads it for those keys (`Interp::class_method_override`,
    /// `class_side_override`); a key without a row is an internal error.
    #[serde(default)]
    pub class_override_rows: Vec<(ClassId, MethodId, MethodId)>,
    /// (class, overridden, overriding): the class-relative part of the
    /// override table (`World::include_overrides`, #536): a method of a
    /// module the class includes over a later ancestor's (its superclass's
    /// or an earlier-included module's), and an abstract one of such a
    /// module with what implements it later.
    #[serde(default)]
    pub include_overrides: Vec<(ClassId, MethodId, MethodId)>,
    /// The ids of `STD_METHOD_IDS`, in its order (#1333): `None` for an
    /// entry of a std module the program does not load.
    #[serde(default)]
    pub std_method_ids: Vec<Option<MethodId>>,
    /// The ids of `JSON_STD_CLASSES`, in its order: `None` for a class of
    /// a std module the program does not load.
    #[serde(default)]
    pub json_native_classes: Vec<Option<ClassId>>,
    /// The classes whose objects `JSON.generate` writes by their
    /// `to_json` (`quarz_types::World::json_serializable_classes`,
    /// #1333), sorted: the conformance to `JSON::Serializable` a run-time
    /// test answers exactly.
    #[serde(default)]
    pub json_serializable: Vec<ClassId>,
    /// (class, a class or module its `Comparable[T]`'s `T` is, exact; a
    /// row per one, a union's members each):
    /// `quarz_types::World::compares_with`, sorted (#1413). A range test
    /// reads it before it sends a `<=>` of the program to a value: a value
    /// that is not of the entry's class is not covered. A class whose
    /// `<=>` would be sent without an entry is an internal error. The test
    /// sees the class only, so a value of an inexact row (one whose type
    /// `World::compares_exactly` says a class test cannot tell, or a type
    /// parameter's bound) may be another instantiation: the test raises a
    /// `TypeError` for it (#1601). The rows decide alone: no test skips
    /// them.
    #[serde(default)]
    pub compares_with: Vec<(ClassId, ClassId, bool)>,
    /// Top-level classes and modules by name.
    #[serde(serialize_with = "sorted")]
    pub top: HashMap<String, ClassId>,
    pub builtin: RtBuiltin,
    /// Display names by file index (0 = the prelude).
    pub file_names: Vec<String>,
    /// Each file's main pseudo-class (its top-level object's class), by
    /// file index.
    #[serde(default)]
    pub file_mains: Vec<Option<ClassId>>,
    /// The symbols of the program (`quarz_lower::rtworld::declared_symbols`,
    /// #1129): the symbol literals its files and the libraries they require
    /// write, and its methods' and fields' names. What `JSON.decode` turns
    /// a string into a `Symbol` for; another string is a decode error, so
    /// a peer's text never grows the symbol table. Never filtered by
    /// `shake`: the VM and a compiled program read the same list. Packed
    /// (`RtSymbols`): a compiled program decodes it at start-up, as one
    /// text rather than a string per name.
    #[serde(default)]
    pub symbols: RtSymbols,
}

/// A list of names packed as one text and where each ends
/// (`RtWorld::symbols`), extend-only.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct RtSymbols {
    text: String,
    ends: Vec<u32>,
}

impl RtSymbols {
    /// The number of names.
    pub fn len(&self) -> usize {
        self.ends.len()
    }

    pub fn is_empty(&self) -> bool {
        self.ends.is_empty()
    }

    /// Adds `name` at the end.
    pub fn push(&mut self, name: &str) {
        self.text.push_str(name);
        self.ends.push(self.text.len() as u32);
    }

    /// The names, in order.
    pub fn iter(&self) -> impl Iterator<Item = &str> + '_ {
        let mut start = 0usize;
        self.ends.iter().map(move |&end| {
            let s = &self.text[start..end as usize];
            start = end as usize;
            s
        })
    }
}

/// What `may_dispatch_to` reads of a program's classes and methods, so
/// that one function answers for the lowering's static rounds (over
/// `quarz_types::World`) and the compile-time runner (over `RtWorld`).
pub trait DispatchView {
    fn method_name(&self, m: MethodId) -> &str;
    fn method_owner(&self, m: MethodId) -> ClassId;
    fn method_singleton(&self, m: MethodId) -> bool;
    fn method_abstract(&self, m: MethodId) -> bool;
    fn class_is_module(&self, c: ClassId) -> bool;
    /// Membership at run time (`RtWorld::class_is_a`,
    /// `World::class_is_a_at_run_time`).
    fn class_is_a_at_run_time(&self, sub: ClassId, sup: ClassId) -> bool;
    fn class_count(&self) -> usize;
    fn object_class(&self) -> ClassId;
    /// `Type` (`Builtin::class_`).
    fn type_class(&self) -> ClassId;
    /// A file's `Main` class, whose methods are the file's functions:
    /// it has no instances, so no receiver's lookup finds them.
    fn class_is_main(&self, c: ClassId) -> bool;
    /// Whether an extension includes `module`, or a module that includes
    /// it: its target's classes are then `module`s at run time, which
    /// `class_is_a_at_run_time` may not show (`RtWorld`'s does not).
    fn extension_brings(&self, module: ClassId) -> bool;
    /// Whether the override table pairs `o` with `m` (`o` overrides `m`:
    /// `RtMethod::overrides`, `World::overrides`).
    fn table_overrides(&self, o: MethodId, m: MethodId) -> bool;
}

/// Whether a call resolved to `m` may run `o`, a method of its name, as a
/// receiver's lookup may find it: what a static round must walk past a
/// call (the lowering's walk of what a statement reaches, the runner's
/// `bad_reach`).
/// - For a module's method `M#f` (#1269): an instance method of a class
///   or module that some class is both an `M` and an instance of (an
///   including class's own, its superclass's, a module beside `M`); a
///   class method only when `Type` is an `M` (class objects are then
///   `M`s, and a class's own `def self.f` answers); never a function. For
///   a module an extension brings, any method of the name but functions,
///   and so for a method of a module an extension brings (the
///   extension's targets are `M`s, or find that module's method, at run
///   time, which `RtWorld`'s ancestry may not show: #1270 makes it
///   exact). This relies on the
///   ancestry being fixed before the first `static` statement runs: no
///   statement adds an `include` or a class (`Meta::ClassDef`'s natives
///   add members only); one that did would need this widened.
/// - For `Object`'s: any method of the name but functions (every class is
///   an `Object`, and so is a class object).
/// - For `Type`'s (or a subclass's, `Meta::ClassDef`'s): a class method
///   the override table pairs with it (exactly what dispatch through a
///   class object reads: `Meta::ClassDef#type` is never a class's own
///   `def self.type`, #553), or a method of a class below it.
/// - For a class method: one of a class below it, or of a module a class
///   below it includes (for a module's, one beside it in an includer).
/// - For an abstract method: also an instance method of a class above its
///   owner, whose method may implement it.
/// - For another class's instance method: one of a class below it, or of
///   a module a class below it includes.
///
/// An approximation that only widens, never consulted for which method
/// runs (#536): by name and hierarchy, wider than the override table
/// (`World::overrides`, `RtMethod::overrides`), except for `Type`'s
/// methods, where it is the table's pairing. What would make the rest
/// exact is the table itself for every method, which a static round
/// cannot rely on for the members a statement generates, declared only
/// after it has run. One function: it replaced the lowering's
/// `is_override` and the runner's `may_dispatch_to`, two copies that
/// differed for `Type`'s methods (#536).
pub fn may_dispatch_to(w: &impl DispatchView, o: MethodId, m: MethodId) -> bool {
    if w.method_name(o) != w.method_name(m) {
        return false;
    }
    let owner = w.method_owner(m);
    let o_owner = w.method_owner(o);
    let o_singleton = w.method_singleton(o);
    let below_both = |a: ClassId, b: ClassId| {
        (0..w.class_count() as ClassId)
            .any(|c| w.class_is_a_at_run_time(c, a) && w.class_is_a_at_run_time(c, b))
    };
    if w.method_singleton(m) {
        if !o_singleton {
            return false;
        }
        if !w.class_is_module(o_owner) && !w.class_is_module(owner) {
            return w.class_is_a_at_run_time(o_owner, owner);
        }
        // (A module's class method: on a class that has both.)
        return below_both(owner, o_owner);
    }
    // An abstract method's implementation may come from above its owner
    // (a superclass's method of the name).
    if w.method_abstract(m) && !o_singleton && w.class_is_a_at_run_time(owner, o_owner) {
        return true;
    }
    // `Type`'s (or a subclass's, `Meta::ClassDef`'s), on class objects:
    // a class method (a module's included too) the override table pairs
    // with it.
    if w.class_is_a_at_run_time(owner, w.type_class()) {
        return (o_singleton && w.table_overrides(o, m))
            || w.class_is_a_at_run_time(o_owner, owner);
    }
    // A module's method or `Object`'s: what a receiver that is one may
    // find. Never a function (a `Main` class has no instances). A class
    // object is an `M` only when `Type` is (its own includes, or an
    // extension's): then a class's own `def self.` may answer. Every
    // class is an `Object`; for a module, the methods of a class (or a
    // module) some class is both an `M` and an instance of, an includer's
    // superclass's implementation among them. A module an extension
    // brings stays wide: the extension's target and its subclasses are
    // `M`s at run time, which `RtWorld`'s ancestry does not show (#1270).
    if w.class_is_module(owner) || owner == w.object_class() {
        if w.class_is_main(o_owner) {
            return false;
        }
        // (So does an implementation in a module an extension brings: a
        // class that is an `M` may find it through the extension's
        // include, which `RtWorld`'s ancestry may not show either.)
        if (w.class_is_module(owner) && w.extension_brings(owner))
            || (w.class_is_module(o_owner) && w.extension_brings(o_owner))
        {
            return true;
        }
        if o_singleton {
            return w.class_is_a_at_run_time(w.type_class(), owner);
        }
        return owner == w.object_class() || below_both(owner, o_owner);
    }
    if o_singleton {
        return false;
    }
    w.class_is_a_at_run_time(o_owner, owner)
        || (w.class_is_module(o_owner) && below_both(owner, o_owner))
}

impl DispatchView for RtWorld {
    fn method_name(&self, m: MethodId) -> &str {
        &self.methods[m as usize].name
    }
    fn method_owner(&self, m: MethodId) -> ClassId {
        self.methods[m as usize].owner
    }
    fn method_singleton(&self, m: MethodId) -> bool {
        self.methods[m as usize].singleton
    }
    fn method_abstract(&self, m: MethodId) -> bool {
        self.methods[m as usize].is_abstract
    }
    fn class_is_module(&self, c: ClassId) -> bool {
        self.classes[c as usize].kind == RtClassKind::Module
    }
    fn class_is_a_at_run_time(&self, sub: ClassId, sup: ClassId) -> bool {
        self.class_is_a(sub, sup)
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
        self.classes[c as usize].kind == RtClassKind::Main
    }
    fn extension_brings(&self, module: ClassId) -> bool {
        self.extensions
            .iter()
            .any(|e| e.includes.iter().any(|&i| self.class_is_a(i, module)))
    }
    fn table_overrides(&self, o: MethodId, m: MethodId) -> bool {
        self.methods[o as usize].overrides.contains(&m)
    }
}

/// The parameter a keyword argument named `name` binds: a positional or
/// keyword-only parameter of that name (docs/01 §9). The runtime's
/// binding (`Interp::bind_params`) and the AOT's layout of a keyword call
/// (`keyword_slots`, #941) both decide it here.
pub fn keyword_param(params: &[RtParam], name: &str) -> Option<usize> {
    params.iter().position(|p| {
        p.name == name && matches!(p.kind, RtParamKind::Positional | RtParamKind::KeywordOnly)
    })
}

/// The parameters a call's keyword arguments bind when the call can be
/// laid out at code generation (#941): `npos` positional arguments, then
/// one keyword per name in `names`, to a method whose parameters are
/// positional ones followed by keyword-only ones. Each name binds
/// `keyword_param`'s parameter, as `bind_params` binds it. `None` (the
/// call stays on the runtime's path) when a name binds nothing or a
/// parameter already given, when there are more positional arguments
/// than positional parameters, when the parameters have another kind,
/// or when a parameter without a default is left out: what the checker
/// refuses is never laid out with a nil in its place. Also `None` for a
/// method of more than 64 parameters: an activation's `provided` mask has
/// a bit for the first 64 only (`HasArg` takes a later one as given), so
/// one left out there could not be told from one given. The checker
/// refuses a default past the 64th (#1002), so such a method is legal
/// only without one; the guard stays, the simpler rule for this layout.
pub fn keyword_slots(params: &[RtParam], npos: usize, names: &[&str]) -> Option<Vec<usize>> {
    if params.len() > 64 {
        return None;
    }
    let positional = params
        .iter()
        .take_while(|p| p.kind == RtParamKind::Positional)
        .count();
    if npos > positional
        || params[positional..]
            .iter()
            .any(|p| p.kind != RtParamKind::KeywordOnly)
    {
        return None;
    }
    let mut given = vec![false; params.len()];
    given[..npos].fill(true);
    let mut out = Vec::with_capacity(names.len());
    for name in names {
        let i = keyword_param(params, name)?;
        if given[i] {
            return None;
        }
        given[i] = true;
        out.push(i);
    }
    if params
        .iter()
        .zip(&given)
        .any(|(p, given)| !given && !p.has_default)
    {
        return None;
    }
    Some(out)
}

/// The `deinitialize` instances of class `cid` run when released: by
/// name, along `lookup` (not the membership `ancestors`). The runtime
/// (`Interp::deinitializer`) and the AOT (a construction inline only for
/// a class without one, #939) both read it here.
pub fn deinitializer(classes: &[RtClass], cid: ClassId) -> Option<MethodId> {
    classes[cid as usize].lookup.iter().find_map(|a| {
        classes[*a as usize]
            .methods
            .get("deinitialize")
            .and_then(|ms| ms.first().copied())
    })
}

impl RtWorld {
    pub fn class(&self, id: ClassId) -> &RtClass {
        &self.classes[id as usize]
    }

    pub fn method(&self, id: MethodId) -> &RtMethod {
        &self.methods[id as usize]
    }

    /// Whether the methods of `ext` take part in the dispatch of a
    /// method declared by `owner` (`extension_dispatches_in`, the
    /// extension's fields as shipped).
    pub fn extension_dispatches(&self, ext: &RtExtension, owner: ClassId) -> bool {
        let t = RtTables {
            world: self,
            method: &|id| &self.methods[id as usize],
        };
        extension_dispatches_in(&t, ext.always_active, &ext.includes, owner)
    }

    /// Whether extension `ext` (an index into `extensions`) applies to
    /// class `cid`: an unconditional one always (`cid` is below its
    /// target wherever it is asked), a conditional one where the lowering
    /// listed it in `cid`'s `RtClass::applied` (#1870). Read, never
    /// recomputed.
    pub fn extension_applies(&self, ext: usize, cid: ClassId) -> bool {
        !self.extensions[ext].conditional
            || self.class(cid).applied.binary_search(&(ext as u32)).is_ok()
    }

    /// What a dynamic call of `mid` runs on a `Value::Object` receiver of
    /// class `cid`: the method itself on its owner's own instances; the
    /// row of `override_rows` for a key `in_witness_rows` admits (a
    /// module's method, its requirements' rows the witness record's; none
    /// there is an internal error); else `find_override` (an abstract
    /// class's requirement, a class's method), `mid` itself when nothing
    /// overrides it. The tail of `Interp::resolve_dynamic` for an object
    /// (its cache keeps the answer per class and slot), and what
    /// `quarz_lower::devirt` devirtualizes to, which tests the receiver
    /// with `Inst::ClassIs`, an object of exactly `cid`: class methods,
    /// extension methods, class objects and native values never reach it
    /// outside `resolve_dynamic`.
    pub fn dispatch_target<'m>(
        &self,
        method: &dyn Fn(MethodId) -> &'m RtMethod,
        cid: ClassId,
        mid: MethodId,
    ) -> MethodId {
        let m = method(mid);
        debug_assert!(
            !m.singleton && !m.is_extension,
            "internal error: `{}` is a class method or an extension's, which dispatch decides apart",
            m.name
        );
        if cid == m.owner {
            return mid;
        }
        if self.in_witness_rows(method, cid, mid) {
            self.override_row(cid, mid).unwrap_or_else(|| {
                panic!(
                    "internal error: no override row for `{}` on `{}`",
                    method(mid).name,
                    self.class(cid).name
                )
            })
        } else {
            self.find_override(method, cid, mid).unwrap_or(mid)
        }
    }

    /// A method of `cid` (or of an ancestor before the owner of `mid`)
    /// that overrides `mid` (`find_override_in` over the shipped tables,
    /// `RtTables`).
    pub fn find_override<'m>(
        &self,
        method: &dyn Fn(MethodId) -> &'m RtMethod,
        cid: ClassId,
        mid: MethodId,
    ) -> Option<MethodId> {
        find_override_in(
            &RtTables {
                world: self,
                method,
            },
            cid,
            mid,
        )
    }

    /// The classes and modules class `cid`'s `Comparable` compares with,
    /// each with whether it is exact (its rows of `compares_with`; none
    /// for a class without).
    pub fn compares_with(&self, cid: ClassId) -> impl Iterator<Item = (ClassId, bool)> + '_ {
        let from = self.compares_with.partition_point(|e| e.0 < cid);
        (self.compares_with[from..].iter())
            .take_while(move |e| e.0 == cid)
            .map(|e| (e.1, e.2))
    }

    /// Whether (class `cid`, method `mid`) is a key of `override_rows`
    /// (and, when `mid` is abstract, of `witness_rows`): `cid` a class
    /// whose values exist (not a module, not a file's top level), `mid`
    /// an instance method a module among `cid`'s ancestors declares. The
    /// one definition of the key set: the rows are built over it, and a
    /// lookup of a key in it finds a row or is an internal error.
    pub fn in_witness_rows<'m>(
        &self,
        method: &dyn Fn(MethodId) -> &'m RtMethod,
        cid: ClassId,
        mid: MethodId,
    ) -> bool {
        in_witness_rows_in(
            &RtTables {
                world: self,
                method,
            },
            cid,
            mid,
        )
    }

    /// Fill `override_rows` and `witness_rows` over every key
    /// `in_witness_rows` admits (the witness record's entry, or `find_override` for
    /// each), evaluated once; keep the rows of `class_override_rows` whose
    /// key `in_class_override_rows` still admits (the lowering builds them,
    /// `shake` drops methods). Called by `quarz_lower::rtworld::build` and
    /// at the end of `shake`, never by the runtime.
    pub fn build_witness_rows(&mut self) {
        self.build_witness_rows_from(0, Vec::new(), Vec::new());
    }

    /// `build_witness_rows` with the rows of the classes before `first`
    /// given (`rows`, `witnesses`: a snapshot of the prelude's, made by
    /// this same function, #551), the others made here.
    #[allow(clippy::type_complexity)]
    pub fn build_witness_rows_from(
        &mut self,
        first: ClassId,
        mut rows: Vec<(ClassId, MethodId, MethodId)>,
        mut witnesses: Vec<(ClassId, MethodId, Option<MethodId>)>,
    ) {
        for cid in first..self.classes.len() as ClassId {
            let (r, w) = self.witness_rows_of(cid);
            rows.extend(r);
            witnesses.extend(w);
        }
        let class_rows: Vec<(ClassId, MethodId, MethodId)> = {
            let method = |id: MethodId| &self.methods[id as usize];
            let owners = self.type_side_owners();
            self.class_override_rows
                .iter()
                .copied()
                .filter(|(c, m, _)| {
                    self.in_class_override_rows_with(&method, Some(&owners), *c, *m)
                })
                .collect()
        };
        rows.sort_unstable();
        rows.dedup();
        witnesses.sort_unstable();
        witnesses.dedup();
        self.override_rows = rows;
        self.witness_rows = witnesses;
        self.class_override_rows = class_rows;
    }

    /// The rows of `override_rows` and `witness_rows` whose class is `cid`
    /// (`build_witness_rows`' body for one class), unsorted: every key
    /// `in_witness_rows` admits among the methods of `cid`'s modules.
    #[allow(clippy::type_complexity)]
    pub fn witness_rows_of(
        &self,
        cid: ClassId,
    ) -> (
        Vec<(ClassId, MethodId, MethodId)>,
        Vec<(ClassId, MethodId, Option<MethodId>)>,
    ) {
        let mut rows: Vec<(ClassId, MethodId, MethodId)> = Vec::new();
        let mut witnesses: Vec<(ClassId, MethodId, Option<MethodId>)> = Vec::new();
        let method = |id: MethodId| &self.methods[id as usize];
        for anc in &self.class(cid).ancestors {
            let a = self.class(*anc);
            if a.kind != RtClassKind::Module {
                continue;
            }
            for &mid in a.methods.values().flatten() {
                if method(mid).owner != *anc || !self.in_witness_rows(&method, cid, mid) {
                    continue;
                }
                // (An abstract method: the record's witness, resolved for
                // the class, #536 step 3's S2; a key the record lacks is an
                // internal error.)
                if method(mid).is_abstract {
                    let w = self.recorded_witness(&method, cid, mid);
                    rows.push((cid, mid, w.unwrap_or(mid)));
                    witnesses.push((cid, mid, w));
                    continue;
                }
                let found = self.find_override(&method, cid, mid).unwrap_or(mid);
                rows.push((cid, mid, found));
            }
        }
        (rows, witnesses)
    }

    /// The witness of abstract method `abs` for class `cid` by the record
    /// (`witness_record`), resolved for `cid` as a call typed through its
    /// owner is: a class's or module's method by `find_override`, an
    /// extension's own method as is (#654's rule).
    pub fn recorded_witness<'m>(
        &self,
        method: &dyn Fn(MethodId) -> &'m RtMethod,
        cid: ClassId,
        abs: MethodId,
    ) -> Option<MethodId> {
        self.record_entry(method, cid, abs).map(|w| {
            if method(w).is_extension || method(w).is_abstract {
                w
            } else {
                self.find_override(method, cid, w).unwrap_or(w)
            }
        })
    }

    /// The record's entry (`witness_record`) for class `cid`'s abstract
    /// method `abs`, as recorded: what `recorded_witness` resolves. A key
    /// the record lacks is an internal error.
    pub fn record_entry<'m>(
        &self,
        method: &dyn Fn(MethodId) -> &'m RtMethod,
        cid: ClassId,
        abs: MethodId,
    ) -> Option<MethodId> {
        let Ok(i) = self
            .witness_record
            .binary_search_by_key(&(cid, abs), |(c, m, _)| (*c, *m))
        else {
            panic!(
                "internal error: the witness record has no entry for `{}`'s `{}`",
                self.class(cid).name,
                method(abs).name
            )
        };
        self.witness_record[i].2
    }

    /// The row of `override_rows` for (`cid`, `mid`).
    pub fn override_row(&self, cid: ClassId, mid: MethodId) -> Option<MethodId> {
        self.override_rows
            .binary_search_by_key(&(cid, mid), |(c, m, _)| (*c, *m))
            .ok()
            .map(|i| self.override_rows[i].2)
    }

    /// The row of `witness_rows` for (`cid`, `abs`): `None` when the key
    /// has no row, else the witness (or none).
    pub fn witness_row(&self, cid: ClassId, abs: MethodId) -> Option<Option<MethodId>> {
        self.witness_rows
            .binary_search_by_key(&(cid, abs), |(c, m, _)| (*c, *m))
            .ok()
            .map(|i| self.witness_rows[i].2)
    }

    /// Whether (class object `cid`, method `mid`) is a key of
    /// `class_override_rows`: the one definition of the key set. The rows
    /// are built over it (`quarz_lower::rtworld`), `shake` keeps the rows it
    /// still admits, and a lookup of a key in it finds a row or is an
    /// internal error. `cid` a class or a module (not a file's top level),
    /// and `mid`
    /// - a class method of `cid` or of an ancestor (`RtClass::ancestors`,
    ///   every conformance: a module an extension brings too), in its
    ///   owner's table; or
    /// - an instance method of `Type` or of an ancestor of a subclass of
    ///   it (`Type#name`, `Object#to_s`, ..., run on a class object), not an
    ///   extension's, whose name a class method on `cid`'s class side
    ///   (`RtClass::class_side`) has. One no class method there is named
    ///   like is outside the set: nothing on the class object can take its
    ///   place, so a call of it runs it, without a row.
    pub fn in_class_override_rows<'m>(
        &self,
        method: &dyn Fn(MethodId) -> &'m RtMethod,
        cid: ClassId,
        mid: MethodId,
    ) -> bool {
        self.in_class_override_rows_with(method, None, cid, mid)
    }

    /// `in_class_override_rows`, with `type_side_owners` computed once by
    /// a caller that asks for many keys (`None`: computed here when
    /// needed).
    pub fn in_class_override_rows_with<'m>(
        &self,
        method: &dyn Fn(MethodId) -> &'m RtMethod,
        type_side_owners: Option<&[ClassId]>,
        cid: ClassId,
        mid: MethodId,
    ) -> bool {
        let c = self.class(cid);
        let m = method(mid);
        if c.kind == RtClassKind::Main {
            return false;
        }
        if m.singleton {
            return (m.owner == cid || c.ancestors.contains(&m.owner))
                && self
                    .class(m.owner)
                    .singleton_methods
                    .get(&m.name)
                    .is_some_and(|ids| ids.contains(&mid));
        }
        // (The cheap tests first: the name on the class side, then the
        // owner among `Type`'s classes.)
        !m.is_extension
            && c.class_side
                .iter()
                .any(|k| self.class(*k).singleton_methods.contains_key(&m.name))
            && match type_side_owners {
                Some(owners) => owners.binary_search(&m.owner).is_ok(),
                None => self.type_side_owners().binary_search(&m.owner).is_ok(),
            }
    }

    /// The classes whose instance methods a class object answers: `Type`,
    /// its subclasses, and their ancestors, sorted (the instance branch of
    /// `in_class_override_rows`, and the candidates of the rows' builder).
    pub fn type_side_owners(&self) -> Vec<ClassId> {
        let class_ = self.builtin.class_;
        let mut out: Vec<ClassId> = Vec::new();
        for (t, k) in self.classes.iter().enumerate() {
            if t as ClassId == class_ || k.ancestors.contains(&class_) {
                out.push(t as ClassId);
                out.extend(k.ancestors.iter().copied());
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    /// Every witness row as a line (`kind class method answer`, by id),
    /// tagged with `stage`: what `QUARZ_WITNESS_NET=rows` prints where the
    /// rows are built and after `shake`, so that the two can be compared.
    pub fn witness_row_lines(&self, stage: &str) -> Vec<String> {
        let mut out = Vec::new();
        for (c, m, by) in &self.override_rows {
            out.push(format!("witness-rows {stage} override {c} {m} {by}"));
        }
        for (c, m, by) in &self.witness_rows {
            let by = by.map_or("-".to_string(), |b| b.to_string());
            out.push(format!("witness-rows {stage} witness {c} {m} {by}"));
        }
        for (c, m, by) in &self.class_override_rows {
            out.push(format!("witness-rows {stage} class {c} {m} {by}"));
        }
        out
    }

    /// The row of `class_override_rows` for (`cid`, `mid`).
    pub fn class_override_row(&self, cid: ClassId, mid: MethodId) -> Option<MethodId> {
        self.class_override_rows
            .binary_search_by_key(&(cid, mid), |(c, m, _)| (*c, *m))
            .ok()
            .map(|i| self.class_override_rows[i].2)
    }

    /// Membership at run time: whether a value of class `sub` is a `sup`
    /// (`RtClass::ancestors`, every conformance, an extension's too, #515,
    /// and nothing else). `is_a?`, `as`/`as?`, `case`/`in` class patterns,
    /// `rescue` and the typed checks (`QUARZ_VERIFY`, compiled code's "a
    /// value not of its static type") read it; never method lookup, which
    /// reads `RtClass::lookup` (#536 step 2).
    pub fn class_is_a(&self, sub: ClassId, sup: ClassId) -> bool {
        sub == sup
            || sup == self.builtin.object
            || self.classes[sub as usize].ancestors.contains(&sup)
    }

    pub fn is_exception_class(&self, id: ClassId) -> bool {
        self.classes[id as usize].is_exception
    }

    pub fn field_index(&self, id: ClassId, name: &str) -> Option<usize> {
        self.classes[id as usize]
            .fields
            .iter()
            .position(|f| f.name == name)
    }

    /// A class by qualified name (`Task::Cancelled`).
    pub fn class_by_name(&self, name: &str) -> Option<ClassId> {
        let mut cur: Option<ClassId> = None;
        for part in name.split("::") {
            cur = Some(match cur {
                Some(c) => *self.classes[c as usize].members.get(part)?,
                None => *self.top.get(part)?,
            });
        }
        cur
    }
}

/// Serialize a module for embedding in a compiled executable.
/// What `shake::shake` dropped is an empty record: it is written as a
/// single byte and read back as the empty record.
pub trait Droppable: Sized {
    fn is_dropped(&self) -> bool;
    fn dropped() -> Self;
}

impl Droppable for RtMethod {
    fn is_dropped(&self) -> bool {
        self.name.is_empty()
    }

    fn dropped() -> Self {
        RtMethod {
            shape: NO_SHAPE,
            name: String::new(),
            owner: 0,
            singleton: false,
            params: Vec::new(),
            has_block: false,
            func: None,
            native_key: None,
            synth: RtSynth::None,
            is_abstract: false,
            is_extension: false,
            overloaded: false,
            overridden: false,
            fast_op: None,
            file: 0,
            result: 0,
            ret: None,
            overrides: Vec::new(),
            makes: Vec::new(),
            keyword_hash: false,
            result_test: None,
            result_union: None,
            result_self: None,
            ext: None,
            positional_only: false,
        }
    }
}

impl Droppable for Function {
    fn is_dropped(&self) -> bool {
        self.name.is_empty()
    }

    fn dropped() -> Self {
        shake::empty_function(String::new(), FuncKind::TopLevel, 0, 0)
    }
}

impl Droppable for FuncInfo {
    fn is_dropped(&self) -> bool {
        self.name.is_empty()
    }

    fn dropped() -> Self {
        // As `shake::empty_function`'s, without building a body.
        FuncInfo {
            name: String::new(),
            kind: FuncKind::TopLevel,
            file: 0,
            nregs: 1,
            frame_size: 0,
            param_kinds: Vec::new(),
            positional_only: true,
            kw_names: Vec::new(),
            arity: 0,
            consts: Vec::new(),
            inlined: Vec::new(),
            facts: FrameFacts::default(),
        }
    }
}

/// What a compiled program carries of its module: the functions without
/// their bodies (its machine code runs them), the methods apart.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Image {
    pub world: RtWorld,
    #[serde(with = "dropped")]
    pub functions: Vec<FuncInfo>,
    pub units: Vec<Unit>,
}

mod dropped {
    use super::Droppable;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    pub fn serialize<T: Serialize + Droppable, S: Serializer>(
        items: &[T],
        s: S,
    ) -> Result<S::Ok, S::Error> {
        let kept: Vec<Option<&T>> = items
            .iter()
            .map(|x| (!x.is_dropped()).then_some(x))
            .collect();
        kept.serialize(s)
    }

    pub fn deserialize<'de, T: Deserialize<'de> + Droppable, D: Deserializer<'de>>(
        d: D,
    ) -> Result<Vec<T>, D::Error> {
        let kept: Vec<Option<T>> = Vec::deserialize(d)?;
        Ok(kept
            .into_iter()
            .map(|x| x.unwrap_or_else(T::dropped))
            .collect())
    }
}

/// The encoding of a module embedded in a compiled program (read once at
/// its start-up).
fn bincode_config() -> impl bincode::config::Config {
    bincode::config::legacy()
}

pub fn encode(module: &Module) -> Vec<u8> {
    bincode::serde::encode_to_vec(module, bincode_config()).expect("serializing QIR")
}

pub fn encode_image(image: &Image) -> Vec<u8> {
    bincode::serde::encode_to_vec(image, bincode_config()).expect("serializing a program")
}

pub fn decode_image(bytes: &[u8]) -> Result<Image, String> {
    bincode::serde::decode_from_slice(bytes, bincode_config())
        .map(|(image, _)| image)
        .map_err(|e| e.to_string())
}

pub fn decode(bytes: &[u8]) -> Result<Module, String> {
    bincode::serde::decode_from_slice(bytes, bincode_config())
        .map(|(module, _)| module)
        .map_err(|e| e.to_string())
}

/// One method, encoded apart (a compiled program decodes each the first
/// time it is needed: see `quarz_vm::methods`).
pub fn encode_method(m: &RtMethod) -> Vec<u8> {
    bincode::serde::encode_to_vec(m, bincode_config()).expect("serializing a method")
}

pub fn decode_method(bytes: &[u8]) -> Result<RtMethod, String> {
    bincode::serde::decode_from_slice(bytes, bincode_config())
        .map(|(m, _)| m)
        .map_err(|e| e.to_string())
}

pub mod by_name;
pub mod dump;
pub mod live;
pub mod shake;

/// What dispatch's walk (`find_override_in`) reads of a world: the
/// tables `RtWorld` ships (`RtTables`), or the checker's `World` they
/// are filled from (`quarz_types::DispatchWorld`), so that the runtime
/// and the checker ask one walk (#1890).
pub trait DispatchTables {
    /// Class `c`'s row, the order dispatch walks (`RtClass::ancestors`).
    fn row(&self, c: ClassId) -> std::borrow::Cow<'_, [ClassId]>;
    /// Whether `c` is a file's top level (`RtClassKind::Main`).
    fn is_main(&self, c: ClassId) -> bool;
    /// Whether `c` is a module (`RtClassKind::Module`).
    fn is_module(&self, c: ClassId) -> bool;
    /// `c`'s own methods named `name` (`RtClass::methods`).
    fn methods_named(&self, c: ClassId, name: &str) -> &[MethodId];
    /// Method `m`'s name, owner, whether it is abstract and whether it
    /// is a class method.
    fn method_name(&self, m: MethodId) -> &str;
    fn method_owner(&self, m: MethodId) -> ClassId;
    fn method_is_abstract(&self, m: MethodId) -> bool;
    fn method_singleton(&self, m: MethodId) -> bool;
    /// Whether the override table pairs `by` with `mid`
    /// (`RtMethod::overrides`).
    fn overrides(&self, by: MethodId, mid: MethodId) -> bool;
    /// Whether an include pair puts `by` over `mid` for a class of `row`
    /// (`RtWorld::include_overrides`).
    fn include_paired(&self, row: &[ClassId], mid: MethodId, by: MethodId) -> bool;
    /// The extensions, in the shipped order (`RtWorld::extensions`), by
    /// index: target, active everywhere, the modules it includes, its
    /// methods named `name`.
    fn extension_count(&self) -> usize;
    fn extension_target(&self, e: usize) -> ClassId;
    fn extension_always_active(&self, e: usize) -> bool;
    fn extension_includes(&self, e: usize) -> std::borrow::Cow<'_, [ClassId]>;
    fn extension_methods_named(&self, e: usize, name: &str) -> &[MethodId];
    /// Whether extension `e` applies to class `c`: an unconditional one
    /// always, a conditional one where `RtClass::applied` lists it
    /// (`RtWorld::extension_applies`, #1870).
    fn extension_applies(&self, e: usize, c: ClassId) -> bool;
}

/// `RtWorld`'s tables for `find_override_in`, its methods read through
/// `method` (the interpreter's table, or the world's own).
pub struct RtTables<'a, 'm> {
    pub world: &'a RtWorld,
    pub method: &'a dyn Fn(MethodId) -> &'m RtMethod,
}

impl<'m> DispatchTables for RtTables<'_, 'm> {
    fn row(&self, c: ClassId) -> std::borrow::Cow<'_, [ClassId]> {
        std::borrow::Cow::Borrowed(&self.world.class(c).ancestors)
    }
    fn is_main(&self, c: ClassId) -> bool {
        self.world.class(c).kind == RtClassKind::Main
    }
    fn is_module(&self, c: ClassId) -> bool {
        self.world.class(c).kind == RtClassKind::Module
    }
    fn methods_named(&self, c: ClassId, name: &str) -> &[MethodId] {
        self.world
            .class(c)
            .methods
            .get(name)
            .map_or(&[], |v| v.as_slice())
    }
    fn method_name(&self, m: MethodId) -> &str {
        &(self.method)(m).name
    }
    fn method_owner(&self, m: MethodId) -> ClassId {
        (self.method)(m).owner
    }
    fn method_is_abstract(&self, m: MethodId) -> bool {
        (self.method)(m).is_abstract
    }
    fn method_singleton(&self, m: MethodId) -> bool {
        (self.method)(m).singleton
    }
    fn overrides(&self, by: MethodId, mid: MethodId) -> bool {
        (self.method)(by).overrides.contains(&mid)
    }
    fn include_paired(&self, row: &[ClassId], mid: MethodId, by: MethodId) -> bool {
        self.world
            .include_overrides
            .iter()
            .any(|(k, o, b)| *o == mid && *b == by && row.contains(k))
    }
    fn extension_count(&self) -> usize {
        self.world.extensions.len()
    }
    fn extension_target(&self, e: usize) -> ClassId {
        self.world.extensions[e].target
    }
    fn extension_always_active(&self, e: usize) -> bool {
        self.world.extensions[e].always_active
    }
    fn extension_includes(&self, e: usize) -> std::borrow::Cow<'_, [ClassId]> {
        std::borrow::Cow::Borrowed(&self.world.extensions[e].includes)
    }
    fn extension_methods_named(&self, e: usize, name: &str) -> &[MethodId] {
        self.world.extensions[e]
            .methods
            .get(name)
            .map_or(&[], |v| v.as_slice())
    }
    fn extension_applies(&self, e: usize, c: ClassId) -> bool {
        self.world.extension_applies(e, c)
    }
}

/// `RtWorld::in_witness_rows` over any tables: (class `cid`, method `mid`)
/// is a key of the witness rows, `cid` a class whose values exist (not a
/// module, not a file's top level), `mid` an instance method a module of
/// `cid`'s row declares. The split `dispatch_target` makes: such a key is
/// answered by the record's witness, any other by `find_override_in`.
/// The checker asks it over the `World` (`quarz_types::dispatch`), so the
/// split has one definition (#1890).
pub fn in_witness_rows_in<T: DispatchTables + ?Sized>(t: &T, cid: ClassId, mid: MethodId) -> bool {
    let owner = t.method_owner(mid);
    !t.is_module(cid)
        && !t.is_main(cid)
        && !t.method_singleton(mid)
        && t.is_module(owner)
        && t.row(cid).contains(&owner)
        && t.methods_named(owner, t.method_name(mid)).contains(&mid)
}

/// Whether the methods of an extension (active everywhere or not, the
/// modules it includes) take part in the dispatch of a method declared
/// by `owner`: always for an extension active everywhere, and for the
/// methods of a module the extension makes its target conform to (a
/// value typed as that module may have come from anywhere, so its
/// conformance must hold everywhere).
pub fn extension_dispatches_in<T: DispatchTables + ?Sized>(
    t: &T,
    always_active: bool,
    includes: &[ClassId],
    owner: ClassId,
) -> bool {
    always_active
        || includes
            .iter()
            .any(|m| *m == owner || t.row(*m).contains(&owner))
}

/// A method of `cid` (or of an ancestor before the owner of `mid`) that
/// overrides `mid`: same name, and the same signature when the name is
/// overloaded (the override table, `RtMethod::overrides`, and the include
/// pairs). For an abstract class's requirement on a dynamic call
/// (`Interp::override_for`), that is its implementation for the class,
/// which comes before it (#687); a module's requirement is the witness
/// rows' (#536 step 3). An extension's own methods are candidates at its
/// target only for a class the extension applies to (`extension_applies`,
/// #1870). The one walk: the runtime asks it of the shipped
/// tables (`RtWorld::find_override`), the checker of the world they are
/// filled from (#1890).
pub fn find_override_in<T: DispatchTables + ?Sized>(
    t: &T,
    cid: ClassId,
    mid: MethodId,
) -> Option<MethodId> {
    let name = t.method_name(mid);
    let owner = t.method_owner(mid);
    let is_abstract = t.method_is_abstract(mid);
    let singleton = t.method_singleton(mid);
    let row = t.row(cid);
    for &anc in row.iter() {
        // (An abstract method stands in for none: what overrides it
        // comes before it.)
        if anc == owner && !is_abstract {
            return None;
        }
        // A file's top-level `def`s are functions, not overrides of
        // `Object`'s methods (docs/01 §1).
        if t.is_main(anc) {
            continue;
        }
        let mut candidates: Vec<MethodId> = Vec::new();
        for e in 0..t.extension_count() {
            // (An extension's own methods are candidates only for a class
            // it applies to: not `AS < AG[String]` under `extension AG[T
            // <: Int]`, whose values the module the call is owned by may
            // reach another way, #1870.)
            if t.extension_target(e) == anc
                && t.extension_applies(e, cid)
                && extension_dispatches_in(
                    t,
                    t.extension_always_active(e),
                    &t.extension_includes(e),
                    owner,
                )
            {
                // (Of `mid`'s side: an extension keeps both sides'
                // methods in one table, #590.)
                candidates.extend(
                    t.extension_methods_named(e, name)
                        .iter()
                        .filter(|i| t.method_singleton(**i) == singleton),
                );
            }
        }
        candidates.extend(t.methods_named(anc, name));
        // (An abstract one stands in for none, the method's own too;
        // whether one replaces `mid` is the override table's answer
        // alone, #536.)
        candidates.retain(|c| !t.method_is_abstract(*c));
        if candidates.is_empty() {
            continue;
        }
        // A module's method over it where a class of the receiver's
        // includes the module (`World::include_overrides`).
        if let Some(o) = candidates.iter().find(|c| t.include_paired(&row, mid, **c)) {
            return Some(*o);
        }
        // What the override table says replaces it (`RtMethod::overrides`,
        // `World::overrides`): any other is an overload, so keep looking.
        if let Some(o) = candidates.iter().find(|c| t.overrides(**c, mid)) {
            return Some(*o);
        }
    }
    None
}
