//! Dropping what a program cannot run, before it is embedded in an
//! executable (a compiled program decodes its module at start-up, and
//! the prelude alone has a thousand methods).
//!
//! Reachability is by name for methods: a call resolved to a method may
//! dispatch to any method of that name in a subclass or an extension,
//! and the few names the runtime itself calls, such as `to_s` and
//! `each`, by their ids, count as reached. Quarz has no way to call a
//! method whose name is computed at run time, so a name that appears
//! nowhere reachable can never be looked up.
//!
//! A method found by name runs only on a value of its owner or of a
//! descendant, so it is kept only once such a class is live: one the
//! reachable code names (a class reference, a construction, a literal),
//! one a reachable native may make (the classes of its result and block
//! types, `RtMethod::makes`, with their descendants and variants), or
//! one the runtime makes by itself (the values of the literals,
//! exceptions). A method called as resolved is kept whatever its owner.
//! Ids stay as they are: a dropped function becomes an empty body (that
//! fails if it ever runs), a dropped method an empty record no table
//! refers to.

use std::collections::HashSet;

use crate::*;

/// Names the runtime calls by itself (interpolation, `p`, hashing,
/// sorting, iteration, ranges, JSON, exceptions, construction, the
/// enumerators natives build). A new call of the runtime's own (a call
/// by an id of `STD_METHOD_IDS`, a requirement's `send_requirement`)
/// must add its name here (and, for a native's, to `NATIVE_NAMES`).
pub const RUNTIME_NAMES: &[&str] = &[
    "to_s",
    "inspect",
    "==",
    "!=",
    "===",
    "<=>",
    "hash",
    "eql?",
    "each",
    // An `Enumerator` subclass's, which `each` and the enumerators over
    // it call.
    "next",
    "rewind",
    "succ",
    "to_json",
    "initialize",
    // Run when an object's last reference goes.
    "deinitialize",
    "message",
    "call",
    // Enumerators made by natives call these on their receiver.
    "each_with_index_pairs",
    "each_slice",
    "each_cons",
    "each_char",
    "times",
    "upto",
    "downto",
    "step",
    "+",
    "-",
    "*",
    "/",
    "%",
    "<",
    "<=",
    ">",
    ">=",
];

/// The names natives call methods of the values they are given by: what
/// `Interp::to_s`, `inspect`, `values_equal`, `compare` and the keys'
/// `==` and `hash` look up, what `Interp::send` is given in the natives,
/// and what they call by an id of `STD_METHOD_IDS` (an `Enumerable`'s
/// `each`, `next` and `rewind`, `JSON::Serializable#to_json`, and the
/// methods enumerators made by natives call on their receiver). A native that calls another name
/// must add it here (and to `RUNTIME_NAMES`).
pub const NATIVE_NAMES: &[&str] = &[
    "to_s",
    "inspect",
    "==",
    "hash",
    "<=>",
    "each",
    "next",
    "rewind",
    // A range of dates steps by `Date#succ` (#884).
    "succ",
    "to_json",
    "each_with_index_pairs",
    "each_slice",
    "each_cons",
    "each_char",
    "times",
    "upto",
    "downto",
    "step",
];

/// What a native not read key by key (`CALLS_ANY_CLASSES`, and a key no
/// arm decides) is taken to call by name: the names the interpreter's own
/// helpers send to any value (`Interp::to_s`, `inspect`, `values_equal`,
/// `compare`, the keys' `==` and `hash`, `natives::collect`'s `each`).
/// The other names of `NATIVE_NAMES` are sent from a few places only,
/// each attributed to the natives that reach it (#394, decided
/// 2026-11-22), all called by id since #1333: `to_json` (`JSON.generate`, `pretty_generate`), `next` and
/// `rewind` (the `Enumerator` natives, `natives/steps.rs`),
/// `succ` (a range of dates stepped: the `Range` natives, `Enumerable`'s
/// ordering ones and the `Enumerator` ones, `natives/collections.rs`'
/// `date_next`) and the methods enumerators are made for (the
/// `Enumerator` natives). quarz-vm's
/// `natives::a_rare_name_is_sent_only_from_its_places` refuses a send by
/// name of one of them anywhere else.
pub const COMMON_CALLS: &[&str] = &["to_s", "inspect", "==", "hash", "<=>", "each"];

/// What an enumerator's natives reach: the method it was made for, one of
/// the first nine, the only ones natives make enumerators of
/// (`natives::numeric::enumerator`, the one place that makes one), and
/// `Enumerator#next`/`#rewind` on a subclass of `Enumerator`, all called
/// by id (`crate::STD_METHOD_IDS`, #1333) and kept here by name with
/// their overrides (`tests::the_names_called_by_id_are_kept`); and, over
/// a range of dates, `Date#succ` and `#<=>`, by id too
/// (`collections::date_within`/`date_next`, which `natives/steps.rs`'
/// `start` and `step` reach).
const ENUMERATOR_CALLS: &[&str] = &[
    "each",
    "each_char",
    "each_cons",
    "each_slice",
    "each_with_index_pairs",
    "step",
    "times",
    "upto",
    "downto",
    "next",
    "rewind",
    "succ",
    "<=>",
];

/// What the native registered as `key`, called by the runtime by `name`,
/// may call by name in turn (#394): its own calls (`native_calls`, which
/// hold whatever name it was reached by), narrowed to the name's
/// (`calls_for`): a collection's native called as `==` compares and
/// hashes, it does not print. `calls_for`'s default arm narrows nothing,
/// so a native reached by another name calls what it is classified to.
pub fn calls_as(key: &str, name: &str) -> impl Iterator<Item = &'static str> {
    let own = native_calls(key);
    calls_for(name)
        .iter()
        .copied()
        .filter(move |n| own.contains(n))
}

/// What a native the runtime calls by `name` calls by name in turn (what
/// a run reaches, for the compile-time walks: the runner's `bad_reach`
/// and a static round's lowering): the printing ones each other's
/// (`Object#to_s` of an array is its elements' `inspect`), `==` and
/// `hash` each other's (a key's), `<=>` itself; for another name, no
/// narrowing: what the native is classified to call (`calls_as` takes
/// both).
pub fn calls_for(name: &str) -> &'static [&'static str] {
    match name {
        "to_s" | "inspect" | "<<" => &["to_s", "inspect"],
        "==" | "hash" => &["==", "hash"],
        "<=>" => &["<=>"],
        _ => NATIVE_NAMES,
    }
}

/// The names the native registered as `key` (`Class#name` or
/// `Class.name`) may call by name on the values it is given
/// (`Interp::to_s`, `inspect`, `values_equal`, `compare`, the keys' `==`
/// and `hash`, enumerators), as `native_calls_decided` decides it for
/// every registered native (#394): none for one whose values are built-in
/// or which calls nothing on them, its real names for one read to call
/// some, and the names any value may be sent by the interpreter's helpers
/// (`COMMON_CALLS`) for the classes not read key by key yet
/// (`CALLS_ANY_CLASSES`) and for a key no arm decides.
pub fn native_calls(key: &str) -> &'static [&'static str] {
    native_calls_decided(key).unwrap_or(COMMON_CALLS)
}

/// The natives that call no method by name on the values they are given
/// (#394): their arguments and receiver are built-in values, or the
/// native only stores, copies or compares them by identity, with no block.
/// By class, read in their natives' code (`quarz-vm/src/natives`):
/// - `Crypto`, its keys and ciphers, `Digest`'s (`crypto.rs`,
///   `digest.rs`, `Base64` there too): bytes, strings and numbers in,
///   bytes out;
/// - `Random` (`random.rs`): numbers and ranges of numbers; `Random#==`
///   compares two generators by identity;
/// - `Signal` (`signal.rs`): signal names and numbers;
/// - the TLS configuration and sockets (`tls.rs`, `tls_io.rs`): bytes,
///   strings, paths;
/// - `Cog`: what the class knows of its cog;
/// - `JS` and `JS::Value` (`js.rs`): built-in values converted by their
///   kind (`nil`, booleans, numbers, strings, bytes, a `JS::Value`'s
///   handle), and handles into JS; `JS.array` and `JS.object` read the
///   collection they are given the same way, element by element;
/// - `Bytes::Secret`: bytes; its `==` compares two secrets' contents;
/// - `Bytes::Builder`: bytes and strings appended as bytes;
/// - `Atom` (`natives/concurrency.rs`): it holds a value, gives it back,
///   compares it by identity (`Value::identical`), and `update` calls the
///   procedure it is given with it;
/// - `Proc`'s natives: its count (`arity`) and copies of its captured
///   frames (`__copy_captures`, `__snapshot`, `natives/concurrency.rs`);
/// - `Task::Local` (#1213, `natives/concurrency.rs`, `natives/fast.rs`):
///   `value` gives back the bound value or the key's default, cloned;
///   `with` calls only the block it is given; `==` compares two keys'
///   `@id`s (integers), never calling the other value's `==`;
///   `__next_id` takes no value. (`value` is both a generic native and a
///   by-reference twin of one `fast!` line, #1035: one key in two
///   registries.)
const CALLS_NONE_CLASSES: &[&str] = &[
    "Crypto",
    "Crypto::RSA",
    "Crypto::RSA::PrivateKey",
    "Crypto::RSA::PublicKey",
    "Crypto::AES::GCM",
    "Crypto::Argon2",
    "Digest::SHA256",
    "Digest::MD5",
    "Digest::HMAC",
    "Digest::PBKDF2",
    "Base64",
    "Random",
    "Signal",
    "TLS::ServerConfig",
    "TLS::Roots",
    "TLS::Testing",
    "TLSSocket",
    "Cog",
    "JS",
    "JS::Value",
    "Bytes::Secret",
    "Bytes::Builder",
    "Atom",
    "Proc",
    "Task::Local",
];

/// Single natives of that kind in classes that also have others (#394):
/// `Bytes::MatchData`'s readers (positions and bytes of a match, its
/// `to_s` the matched bytes, `inspect` its captures: `MatchData`'s own
/// functions, `md_*`), `Date.parse` and `Date.parse?` (a string in), `Proc#arity`
/// (the procedure's own count), `Exception`'s `==` and `hash` (by its
/// identity), `backtrace`, `cause` and `full_message` (its own fields,
/// `Interp::exception_message`), and `Meta`'s two markers of a static run.
pub const CALLS_NONE_KEYS: &[&str] = &[
    "Bytes::MatchData#[]",
    "Bytes::MatchData#begin",
    "Bytes::MatchData#end",
    "Bytes::MatchData#captures",
    "Bytes::MatchData#named_captures",
    "Bytes::MatchData#names",
    "Bytes::MatchData#pre_match",
    "Bytes::MatchData#post_match",
    "Bytes::MatchData#size",
    "Bytes::MatchData#to_a",
    "Bytes::MatchData#to_s",
    "Bytes::MatchData#values_at",
    "Bytes::MatchData#inspect",
    "Date.parse",
    "Date.parse?",
    "Exception#==",
    "Exception#hash",
    "Exception#backtrace",
    "Exception#cause",
    "Exception#full_message",
    "Meta.__static_enter",
    "Meta.__static_leave",
    // Natives that only call the procedure they are given (a block
    // parameter, `natives::block` or `Args::block`), with values of their
    // own (lines, names, received values, the atom's value) and nothing
    // done by name with what it returns: the walk reaches the block's
    // function on its own, by the `MakeBlock` that made it
    // (`reach_refs`, `Ref::Func`).
    "Channel#each",
    "Dir.each_child",
    "Dir.chdir",
    "IO#each_line",
    "File.each_line",
    "File.foreach",
    "File.open",
    "Kernel#loop",
    // (A file's offset moved, its buffers' only: `natives/io.rs`.)
    "IO#rewind",
    // (A string parsed: `natives/time.rs`' `time_parse`, `date_parse`.)
    "Kernel#Time",
    "Kernel#Date",
];

/// The natives taken to call the common names (`COMMON_CALLS`,
/// `native_calls`' default), by class, on purpose (#394): those not read
/// key by key yet, some of which print, compare or iterate a value they
/// are given (`IO`'s and `File`'s writers, `Kernel`'s conversions and
/// printing, `Comparable#clamp`, `JSON.parse`'s and `decode`'s builders,
/// the tasks and channels, which hold values and run blocks,
/// `Process`'s), and the sockets, which print a non-bytes payload
/// (`net::payload`). Their natives already read are listed above
/// (`CALLS_NONE_KEYS`) or in an arm of their own. A new native of these classes falls here; one of any
/// other class must be classified for the test
/// (`natives::every_native_calls_by_name_on_purpose` in quarz-vm).
pub const CALLS_ANY_CLASSES: &[&str] = &[
    "IO",
    "File",
    "Dir",
    "Kernel",
    "Task",
    "Task::Scope",
    "Channel",
    "Channel::Selector",
    "Process",
    "Process::Child",
    "Process::Output",
    "Comparable",
    "JSON",
    "Date",
    "Meta",
    "Socket",
    "TCPSocket",
    "TCPServer",
    "UDPSocket",
    "UNIXSocket",
    "UNIXServer",
];

/// `native_calls` when one of its arms decides `key` (a class's row, a
/// key's, or `CALLS_ANY_CLASSES`), `None` when only the default would:
/// every registered native is decided, which a test of quarz-vm checks.
pub fn native_calls_decided(key: &str) -> Option<&'static [&'static str]> {
    let (class, name) = key
        .split_once('#')
        .or_else(|| key.split_once('.'))
        .unwrap_or(("", key));
    if CALLS_NONE_KEYS.contains(&key) || CALLS_NONE_CLASSES.contains(&class) {
        return Some(&[]);
    }
    Some(match (class, name) {
        // (A string's `sub` and `gsub` with a block, and a builder's
        // `<<`, make strings of what they are given.)
        ("String", "sub" | "gsub" | "sub!" | "gsub!" | "%") | ("String::Builder", _) => {
            &["to_s", "inspect"]
        }
        (
            "Int" | "Float" | "Integer" | "Math" | "Duration" | "Time" | "Bytes" | "Regexp"
            | "MatchData" | "Symbol" | "Bool" | "Nil" | "String" | "Type",
            _,
        ) => &[],
        // (Compile-time natives: names and types, no values of a program's.)
        (c, _) if c.starts_with("Meta::") => &[],
        // An object's own: what it is for.
        // (`IO`'s print itself with `Interp::inspect`, `natives/io.rs`.)
        ("Object", "to_s" | "inspect") | ("Exception", "inspect") | ("IO", "to_s" | "inspect") => {
            &["to_s", "inspect"]
        }
        ("Object", "==" | "!=" | "hash") => &["==", "hash"],
        ("Object", _) => &[],
        // The in-place updates that look at no element (read in
        // `quarz-vm`'s `natives/collections.rs`, each `owned!` twin and
        // its ordinary native, errors included: they name a class, never
        // a value), and those that compare or hash elements or keys
        // (`values_equal`, the keys' `==` and `hash`) and print none. The
        // lowering reads these to keep a field updated in place only
        // where no program code runs meanwhile (#927).
        (
            "Array",
            "push" | "pop" | "shift" | "unshift" | "concat" | "+" | "set" | "compact" | "reverse",
        ) => &[],
        // (Each element's `Interp::to_s`, which prints a nested one with
        // `inspect`; `natives/collections.rs`'s `array_join`, #394.)
        ("Array", "join") => &["to_s", "inspect"],
        ("Array", "delete") | ("Hash", "put" | "delete") | ("Set", "add" | "delete") => {
            &["==", "hash"]
        }
        // (A range of dates steps by `Date#succ` and compares by `<=>`,
        // `collections::date_steps` and `date_next`, #884: `Range#each`,
        // `to_a`, `empty?`, `reverse_each`, and the others through
        // `range_to_vec`.)
        ("Range", _) => &["to_s", "inspect", "==", "hash", "<=>", "succ"],
        // A collection's elements are printed, compared, hashed and
        // ordered, not iterated by name (those taking a collection,
        // `Set#merge`, iterate a built-in one).
        ("Array" | "Hash" | "Set" | "Array::Builder" | "Hash::Builder" | "Set::Builder", _) => {
            &["to_s", "inspect", "==", "hash", "<=>"]
        }
        ("Kernel", "p" | "pp" | "puts" | "print" | "warn" | "format" | "sprintf") => {
            &["to_s", "inspect"]
        }
        // (Its receiver's `each`, by name, with a block of its own that
        // passes each element and its index to the one it was given:
        // `natives/enumerable.rs`, `i.send_requirement(r, i.req_each(),
        // "each", ..)`, #394.)
        ("Enumerable", "each_with_index_pairs") => &["each"],
        // (A value's `to_json` when it has one, else its `Interp::to_s`:
        // `natives/json.rs`' `generate`, #394.)
        ("JSON", "generate" | "pretty_generate") => &["to_json", "to_s", "inspect"],
        // (These make an enumerator, `natives::numeric::enumerator`,
        // calling nothing; the enumerator's natives drive it.)
        ("Enumerable", "to_enum" | "map" | "each_with_index" | "each_slice" | "each_cons") => &[],
        // (The elements through the receiver's `each`, `natives::collect`
        // (`send_requirement(recv, .., "each", ..)`), ordered by `<=>`
        // (`Interp::sort_compared`, `compare`) or by a comparator block
        // whose results are read as numbers (`block_ordering`), #394.)
        // (A range's elements are stepped there too, `range_to_vec`: a
        // range of dates by `succ`.)
        ("Enumerable", "sort" | "sort_pairs" | "min" | "max" | "minmax") => {
            &["each", "<=>", "succ"]
        }
        // (An enumerator drives the method it was made for on its
        // receiver, by id (`STD_METHOD_IDS`, #1333): one of
        // `ENUMERATOR_CALLS`' first nine, the only ones natives make
        // enumerators of, or an override of it, which this keeps by name.
        // `natives/collections.rs`' `enumerator_each`:
        // `interp.send_by_id(&e.recv, e.source, ..)`; `next`, `peek`,
        // `rewind` and `size` the same through `natives/steps.rs` and
        // `collect`, which also call `Enumerator#next` and `#rewind` by id
        // on a subclass of `Enumerator` (its overrides); `with_index` also
        // calls its block, #394.)
        ("Enumerator", "each" | "next" | "peek" | "rewind" | "size" | "with_index") => {
            ENUMERATOR_CALLS
        }
        // (Its receiver's `status` field, read by its slot, no call:
        // `natives/io.rs`, #1333.)
        ("Process::Output", "success?") => &[],
        (c, _) if CALLS_ANY_CLASSES.contains(&c) => COMMON_CALLS,
        _ => return None,
    })
}

struct Shake<'a> {
    module: &'a Module,
    by_name: HashMap<&'a str, Vec<MethodId>>,
    /// The methods each class owns (an extension's, its target's).
    by_owner: Vec<Vec<MethodId>>,
    /// The classes that list each one as their superclass or variant of.
    children: Vec<Vec<ClassId>>,
    funcs: Vec<bool>,
    methods: Vec<bool>,
    consts: Vec<bool>,
    names: HashSet<String>,
    /// Classes with possible instances (or class objects).
    live: Vec<bool>,
    /// Classes whose methods may run: the ancestors of the live ones (the
    /// modules they include, whose class methods they have, among them).
    active: Vec<bool>,
    work: Vec<FuncId>,
}

impl Shake<'_> {
    fn func(&mut self, f: FuncId) {
        if let Some(seen) = self.funcs.get_mut(f as usize) {
            if !*seen {
                *seen = true;
                self.work.push(f);
            }
        }
    }

    fn name(&mut self, name: &str) {
        if self.names.contains(name) {
            return;
        }
        self.names.insert(name.to_string());
        let mids = self.by_name.get(name).cloned().unwrap_or_default();
        for m in mids {
            let owner = self.module.world.methods[m as usize].owner;
            if self.active.get(owner as usize).copied().unwrap_or(true) {
                self.method(m);
            }
        }
    }

    /// Class `c` may have instances.
    fn class(&mut self, c: ClassId) {
        let Some(seen) = self.live.get_mut(c as usize) else {
            return;
        };
        if *seen {
            return;
        }
        *seen = true;
        let classes = &self.module.world.classes;
        let class = &classes[c as usize];
        // (The modules whose class methods it has are among them.)
        let mut act: Vec<ClassId> = class.ancestors.clone();
        act.push(c);
        // (And the owners of what its class-side calls run, the rows of
        // `class_override_rows` for it (`World::class_method_target`): the
        // witnesses of its conformances through extensions, or its
        // superclasses' (`N.d` for `M.d` when an extension includes `N`,
        // which may be no ancestor here, #504).)
        let witnesses: Vec<ClassId> = self
            .module
            .world
            .class_override_rows
            .iter()
            .filter(|(k, _, _)| *k == c)
            .map(|(_, _, by)| self.module.world.methods[*by as usize].owner)
            .collect();
        act.extend(witnesses);
        for a in act {
            self.activate(a);
        }
        let variants = class.variants.clone();
        for v in variants {
            self.class(v);
        }
    }

    /// Class `c` and its descendants may have instances.
    fn class_and_descendants(&mut self, c: ClassId) {
        let mut stack = vec![c];
        let mut seen = HashSet::new();
        while let Some(c) = stack.pop() {
            if !seen.insert(c) {
                continue;
            }
            self.class(c);
            if let Some(ch) = self.children.get(c as usize) {
                stack.extend(ch.iter().copied());
            }
        }
    }

    /// The methods of class `c` may run: those whose names are reached
    /// are kept.
    fn activate(&mut self, c: ClassId) {
        let Some(seen) = self.active.get_mut(c as usize) else {
            return;
        };
        if *seen {
            return;
        }
        *seen = true;
        let mids = self.by_owner[c as usize].clone();
        for m in mids {
            if self
                .names
                .contains(&self.module.world.methods[m as usize].name)
            {
                self.method(m);
            }
        }
    }

    fn method(&mut self, m: MethodId) {
        let Some(seen) = self.methods.get_mut(m as usize) else {
            return;
        };
        if *seen {
            return;
        }
        *seen = true;
        let method = &self.module.world.methods[m as usize];
        let (name, func) = (method.name.as_str(), method.func);
        // What a native hands out is of these classes, or of
        // descendants of theirs (but `Object`'s: every class is one).
        let object = self.module.world.builtin.object;
        for c in method.makes.clone() {
            if c == object {
                self.class(c);
            } else {
                self.class_and_descendants(c);
            }
        }
        self.name(name);
        if let Some(f) = func {
            self.func(f);
        }
    }

    fn constant(&mut self, c: ConstId) {
        if let Some(seen) = self.consts.get_mut(c as usize) {
            if !*seen {
                *seen = true;
                if let Some(f) = self.module.world.consts[c as usize].init {
                    self.func(f);
                }
            }
        }
    }

    fn scan(&mut self, fid: FuncId) {
        let f = &self.module.functions[fid as usize];
        refs(f, &mut |r| match r {
            Ref::Method(m) => self.method(m),
            Ref::Name(n) => self.name(n),
            Ref::Func(f) => self.func(f),
            Ref::Const(c) => self.constant(c),
            Ref::Class(c) => self.class(c),
            Ref::Regexp => self.class(self.module.world.builtin.regexp),
            Ref::Bytes => self.class(self.module.world.builtin.bytes),
            // (Only `reach_refs` gives these.)
            Ref::Runtime(n) => self.name(n),
            Ref::Exact { method: m, .. }
            | Ref::Bounded { method: m, .. }
            | Ref::ClassSide { method: m, .. } => self.method(m),
            Ref::Construct { class, init, .. } => {
                self.class(class);
                self.name("initialize");
                if let Some(m) = init {
                    self.method(m);
                }
            }
        });
    }
}

/// What a function refers to, for reachability (here and when the
/// lowering decides which prelude methods to lower).
pub enum Ref<'a> {
    /// A method called as resolved (one of that name in a subclass or an
    /// extension may run instead: its name counts too).
    Method(MethodId),
    /// A method name looked up at run time.
    Name(&'a str),
    Func(FuncId),
    Const(ConstId),
    /// A class named: its instances or its class object may exist.
    Class(ClassId),
    /// A regular expression made (`Regexp` instances exist).
    Regexp,
    /// A `Bytes` constant.
    Bytes,
    /// A method of an object's the runtime calls by this name for an
    /// instruction (an interpolation's `to_s`, a hash literal's `hash`):
    /// from `reach_refs` only.
    Runtime(&'static str),
    /// A method called as it is, never an override (`super`, a
    /// function): from `reach_refs` only. `on_self`: a `super` run on the
    /// `self` of the method it is written in (`Inst::Call::on_self`).
    Exact {
        method: MethodId,
        on_self: bool,
    },
    /// A method called as resolved on a receiver whose static type says
    /// it is an instance of one of `classes` or of a subclass
    /// (`Inst::Call::recv_classes`), or on the method's own `self`
    /// (`on_self`, `Inst::Call::on_self`), which a run may know a bound
    /// for: an override runs in its place only if such a receiver's
    /// lookup may find it, and its body runs with that receiver as
    /// `self` (docs/14 §7). From `reach_refs` only; `refs` gives
    /// `Method`, what is kept in a compiled program not being narrowed
    /// by it.
    Bounded {
        method: MethodId,
        classes: Option<&'a [ClassId]>,
        on_self: bool,
    },
    /// A method called as resolved on a class value whose static type
    /// says it is the class object of one of `classes` or of a subclass
    /// (of a class including it, for a module): `Type[C]`,
    /// `Inst::Call::recv_class_objects`. A run calls the method, or what
    /// such a class object runs in its place (a class method of its class
    /// side, `RtWorld::class_override_rows`), never an instance method
    /// of a program class (docs/14 §8, #1173). From `reach_refs` only;
    /// `refs` gives `Method`.
    ClassSide {
        method: MethodId,
        classes: &'a [ClassId],
    },
    /// `Class.new(...)` (`recv` false: an instance of `class` itself) or
    /// `new` on the receiver of a class method (`recv`: of `class` or a
    /// subclass), built with `init` when it is `class`'s (its own or an
    /// inherited `initialize`): from
    /// `reach_refs` only.
    Construct {
        class: ClassId,
        init: Option<MethodId>,
        recv: bool,
    },
}

/// Visit what `f` refers to.
pub fn refs<'a>(f: &'a Function, visit: &mut dyn FnMut(Ref<'a>)) {
    refs_in(f, false, visit)
}

/// What `f` refers to, for what a run of it may reach (the compile-time
/// checks of `static` code): as `refs`, but a `super` call and a
/// function's are `Ref::Exact`, a construction is `Ref::Construct`
/// (not every `initialize` by name), a symbol constant is no method's
/// name, and the runtime's calls by name for an instruction are
/// `Ref::Runtime`.
pub fn reach_refs<'a>(f: &'a Function, visit: &mut dyn FnMut(Ref<'a>)) {
    refs_in(f, true, visit)
}

fn refs_in<'a>(f: &'a Function, exact: bool, visit: &mut dyn FnMut(Ref<'a>)) {
    for c in &f.consts {
        match c {
            // A symbol is a method's name only where a call says so: the
            // instructions that call by name (`&:name` and `.:name`
            // without a method) carry their names
            // themselves, and no native calls a method a `Symbol` value
            // names (`Meta::Method#bind` in a generated body is replaced
            // by the call of its method; the runtime's own calls by name,
            // `RUNTIME_NAMES`, use names of its own). So what a run
            // reaches does not count a symbol value (`:count` as a hash
            // key or a tag); shake keeps the methods of every symbol's
            // name all the same.
            Constant::Symbol(_) if exact => {}
            Constant::Symbol(s) => visit(Ref::Name(s)),
            Constant::Regexp { .. } => visit(Ref::Regexp),
            // A `JSON.decode[T]` descriptor: the native builds values of
            // the `data` classes it names (`dC:...`), of `Date` (`DC`, by
            // its `initialize`, a runtime name), and of `Decimal` (`xC:M`,
            // by `Decimal.parse?`, the method `M`).
            Constant::Str(s) if s.starts_with(crate::JSON_TYPE_PREFIX) => {
                for n in s[crate::JSON_TYPE_PREFIX.len()..].split(';') {
                    if let Some(c) = n
                        .strip_prefix('d')
                        .and_then(|n| n.split_once(':'))
                        .and_then(|(c, _)| c.parse::<ClassId>().ok())
                    {
                        visit(Ref::Class(c));
                    }
                    if let Some(c) = n.strip_prefix('D').and_then(|c| c.parse::<ClassId>().ok()) {
                        visit(Ref::Class(c));
                    }
                    // (A `Decimal`, `xC:M`: built by `Decimal.parse?`, the
                    // method `M`, which nothing else in the program may call.)
                    if let Some((c, m)) = n.strip_prefix('x').and_then(|n| n.split_once(':')) {
                        if let (Ok(c), Ok(m)) = (c.parse::<ClassId>(), m.parse::<MethodId>()) {
                            visit(Ref::Class(c));
                            visit(Ref::Method(m));
                        }
                    }
                }
            }
            Constant::Bytes(_) => visit(Ref::Bytes),
            _ => {}
        }
    }
    for o in &f.inlined {
        visit(Ref::Func(o.callee));
    }
    for blk in &f.blocks {
        for inst in &blk.insts {
            match inst {
                Inst::Call {
                    kind,
                    recv_classes,
                    recv_class_objects,
                    on_self,
                    ..
                } => match kind {
                    CallKind::Super(m) if exact => visit(Ref::Exact {
                        method: *m,
                        on_self: *on_self,
                    }),
                    CallKind::Function(m) if exact => visit(Ref::Exact {
                        method: *m,
                        on_self: false,
                    }),
                    CallKind::Construct { init, class } if exact => visit(Ref::Construct {
                        class: *class,
                        init: *init,
                        recv: false,
                    }),
                    CallKind::ConstructRecv { init, class } if exact => visit(Ref::Construct {
                        class: *class,
                        init: *init,
                        recv: true,
                    }),
                    CallKind::Method(m) if exact && recv_class_objects.is_some() => {
                        visit(Ref::ClassSide {
                            method: *m,
                            classes: recv_class_objects.as_deref().unwrap_or_default(),
                        })
                    }
                    CallKind::Method(m) if exact && (recv_classes.is_some() || *on_self) => {
                        visit(Ref::Bounded {
                            method: *m,
                            classes: recv_classes.as_deref(),
                            on_self: *on_self,
                        })
                    }
                    CallKind::Method(m) | CallKind::Super(m) | CallKind::Function(m) => {
                        visit(Ref::Method(*m))
                    }
                    // (A call the checker refused, one never reached, or
                    // one with no method, reaches nothing: it is never
                    // made, #1333.)
                    CallKind::Refused(_) | CallKind::Dead(_) | CallKind::Missing(_) => {}
                    // By name: the receiver's class may be a subclass,
                    // with an `initialize` of its own.
                    CallKind::Construct { init, class }
                    | CallKind::ConstructRecv { init, class } => {
                        visit(Ref::Class(*class));
                        visit(Ref::Name("initialize"));
                        if let Some(m) = init {
                            visit(Ref::Method(*m));
                        }
                    }
                    CallKind::ProcCall
                    | CallKind::Yield
                    | CallKind::InstanceExec
                    | CallKind::Raise => {}
                },
                Inst::OwnedCall { method, .. } => visit(Ref::Method(*method)),
                // (The native it calls for what it does not read in place.)
                Inst::BytesIndex { method, .. } => visit(Ref::Method(*method)),
                // An operator the checks resolved to an `Int` or `Float`
                // native: what a run may call is that method alone, which
                // the fallback for operands that are not numbers
                // dispatches on (`Interp::op_binop`) with a receiver of
                // that class, and `Int` and `Float` have no subclasses;
                // not every method of the operator's name, nor the
                // implementations of `Comparable`'s it overrides (docs/14
                // §8, #1173). Otherwise the method and what overrides it:
                // the fallback dispatches it by id, never by the operator's
                // name (#1333).
                Inst::BinOp { method, .. } if exact => visit(Ref::Exact {
                    method: *method,
                    on_self: false,
                }),
                Inst::BinOp { method, .. } => visit(Ref::Method(*method)),
                Inst::SymbolProc {
                    method: Some(m),
                    among,
                    ..
                } => {
                    visit(Ref::Method(*m));
                    for (_, m) in among {
                        visit(Ref::Method(*m));
                    }
                }
                // Called by name (the checks found different methods).
                Inst::SymbolProc {
                    method: None, name, ..
                } => {
                    if let Some(Constant::Str(n)) = f.consts.get(*name as usize) {
                        visit(Ref::Name(n));
                    }
                }
                Inst::MethodRef {
                    method: Some(m), ..
                } => visit(Ref::Method(*m)),
                // `.:name` the checks could not choose a method for: by
                // name at run time.
                Inst::MethodRef {
                    method: None, name, ..
                } => {
                    if let Some(Constant::Str(n)) = f.consts.get(*name as usize) {
                        visit(Ref::Name(n));
                    }
                }
                Inst::MakeBlock { func, .. } => visit(Ref::Func(*func)),
                Inst::ConstGet { id, .. } => visit(Ref::Const(*id)),
                Inst::ClassRef { class, .. } | Inst::VariantSingleton { class, .. } => {
                    visit(Ref::Class(*class))
                }
                Inst::MakeRegexp { .. } => visit(Ref::Regexp),
                // The runtime's calls by name an instruction makes (what a
                // run reaches; shake keeps `RUNTIME_NAMES` anyway).
                // (`Interp::to_s` of an array or a `data` value is its
                // elements' and fields' `inspect`.)
                Inst::Interpolate { .. } if exact => {
                    visit(Ref::Runtime("to_s"));
                    visit(Ref::Runtime("inspect"));
                    visit(Ref::Runtime("<<"));
                }
                // (`values_equal` of two hashes or sets looks their keys
                // up: `hash` as well.)
                Inst::Equal { .. } if exact => {
                    visit(Ref::Runtime("=="));
                    visit(Ref::Runtime("hash"));
                }
                // (`case_eq`: a range's bounds by `<=>`, else `==`.)
                Inst::CaseEq { .. } if exact => {
                    visit(Ref::Runtime("=="));
                    visit(Ref::Runtime("hash"));
                    visit(Ref::Runtime("<=>"));
                }
                Inst::MakeHash { .. } if exact => {
                    visit(Ref::Runtime("hash"));
                    visit(Ref::Runtime("=="));
                }
                // (Its message shows the value: `inspect`.)
                Inst::NoMatch { .. } if exact => visit(Ref::Runtime("inspect")),
                _ => {}
            }
        }
    }
}

/// A function whose body only fails (`Term::Unreachable`).
pub fn empty_function(name: String, kind: FuncKind, file: u32, arity: i32) -> Function {
    Function {
        name,
        kind,
        file,
        nregs: 1,
        frame_size: 0,
        param_kinds: Vec::new(),
        kw_names: Vec::new(),
        arity,
        consts: Vec::new(),
        blocks: vec![Block {
            insts: Vec::new(),
            lines: Vec::new(),
            term: Term::Unreachable,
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

/// Replace what `module` cannot run by empty records (see the module
/// documentation). Returns the number of functions dropped.
pub fn shake(module: &mut Module) -> usize {
    let mut by_name: HashMap<&str, Vec<MethodId>> = HashMap::default();
    for (i, m) in module.world.methods.iter().enumerate() {
        by_name
            .entry(m.name.as_str())
            .or_default()
            .push(i as MethodId);
    }
    let nclasses = module.world.classes.len();
    let mut by_owner: Vec<Vec<MethodId>> = vec![Vec::new(); nclasses];
    for (i, m) in module.world.methods.iter().enumerate() {
        if let Some(v) = by_owner.get_mut(m.owner as usize) {
            v.push(i as MethodId);
        }
    }
    let mut children: Vec<Vec<ClassId>> = vec![Vec::new(); nclasses];
    for (i, c) in module.world.classes.iter().enumerate() {
        for p in c.superclass.iter().chain(c.variant_of.iter()) {
            if let Some(v) = children.get_mut(*p as usize) {
                v.push(i as ClassId);
            }
        }
        // A module's descendants are the classes that include it.
        for a in &c.ancestors {
            if *a != i as ClassId && module.world.classes[*a as usize].kind == RtClassKind::Module {
                children[*a as usize].push(i as ClassId);
            }
        }
    }
    let mut s = Shake {
        module,
        by_name,
        by_owner,
        children,
        funcs: vec![false; module.functions.len()],
        methods: vec![false; module.world.methods.len()],
        consts: vec![false; module.world.consts.len()],
        names: HashSet::new(),
        live: vec![false; nclasses],
        active: vec![false; nclasses],
        work: Vec::new(),
    };
    // What the runtime makes by itself: the values of the literals and of
    // the operations on them, procs, classes, and every exception.
    let b = &module.world.builtin;
    for c in [
        b.object, b.nil, b.bool_, b.int, b.integer, b.float, b.string, b.symbol, b.array, b.hash,
        b.range, b.proc_, b.class_,
    ] {
        s.class(c);
    }
    for (i, c) in module.world.classes.iter().enumerate() {
        if c.is_exception || c.kind == RtClassKind::Main {
            s.class(i as ClassId);
        }
        // A cog's root module is a `Cog` value (docs/10 §6).
        if c.cog.is_some() {
            s.class(b.cog);
        }
    }
    for u in &module.units {
        s.func(u.body);
    }
    for c in &module.world.classes {
        for f in &c.fields {
            if let Some(d) = f.default {
                s.func(d);
            }
        }
        for v in &c.ivars {
            if let Some(d) = v.default {
                s.func(d);
            }
        }
    }
    for n in RUNTIME_NAMES {
        s.name(n);
    }
    while let Some(f) = s.work.pop() {
        s.scan(f);
    }
    let (funcs, methods, names) = (s.funcs, s.methods, s.names);
    #[cfg(debug_assertions)]
    let live = s.live;
    // (Dispatch's walk for every class that may have values and every
    // instance method of its row shake keeps, before the pruning: the same
    // after it, or shake changed what a dynamic call runs, #1890. The
    // checker judged the unshaken world.)
    #[cfg(debug_assertions)]
    let walked: Vec<(ClassId, MethodId, Option<MethodId>)> = {
        let w = &module.world;
        let method = |id: MethodId| &w.methods[id as usize];
        let mut out = Vec::new();
        for (c, class) in w.classes.iter().enumerate() {
            if !live[c] || matches!(class.kind, RtClassKind::Module | RtClassKind::Main) {
                continue;
            }
            for &anc in &class.ancestors {
                for &mid in w.class(anc).methods.values().flatten() {
                    let m = method(mid);
                    if m.owner == anc && !m.singleton && !m.is_extension && methods[mid as usize] {
                        out.push((
                            c as ClassId,
                            mid,
                            w.find_override(&method, c as ClassId, mid),
                        ));
                    }
                }
            }
        }
        out
    };

    let mut dropped = 0;
    for (i, f) in module.functions.iter_mut().enumerate() {
        if funcs[i] {
            continue;
        }
        dropped += 1;
        // The name goes too: nothing reachable shows this function (an
        // inlined copy keeps its origin reachable).
        *f = empty_function(String::new(), f.kind, f.file, f.arity);
    }
    for (i, m) in module.world.methods.iter_mut().enumerate() {
        if methods[i] {
            continue;
        }
        // (`result` stays: a fact of the declaration, which
        // `Meta::MethodRef#result` reads for a method a quoted block's tree
        // names, #1011. The tree's `Symbol` constant keeps the name, so the
        // per-name lists below keep the method's id where the reference's
        // `index` finds it, though its body may be gone.)
        m.name.clear();
        m.params.clear();
        m.native_key = None;
        m.func = None;
        m.ret = None;
        m.overridden = false;
        m.overloaded = false;
    }
    let keep =
        |map: &mut HashMap<String, Vec<MethodId>>| map.retain(|name, _| names.contains(name));
    for c in &mut module.world.classes {
        keep(&mut c.methods);
        keep(&mut c.singleton_methods);
    }
    for e in &mut module.world.extensions {
        keep(&mut e.methods);
    }
    // (The extensions and methods changed: the witness rows are made
    // again, so that they are what the runtime's walks over this world give
    // and name no method dropped here.)
    module.world.build_witness_rows();
    #[cfg(debug_assertions)]
    {
        let w = &module.world;
        let method = |id: MethodId| &w.methods[id as usize];
        for &(c, mid, before) in &walked {
            let after = w.find_override(&method, c, mid);
            // (A difference is shake's: it dropped what dispatch runs, or
            // a table the walk reads. So is a walk that still answers by a
            // method shake dropped, for a class that may have values and a
            // method it keeps.)
            if after != before || before.is_some_and(|b| !methods[b as usize]) {
                panic!(
                    "internal error: shake changed dispatch's walk for `{}`'s `{}`: {before:?} before, {after:?} after (#1890)",
                    w.class(c).name,
                    w.methods[mid as usize].name
                );
            }
        }
    }
    // (The rows read the witness record, #536 step 3's S2: for a class
    // that may have instances and a requirement shake keeps (its name is
    // called), the witness the record names is kept too, or a row that a
    // call reads would name a dropped method. The other rows are never
    // read.)
    #[cfg(debug_assertions)]
    {
        let w = &module.world;
        for &(c, r, m) in &w.override_rows {
            if live[c as usize] && methods[r as usize] && m != r && !methods[m as usize] {
                panic!(
                    "internal error: the row of `{}`'s `{}` names a method shake dropped",
                    w.class(c).name,
                    w.methods[r as usize].name
                );
            }
        }
    }
    dropped
}

#[cfg(test)]
mod tests {
    /// What the run time calls by id (`crate::STD_METHOD_IDS`, #1333) is
    /// kept by name here: every name of the table is one the run time's
    /// own calls (`RUNTIME_NAMES`) or the `Enumerator` natives
    /// (`ENUMERATOR_CALLS`) keep, so an override of it survives in a
    /// compiled program; an entry added to the table without its name in
    /// either fails.
    #[test]
    fn the_names_called_by_id_are_kept() {
        for (key, _, _, name, _) in crate::STD_METHOD_IDS {
            assert!(
                super::RUNTIME_NAMES.contains(name) || super::ENUMERATOR_CALLS.contains(name),
                "`{key}` calls `{name}` by id, which neither RUNTIME_NAMES nor ENUMERATOR_CALLS keeps"
            );
        }
    }

    use super::native_calls;

    #[test]
    fn the_in_place_updates_call_only_what_they_compare_by() {
        // #927: the lowering updates a field in place only through a
        // native that runs no code of the program, which it reads here.
        for key in [
            "Array#push",
            "Array#pop",
            "Array#shift",
            "Array#unshift",
            "Array#concat",
            "Array#+",
            "Array#set",
            "Array#compact",
            "Array#reverse",
        ] {
            assert_eq!(native_calls(key), &[] as &[&str], "{key}");
        }
        for key in [
            "Array#delete",
            "Hash#put",
            "Hash#delete",
            "Set#add",
            "Set#delete",
        ] {
            assert_eq!(native_calls(key), &["==", "hash"], "{key}");
        }
        // The collections' other natives keep the whole list: they print,
        // compare, hash and order elements.
        for key in [
            "Array#sort",
            "Array#to_s",
            "Array#include?",
            "Hash#merge",
            "Set#to_s",
        ] {
            assert_eq!(
                native_calls(key),
                &["to_s", "inspect", "==", "hash", "<=>"],
                "{key}"
            );
        }
    }
}
