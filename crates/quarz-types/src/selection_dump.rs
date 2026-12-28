//! The selection dump (`QUARZ_DUMP_CALLS=PATH`, off by default): what
//! each call of a checked program resolved to, one line per record, for
//! comparing two builds of the checker (`tools/check-diff.sh --calls`).
//! `tools/check-diff.sh` compares verdicts and messages, and the trials'
//! oracle (`QUARZ_VERIFY_TRIALS`) the state after an undone check;
//! neither says which method an accepted call selected (#2227).
//!
//! Not for users: the format changes without notice.
//!
//! What it holds, of the last check in the process, refused or not (a
//! check that stops at the declarations writes nothing, nor does the
//! check that makes a standard-library set at first use), for every
//! file (the prelude's and the standard library's too, as they stand in
//! the output, read back or checked), each record under its own word:
//!
//! - `call`, `union` (each member with its method, in the table's
//!   order), `conflict`, `refused`: `Output::calls`, `union_calls`,
//!   `union_conflicts`, `refused_calls`;
//! - `logical call`, `logical union`, `logical conflict`: a compound
//!   assignment's logical call (`op_logical_calls`);
//! - `type_args`: the type arguments a generic method's call was
//!   resolved with (`call_type_args`), `static type_args` a `static
//!   def`'s (`type_args`);
//! - `outer self N`: an implicit-self call in a block with a receiver
//!   that goes to an enclosing `self`, N blocks out (`outer_self_calls`,
//!   `outer_self_depths`; `-` without a depth);
//! - `methods`, `varied`: `union_methods`, `varied_symbols`;
//! - `symbol`: the method of a `&:name` (`block_pass`);
//! - `not`, `not builtin`: `!x` on a union (`not_dispatch`,
//!   `not_builtin`);
//! - `to_s`, `to_s conflict`: an interpolation's (`interp_to_s`,
//!   `interp_conflicts`);
//! - `!= negated`: `ne_negated`;
//! - `lexical`: `lexical_class_calls`.
//!
//! Left out: `inherited_inits` (computed for the whole program after
//! the checks, by no trial), and the tables that select no method.
//!
//! A line is `FILE`, `START..END` (the node's span, in bytes from the
//! file's start), and the record, separated by tabs, in the order of the
//! files, then of the spans; records of one span (a compound
//! assignment's reader and operator) in the order of their node ids,
//! which are not printed. A record of a node no file holds (the
//! `inherited` hook's statement) comes after the files', as `?`, `-` and
//! the record, in the order of the ids. A method is its owner, `#` or
//! `.`, its signature as diagnostics print it, and where it is
//! declared. An inference variable left in a type is `?`, without its
//! number, which counts the variables made before it: two variables
//! print alike, and a type parameter prints by its name alone.

use std::fmt::Write as _;

use quarz_syntax::ast::{NodeId, Program};
use quarz_syntax::Span;
use rustc_hash::FxHashMap;

use crate::check::{BlockPass, CallTarget, Output};
use crate::load::UNIT_BITS;
use crate::types::{MethodId, Type};
use crate::world::World;

/// Where the dump goes, when asked for.
pub(crate) fn path() -> Option<std::ffi::OsString> {
    std::env::var_os("QUARZ_DUMP_CALLS").filter(|p| !p.is_empty())
}

type Nodes = FxHashMap<NodeId, (u32, Span)>;

/// The nodes of what is serialized into it (a part of the syntax tree),
/// with their spans: whatever has an `id` and a `span`, and a compound
/// assignment's `reader_id` and `op_id` (the ids of its reader's and its
/// operator's calls) with the span of the node around them. A walk of
/// the tree through its `Serialize`, so that no list of the tree's
/// variants is kept here.
struct Walk<'a> {
    file: u32,
    /// The span of the node around what is walked.
    around: Option<Span>,
    into: &'a mut Nodes,
}

/// What a walked value was, for the struct that holds it.
enum Leaf {
    Number(u64),
    Span(Span),
    Other,
}

/// No walk fails.
#[derive(Debug)]
struct Never;

impl std::fmt::Display for Never {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("the selection dump's walk")
    }
}

impl std::error::Error for Never {}

impl serde::ser::Error for Never {
    fn custom<T: std::fmt::Display>(_: T) -> Never {
        Never
    }
}

/// A struct, a sequence or a map being walked.
struct Inside<'a> {
    file: u32,
    around: Option<Span>,
    into: &'a mut Nodes,
    /// Of a struct: its `id`, `span`, `start` and `end` fields.
    id: Option<u64>,
    span: Option<Span>,
    start: Option<u64>,
    end: Option<u64>,
}

impl Inside<'_> {
    fn walk<T: ?Sized + serde::Serialize>(&mut self, value: &T) -> Leaf {
        let walk = Walk {
            file: self.file,
            around: self.span.or(self.around),
            into: self.into,
        };
        value.serialize(walk).unwrap_or(Leaf::Other)
    }

    fn field<T: ?Sized + serde::Serialize>(&mut self, key: &'static str, value: &T) {
        match (key, self.walk(value)) {
            ("id", Leaf::Number(n)) => self.id = Some(n),
            ("span", Leaf::Span(s)) => self.span = Some(s),
            ("start", Leaf::Number(n)) => self.start = Some(n),
            ("end", Leaf::Number(n)) => self.end = Some(n),
            ("reader_id" | "op_id", Leaf::Number(n)) => {
                if let Some(span) = self.around {
                    self.into.insert(n as NodeId, (self.file, span));
                }
            }
            _ => {}
        }
    }

    fn done(self) -> Leaf {
        if let (Some(id), Some(span)) = (self.id, self.span) {
            self.into.insert(id as NodeId, (self.file, span));
        }
        match (self.start, self.end) {
            (Some(start), Some(end)) => Leaf::Span(Span {
                start: start as u32,
                end: end as u32,
            }),
            _ => Leaf::Other,
        }
    }
}

impl<'a> Walk<'a> {
    fn inside(self) -> Result<Inside<'a>, Never> {
        Ok(Inside {
            file: self.file,
            around: self.around,
            into: self.into,
            id: None,
            span: None,
            start: None,
            end: None,
        })
    }
}

macro_rules! leaves {
    ($($method:ident: $t:ty => $leaf:expr;)*) => {
        $(fn $method(self, v: $t) -> Result<Leaf, Never> {
            let _ = &v;
            #[allow(clippy::redundant_closure_call)]
            Ok(($leaf)(v))
        })*
    };
}

impl<'a> serde::Serializer for Walk<'a> {
    type Ok = Leaf;
    type Error = Never;
    type SerializeSeq = Inside<'a>;
    type SerializeTuple = Inside<'a>;
    type SerializeTupleStruct = Inside<'a>;
    type SerializeTupleVariant = Inside<'a>;
    type SerializeMap = Inside<'a>;
    type SerializeStruct = Inside<'a>;
    type SerializeStructVariant = Inside<'a>;

    leaves! {
        serialize_bool: bool => |_| Leaf::Other;
        serialize_i8: i8 => |_| Leaf::Other;
        serialize_i16: i16 => |_| Leaf::Other;
        serialize_i32: i32 => |_| Leaf::Other;
        serialize_i64: i64 => |_| Leaf::Other;
        serialize_u8: u8 => |n| Leaf::Number(u64::from(n));
        serialize_u16: u16 => |n| Leaf::Number(u64::from(n));
        serialize_u32: u32 => |n| Leaf::Number(u64::from(n));
        serialize_u64: u64 => Leaf::Number;
        serialize_f32: f32 => |_| Leaf::Other;
        serialize_f64: f64 => |_| Leaf::Other;
        serialize_char: char => |_| Leaf::Other;
        serialize_str: &str => |_| Leaf::Other;
        serialize_bytes: &[u8] => |_| Leaf::Other;
        serialize_unit_struct: &'static str => |_| Leaf::Other;
    }

    fn serialize_none(self) -> Result<Leaf, Never> {
        Ok(Leaf::Other)
    }

    fn serialize_some<T: ?Sized + serde::Serialize>(self, value: &T) -> Result<Leaf, Never> {
        value.serialize(self)
    }

    fn serialize_unit(self) -> Result<Leaf, Never> {
        Ok(Leaf::Other)
    }

    fn serialize_unit_variant(
        self,
        _: &'static str,
        _: u32,
        _: &'static str,
    ) -> Result<Leaf, Never> {
        Ok(Leaf::Other)
    }

    fn serialize_newtype_struct<T: ?Sized + serde::Serialize>(
        self,
        _: &'static str,
        value: &T,
    ) -> Result<Leaf, Never> {
        value.serialize(self)
    }

    fn serialize_newtype_variant<T: ?Sized + serde::Serialize>(
        self,
        _: &'static str,
        _: u32,
        _: &'static str,
        value: &T,
    ) -> Result<Leaf, Never> {
        value.serialize(self)?;
        Ok(Leaf::Other)
    }

    fn serialize_seq(self, _: Option<usize>) -> Result<Inside<'a>, Never> {
        self.inside()
    }

    fn serialize_tuple(self, _: usize) -> Result<Inside<'a>, Never> {
        self.inside()
    }

    fn serialize_tuple_struct(self, _: &'static str, _: usize) -> Result<Inside<'a>, Never> {
        self.inside()
    }

    fn serialize_tuple_variant(
        self,
        _: &'static str,
        _: u32,
        _: &'static str,
        _: usize,
    ) -> Result<Inside<'a>, Never> {
        self.inside()
    }

    fn serialize_map(self, _: Option<usize>) -> Result<Inside<'a>, Never> {
        self.inside()
    }

    fn serialize_struct(self, _: &'static str, _: usize) -> Result<Inside<'a>, Never> {
        self.inside()
    }

    fn serialize_struct_variant(
        self,
        _: &'static str,
        _: u32,
        _: &'static str,
        _: usize,
    ) -> Result<Inside<'a>, Never> {
        self.inside()
    }
}

/// The parts of a sequence, a tuple or a map: walked, and nothing of
/// them is the holder's own.
macro_rules! parts {
    ($($tr:ident: $($method:ident)+;)*) => {
        $(impl serde::ser::$tr for Inside<'_> {
            type Ok = Leaf;
            type Error = Never;
            $(fn $method<T: ?Sized + serde::Serialize>(&mut self, value: &T) -> Result<(), Never> {
                self.walk(value);
                Ok(())
            })+
            fn end(self) -> Result<Leaf, Never> {
                Ok(Leaf::Other)
            }
        })*
    };
}

parts! {
    SerializeSeq: serialize_element;
    SerializeTuple: serialize_element;
    SerializeTupleStruct: serialize_field;
    SerializeTupleVariant: serialize_field;
    SerializeMap: serialize_key serialize_value;
}

impl serde::ser::SerializeStruct for Inside<'_> {
    type Ok = Leaf;
    type Error = Never;

    fn serialize_field<T: ?Sized + serde::Serialize>(
        &mut self,
        key: &'static str,
        value: &T,
    ) -> Result<(), Never> {
        self.field(key, value);
        Ok(())
    }

    fn end(self) -> Result<Leaf, Never> {
        Ok(self.done())
    }
}

impl serde::ser::SerializeStructVariant for Inside<'_> {
    type Ok = Leaf;
    type Error = Never;

    fn serialize_field<T: ?Sized + serde::Serialize>(
        &mut self,
        key: &'static str,
        value: &T,
    ) -> Result<(), Never> {
        self.field(key, value);
        Ok(())
    }

    fn end(self) -> Result<Leaf, Never> {
        self.done();
        Ok(Leaf::Other)
    }
}

/// Adds the nodes of `part`, of file `file`.
fn spans<T: ?Sized + serde::Serialize>(part: &T, file: u32, into: &mut Nodes) {
    let walk = Walk {
        file,
        around: None,
        into,
    };
    let _ = part.serialize(walk);
}

/// What the dump's lines are ordered by: the file, the span's start and
/// end, the node's id, the table's rank.
type Key = (u32, u32, u32, NodeId, u8);

/// A span's offsets in its file.
fn offsets(span: Span) -> (u32, u32) {
    let mask = (1 << UNIT_BITS) - 1;
    (span.start & mask, span.end & mask)
}

/// Writes the dump of `out` to `path`. `programs` are the files in the
/// order of their indices (the prelude, the units, the extra units),
/// each with its name.
pub(crate) fn write(
    path: &std::ffi::OsStr,
    world: &World,
    out: &Output,
    programs: &[(&str, &Program)],
) {
    let mut nodes = Nodes::default();
    for (file, (_, program)) in programs.iter().enumerate() {
        spans(&program.body, file as u32, &mut nodes);
    }
    // What the world holds of a file read back, whose program has no
    // bodies: the methods' definitions, the constants' initializers and
    // the fields' defaults.
    for m in &world.methods {
        if let Some(def) = &m.body {
            spans(&**def, m.file, &mut nodes);
        }
    }
    for c in &world.consts {
        if let Some(value) = &c.value {
            spans(&**value, c.file, &mut nodes);
        }
    }
    for c in &world.classes {
        for d in c.fields.iter().filter_map(|f| f.default.as_deref()) {
            spans(d, c.file, &mut nodes);
        }
    }
    let name = |file: u32| programs.get(file as usize).map_or("?", |(n, _)| n);
    let method = |m: MethodId| -> String {
        let info = world.method(m);
        let side = if info.singleton { '.' } else { '#' };
        format!(
            "{}{side}{} @{}:{}",
            world.class(info.owner).name,
            world.method_signature(info),
            name(info.file),
            offsets(info.span).0,
        )
    };
    // A type, an inference variable without its number.
    let ty = |t: &Type| -> String {
        let name = world.type_name(t);
        if !t.has_vars() {
            return name;
        }
        let mut out = String::new();
        let mut after_mark = false;
        for c in name.chars() {
            if !(after_mark && c.is_ascii_digit()) {
                out.push(c);
                after_mark = c == '?';
            }
        }
        out
    };
    let table = |table: &[(Type, MethodId)]| -> String {
        let entries: Vec<String> = table
            .iter()
            .map(|(t, m)| format!("{} => {}", ty(t), method(*m)))
            .collect();
        entries.join("; ")
    };
    let target = |target: &CallTarget| -> String {
        match target {
            CallTarget::Method { method: m } => format!("method {}", method(*m)),
            CallTarget::Super { method: m } => format!("super {}", method(*m)),
            CallTarget::Constructor { class, init } => format!(
                "new {} {}",
                world.class(*class).name,
                init.map_or("-".to_string(), method)
            ),
            CallTarget::ProcCall => "proc".to_string(),
            CallTarget::InstanceExec => "instance_exec".to_string(),
            CallTarget::IsA(t) => format!("is_a? {}", ty(t)),
            CallTarget::As { ty: t, optional } => {
                format!("as{} {}", if *optional { "?" } else { "" }, ty(t))
            }
            CallTarget::Raise { new: None } => "raise -".to_string(),
            CallTarget::Raise {
                new: Some((class, init, string)),
            } => format!(
                "raise {} {} ({})",
                world.class(*class).name,
                method(*init),
                // What `initialize` is given: the message or the
                // class's name, or nothing.
                if *string { "a String" } else { "nothing" }
            ),
        }
    };
    let mut lines: Vec<(Key, String)> = Vec::new();
    let mut add = |id: NodeId, rank: u8, record: String| {
        // A node no file holds (a made-up statement's): after the files',
        // by its id.
        let (file, span) = nodes
            .get(&id)
            .copied()
            .unwrap_or((u32::MAX, Span::default()));
        lines.push(((file, span.start, span.end, id, rank), record));
    };
    for (id, t) in &out.calls {
        add(*id, 0, format!("call {}", target(t)));
    }
    for (id, t) in &out.union_calls {
        add(*id, 1, format!("union {}", table(t)));
    }
    for id in &out.union_conflicts {
        add(*id, 2, "conflict".to_string());
    }
    for id in &out.refused_calls {
        add(*id, 3, "refused".to_string());
    }
    for (id, record) in &out.op_logical_calls {
        if let Some(t) = &record.target {
            add(*id, 4, format!("logical call {}", target(t)));
        }
        if let Some(t) = &record.table {
            add(*id, 5, format!("logical union {}", table(t)));
        }
        if record.conflict {
            add(*id, 6, "logical conflict".to_string());
        }
    }
    for (id, args) in &out.call_type_args {
        let args: Vec<String> = args
            .iter()
            .map(|(p, t)| format!("{} = {}", ty(&Type::Param(*p)), ty(t)))
            .collect();
        add(*id, 7, format!("type_args {}", args.join(", ")));
    }
    for (id, args) in &out.type_args {
        let args: Vec<String> = args
            .iter()
            .map(|(p, t)| format!("{} = {}", ty(&Type::Param(*p)), ty(t)))
            .collect();
        add(*id, 17, format!("static type_args {}", args.join(", ")));
    }
    for id in &out.outer_self_calls {
        let depth = out
            .outer_self_depths
            .get(id)
            .map_or("-".to_string(), |d| d.to_string());
        add(*id, 18, format!("outer self {depth}"));
    }
    for (id, methods) in &out.union_methods {
        let methods: Vec<String> = methods.iter().map(|m| method(*m)).collect();
        add(*id, 8, format!("methods {}", methods.join("; ")));
    }
    for id in &out.varied_symbols {
        add(*id, 9, "varied".to_string());
    }
    for (id, pass) in &out.block_pass {
        if let BlockPass::Symbol(_, m, discarded) = pass {
            let discarded = if *discarded { " (discarded)" } else { "" };
            add(*id, 10, format!("symbol {}{discarded}", method(*m)));
        }
    }
    for (id, t) in &out.not_dispatch {
        add(*id, 11, format!("not {}", table(t)));
    }
    for id in &out.not_builtin {
        add(*id, 12, "not builtin".to_string());
    }
    for (id, members) in &out.interp_to_s {
        let members: Vec<String> = members
            .iter()
            .map(|(class, m)| {
                format!(
                    "{} => {}",
                    world.class(*class).name,
                    m.map_or("-".to_string(), method)
                )
            })
            .collect();
        add(*id, 13, format!("to_s {}", members.join("; ")));
    }
    for id in &out.interp_conflicts {
        add(*id, 14, "to_s conflict".to_string());
    }
    for (id, negated) in &out.ne_negated {
        if *negated {
            add(*id, 15, "!= negated".to_string());
        }
    }
    for id in &out.lexical_class_calls {
        add(*id, 16, "lexical".to_string());
    }
    lines.sort();
    let mut text = String::new();
    for ((file, start, end, _, _), record) in &lines {
        if *file == u32::MAX {
            let _ = writeln!(text, "?\t-\t{record}");
        } else {
            let (start, end) = offsets(Span {
                start: *start,
                end: *end,
            });
            let _ = writeln!(text, "{}\t{start}..{end}\t{record}", name(*file));
        }
    }
    if let Err(e) = std::fs::write(path, text) {
        eprintln!(
            "quarz: QUARZ_DUMP_CALLS: cannot write {}: {e}",
            path.to_string_lossy()
        );
    }
}
