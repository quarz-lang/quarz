//! `JSON.parse`, `JSON.generate` and `JSON.pretty_generate` (the rest of
//! the module is written in Quarz, see `std/json.qz`).

use crate::rc::Rc;

use quarz_ir::{ClassId, MethodId, RtClassKind};

use crate::interp::{EvalResult, Flow, Interp, NativeFn};
use crate::value::*;

use super::string;

pub fn register(m: &mut super::Registry<NativeFn>) {
    native!(m, "JSON.parse", |i, _, a| {
        let text = string(i, a.arg(0), "text")?;
        let max_nesting = max_nesting(i, &a)?;
        let classes = classes(i)?;
        let mut p = Parser {
            interp: i,
            classes: &classes,
            src: text.as_bytes(),
            pos: 0,
            depth: 0,
            max_nesting,
            raw: false,
        };
        p.skip_ws();
        let v = p.value()?;
        p.skip_ws();
        if p.pos < p.src.len() {
            return Err(p.error("unexpected token"));
        }
        Ok(v)
    });
    native!(m, "JSON.generate", |i, _, a| {
        let mut out = String::new();
        generate(i, a.arg(0), None, &mut out, 0)?;
        Ok(Value::string(out))
    });
    native!(m, "JSON.pretty_generate", |i, _, a| {
        let mut out = String::new();
        generate(i, a.arg(0), Some("  "), &mut out, 0)?;
        Ok(Value::string(out))
    });
    native!(m, "JSON.decode", |i, _, a| decode(i, &a, false));
    native!(m, "JSON.decode?", |i, _, a| decode(i, &a, true));
}

/// The classes of `std/json.qz`, looked up by name.
struct Classes {
    null: ClassId,
    boolean: ClassId,
    number: ClassId,
    string: ClassId,
    array: ClassId,
    object: ClassId,
    parse_error: ClassId,
    generator_error: ClassId,
    decode_error: ClassId,
    /// `DecodeError`'s `@path` and `@expected`.
    decode_path: usize,
    decode_expected: usize,
}

fn classes(interp: &Interp) -> Result<Classes, Flow> {
    let world = &interp.program.world;
    let missing = || interp.err_type("the json library is not loaded");
    let Some(json) = world.top.get("JSON") else {
        return Err(missing());
    };
    let member = |name: &str| match world.class(*json).members.get(name) {
        Some(id) => Ok(*id),
        None => Err(missing()),
    };
    let value = member("Value")?;
    let field = |name: &str| {
        member("DecodeError").and_then(|c| interp.field_index(c, name).ok_or_else(missing))
    };
    let variant = |name: &str| {
        world
            .class(value)
            .variants
            .iter()
            .copied()
            .find(|v| world.class(*v).short_name() == name)
            .ok_or_else(missing)
    };
    Ok(Classes {
        null: variant("Null")?,
        boolean: variant("Bool")?,
        number: variant("Number")?,
        string: variant("String")?,
        array: variant("Array")?,
        object: variant("Object")?,
        parse_error: member("ParseError")?,
        generator_error: member("GeneratorError")?,
        decode_error: member("DecodeError")?,
        decode_path: field("path")?,
        decode_expected: field("expected")?,
    })
}

fn variant(class: ClassId, field: Value) -> Value {
    Value::Object(Object::new(class, smallvec::SmallVec::from([field])))
}

// ----- decoding (`JSON.decode[T]`) ------------------------------------------------

/// A node of a type's descriptor (`quarz_types::json_decode`).
#[derive(Clone, Debug)]
enum Node {
    Int,
    Integer,
    Float,
    Str,
    Bool,
    Sym,
    Nil,
    Time,
    /// A `Date` (#884), of the class it names: an ISO 8601 `YYYY-MM-DD`
    /// string, built by `Date`'s `initialize` (which refuses a day that
    /// does not exist).
    Date(ClassId),
    /// A `Decimal` (#889), of the class it names: a JSON number's text as
    /// the document writes it (the parser's raw mode keeps it), or a
    /// string, built by `Decimal.parse`.
    Decimal(ClassId, MethodId),
    Bytes,
    Value,
    Opt(usize),
    Array(usize),
    Set(usize),
    HashStr(usize),
    HashSym(usize),
    /// A `data` class and its fields' nodes.
    Data(ClassId, Vec<usize>),
    /// A union: the node for each kind of JSON value it takes, by the
    /// kind's letter (`s` string, `n` number, `b` bool, `a` array, `o`
    /// object), in that order.
    Union(Vec<(u8, usize)>),
}

/// The nodes of descriptor `text` (`quarz_types::json_decode`: a prefix,
/// then the nodes), the root first. `None` for a malformed one (no
/// lowering makes it), or a marker the statement's run did not replace.
fn descriptor(text: &str, classes: usize) -> Option<Vec<Node>> {
    let num = |s: &str| s.parse::<usize>().ok();
    let text = text.strip_prefix(quarz_ir::JSON_TYPE_PREFIX)?;
    text.split(';')
        .map(|n| {
            let (k, rest) = n.split_at(n.char_indices().nth(1).map_or(n.len(), |(i, _)| i));
            Some(match k {
                "i" => Node::Int,
                "I" => Node::Integer,
                "f" => Node::Float,
                "s" => Node::Str,
                "b" => Node::Bool,
                "y" => Node::Sym,
                "n" => Node::Nil,
                "t" => Node::Time,
                "D" => Node::Date(rest.parse().ok()?),
                "x" => {
                    let (c, m) = rest.split_once(':')?;
                    Node::Decimal(c.parse().ok()?, m.parse().ok()?)
                }
                "B" => Node::Bytes,
                "v" => Node::Value,
                "?" => Node::Opt(num(rest)?),
                "a" => Node::Array(num(rest)?),
                "e" => Node::Set(num(rest)?),
                "h" => Node::HashStr(num(rest)?),
                "H" => Node::HashSym(num(rest)?),
                "u" => Node::Union(
                    rest.split(',')
                        .map(|e| {
                            let (&k, n) = e.as_bytes().split_first()?;
                            matches!(k, b's' | b'n' | b'b' | b'a' | b'o')
                                .then_some((k, num(std::str::from_utf8(n).ok()?)?))
                        })
                        .collect::<Option<Vec<_>>>()?,
                ),
                "d" => {
                    let (c, fields) = rest.split_once(':')?;
                    let fields = if fields.is_empty() {
                        Vec::new()
                    } else {
                        fields.split(',').map(num).collect::<Option<Vec<_>>>()?
                    };
                    Node::Data(
                        c.parse::<ClassId>()
                            .ok()
                            .filter(|c| (*c as usize) < classes)?,
                        fields,
                    )
                }
                _ => return None,
            })
        })
        .collect()
}

/// Why decoding stopped: the document's shape (`JSON::DecodeError`, or nil
/// for `decode?`), or anything else raised (a field's default).
enum DecodeFail {
    /// The error's message and its readers' values (#1169): `path`,
    /// where decoding stopped, and `expected`, when the error names it.
    Shape {
        message: String,
        path: String,
        expected: Option<String>,
    },
    Raised(Flow),
}

impl From<Flow> for DecodeFail {
    fn from(f: Flow) -> Self {
        DecodeFail::Raised(f)
    }
}

/// `JSON.decode[T](text)` / `(value)` and `JSON.decode?[T](text)`.
fn decode(interp: &Interp, args: &crate::interp::Args, maybe: bool) -> EvalResult {
    let classes = classes(interp)?;
    let text = match args.kw(interp, quarz_ir::JSON_DECODE_TYPE) {
        Some(v) => string(interp, v, "type")?.to_string(),
        None => {
            return Err(
                interp.err_type("JSON.decode needs the type to decode into written at the call")
            )
        }
    };
    let Some(nodes) = descriptor(&text, interp.program.world.classes.len()) else {
        return Err(interp.err_type("JSON.decode: a malformed type descriptor"));
    };
    // (A `Decimal` reads a number's digits as written: the parser keeps
    // the text of a number with a fraction or an exponent, which only the
    // decoder sees, `Decoder::cooked`.)
    let raw = nodes.iter().any(|n| matches!(n, Node::Decimal(..)));
    let doc = match args.arg(0) {
        v @ (Value::Str(_) | Value::Short(_)) => {
            let text = string(interp, v, "text")?;
            let max_nesting = max_nesting(interp, args)?;
            let mut p = Parser {
                interp,
                classes: &classes,
                src: text.as_bytes(),
                pos: 0,
                depth: 0,
                max_nesting,
                raw,
            };
            p.skip_ws();
            let parsed = p.value().and_then(|v| {
                p.skip_ws();
                if p.pos < p.src.len() {
                    Err(p.error("unexpected token"))
                } else {
                    Ok(v)
                }
            });
            match parsed {
                Ok(v) => v,
                Err(_) if maybe => return Ok(Value::Nil),
                Err(e) => return Err(e),
            }
        }
        v => v.clone(),
    };
    let mut d = Decoder {
        interp,
        classes: &classes,
        nodes: &nodes,
        path: String::from("$"),
    };
    match d.decode(&doc, 0) {
        Ok(v) => Ok(v),
        Err(DecodeFail::Shape { .. }) if maybe => Ok(Value::Nil),
        Err(DecodeFail::Shape {
            message,
            path,
            expected,
        }) => {
            let e = interp.make_exception(classes.decode_error, &message);
            if let Value::Object(o) = &e {
                o.set_field(classes.decode_path, Value::string(path));
                o.set_field(
                    classes.decode_expected,
                    expected.map_or(Value::Nil, Value::string),
                );
            }
            Err(Flow::Raise(e))
        }
        Err(DecodeFail::Raised(f)) => Err(f),
    }
}

struct Decoder<'a> {
    interp: &'a Interp,
    classes: &'a Classes,
    nodes: &'a [Node],
    /// Where in the document (`$.user.tags[2]`).
    path: String,
}

impl Decoder<'_> {
    /// The value `v` (a `JSON::Value`) decoded as node `n`.
    fn decode(&mut self, v: &Value, n: usize) -> Result<Value, DecodeFail> {
        // (A recursive type walks a hand-built value as deep as it is:
        // one nested too deeply for this stack raises, #923.)
        if crate::sched::stack_exhausted() {
            return Err(DecodeFail::Raised(self.interp.too_deep("decode")));
        }
        #[cfg(target_family = "wasm")]
        let Some(_depth) = crate::coro::Depth::enter() else {
            return Err(DecodeFail::Raised(self.interp.too_deep("decode")));
        };
        let node = self.nodes[n].clone();
        // The variant and its field.
        let (class, inner) = match v {
            Value::Object(o) => (o.class, o.field(0)),
            _ => return Err(self.shape(&node, "something that is no JSON value")),
        };
        let c = self.classes;
        let is_null = class == c.null;
        // (A raw number, `Parser::raw`, as the parser makes it otherwise:
        // every node but a `Decimal` sees it so; a nullable node and a
        // union pass it on to their member as it is.)
        let (v, inner) = match (&node, &inner) {
            (Node::Decimal(..) | Node::Opt(_) | Node::Union(_), _) => (v.clone(), inner),
            (_, Some(Value::Str(_) | Value::Short(_))) if class == c.number => {
                let cooked = self.cooked(v)?;
                let inner = match &cooked {
                    Value::Object(o) => o.field(0),
                    _ => None,
                };
                (cooked, inner)
            }
            _ => (v.clone(), inner),
        };
        let v = &v;
        match node {
            Node::Value => self.cooked(v),
            Node::Union(ref entries) => {
                let kind = if class == c.string {
                    b's'
                } else if class == c.number {
                    b'n'
                } else if class == c.boolean {
                    b'b'
                } else if class == c.array {
                    b'a'
                } else if class == c.object {
                    b'o'
                } else {
                    0
                };
                match entries.iter().find(|(k, _)| *k == kind) {
                    Some(&(_, m)) => self.decode(v, m),
                    None => Err(self.shape(&node, &self.found(v))),
                }
            }
            Node::Opt(m) => {
                if is_null {
                    Ok(Value::Nil)
                } else {
                    self.decode(v, m)
                }
            }
            Node::Nil if is_null => Ok(Value::Nil),
            Node::Bool if class == c.boolean => Ok(inner.unwrap_or(Value::Nil)),
            Node::Str if class == c.string => Ok(inner.unwrap_or(Value::Nil)),
            Node::Sym if class == c.string => {
                let s = string(self.interp, &inner.unwrap_or(Value::Nil), "string")?.to_string();
                // Only a symbol of the program: interning a peer's strings
                // would grow the symbol table for good (#1129).
                match self.interp.declared_symbol(&s) {
                    Some(sym) => Ok(Value::Symbol(sym)),
                    None => {
                        Err(self
                            .shape_text("a symbol of the program".to_string(), "another string"))
                    }
                }
            }
            Node::Int if class == c.number => match inner {
                Some(Value::Int(i)) => Ok(Value::Int(i)),
                _ => Err(self.shape(&node, &self.found(v))),
            },
            Node::Integer if class == c.number => match inner {
                Some(Value::Int(i)) => Ok(Value::BigInt(Rc::new(num_bigint::BigInt::from(i)))),
                Some(b @ Value::BigInt(_)) => Ok(b),
                _ => Err(self.shape(&node, &self.found(v))),
            },
            Node::Float if class == c.number => match inner {
                Some(Value::Int(i)) => Ok(Value::Float(i as f64)),
                Some(Value::BigInt(b)) => {
                    use num_traits::ToPrimitive;
                    match b.to_f64() {
                        Some(f) if f.is_finite() => Ok(Value::Float(f)),
                        // An integer past a Float's range (#1133): the
                        // text is JSON, the target cannot hold it, so a
                        // decode error (decided 2026-11-24).
                        _ => Err(self.shape_text(
                            "a number that fits a Float".to_string(),
                            "a larger integer",
                        )),
                    }
                }
                Some(f @ Value::Float(_)) => Ok(f),
                _ => Err(self.shape(&node, &self.found(v))),
            },
            Node::Time if class == c.string => {
                let s = string(self.interp, &inner.unwrap_or(Value::Nil), "string")?.to_string();
                super::time::parse_rfc3339(&s).ok_or_else(|| self.shape(&node, &self.found(v)))
            }
            Node::Date(date) if class == c.string => {
                let s = string(self.interp, &inner.unwrap_or(Value::Nil), "string")?.to_string();
                // (`Date.parse?`'s reading, `date_from_text`: nil for a
                // text of another shape or a day that does not exist,
                // the shape's error here.)
                match super::time::date_from_text(self.interp, date, &s) {
                    Ok(Some(d)) => Ok(d),
                    Ok(None) => Err(self.shape(&node, &self.found(v))),
                    Err(e) => Err(DecodeFail::Raised(e)),
                }
            }
            Node::Decimal(decimal, parse) if class == c.number || class == c.string => {
                // The number's text as written (raw), an integer's digits,
                // a parsed `Float`'s shortest text, or the string.
                let text = match &inner {
                    Some(Value::Int(i)) => i.to_string(),
                    Some(Value::BigInt(b)) => b.to_string(),
                    Some(Value::Float(f)) => crate::interp::format_float(*f),
                    Some(s @ (Value::Str(_) | Value::Short(_))) => {
                        string(self.interp, s, "number")?.to_string()
                    }
                    _ => return Err(self.shape(&node, &self.found(v))),
                };
                // (`Decimal.parse?`, which the descriptor names: one
                // grammar, the module's. Nil for text that is not a
                // decimal: the shape's error; an `ArgumentError` past a
                // limit: its message at the path; anything else goes
                // through as it is.)
                match self.interp.invoke(
                    parse,
                    Value::Class(decimal),
                    smallvec::SmallVec::from([Value::string(text)]),
                    Vec::new(),
                    None,
                ) {
                    Ok(Value::Nil) => Err(self.shape(&node, &self.found(v))),
                    Ok(d) => Ok(d),
                    Err(Flow::Raise(exc))
                        if self
                            .interp
                            .exception_is_a(&exc, self.interp.program.exc.argument_error) =>
                    {
                        let m = self.interp.exception_message(&exc);
                        Err(DecodeFail::Shape {
                            message: format!("{}: {m}", self.path),
                            path: self.path.clone(),
                            expected: None,
                        })
                    }
                    Err(other) => Err(DecodeFail::Raised(other)),
                }
            }
            Node::Bytes if class == c.string => {
                use base64::Engine;
                let s = string(self.interp, &inner.unwrap_or(Value::Nil), "string")?.to_string();
                match base64::engine::general_purpose::STANDARD.decode(s.as_bytes()) {
                    Ok(b) => Ok(Value::bytes(b)),
                    Err(_) => Err(self.shape(&node, &self.found(v))),
                }
            }
            Node::Array(m) | Node::Set(m) if class == c.array => {
                let items = match inner {
                    Some(Value::Array(items)) => items.values().to_vec(),
                    _ => Vec::new(),
                };
                let mut out = Vec::with_capacity(items.len());
                for (i, item) in items.iter().enumerate() {
                    let len = self.path.len();
                    self.path.push_str(&format!("[{i}]"));
                    out.push(self.decode(item, m)?);
                    self.path.truncate(len);
                }
                Ok(match node {
                    Node::Set(_) => Value::Set(Rc::new(out.into_iter().collect())),
                    _ => Value::array(out),
                })
            }
            Node::HashStr(m) | Node::HashSym(m) if class == c.object => {
                let members = self.members(inner);
                let mut map = ValueMap::default();
                for (k, item) in members {
                    // A `Symbol` key: only a symbol of the program (#1129).
                    let sym = match node {
                        Node::HashSym(_) => match self.interp.declared_symbol(&k) {
                            Some(sym) => Some(sym),
                            None => {
                                return Err(self.shape_text(
                                    "keys that are symbols of the program".to_string(),
                                    "another",
                                ))
                            }
                        },
                        _ => None,
                    };
                    let len = self.path.len();
                    self.push_key(&k);
                    let value = self.decode(&item, m)?;
                    self.path.truncate(len);
                    let key = match sym {
                        Some(sym) => Value::Symbol(sym),
                        None => Value::string(k),
                    };
                    map.insert(key, value);
                }
                Ok(Value::Hash(Rc::new(HashData::from(map))))
            }
            Node::Data(cid, ref fields) if class == c.object => {
                let members: ValueMap = self
                    .members(inner)
                    .into_iter()
                    .map(|(k, v)| (Value::string(k), v))
                    .collect();
                // Built from its fields, no `initialize` of its own run.
                let obj = self.interp.construct(
                    cid,
                    None,
                    smallvec::SmallVec::from([]),
                    Vec::new(),
                    None,
                )?;
                let Value::Object(o) = &obj else {
                    return Err(DecodeFail::Raised(
                        self.interp.err_type("JSON.decode: not a data type"),
                    ));
                };
                let rc = self.interp.program.world.class(cid);
                for (i, (f, &m)) in rc.ivars.iter().zip(fields.iter()).enumerate() {
                    let value = match members.get(&Value::string(f.name.clone())) {
                        Some(item) => {
                            let len = self.path.len();
                            self.push_key(&f.name);
                            let value = self.decode(item, m)?;
                            self.path.truncate(len);
                            value
                        }
                        None => match f.default {
                            Some(d) => self.interp.run_init(d, obj.clone(), rc.file)?,
                            None => {
                                // The message names the object; the
                                // readers name the field and what it
                                // holds (decided 2026-11-25, #1169).
                                let message = format!(
                                    "{}: missing field `{}` of {}",
                                    self.path, f.name, rc.name
                                );
                                let len = self.path.len();
                                self.push_key(&f.name);
                                let path = self.path.clone();
                                self.path.truncate(len);
                                return Err(DecodeFail::Shape {
                                    message,
                                    path,
                                    expected: Some(self.expected(&self.nodes[m])),
                                });
                            }
                        },
                    };
                    self.interp.logical_set(o, i, value);
                }
                Ok(obj)
            }
            _ => Err(self.shape(&node, &self.found(v))),
        }
    }

    /// `v` with every raw number in it (`Parser::raw`) a `Float`, as the
    /// parser makes it otherwise: what a `JSON::Value` the decode gives
    /// holds, and what every node but a `Decimal` reads.
    fn cooked(&self, v: &Value) -> Result<Value, DecodeFail> {
        // (A hand-built value nested too deeply for this stack raises,
        // as `JSON.generate` of one does, #923.)
        if crate::sched::stack_exhausted() {
            return Err(DecodeFail::Raised(self.interp.too_deep("decode")));
        }
        #[cfg(target_family = "wasm")]
        let Some(_depth) = crate::coro::Depth::enter() else {
            return Err(DecodeFail::Raised(self.interp.too_deep("decode")));
        };
        let c = self.classes;
        let Value::Object(o) = v else {
            return Ok(v.clone());
        };
        Ok(match o.field(0) {
            Some(Value::Str(_) | Value::Short(_)) if o.class == c.number => {
                let text =
                    string(self.interp, &o.field(0).unwrap_or(Value::Nil), "number")?.to_string();
                // (The parser's conversion, which checked the text; a
                // number past a Float's range is refused as the parser
                // refuses it, #1133.)
                let f = number_float(&text).ok_or_else(|| {
                    DecodeFail::Raised(self.interp.raise(c.parse_error, "invalid number"))
                })?;
                if !f.is_finite() {
                    return Err(DecodeFail::Raised(
                        self.interp.raise(c.parse_error, "number out of range"),
                    ));
                }
                variant(c.number, Value::Float(f))
            }
            Some(Value::Array(items)) if o.class == c.array => {
                let mut out = Vec::with_capacity(items.len());
                for item in items.values().iter() {
                    out.push(self.cooked(item)?);
                }
                variant(c.array, Value::array(out))
            }
            Some(Value::Hash(h)) if o.class == c.object => {
                let mut members = ValueMap::default();
                for (k, item) in h.as_map().iter() {
                    members.insert(k.clone(), self.cooked(item)?);
                }
                variant(c.object, Value::Hash(Rc::new(HashData::from(members))))
            }
            _ => v.clone(),
        })
    }

    /// An object's members, by key.
    fn members(&self, inner: Option<Value>) -> Vec<(String, Value)> {
        match inner {
            Some(Value::Hash(h)) => h
                .as_map()
                .iter()
                .map(|(k, v)| {
                    let k = match k {
                        Value::Str(s) => s.to_string(),
                        Value::Short(s) => s.as_str().to_string(),
                        _ => String::new(),
                    };
                    (k, v.clone())
                })
                .collect(),
            _ => Vec::new(),
        }
    }

    fn push_key(&mut self, k: &str) {
        let plain = !k.is_empty()
            && k.chars().all(|c| c.is_alphanumeric() || c == '_')
            && !k.starts_with(|c: char| c.is_ascii_digit());
        if plain {
            self.path.push('.');
            self.path.push_str(k);
        } else {
            let mut quoted = String::new();
            escape(k, &mut quoted);
            self.path.push_str(&format!("[{quoted}]"));
        }
    }

    /// What `v` is, for an error: a scalar as written, an array or an
    /// object by its kind.
    fn found(&self, v: &Value) -> String {
        let Value::Object(o) = v else {
            return "something else".to_string();
        };
        let c = self.classes;
        let inner = o.field(0);
        if o.class == c.null {
            "null".to_string()
        } else if o.class == c.array {
            "an array".to_string()
        } else if o.class == c.object {
            "an object".to_string()
        } else if o.class == c.string {
            let mut s = String::new();
            if let Some(Value::Str(t)) = &inner {
                escape(t, &mut s);
            } else if let Some(Value::Short(t)) = &inner {
                escape(t.as_str(), &mut s);
            }
            s
        } else {
            match inner {
                Some(Value::Bool(b)) => b.to_string(),
                Some(Value::Int(i)) => i.to_string(),
                Some(Value::BigInt(b)) => b.to_string(),
                Some(Value::Float(f)) => crate::interp::format_float(f),
                _ => "something else".to_string(),
            }
        }
    }

    /// The error for a value that is not what `node` decodes.
    fn shape(&self, node: &Node, found: &str) -> DecodeFail {
        self.shape_text(self.expected(node), found)
    }

    /// The error for a value that is not `expected`.
    fn shape_text(&self, expected: String, found: &str) -> DecodeFail {
        DecodeFail::Shape {
            message: format!("{}: expected {expected}, found {found}", self.path),
            path: self.path.clone(),
            expected: Some(expected),
        }
    }

    /// What `node` decodes, for an error.
    fn expected(&self, node: &Node) -> String {
        match node {
            Node::Int => "an integer that fits an Int".to_string(),
            Node::Integer => "an integer".to_string(),
            Node::Float => "a number".to_string(),
            Node::Str => "a string".to_string(),
            Node::Bool => "true or false".to_string(),
            Node::Sym => "a string (for a Symbol)".to_string(),
            Node::Nil => "null".to_string(),
            Node::Time => "an RFC 3339 time string".to_string(),
            Node::Date(_) => "an ISO 8601 date string (YYYY-MM-DD)".to_string(),
            Node::Decimal(..) => "a decimal (a number, or a string of one)".to_string(),
            Node::Bytes => "a Base64 string".to_string(),
            Node::Value => "a JSON value".to_string(),
            Node::Opt(_) => "a value or null".to_string(),
            Node::Array(_) | Node::Set(_) => "an array".to_string(),
            Node::HashStr(_) | Node::HashSym(_) => "an object".to_string(),
            Node::Data(cid, _) => format!(
                "an object (for {})",
                self.interp.program.world.class(*cid).name
            ),
            Node::Union(entries) => {
                let parts: Vec<String> = entries
                    .iter()
                    .map(|&(_, m)| match self.nodes[m] {
                        // (Beside other members, "true or false" would
                        // read as two of them.)
                        Node::Bool => "a boolean".to_string(),
                        ref n => self.expected(n),
                    })
                    .collect();
                match parts.as_slice() {
                    [] => "a JSON value".to_string(),
                    [one] => one.clone(),
                    [init @ .., last] => format!("{} or {last}", init.join(", ")),
                }
            }
        }
    }
}

// ----- parsing ------------------------------------------------------------------

/// A JSON number's text with a fraction or an exponent as a `Float`: the
/// one conversion, for the parser and for a raw number cooked
/// (`Decoder::cooked`).
fn number_float(text: &str) -> Option<f64> {
    text.parse().ok()
}

/// The most digits a JSON integer may have (#1125): converting decimal
/// digits to an `Integer` takes time quadratic in their number, so a
/// longer one is a parse error rather than seconds of one native's time.
/// The same bound as `Decimal`'s `MAX_DIGITS`.
const MAX_INTEGER_DIGITS: usize = 10_000;

/// The deepest nesting `JSON.generate` writes, and the most a parse may
/// allow (`max_nesting:`, its default).
const MAX_NESTING: usize = 100;

/// A parse's `max_nesting:` (#974): 1 to `MAX_NESTING`, the default
/// `MAX_NESTING`. Each array or object counts one level, a value at the
/// top level none: `1` allows `[1]` and `{"a": 1}`, not `[[1]]`.
fn max_nesting(interp: &Interp, args: &crate::interp::Args) -> Result<usize, Flow> {
    match args.kw(interp, "max_nesting") {
        None => Ok(MAX_NESTING),
        Some(v) => {
            let n = super::int(interp, v, "max_nesting")?;
            if (1..=MAX_NESTING as i64).contains(&n) {
                Ok(n as usize)
            } else {
                Err(interp.err_arg(&format!("max_nesting: 1 to {MAX_NESTING}, not {n}")))
            }
        }
    }
}

struct Parser<'a> {
    interp: &'a Interp,
    classes: &'a Classes,
    src: &'a [u8],
    pos: usize,
    depth: usize,
    /// The deepest nesting allowed (`max_nesting`).
    max_nesting: usize,
    /// Whether a number with a fraction or an exponent keeps its text (a
    /// `Number` holding a string, for `JSON.decode` into a `Decimal`):
    /// such a value never leaves the native (`Decoder::cooked`).
    raw: bool,
}

impl Parser<'_> {
    fn error(&self, what: &str) -> Flow {
        let (mut line, mut col) = (1, 1);
        for &b in &self.src[..self.pos.min(self.src.len())] {
            if b == b'\n' {
                line += 1;
                col = 1;
            } else {
                col += 1;
            }
        }
        self.interp.raise(
            self.classes.parse_error,
            &format!("{what} at line {line} column {col}"),
        )
    }

    fn peek(&self) -> Option<u8> {
        self.src.get(self.pos).copied()
    }

    fn skip_ws(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\n' | b'\r')) {
            self.pos += 1;
        }
    }

    fn expect_word(&mut self, word: &str) -> Result<(), Flow> {
        if self.src[self.pos..].starts_with(word.as_bytes()) {
            self.pos += word.len();
            Ok(())
        } else {
            Err(self.error("unexpected token"))
        }
    }

    fn value(&mut self) -> EvalResult {
        match self.peek() {
            Some(b'{') => self.object(),
            Some(b'[') => self.array(),
            Some(b'"') => Ok(variant(self.classes.string, Value::string(self.string()?))),
            Some(b't') => {
                self.expect_word("true")?;
                Ok(variant(self.classes.boolean, Value::Bool(true)))
            }
            Some(b'f') => {
                self.expect_word("false")?;
                Ok(variant(self.classes.boolean, Value::Bool(false)))
            }
            Some(b'n') => {
                self.expect_word("null")?;
                Ok(self.interp.variant_singleton(self.classes.null))
            }
            Some(b'-' | b'0'..=b'9') => self.number(),
            Some(_) => Err(self.error("unexpected token")),
            None => Err(self.error("unexpected end of input")),
        }
    }

    fn enter(&mut self) -> Result<(), Flow> {
        self.depth += 1;
        if self.depth > self.max_nesting {
            return Err(self.error(&format!(
                "nesting of {} is too deep (max_nesting: {})",
                self.depth, self.max_nesting
            )));
        }
        Ok(())
    }

    fn object(&mut self) -> EvalResult {
        self.enter()?;
        self.pos += 1;
        let mut members = ValueMap::default();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(variant(
                self.classes.object,
                Value::Hash(Rc::new(crate::value::HashData::from(members))),
            ));
        }
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(self.error("expected a string key"));
            }
            let key = self.string()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(self.error("expected ':'"));
            }
            self.pos += 1;
            self.skip_ws();
            let v = self.value()?;
            members.insert(Value::string(key), v);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    break;
                }
                Some(_) => return Err(self.error("expected ',' or '}'")),
                None => return Err(self.error("unexpected end of input")),
            }
        }
        self.depth -= 1;
        Ok(variant(
            self.classes.object,
            Value::Hash(Rc::new(crate::value::HashData::from(members))),
        ))
    }

    fn array(&mut self) -> EvalResult {
        self.enter()?;
        self.pos += 1;
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(variant(self.classes.array, Value::array(items)));
        }
        loop {
            self.skip_ws();
            items.push(self.value()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    break;
                }
                Some(_) => return Err(self.error("expected ',' or ']'")),
                None => return Err(self.error("unexpected end of input")),
            }
        }
        self.depth -= 1;
        Ok(variant(self.classes.array, Value::array(items)))
    }

    fn number(&mut self) -> EvalResult {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        let int_start = self.pos;
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.pos += 1;
        }
        let digits = &self.src[int_start..self.pos];
        if digits.is_empty() || (digits.len() > 1 && digits[0] == b'0') {
            return Err(self.error("invalid number"));
        }
        let digits_len = digits.len();
        let mut is_float = false;
        if self.peek() == Some(b'.') {
            is_float = true;
            self.pos += 1;
            let frac_start = self.pos;
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
            if self.pos == frac_start {
                return Err(self.error("invalid number"));
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            is_float = true;
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            let exp_start = self.pos;
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
            if self.pos == exp_start {
                return Err(self.error("invalid number"));
            }
        }
        let text = std::str::from_utf8(&self.src[start..self.pos]).unwrap_or("0");
        if is_float && self.raw {
            return Ok(variant(
                self.classes.number,
                Value::string(text.to_string()),
            ));
        }
        if is_float {
            let f = number_float(text).ok_or_else(|| self.error("invalid number"))?;
            // Past a Float's range: infinity, which `JSON.generate` refuses
            // to write, so a value read could not be written back (#1133).
            // (Below its range, zero: finite, as other parsers take it.)
            if !f.is_finite() {
                self.pos = start;
                return Err(self.error("number out of range"));
            }
            Ok(variant(self.classes.number, Value::Float(f)))
        } else {
            // An integer: an `Int`, or an `Integer` (exact) when too large,
            // of at most `MAX_INTEGER_DIGITS` digits.
            if digits_len > MAX_INTEGER_DIGITS {
                self.pos = start;
                return Err(
                    self.error(&format!("integer of more than {MAX_INTEGER_DIGITS} digits"))
                );
            }
            match text.parse::<i64>() {
                Ok(i) => Ok(variant(self.classes.number, Value::Int(i))),
                Err(_) => Ok(variant(
                    self.classes.number,
                    crate::interp::parse_integer(text, 10),
                )),
            }
        }
    }

    /// A string literal starting at the opening quote.
    fn string(&mut self) -> Result<String, Flow> {
        self.pos += 1;
        let mut out = String::new();
        loop {
            let start = self.pos;
            while let Some(b) = self.peek() {
                if b == b'"' || b == b'\\' || b < 0x20 {
                    break;
                }
                self.pos += 1;
            }
            out.push_str(
                std::str::from_utf8(&self.src[start..self.pos])
                    .map_err(|_| self.error("invalid UTF-8"))?,
            );
            match self.peek() {
                Some(b'"') => {
                    self.pos += 1;
                    return Ok(out);
                }
                Some(b'\\') => {
                    self.pos += 1;
                    let c = self
                        .peek()
                        .ok_or_else(|| self.error("unexpected end of input"))?;
                    self.pos += 1;
                    match c {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{8}'),
                        b'f' => out.push('\u{c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let mut code = self.hex4()?;
                            if (0xD800..0xDC00).contains(&code) {
                                // A high surrogate: with the low one that
                                // follows, a pair; unpaired, U+FFFD, and
                                // what follows is read on its own (#973),
                                // as an unpaired low one is below.
                                match self.low_surrogate_next() {
                                    Some(low) => {
                                        self.pos += 6;
                                        code = 0x10000 + ((code - 0xD800) << 10) + (low - 0xDC00);
                                    }
                                    None => code = 0xFFFD,
                                }
                            }
                            // An unpaired low surrogate is no `char`:
                            // U+FFFD.
                            out.push(char::from_u32(code).unwrap_or('\u{FFFD}'));
                        }
                        _ => return Err(self.error("invalid escape")),
                    }
                }
                Some(_) => return Err(self.error("control character in string")),
                None => return Err(self.error("unexpected end of input")),
            }
        }
    }

    /// The low surrogate a `\uDC00`–`\uDFFF` escape at the position
    /// holds, without moving past it; `None` for anything else.
    fn low_surrogate_next(&self) -> Option<u32> {
        let rest = self.src.get(self.pos..self.pos + 6)?;
        if &rest[..2] != b"\\u" {
            return None;
        }
        let code = rest[2..]
            .iter()
            .try_fold(0u32, |n, &b| Some(n * 16 + (b as char).to_digit(16)?))?;
        (0xDC00..0xE000).contains(&code).then_some(code)
    }

    fn hex4(&mut self) -> Result<u32, Flow> {
        let mut code = 0u32;
        for _ in 0..4 {
            let d = self
                .peek()
                .and_then(|b| (b as char).to_digit(16))
                .ok_or_else(|| self.error("invalid Unicode escape"))?;
            code = code * 16 + d;
            self.pos += 1;
        }
        Ok(code)
    }
}

// ----- generation ---------------------------------------------------------------

fn generate(
    interp: &Interp,
    v: &Value,
    indent: Option<&str>,
    out: &mut String,
    depth: usize,
) -> Result<(), Flow> {
    if depth > MAX_NESTING {
        return Err(generator_error(
            interp,
            &format!("nesting of {depth} is too deep"),
        ));
    }
    match v {
        Value::Nil => out.push_str("null"),
        Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Value::Int(i) => out.push_str(&i.to_string()),
        Value::BigInt(b) => out.push_str(&b.to_string()),
        Value::Float(f) => {
            if !f.is_finite() {
                return Err(generator_error(
                    interp,
                    &format!("{} not allowed in JSON", crate::interp::format_float(*f)),
                ));
            }
            out.push_str(&crate::interp::format_float(*f));
        }
        Value::Str(s) => escape(s, out),
        Value::Short(s) => escape(s.as_str(), out),
        Value::Symbol(s) => escape(&interp.symbol_name(*s), out),
        Value::Array(items) => {
            generate_seq(interp, items.values().iter(), indent, out, depth)?;
        }
        Value::Set(items) => {
            generate_seq(interp, items.iter(), indent, out, depth)?;
        }
        Value::Hash(h) => {
            let mut members = Vec::with_capacity(h.len());
            for (k, v) in h.as_map().iter() {
                let key = match k {
                    Value::Str(s) => s.to_string(),
                    Value::Short(s) => s.as_str().to_string(),
                    Value::Symbol(s) => interp.symbol_name(*s).to_string(),
                    other => interp.to_s(other)?.to_string(),
                };
                members.push((key, v.clone()));
            }
            generate_map(interp, &members, indent, out, depth)?;
        }
        Value::Class(c) => escape(&interp.program.world.class(*c).name, out),
        // (What `JSON.decode` reads back: RFC 3339 in UTC, and Base64.)
        Value::Time(t) => escape(&super::time::json_time(t), out),
        Value::Bytes(b) => {
            use base64::Engine;
            escape(
                &base64::engine::general_purpose::STANDARD.encode(&b[..]),
                out,
            )
        }
        Value::Duration(_) | Value::Range(_) | Value::Regexp(_) => escape(&interp.to_s(v)?, out),
        Value::Object(o) => {
            let class = interp.program.world.class(o.class);
            let world = &interp.program.world;
            // The ids of `quarz_ir::JSON_STD_CLASSES`' objects, never a
            // program's class of the name.
            let native = |name: &str| {
                (quarz_ir::JSON_STD_CLASSES.iter())
                    .position(|e| e.1 == name)
                    .and_then(|i| world.json_native_classes.get(i).copied().flatten())
            };
            // `JSON::Value` is generated as the document it represents.
            if let Some(value_class) = class.variant_of {
                if Some(value_class) == native("JSON::Value") {
                    let field = o.field(0);
                    return match (class.short_name(), field) {
                        ("Null", _) => {
                            out.push_str("null");
                            Ok(())
                        }
                        (_, Some(inner)) => generate(interp, &inner, indent, out, depth),
                        _ => Ok(()),
                    };
                }
            }
            // An object whose class conforms to `JSON::Serializable` as a
            // run-time test sees it, for every value of the class
            // (`RtWorld::json_serializable`, #1333): its `to_json`,
            // dispatched by the requirement's id, the text kept as it is.
            // Not a class conforming only through a conditional extension,
            // whose bound this value may not meet.
            if world.json_serializable.binary_search(&o.class).is_ok() {
                let req = interp.std_method("JSON::Serializable#to_json");
                let r = interp.send_by_id(v, req, smallvec::SmallVec::from([]), None)?;
                out.push_str(&interp.to_s(&r)?);
                return Ok(());
            }
            // In a compile-time run, a class that is a `JSON::Serializable`
            // by its declarations but whose `to_json` a later statement is
            // still to generate (its witness row has none yet): an error,
            // as a call of a method without its body is, never its fields.
            if interp.reflect.borrow().is_some() {
                if let Some(req) = (quarz_ir::STD_METHOD_IDS.iter())
                    .position(|e| e.0 == "JSON::Serializable#to_json")
                    .and_then(|i| world.std_method_ids.get(i).copied().flatten())
                {
                    if world.witness_row(o.class, req) == Some(None) {
                        return Err(interp.err_compile_time(&format!(
                            "`to_json` of `{}` has no body at compile time: `JSON.generate` writes a `JSON::Serializable` by it, which a later `static` statement generates (docs/14)",
                            class.name
                        )));
                    }
                }
            }
            // The standard library's classes the generator writes itself
            // (`quarz_ir::JSON_STD_CLASSES`): a `Date` (#884) as
            // `JSON.decode` reads it back, its ISO 8601 text; a `Decimal`
            // or a value of a subclass of it as a number, its scale kept,
            // by `Decimal#to_s` itself (an override does not change it).
            if Some(o.class) == native("Date") {
                escape(&interp.to_s(v)?, out);
                return Ok(());
            }
            if native("Decimal").is_some_and(|d| world.class_is_a(o.class, d)) {
                let mid = interp.std_method("Decimal#to_s");
                let r =
                    interp.invoke(mid, v.clone(), smallvec::SmallVec::from([]), vec![], None)?;
                out.push_str(&interp.to_s(&r)?);
                return Ok(());
            }
            if class.kind == RtClassKind::Variant && o.field_count() == 0 {
                escape(class.short_name(), out);
                return Ok(());
            }
            if interp.program.world.is_exception_class(o.class) {
                escape(&interp.to_s(v)?, out);
                return Ok(());
            }
            let members: Vec<(String, Value)> = class
                .ivars
                .iter()
                .zip(interp.logical_values(o))
                .map(|(f, v)| (f.name.clone(), v))
                .collect();
            generate_map(interp, &members, indent, out, depth)?;
        }
        other => {
            if crate::verify::enabled() {
                verify_std_class(interp, other, quarz_ir::JsonWrite::Refused);
            }
            return Err(generator_error(
                interp,
                &format!("cannot generate JSON for {}", interp.class_name(other)),
            ));
        }
    }
    if crate::verify::enabled() {
        verify_std_class(interp, v, quarz_ir::JsonWrite::Itself);
    }
    Ok(())
}

/// Under `QUARZ_VERIFY`: a value that is not an object, which the
/// generator wrote (`Itself`) or refused (`Refused`) by its kind, is of a
/// class `quarz_ir::JSON_STD_CLASSES` gives that outcome (or of a cog's
/// `native class`, refused), the rule the checker reads
/// (`World::json_written_as`, #1333); else a violation, so that the table
/// and this match cannot drift apart. An object (written as one) is of
/// no class the table gives as `Itself` or `Refused`, whose values the
/// runtime holds itself: one is an object made by an argument-less `new`
/// of such a class (#1342).
fn verify_std_class(interp: &Interp, v: &Value, done: quarz_ir::JsonWrite) {
    let world = &interp.program.world;
    let c = interp.class_of(v);
    if matches!(v, Value::Object(_)) {
        let listed = (quarz_ir::JSON_STD_CLASSES.iter())
            .zip(&world.json_native_classes)
            .find(|(e, id)| {
                **id == Some(c) && e.2 != quarz_ir::JsonWrite::ItselfUnlessSerializable
            });
        if let Some((e, _)) = listed {
            interp.violated(format!(
                "`JSON.generate` wrote an object of `{}`, whose values quarz_ir::JSON_STD_CLASSES gives as {:?}, never objects (#1342)",
                e.1, e.2
            ));
        }
        return;
    }
    let listed = (quarz_ir::JSON_STD_CLASSES.iter())
        .zip(&world.json_native_classes)
        .find(|(_, id)| **id == Some(c))
        .map(|(e, _)| e.2);
    let native = matches!(v, Value::Native(_));
    let ok = match listed {
        Some(w) => w == done,
        None => native && done == quarz_ir::JsonWrite::Refused,
    };
    if !ok {
        interp.violated(format!(
            "`JSON.generate` {} a `{}`, which quarz_ir::JSON_STD_CLASSES gives as {listed:?}",
            if done == quarz_ir::JsonWrite::Refused {
                "refused"
            } else {
                "wrote"
            },
            world.class(c).name
        ));
    }
}

fn generate_seq<'a>(
    interp: &Interp,
    items: impl ExactSizeIterator<Item = &'a Value>,
    indent: Option<&str>,
    out: &mut String,
    depth: usize,
) -> Result<(), Flow> {
    if items.len() == 0 {
        out.push_str("[]");
        return Ok(());
    }
    out.push('[');
    for (k, item) in items.enumerate() {
        if k > 0 {
            out.push(',');
        }
        newline(indent, out, depth + 1);
        generate(interp, item, indent, out, depth + 1)?;
    }
    newline(indent, out, depth);
    out.push(']');
    Ok(())
}

fn generate_map(
    interp: &Interp,
    members: &[(String, Value)],
    indent: Option<&str>,
    out: &mut String,
    depth: usize,
) -> Result<(), Flow> {
    if members.is_empty() {
        out.push_str("{}");
        return Ok(());
    }
    out.push('{');
    for (k, (key, value)) in members.iter().enumerate() {
        if k > 0 {
            out.push(',');
        }
        newline(indent, out, depth + 1);
        escape(key, out);
        out.push(':');
        if indent.is_some() {
            out.push(' ');
        }
        generate(interp, value, indent, out, depth + 1)?;
    }
    newline(indent, out, depth);
    out.push('}');
    Ok(())
}

fn newline(indent: Option<&str>, out: &mut String, depth: usize) {
    if let Some(unit) = indent {
        out.push('\n');
        for _ in 0..depth {
            out.push_str(unit);
        }
    }
}

fn escape(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

fn generator_error(interp: &Interp, message: &str) -> Flow {
    match classes(interp) {
        Ok(c) => interp.raise(c.generator_error, message),
        Err(_) => interp.raise(interp.program.exc.runtime_error, message),
    }
}
