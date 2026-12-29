//! `std/js.qz`: the bridge to JavaScript (#1681), in a module
//! `quarz build --js` makes. A `JS::Value` holds a handle into the glue's
//! table of JS values (`glue.mjs`, `bridge`): an index and a generation,
//! packed in its one field. The glue's imports (`quarz_js`) do the JS
//! side. Each is wrapped there so that no JS exception crosses a wasm
//! frame: it returns a status, and for a throw the handle of what JS
//! threw, which becomes a `JS::Error`.
//!
//! Elsewhere (natively, and in a WASI module) the imports are stubs that
//! answer `NO_BRIDGE`, and every native raises `NotImplementedError`.

use crate::interp::{EvalResult, Flow, Interp, NativeFn};
use crate::value::*;

use super::string;

// What an import returns.
const OK: i32 = 0;
/// JS threw: the handle of what it threw is in `out`.
const THREW: i32 = 1;
/// A handle released already (its generation moved on).
const STALE: i32 = 2;
/// Not the kind of value the import reads (`as_*`).
const WRONG_TYPE: i32 = 3;
/// A string with a lone surrogate.
const NOT_UNICODE: i32 = 4;
/// `JSON.stringify` gave `undefined`.
const NO_TEXT: i32 = 5;
// (6: an error without such a string property, `text`'s error modes:
// `read_text` gives it back as it does any status it does not handle.)
/// Not a `--js` module: no bridge.
const NO_BRIDGE: i32 = 7;

// `constant`'s values.
const GLOBAL: u32 = 0;
const UNDEFINED: u32 = 1;
const NULL: u32 = 2;

// `text`'s modes.
/// The string itself, for a JS string (`as_string`).
const AS_STRING: u32 = 0;
/// `String(value)` (`to_s`).
const TO_S: u32 = 1;
/// `JSON.stringify(value)`.
const STRINGIFY: u32 = 2;
/// What `inspect` shows, which runs no JS.
const DESCRIBE: u32 = 3;
/// An error's `message` (`String(error)` without one), `name`, `stack`.
const MESSAGE: u32 = 4;
const NAME: u32 = 5;
const STACK: u32 = 6;

/// `typeof`'s answers, by the code the glue gives.
const TYPEOF: [&str; 8] = [
    "undefined",
    "object",
    "boolean",
    "number",
    "bigint",
    "string",
    "symbol",
    "function",
];

/// JS's `Number.MAX_SAFE_INTEGER`.
const MAX_SAFE: i64 = (1 << 53) - 1;

/// Where an import writes its result: a handle (index, generation), a
/// length, a flag or a code in the first word; a number over both.
type Out = [u32; 2];

/// A handle into the glue's table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Handle {
    index: u32,
    generation: u32,
}

impl Handle {
    fn of(out: &Out) -> Handle {
        Handle {
            index: out[0],
            generation: out[1],
        }
    }

    fn pack(self) -> i64 {
        ((u64::from(self.generation) << 32) | u64::from(self.index)) as i64
    }

    fn unpack(n: i64) -> Handle {
        Handle {
            index: n as u32,
            generation: ((n as u64) >> 32) as u32,
        }
    }
}

/// The glue's imports, or their stubs where there is no glue: the same
/// signatures either way, so that the code above them is built (and
/// linted) on every target.
macro_rules! imports {
    ($(fn $name:ident($($p:ident: $t:ty),* $(,)?);)*) => {
        #[cfg(all(target_family = "wasm", feature = "jspi"))]
        mod sys {
            #[link(wasm_import_module = "quarz_js")]
            unsafe extern "C" {
                $(pub fn $name($($p: $t),*) -> i32;)*
            }
        }
        // (Natively, `await` raises before reaching its imports.)
        #[cfg(not(all(target_family = "wasm", feature = "jspi")))]
        #[allow(unused_variables, dead_code)]
        mod sys {
            $(
                /// # Safety
                /// None needed: a stub.
                pub unsafe fn $name($($p: $t),*) -> i32 {
                    super::NO_BRIDGE
                }
            )*
        }
    };
}

imports! {
    fn constant(which: u32, out: *mut u32);
    fn number(n: f64, out: *mut u32);
    fn boolean(b: u32, out: *mut u32);
    fn string(ptr: *const u8, len: usize, out: *mut u32);
    fn bytes(ptr: *const u8, len: usize, out: *mut u32);
    fn get(i: u32, g: u32, ptr: *const u8, len: usize, out: *mut u32);
    fn get_index(i: u32, g: u32, n: f64, out: *mut u32);
    fn set(i: u32, g: u32, ptr: *const u8, len: usize, vi: u32, vg: u32, out: *mut u32);
    fn has(i: u32, g: u32, ptr: *const u8, len: usize, out: *mut u32);
    fn remove(i: u32, g: u32, ptr: *const u8, len: usize, out: *mut u32);
    fn call(i: u32, g: u32, ptr: *const u8, len: usize, args: *const u32, argc: usize, out: *mut u32);
    fn invoke(i: u32, g: u32, args: *const u32, argc: usize, out: *mut u32);
    fn construct(i: u32, g: u32, args: *const u32, argc: usize, out: *mut u32);
    fn type_of(i: u32, g: u32, out: *mut u32);
    fn instance_of(i: u32, g: u32, ci: u32, cg: u32, out: *mut u32);
    fn is(i: u32, g: u32, j: u32, h: u32, out: *mut u32);
    fn hash(i: u32, g: u32, out: *mut u32);
    fn text(i: u32, g: u32, mode: u32, out: *mut u32);
    fn take(ptr: *mut u8);
    fn read_number(i: u32, g: u32, out: *mut u32);
    fn read_bool(i: u32, g: u32, out: *mut u32);
    fn read_bytes(i: u32, g: u32, out: *mut u32);
    fn array(args: *const u32, n: usize, out: *mut u32);
    fn object(pairs: *const u32, n: usize, out: *mut u32);
    fn parse(ptr: *const u8, len: usize, out: *mut u32);
    fn release(i: u32, g: u32);
    fn await_promise(i: u32, g: u32, op: u32, out: *mut u32);
    fn respond(i: u32, g: u32, out: *mut u32);
    fn respond_error(ptr: *const u8, len: usize, out: *mut u32);
    fn body_started(out: *mut u32);
    fn body_ended(out: *mut u32);
    fn generation(i: u32, out: *mut u32);
}

pub fn register(m: &mut super::Registry<NativeFn>) {
    native!(m, "JS::Value.new", |i, _, _| Err(i.err_type(
        "internal error: a checker bug: `JS::Value.new` was called"
    )));
    native!(m, "JS.global", |i, _, _| constant_value(i, GLOBAL));
    native!(m, "JS.undefined", |i, _, _| constant_value(i, UNDEFINED));
    native!(m, "JS.null", |i, _, _| constant_value(i, NULL));
    native!(m, "JS.array", |i, _, a| {
        let mut temps = Temps::default();
        let mut words = Vec::new();
        match a.arg(0) {
            Value::Array(values) => {
                for v in values.iter() {
                    push(&mut words, arg_handle(i, &v, &mut temps)?);
                }
            }
            v => return Err(i.err_type(&format!("not an array: {}", i.class_name(v)))),
        }
        let mut out = Out::default();
        let s = unsafe { sys::array(words.as_ptr(), words.len() / 2, out.as_mut_ptr()) };
        made(i, s, &out)
    });
    native!(m, "JS.object", |i, _, a| {
        let mut temps = Temps::default();
        let mut words = Vec::new();
        match a.arg(0) {
            Value::Hash(pairs) => {
                for (k, v) in pairs.as_map().iter() {
                    push(&mut words, arg_handle(i, k, &mut temps)?);
                    push(&mut words, arg_handle(i, v, &mut temps)?);
                }
            }
            v => return Err(i.err_type(&format!("not a hash: {}", i.class_name(v)))),
        }
        let mut out = Out::default();
        let s = unsafe { sys::object(words.as_ptr(), words.len() / 4, out.as_mut_ptr()) };
        made(i, s, &out)
    });
    native!(m, "JS.from_arg", |i, _, a| {
        let v = a.arg(0);
        if js_handle(i, v)?.is_some() {
            return Ok(v.clone());
        }
        // (The handle made goes to the new value, not to `temps`.)
        let mut temps = Temps::default();
        let h = arg_handle(i, v, &mut temps)?;
        temps.0.clear();
        Ok(wrap(i, h))
    });
    native!(m, "JS.json_text", |i, _, a| {
        let h = handle_of(i, a.arg(0))?;
        match read_text(i, h, STRINGIFY)? {
            Ok(text) => Ok(Value::string(text)),
            Err(NO_TEXT) => Err(i.err_type(&format!(
                "JSON.stringify gives no text for a JS {}",
                type_name(i, h)?
            ))),
            Err(s) => Err(unexpected(i, s)),
        }
    });
    native!(m, "JS.parse", |i, _, a| {
        let text = string(i, a.arg(0), "text")?;
        let mut out = Out::default();
        let s = unsafe { sys::parse(text.as_ptr(), text.len(), out.as_mut_ptr()) };
        made(i, s, &out)
    });

    native!(m, "JS::Value#get", |i, r, a| {
        let h = handle_of(i, r)?;
        let name = string(i, a.arg(0), "name")?;
        let mut out = Out::default();
        let s = unsafe {
            sys::get(
                h.index,
                h.generation,
                name.as_ptr(),
                name.len(),
                out.as_mut_ptr(),
            )
        };
        made(i, s, &out)
    });
    native!(m, "JS::Value#set", |i, r, a| {
        let h = handle_of(i, r)?;
        let name = string(i, a.arg(0), "name")?;
        let mut temps = Temps::default();
        let v = arg_handle(i, a.arg(1), &mut temps)?;
        let mut out = Out::default();
        let s = unsafe {
            sys::set(
                h.index,
                h.generation,
                name.as_ptr(),
                name.len(),
                v.index,
                v.generation,
                out.as_mut_ptr(),
            )
        };
        check(i, s, &out)?;
        Ok(Value::Nil)
    });
    native!(m, "JS::Value#[]", |i, r, a| {
        let h = handle_of(i, r)?;
        let index = super::int(i, a.arg(0), "index")?;
        let mut out = Out::default();
        let s = unsafe { sys::get_index(h.index, h.generation, index as f64, out.as_mut_ptr()) };
        made(i, s, &out)
    });
    native!(m, "JS::Value#has?", |i, r, a| {
        let (h, name) = (handle_of(i, r)?, string(i, a.arg(0), "name")?);
        let mut out = Out::default();
        let s = unsafe {
            sys::has(
                h.index,
                h.generation,
                name.as_ptr(),
                name.len(),
                out.as_mut_ptr(),
            )
        };
        check(i, s, &out)?;
        Ok(Value::Bool(out[0] != 0))
    });
    native!(m, "JS::Value#delete", |i, r, a| {
        let (h, name) = (handle_of(i, r)?, string(i, a.arg(0), "name")?);
        let mut out = Out::default();
        let s = unsafe {
            sys::remove(
                h.index,
                h.generation,
                name.as_ptr(),
                name.len(),
                out.as_mut_ptr(),
            )
        };
        check(i, s, &out)?;
        Ok(Value::Bool(out[0] != 0))
    });
    native!(m, "JS::Value#call", |i, r, a| {
        let h = handle_of(i, r)?;
        let name = string(i, a.arg(0), "method")?;
        let mut temps = Temps::default();
        let words = arg_words(i, &a.pos[1..], &mut temps)?;
        let mut out = Out::default();
        let s = unsafe {
            sys::call(
                h.index,
                h.generation,
                name.as_ptr(),
                name.len(),
                words.as_ptr(),
                words.len() / 2,
                out.as_mut_ptr(),
            )
        };
        made(i, s, &out)
    });
    native!(m, "JS::Value#invoke", |i, r, a| {
        let h = handle_of(i, r)?;
        let mut temps = Temps::default();
        let words = arg_words(i, &a.pos, &mut temps)?;
        let mut out = Out::default();
        let s = unsafe {
            sys::invoke(
                h.index,
                h.generation,
                words.as_ptr(),
                words.len() / 2,
                out.as_mut_ptr(),
            )
        };
        made(i, s, &out)
    });
    native!(m, "JS::Value#construct", |i, r, a| {
        let h = handle_of(i, r)?;
        let mut temps = Temps::default();
        let words = arg_words(i, &a.pos, &mut temps)?;
        let mut out = Out::default();
        let s = unsafe {
            sys::construct(
                h.index,
                h.generation,
                words.as_ptr(),
                words.len() / 2,
                out.as_mut_ptr(),
            )
        };
        made(i, s, &out)
    });
    native!(m, "JS::Value#typeof", |i, r, _| {
        let h = handle_of(i, r)?;
        Ok(Value::string(type_name(i, h)?.to_string()))
    });
    native!(m, "JS::Value#null?", |i, r, _| {
        let h = handle_of(i, r)?;
        let mut out = Out::default();
        let mut null = Out::default();
        let s = unsafe { sys::constant(NULL, null.as_mut_ptr()) };
        check(i, s, &null)?;
        let null = Owned(Handle::of(&null));
        let s = unsafe {
            sys::is(
                h.index,
                h.generation,
                null.0.index,
                null.0.generation,
                out.as_mut_ptr(),
            )
        };
        check(i, s, &out)?;
        Ok(Value::Bool(out[0] != 0))
    });
    native!(m, "JS::Value#instance_of?", |i, r, a| {
        let h = handle_of(i, r)?;
        let c = handle_of(i, a.arg(0))?;
        let mut out = Out::default();
        let s = unsafe {
            sys::instance_of(
                h.index,
                h.generation,
                c.index,
                c.generation,
                out.as_mut_ptr(),
            )
        };
        check(i, s, &out)?;
        Ok(Value::Bool(out[0] != 0))
    });
    native!(m, "JS::Value#as_string", |i, r, _| {
        let h = handle_of(i, r)?;
        match read_text(i, h, AS_STRING)? {
            Ok(text) => Ok(Value::string(text)),
            Err(WRONG_TYPE) => Err(wrong_type(i, h, "a string")),
            Err(NOT_UNICODE) => Err(not_unicode(i)),
            Err(s) => Err(unexpected(i, s)),
        }
    });
    native!(m, "JS::Value#as_float", |i, r, _| {
        Ok(Value::Float(number_of(i, handle_of(i, r)?)?))
    });
    native!(m, "JS::Value#as_int", |i, r, _| {
        let n = number_of(i, handle_of(i, r)?)?;
        if n.fract() != 0.0 || n.abs() > MAX_SAFE as f64 {
            return Err(i.raise(
                i.program.exc.range_error,
                &format!("not a safe integer: {n}"),
            ));
        }
        Ok(Value::Int(n as i64))
    });
    native!(m, "JS::Value#as_bool", |i, r, _| {
        let h = handle_of(i, r)?;
        let mut out = Out::default();
        let s = unsafe { sys::read_bool(h.index, h.generation, out.as_mut_ptr()) };
        if s == WRONG_TYPE {
            return Err(wrong_type(i, h, "a boolean"));
        }
        check(i, s, &out)?;
        Ok(Value::Bool(out[0] != 0))
    });
    native!(m, "JS::Value#as_bytes", |i, r, _| {
        let h = handle_of(i, r)?;
        let mut out = Out::default();
        let s = unsafe { sys::read_bytes(h.index, h.generation, out.as_mut_ptr()) };
        if s == WRONG_TYPE {
            return Err(wrong_type(
                i,
                h,
                "a Uint8Array, an ArrayBuffer or a view of one",
            ));
        }
        check(i, s, &out)?;
        Ok(Value::bytes(taken(out[0])))
    });
    native!(m, "JS::Value#to_s", |i, r, _| {
        let h = handle_of(i, r)?;
        match read_text(i, h, TO_S)? {
            Ok(text) => Ok(Value::string(text)),
            Err(NOT_UNICODE) => Err(not_unicode(i)),
            Err(s) => Err(unexpected(i, s)),
        }
    });
    native!(m, "JS::Value#inspect", |i, r, _| {
        let h = handle_of(i, r)?;
        match read_text(i, h, DESCRIBE)? {
            Ok(text) => Ok(Value::string(text)),
            Err(s) => Err(unexpected(i, s)),
        }
    });
    native!(m, "JS::Value#same_value?", |i, r, a| {
        let h = handle_of(i, r)?;
        let o = handle_of(i, a.arg(0))?;
        let mut out = Out::default();
        let s = unsafe {
            sys::is(
                h.index,
                h.generation,
                o.index,
                o.generation,
                out.as_mut_ptr(),
            )
        };
        check(i, s, &out)?;
        Ok(Value::Bool(out[0] != 0))
    });
    native!(m, "JS::Value#js_hash", |i, r, _| {
        let h = handle_of(i, r)?;
        let mut out = Out::default();
        let s = unsafe { sys::hash(h.index, h.generation, out.as_mut_ptr()) };
        check(i, s, &out)?;
        // (Spread over an Int: the glue's hash is 32 bits.)
        Ok(Value::Int(
            (u64::from(out[0]).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 1) as i64,
        ))
    });
    native!(m, "JS.serve_with", |i, _, a| {
        if !cfg!(all(target_family = "wasm", feature = "jspi")) {
            return Err(unexpected(i, NO_BRIDGE));
        }
        let run = super::block(i, &a)?;
        let mut served = i.served.borrow_mut();
        if served.is_some() {
            return Err(
                i.err_runtime("JS.serve was called already: call it once, at the top level")
            );
        }
        *served = Some(run);
        Ok(Value::Nil)
    });
    native!(m, "JS.respond", |i, _, a| {
        let h = handle_of(i, a.arg(0))?;
        let mut out = Out::default();
        let s = unsafe { sys::respond(h.index, h.generation, out.as_mut_ptr()) };
        check(i, s, &out)?;
        Ok(Value::Nil)
    });
    native!(m, "JS.respond_error", |i, _, a| {
        let message = string(i, a.arg(0), "message")?;
        let mut out = Out::default();
        let s = unsafe { sys::respond_error(message.as_ptr(), message.len(), out.as_mut_ptr()) };
        check(i, s, &out)?;
        Ok(Value::Nil)
    });
    native!(m, "JS.body_started", |i, _, _| {
        let mut out = Out::default();
        let s = unsafe { sys::body_started(out.as_mut_ptr()) };
        check(i, s, &out)?;
        Ok(Value::Nil)
    });
    native!(m, "JS.body_ended", |i, _, _| {
        let mut out = Out::default();
        let s = unsafe { sys::body_ended(out.as_mut_ptr()) };
        check(i, s, &out)?;
        Ok(Value::Nil)
    });
    native!(m, "JS::Value#await", |i, r, _| {
        let h = handle_of(i, r)?;
        await_value(i, h)
    });
    native!(m, "JS::Value#release", |i, r, _| {
        // A stale handle was released already (a value its instance
        // forgot, 1b): nothing to do.
        let h = handle_of(i, r)?;
        unsafe { sys::release(h.index, h.generation) };
        Ok(Value::Nil)
    });
}

/// Handles the bridge made for a call's arguments (from Quarz values, not
/// the `JS::Value`s given), released when the call is over.
#[derive(Default)]
struct Temps(Vec<Handle>);

impl Drop for Temps {
    fn drop(&mut self) {
        for h in &self.0 {
            unsafe { sys::release(h.index, h.generation) };
        }
    }
}

/// One handle the native holds for itself, released at its end.
struct Owned(Handle);

impl Drop for Owned {
    fn drop(&mut self) {
        unsafe { sys::release(self.0.index, self.0.generation) };
    }
}

fn push(words: &mut Vec<u32>, h: Handle) {
    words.push(h.index);
    words.push(h.generation);
}

/// `args` as the handles the glue reads, two words each.
fn arg_words(i: &Interp, args: &[Value], temps: &mut Temps) -> Result<Vec<u32>, Flow> {
    let mut words = Vec::with_capacity(args.len() * 2);
    for v in args {
        push(&mut words, arg_handle(i, v, temps)?);
    }
    Ok(words)
}

/// A `JS::Arg` as a handle: a `JS::Value`'s own, or a new one in `temps`.
fn arg_handle(i: &Interp, v: &Value, temps: &mut Temps) -> Result<Handle, Flow> {
    if let Some(h) = js_handle(i, v)? {
        return Ok(h);
    }
    let mut out = Out::default();
    let o = out.as_mut_ptr();
    let s = unsafe {
        match v {
            Value::Nil => sys::constant(NULL, o),
            Value::Bool(b) => sys::boolean(u32::from(*b), o),
            Value::Int(n) => {
                if n.unsigned_abs() > MAX_SAFE as u64 {
                    return Err(i.raise(
                        i.program.exc.range_error,
                        &format!("{n} is not a safe integer, which a JS number holds exactly"),
                    ));
                }
                sys::number(*n as f64, o)
            }
            Value::Float(f) => sys::number(*f, o),
            Value::Bytes(b) => sys::bytes(b.as_ptr(), b.len(), o),
            _ => match v.as_str() {
                Some(text) => sys::string(text.as_ptr(), text.len(), o),
                None => {
                    return Err(i.err_type(&format!(
                        "not a JS::Arg (nil, Bool, Int, Float, String, Bytes or JS::Value): {}",
                        i.class_name(v)
                    )))
                }
            },
        }
    };
    check(i, s, &out)?;
    let h = Handle::of(&out);
    temps.0.push(h);
    Ok(h)
}

/// `v`'s handle when it is a `JS::Value`.
fn js_handle(i: &Interp, v: &Value) -> Result<Option<Handle>, Flow> {
    match v {
        Value::Object(o) if o.class == i.program.rt.js_value => match o.field(0) {
            Some(Value::Int(n)) => Ok(Some(Handle::unpack(n))),
            _ => Err(i.err_type("internal error: a JS::Value without its handle")),
        },
        _ => Ok(None),
    }
}

/// The receiver's (or an argument's) handle.
fn handle_of(i: &Interp, v: &Value) -> Result<Handle, Flow> {
    js_handle(i, v)?.ok_or_else(|| i.err_type(&format!("not a JS::Value: {}", i.class_name(v))))
}

/// A new `JS::Value` holding `h`, which it releases when it goes.
fn wrap(i: &Interp, h: Handle) -> Value {
    let class = i.program.rt.js_value;
    let obj = Object::with_nil_fields(class, 1);
    obj.set_field(0, Value::Int(h.pack()));
    Value::Object(obj)
}

/// The value an import made, by its status.
fn made(i: &Interp, s: i32, out: &Out) -> EvalResult {
    check(i, s, out)?;
    Ok(wrap(i, Handle::of(out)))
}

fn constant_value(i: &Interp, which: u32) -> EvalResult {
    let mut out = Out::default();
    let s = unsafe { sys::constant(which, out.as_mut_ptr()) };
    made(i, s, &out)
}

/// An import's status as a result: a throw as `JS::Error`.
fn check(i: &Interp, s: i32, out: &Out) -> Result<(), Flow> {
    match s {
        OK => Ok(()),
        THREW => Err(js_error(i, Handle::of(out))),
        _ => Err(unexpected(i, s)),
    }
}

/// A status no caller expected: a released handle, no bridge, or a bug.
fn unexpected(i: &Interp, s: i32) -> Flow {
    match s {
        STALE => i.err_type("a JS::Value used after its handle was released"),
        NO_BRIDGE => i.raise(
            i.program.exc.not_implemented,
            "the JS bridge exists only in a --js module",
        ),
        _ => i.err_type(&format!("internal error: the JS bridge answered {s}")),
    }
}

/// What JS threw, held by `h`, as a `JS::Error`.
fn js_error(i: &Interp, h: Handle) -> Flow {
    let field = |text: Result<Result<String, i32>, Flow>| match text {
        Ok(Ok(t)) => Value::string(t),
        _ => Value::Nil,
    };
    let message = match read_text(i, h, MESSAGE) {
        Ok(Ok(t)) => t,
        _ => "a JS value that gives no message".to_string(),
    };
    let name = field(read_text(i, h, NAME));
    let stack = field(read_text(i, h, STACK));
    let class = i.program.exc.js_error;
    let e = i.make_exception(class, &message);
    if let Value::Object(o) = &e {
        for (f, v) in [
            ("js_name", name),
            ("js_stack", stack),
            ("value", wrap(i, h)),
        ] {
            match i.field_index(class, f) {
                Some(n) => o.set_field(n, v),
                None => {
                    return i.err_type(&format!("internal error: JS::Error has no field `{f}`"))
                }
            }
        }
    }
    Flow::Raise(e)
}

/// A `JS::Error` for a JS string that is not valid Unicode.
fn not_unicode(i: &Interp) -> Flow {
    i.raise(
        i.program.exc.js_error,
        "not valid Unicode: the JS string has a lone surrogate (its toWellFormed() replaces them)",
    )
}

/// A `TypeError` for an `as_*` of a value of another kind.
fn wrong_type(i: &Interp, h: Handle, wanted: &str) -> Flow {
    match type_name(i, h) {
        Ok(t) => i.err_type(&format!("not {wanted}: a JS {t}")),
        Err(f) => f,
    }
}

/// JS's `typeof` of `h`.
fn type_name(i: &Interp, h: Handle) -> Result<&'static str, Flow> {
    let mut out = Out::default();
    let s = unsafe { sys::type_of(h.index, h.generation, out.as_mut_ptr()) };
    check(i, s, &out)?;
    TYPEOF
        .get(out[0] as usize)
        .copied()
        .ok_or_else(|| unexpected(i, -1))
}

/// The number `h` holds, for a JS number.
fn number_of(i: &Interp, h: Handle) -> Result<f64, Flow> {
    let mut out = Out::default();
    let s = unsafe { sys::read_number(h.index, h.generation, out.as_mut_ptr()) };
    if s == WRONG_TYPE {
        return Err(wrong_type(i, h, "a number"));
    }
    check(i, s, &out)?;
    Ok(f64::from_bits(
        u64::from(out[0]) | (u64::from(out[1]) << 32),
    ))
}

/// A text of `h` (`mode`): the string, or a status the caller decides
/// on (`WRONG_TYPE`, ...); a throw or a released handle as a flow.
fn read_text(i: &Interp, h: Handle, mode: u32) -> Result<Result<String, i32>, Flow> {
    let mut out = Out::default();
    let s = unsafe { sys::text(h.index, h.generation, mode, out.as_mut_ptr()) };
    match s {
        OK => {
            let bytes = taken(out[0]);
            String::from_utf8(bytes).map(Ok).map_err(|_| {
                i.err_type("internal error: the JS bridge gave text that is not UTF-8")
            })
        }
        THREW | STALE | NO_BRIDGE => Err(check(i, s, &out).unwrap_err()),
        other => Ok(Err(other)),
    }
}

/// The `len` bytes the last import left with the glue.
fn taken(len: u32) -> Vec<u8> {
    let mut buf = vec![0u8; len as usize];
    unsafe { sys::take(buf.as_mut_ptr()) };
    buf
}

/// `await`: the task waits, as for any host operation, until the glue
/// delivers the promise's settlement between two runs of the loop
/// (`quarz_complete`, with the settled value's index in the status:
/// itself when fulfilled, `-1 - index` when rejected). A task that stops
/// waiting (cancelled) gives the operation up: a settlement that came
/// already is released here, and a later one by the glue, which
/// `quarz_complete` refuses.
#[cfg(target_family = "wasm")]
fn await_value(i: &Interp, h: Handle) -> EvalResult {
    let id = i.current_task().id;
    let op = i.sched.borrow_mut().start_host_op(id);
    let mut out = Out::default();
    let s = unsafe { sys::await_promise(h.index, h.generation, op, out.as_mut_ptr()) };
    if s != OK {
        i.sched.borrow_mut().abandon_host_op(op);
        check(i, s, &out)?;
    }
    loop {
        let done = i.sched.borrow_mut().take_host_result(op);
        if let Some(r) = done {
            return settled(i, r.status);
        }
        if let Err(e) = i.park() {
            let done = i.sched.borrow_mut().abandon_host_op(op);
            if let Some(r) = done {
                let s = settled_handle(r.status).0;
                unsafe { sys::release(s.index, s.generation) };
            }
            return Err(e);
        }
    }
}

#[cfg(not(target_family = "wasm"))]
fn await_value(i: &Interp, _: Handle) -> EvalResult {
    Err(unexpected(i, NO_BRIDGE))
}

/// A settlement's handle, and whether it was a rejection.
#[cfg(target_family = "wasm")]
fn settled_handle(status: i32) -> (Handle, bool) {
    let (index, rejected) = if status < 0 {
        ((-1 - i64::from(status)) as u32, true)
    } else {
        (status as u32, false)
    };
    let mut out = Out::default();
    unsafe { sys::generation(index, out.as_mut_ptr()) };
    (
        Handle {
            index,
            generation: out[0],
        },
        rejected,
    )
}

/// The value a promise settled with, or its rejection as `JS::Error`.
#[cfg(target_family = "wasm")]
fn settled(i: &Interp, status: i32) -> EvalResult {
    match settled_handle(status) {
        (h, false) => Ok(wrap(i, h)),
        (h, true) => Err(js_error(i, h)),
    }
}

/// An event's value, from the handle the glue made for it (`quarz_event`).
#[cfg(target_family = "wasm")]
pub(crate) fn event_value(i: &Interp, index: u32, generation: u32) -> Value {
    wrap(i, Handle { index, generation })
}
