//! Bytes and Bytes::Builder.

use crate::rc::{BytesBuf, Rc};
use std::borrow::Cow;
use std::cell::RefCell;

use crate::interp::{Args, EvalResult, Flow, Interp, NativeFn};
use crate::value::*;

use super::{block, int, string};

pub fn register(m: &mut super::Registry<NativeFn>) {
    register_secret(m);
    native!(m, "Bytes.new", |_, _, _| Ok(Value::bytes(Vec::new())));
    native!(m, "Bytes.[]", |i, _, a| {
        let mut out = Vec::with_capacity(a.pos.len());
        for v in a.pos.iter() {
            out.push(byte(i, v)?);
        }
        Ok(Value::bytes(out))
    });
    native!(m, "Bytes.from", |i, _, a| match a.arg(0) {
        Value::Array(items) => {
            let mut out = Vec::with_capacity(items.len());
            for v in items.iter() {
                out.push(byte(i, &v)?);
            }
            Ok(Value::bytes(out))
        }
        other => Err(i.err_type(&format!(
            "Bytes.from takes an Array[Int], got {}",
            i.class_name(other)
        ))),
    });
    native!(m, "Bytes.from_hex", |i, _, a| {
        let text = string(i, a.arg(0), "hex")?;
        let digits: Vec<u8> = text.bytes().filter(|b| !b.is_ascii_whitespace()).collect();
        if !digits.len().is_multiple_of(2) || !digits.iter().all(u8::is_ascii_hexdigit) {
            return Err(i.err_arg(&format!("invalid hex string {:?}", text)));
        }
        let out = digits
            .chunks(2)
            .map(|pair| {
                let hi = (pair[0] as char).to_digit(16).unwrap() as u8;
                let lo = (pair[1] as char).to_digit(16).unwrap() as u8;
                hi << 4 | lo
            })
            .collect();
        Ok(Value::bytes(out))
    });
    native!(m, "Bytes.build", |i, _, a| {
        let b = block(i, &a)?;
        let builder = Rc::new(RefCell::new(BytesBuf::new()));
        i.call_block(
            &b,
            smallvec::SmallVec::from([Value::BytesBuilder(builder.clone())]),
        )?;
        let out = builder.borrow_mut().finish();
        Ok(Value::Bytes(out))
    });

    native!(m, "Bytes#each", bytes_each);
    native!(m, "Bytes#each_byte", bytes_each);
    native!(m, "Bytes#[]", |i, r, a| {
        let data = bs(i, r)?;
        match a.arg(0) {
            Value::Int(idx) => match offset(&data, *idx) {
                Some(k) => Ok(Value::Int(data[k] as i64)),
                None => Err(i.err_index(&format!("index {idx} out of bounds"))),
            },
            Value::Range(range) => match super::string::range_bounds(i, range, data.len())? {
                Some((lo, hi)) => Ok(Value::bytes_of(&data[lo..hi])),
                None => Err(i.err_index("range out of bounds")),
            },
            other => Err(i.err_type(&format!(
                "Bytes#[] takes an Int or Range, got {}",
                i.class_name(other)
            ))),
        }
    });
    native!(m, "Bytes#slice", |i, r, a| {
        let data = bs(i, r)?;
        let start = int(i, a.arg(0), "start")?;
        let len = int(i, a.arg(1), "length")?.max(0) as usize;
        let start = match offset(&data, start) {
            Some(k) => k,
            None if start == data.len() as i64 => data.len(),
            None => return Err(i.err_index(&format!("index {start} out of bounds"))),
        };
        let end = (start + len).min(data.len());
        Ok(Value::bytes_of(&data[start..end]))
    });
    native!(m, "Bytes#+", |i, r, a| {
        let mut out = bs(i, r)?.to_vec();
        out.extend_from_slice(&bs(i, a.arg(0))?);
        Ok(Value::bytes(out))
    });
    native!(m, "Bytes#<=>", |i, r, a| {
        Ok(Value::Int(bs(i, r)?.cmp(&bs(i, a.arg(0))?) as i64))
    });
    native!(m, "Bytes#hash", |i, r, _| {
        use std::hash::Hasher;
        let mut h = std::collections::hash_map::DefaultHasher::new();
        // (Its length as a 64-bit word on every target: `value::hash_len`.)
        let b = bs(i, r)?;
        crate::value::hash_len(b.len(), &mut h);
        h.write(&b);
        Ok(Value::Int((h.finish() >> 1) as i64))
    });
    native!(m, "Bytes#reverse", |i, r, _| {
        let mut out = bs(i, r)?.to_vec();
        out.reverse();
        Ok(Value::bytes(out))
    });
    native!(m, "Bytes#to_a", |i, r, _| {
        Ok(Value::array(
            bs(i, r)?.iter().map(|b| Value::Int(*b as i64)).collect(),
        ))
    });
    native!(m, "Bytes#decode", |i, r, a| {
        let data = bs(i, r)?;
        let encoding = match a.pos.first() {
            Some(v) => string(i, v, "encoding")?,
            None => "UTF-8",
        };
        match decode(&data, encoding) {
            Some(Ok(s)) => Ok(Value::str(&s)),
            Some(Err(at)) => Err(i.err_arg(&format!(
                "invalid {} byte sequence at offset {at}",
                encoding.to_uppercase()
            ))),
            None => Err(i.err_arg(&format!("unknown encoding {:?}", encoding))),
        }
    });
    native!(m, "Bytes#decode?", |i, r, _| {
        Ok(match std::str::from_utf8(&bs(i, r)?) {
            Ok(s) => Value::str(s),
            Err(_) => Value::Nil,
        })
    });
    native!(m, "Bytes#hex", |i, r, _| {
        Ok(Value::string(
            bs(i, r)?.iter().map(|b| format!("{b:02x}")).collect(),
        ))
    });
    native!(m, "Bytes#to_s", |i, r, _| {
        Ok(Value::string(inspect_bytes(&bs(i, r)?)))
    });
    native!(m, "Bytes#inspect", |i, r, _| {
        Ok(Value::string(inspect_bytes(&bs(i, r)?)))
    });

    native!(m, "Bytes::Builder.new", |_, _, _| {
        Ok(Value::BytesBuilder(Rc::new(RefCell::new(BytesBuf::new()))))
    });
    // (`<<` and `push`: `fast!` in `fast.rs`, #1284.)
    native!(m, "Bytes::Builder#size", |i, r, _| {
        Ok(Value::Int(bb(i, r)?.borrow().len() as i64))
    });
    native!(m, "Bytes::Builder#empty?", |i, r, _| {
        Ok(Value::Bool(bb(i, r)?.borrow().is_empty()))
    });
    native!(m, "Bytes::Builder#clear", |i, r, _| {
        bb(i, r)?.borrow_mut().clear();
        Ok(r.clone())
    });
    native!(m, "Bytes::Builder#to_bytes", |i, r, _| {
        Ok(Value::bytes_of(&bb(i, r)?.borrow()))
    });
    native!(m, "Bytes::Builder#drain", |i, r, _| {
        Ok(Value::Bytes(bb(i, r)?.borrow_mut().finish()))
    });
    native!(m, "Bytes::Builder#snapshot", |i, r, _| {
        Ok(Value::bytes_of(&bb(i, r)?.borrow()))
    });
    native!(m, "Bytes::Builder#to_s", |i, r, _| {
        Ok(Value::string(inspect_bytes(&bb(i, r)?.borrow())))
    });
    native!(m, "Bytes::Builder#inspect", |i, r, _| {
        Ok(Value::string(inspect_bytes(&bb(i, r)?.borrow())))
    });

    native!(m, "String#to_bytes", string_to_bytes);
    native!(m, "String#b", string_to_bytes);
    native!(m, "String#encode", |i, r, a| {
        let text = string(i, r, "receiver")?;
        let encoding = match a.pos.first() {
            Some(v) => string(i, v, "encoding")?,
            None => "UTF-8",
        };
        match encode(text, encoding) {
            Some(Ok(bytes)) => Ok(Value::bytes_of(&bytes)),
            Some(Err(c)) => Err(i.err_arg(&format!(
                "{c:?} cannot be encoded in {}",
                encoding.to_uppercase()
            ))),
            None => Err(i.err_arg(&format!("unknown encoding {:?}", encoding))),
        }
    });
}

/// `String#to_bytes` and `String#b`: the UTF-8 bytes.
fn string_to_bytes(interp: &Interp, recv: &Value, _: Args) -> EvalResult {
    Ok(Value::bytes_of(
        string(interp, recv, "receiver")?.as_bytes(),
    ))
}

/// `Bytes#==`: whether `other` is a byte string with the bytes `b`. The
/// one definition of a byte string's equality: `Bytes#==`, `Value`'s
/// equality and identity (`Value::identical`), and so `Object#!=` on a
/// byte string, which negates it (#1035).
pub fn equal(b: &[u8], other: &Value) -> bool {
    // (The same bytes, a byte string compared with itself: none read.)
    matches!(other, Value::Bytes(o) if std::ptr::eq(&**o, b) || **o == *b)
}

/// Whether `hay` starts with `p`, ends with it, or holds it: `String`'s
/// and `Bytes`' `start_with?`, `end_with?` and `include?` with a plain
/// argument, the same on a string's bytes (UTF-8: a byte prefix, suffix
/// or substring of valid text is a text one) and on a byte string's
/// (#1036).
pub fn starts_with(hay: &[u8], p: &[u8]) -> bool {
    hay.starts_with(p)
}

pub fn ends_with(hay: &[u8], p: &[u8]) -> bool {
    hay.ends_with(p)
}

pub fn contains(hay: &[u8], p: &[u8]) -> bool {
    memchr::memmem::find(hay, p).is_some()
}

pub(super) fn bs(interp: &Interp, v: &Value) -> Result<Rc<[u8]>, Flow> {
    match v {
        Value::Bytes(b) => Ok(b.clone()),
        _ => Err(interp.err_type(&format!("expected Bytes, got {}", interp.class_name(v)))),
    }
}

fn bb<'a>(interp: &Interp, v: &'a Value) -> Result<&'a Rc<RefCell<BytesBuf>>, Flow> {
    match v {
        Value::BytesBuilder(b) => Ok(b),
        _ => Err(interp.err_type("expected a Bytes::Builder")),
    }
}

fn byte(interp: &Interp, v: &Value) -> Result<u8, Flow> {
    let n = int(interp, v, "byte")?;
    u8::try_from(n).map_err(|_| {
        interp.raise(
            interp.program.exc.range_error,
            &format!("{n} is not a byte (0..255)"),
        )
    })
}

pub(super) fn offset(data: &[u8], idx: i64) -> Option<usize> {
    let n = data.len() as i64;
    let k = if idx < 0 { n + idx } else { idx };
    (0..n).contains(&k).then_some(k as usize)
}

fn bytes_each(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    let data = bs(interp, recv)?;
    let b = block(interp, &args)?;
    let rb = interp.repeated_block(&b);
    for byte in data.iter() {
        rb.call(interp, smallvec::SmallVec::from([Value::Int(*byte as i64)]))?;
    }
    Ok(Value::Nil)
}

/// `Bytes::Builder#<<` and `#push`, every overload (a byte, `Bytes`, a
/// `String`), where its twin (`fast.rs`) declines: what the twin does
/// not answer raises here (a byte out of 0..255, a receiver of another
/// kind).
pub(super) fn builder_push(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    let builder = bb(interp, recv)?;
    match args.arg(0) {
        Value::Bytes(b) => builder.borrow_mut().extend_from_slice(b),
        v if v.is_str() => builder
            .borrow_mut()
            .extend_from_slice(v.as_str().unwrap_or("").as_bytes()),
        v => {
            let b = byte(interp, v)?;
            builder.borrow_mut().push(b);
        }
    }
    Ok(recv.clone())
}

/// Decode `data` in `encoding`; `None` for an unknown encoding, `Err(at)`
/// for an invalid sequence at byte `at`. Borrowed where the text's UTF-8
/// is `data` itself (#1984).
fn decode<'a>(data: &'a [u8], encoding: &str) -> Option<Result<Cow<'a, str>, usize>> {
    match encoding.to_ascii_uppercase().as_str() {
        "UTF-8" | "UTF8" => Some(
            std::str::from_utf8(data)
                .map(Cow::Borrowed)
                .map_err(|e| e.valid_up_to()),
        ),
        "ASCII" | "US-ASCII" => Some(match data.iter().position(|b| !b.is_ascii()) {
            Some(at) => Err(at),
            None => std::str::from_utf8(data)
                .map(Cow::Borrowed)
                .map_err(|e| e.valid_up_to()),
        }),
        "ISO-8859-1" | "LATIN1" | "LATIN-1" => Some(Ok(Cow::Owned(latin1(data)))),
        _ => None,
    }
}

/// The text whose characters are the bytes `data` (ISO-8859-1). Not
/// inlined: inside `decode` the same loop took 22 % more instructions than
/// here (64 KiB of ASCII).
#[inline(never)]
fn latin1(data: &[u8]) -> String {
    data.iter().map(|b| *b as char).collect()
}

/// Encode `text` in `encoding`; `None` for an unknown encoding, `Err(c)`
/// for a character it does not have. Borrowed where the bytes are the
/// text's own (#1984).
fn encode<'a>(text: &'a str, encoding: &str) -> Option<Result<Cow<'a, [u8]>, char>> {
    match encoding.to_ascii_uppercase().as_str() {
        "UTF-8" | "UTF8" => Some(Ok(Cow::Borrowed(text.as_bytes()))),
        "ASCII" | "US-ASCII" => Some(match text.chars().find(|c| !c.is_ascii()) {
            Some(c) => Err(c),
            None => Ok(Cow::Borrowed(text.as_bytes())),
        }),
        "ISO-8859-1" | "LATIN1" | "LATIN-1" => {
            let mut out = Vec::with_capacity(text.len());
            for c in text.chars() {
                match u8::try_from(c as u32) {
                    Ok(b) => out.push(b),
                    Err(_) => return Some(Err(c)),
                }
            }
            Some(Ok(Cow::Owned(out)))
        }
        _ => None,
    }
}

/// `b"..."` with printable ASCII kept and everything else escaped.
pub fn inspect_bytes(data: &[u8]) -> String {
    let mut out = String::with_capacity(data.len() + 3);
    out.push_str("b\"");
    for &b in data {
        match b {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            b'\n' => out.push_str("\\n"),
            b'\t' => out.push_str("\\t"),
            b'\r' => out.push_str("\\r"),
            0x20..=0x7e => out.push(b as char),
            _ => out.push_str(&format!("\\x{b:02x}")),
        }
    }
    out.push('"');
    out
}

/// The contents of `buf`, copied at their size, then cleared in it: its
/// whole allocation, with what longer contents left past these.
fn copied_and_cleared(buf: &mut BytesBuf) -> Vec<u8> {
    let contents = buf.to_vec();
    buf.extend_to_capacity();
    clear_bytes(buf);
    contents
}

/// `Bytes::Secret` (#963): bytes the runtime clears on `wipe` and on the
/// last release (`value::SecretBytes`). Its constructors that need a
/// module are `Crypto.random_secret` and `Base64.decode_secret`.
fn register_secret(m: &mut super::Registry<NativeFn>) {
    native!(m, "Bytes::Secret.of", |i, _, a| match a.arg(0) {
        Value::Bytes(b) => Ok(secret(b.to_vec())),
        Value::BytesBuilder(b) => {
            // (The builder is left empty, its cleared buffer freed here.)
            let mut taken = std::mem::take(&mut *b.borrow_mut());
            Ok(secret(copied_and_cleared(&mut taken)))
        }
        v => Err(i.err_type(&format!(
            "a secret is made of Bytes or a Bytes::Builder, not {}",
            i.class_name(v)
        ))),
    });
    native!(m, "Bytes::Secret.join", |i, _, a| {
        // quarz#1015: the parts' sizes summed first, then one buffer of
        // the final size written once, so that no buffer outgrown stays
        // uncleared. Plain parts are read as they are (not cleared).
        let Value::Array(items) = a.arg(0) else {
            return Err(i.err_type(&format!(
                "Bytes::Secret.join takes an Array, got {}",
                i.class_name(a.arg(0))
            )));
        };
        let parts: Vec<Value> = items.iter().collect();
        let mut total = 0usize;
        for v in &parts {
            total += match v {
                Value::Secret(_) => {
                    let s = secret_of(i, v)?;
                    if s.wiped() {
                        return Err(wiped(i));
                    }
                    s.size()
                }
                Value::Bytes(b) => b.len(),
                v => match v.as_str() {
                    Some(t) => t.len(),
                    None => {
                        return Err(i.err_type(&format!(
                            "a part of Bytes::Secret.join must be Bytes, a String or a Bytes::Secret, got {}",
                            i.class_name(v)
                        )))
                    }
                },
            };
        }
        let mut buf = Vec::with_capacity(total);
        for v in &parts {
            match v {
                Value::Secret(_) => {
                    // (Wiped by another task since the check above: the
                    // buffer written so far is cleared.)
                    if secret_of(i, v)?
                        .with(|b| buf.extend_from_slice(b))
                        .is_none()
                    {
                        clear_bytes(&mut buf);
                        return Err(wiped(i));
                    }
                }
                Value::Bytes(b) => buf.extend_from_slice(b),
                v => buf.extend_from_slice(v.as_str().unwrap_or("").as_bytes()),
            }
        }
        debug_assert_eq!(buf.len(), total);
        Ok(secret(buf))
    });
    native!(m, "Bytes::Secret#size", |i, r, _| {
        Ok(Value::Int(secret_of(i, r)?.size() as i64))
    });
    native!(m, "Bytes::Secret#wipe", |i, r, _| {
        secret_of(i, r)?.wipe();
        Ok(Value::Nil)
    });
    native!(m, "Bytes::Secret#wiped?", |i, r, _| {
        Ok(Value::Bool(secret_of(i, r)?.wiped()))
    });
    native!(m, "Bytes::Secret#==", |i, r, a| {
        let x = secret_of(i, r)?;
        let Some(SecretVal::Bytes(y)) = (match a.arg(0) {
            Value::Secret(other) => Some(&**other),
            _ => None,
        }) else {
            if x.wiped() {
                return Err(wiped(i));
            }
            return Ok(Value::Bool(false));
        };
        // Raises for a wiped one, itself included (`Value`'s `==`, which
        // cannot raise, differs there: `SecretVal::same_contents`).
        let same = SecretBytes::equal(x, y).ok_or_else(|| wiped(i))?;
        Ok(Value::Bool(same))
    });
    native!(m, "Bytes::Secret#expose_bytes", |i, r, _| {
        let x = secret_of(i, r)?;
        // (Straight into the result: a copy on the way would be freed with
        // the secret still in it.)
        x.with(Value::bytes_of).ok_or_else(|| wiped(i))
    });
}

/// A new `Bytes::Secret` holding `buf` (made at its final size).
pub(super) fn secret(buf: Vec<u8>) -> Value {
    Value::Secret(Rc::new(SecretVal::Bytes(SecretBytes::new(buf))))
}

/// The secret bytes of a `Bytes::Secret` receiver or argument.
pub(super) fn secret_of<'a>(interp: &Interp, v: &'a Value) -> Result<&'a SecretBytes, Flow> {
    match v {
        Value::Secret(s) if matches!(&**s, SecretVal::Bytes(_)) => {
            let SecretVal::Bytes(b) = &**s else {
                unreachable!()
            };
            Ok(b)
        }
        v => Err(interp.err_type(&format!(
            "a Bytes::Secret was expected, not {}",
            interp.class_name(v)
        ))),
    }
}

/// A copy of secret input (a key, a password) that is cleared when
/// dropped: the bytes of a `Bytes::Secret`, copied under its lock so
/// that no lock is held while a native hashes or derives from them, or
/// of a `Bytes` or a `String` (#963).
pub(super) struct Cleared(pub Vec<u8>);

impl Drop for Cleared {
    fn drop(&mut self) {
        clear_bytes(&mut self.0);
    }
}

impl std::ops::Deref for Cleared {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        &self.0
    }
}

/// A secret input (a key, a password): the bytes of a `Bytes` or a
/// `String`'s UTF-8, borrowed as they are (the plain path copies
/// nothing), or of a `Bytes::Secret`, copied under its lock into a
/// `Cleared` buffer, so that no lock is held while a native hashes or
/// derives from them (#963).
pub(super) enum SecretInput<'a> {
    Borrowed(&'a [u8]),
    Copied(Cleared),
}

impl std::ops::Deref for SecretInput<'_> {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        match self {
            SecretInput::Borrowed(b) => b,
            SecretInput::Copied(c) => c,
        }
    }
}

impl SecretInput<'_> {
    /// An owned copy, cleared when dropped (for a helper thread): the
    /// secret's copy as it is, a borrowed input copied. (Argon2's, in
    /// the `crypto` feature; a TLS server's key, in the `tls` feature.)
    #[cfg_attr(not(any(feature = "crypto", feature = "tls")), allow(dead_code))]
    pub(super) fn into_owned(self) -> Cleared {
        match self {
            SecretInput::Borrowed(b) => Cleared(b.to_vec()),
            SecretInput::Copied(c) => c,
        }
    }
}

/// The bytes of a secret input `v`: a `Bytes::Secret` (a wiped one
/// raises `WipedError`), a `Bytes`, or a `String`'s UTF-8.
pub(super) fn secret_input<'a>(
    interp: &Interp,
    v: &'a Value,
    what: &str,
) -> Result<SecretInput<'a>, Flow> {
    match v {
        Value::Secret(_) => secret_of(interp, v)?
            .with(|b| SecretInput::Copied(Cleared(b.to_vec())))
            .ok_or_else(|| wiped(interp)),
        Value::Bytes(b) => Ok(SecretInput::Borrowed(b)),
        v => match v.as_str() {
            Some(s) => Ok(SecretInput::Borrowed(s.as_bytes())),
            None => Err(interp.err_type(&format!(
                "{what} must be Bytes, a String or a Bytes::Secret, got {}",
                interp.class_name(v)
            ))),
        },
    }
}

/// What a use of a wiped secret raises (but `size` and `wiped?`).
pub(super) fn wiped(interp: &Interp) -> Flow {
    interp.raise(interp.program.exc.secret_wiped, "the secret was wiped")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `Bytes::Secret.of` clears all of a builder's buffer: what longer
    /// contents left past the ones it copies too.
    #[test]
    fn a_builders_whole_buffer_is_cleared() {
        let mut buf = BytesBuf::new();
        buf.extend_from_slice(&[7; 1000]);
        buf.clear();
        buf.extend_from_slice(b"key");
        assert_eq!(copied_and_cleared(&mut buf), b"key");
        assert!(buf.len() >= 1000, "{}", buf.len());
        assert!(buf.iter().all(|&b| b == 0));
    }
}
