//! What still calls a method by name (#1333's plan, step 2): a count, with
//! no behaviour changed. `QUARZ_BY_NAME=report:<path>` appends one JSON
//! line per event to `<path>`:
//!
//! - `{"kind":"site", ...}`: the lowering made a call by name for a
//!   program the checker accepted (the file, line, name and the category
//!   saying why, `quarz_lower`'s `ByName`);
//! - `{"kind":"call", ...}`: the run time resolved a call by name (the
//!   name, the receiver's class, the innermost frame), whatever made it:
//!   a site above, a method reference, or a native's own call;
//! - `{"kind":"lowered", ...}`: a lowering ran over these files, so that a
//!   part of the corpus that lowered nothing does not read as zero.
//!
//! Each line is one `write` to a file opened for appending, so processes
//! sharing the path (a cog's tests starting `quarz`) do not interleave.
//! `QUARZ_BY_NAME=strict` makes every site a compile error instead, for
//! the generator; without the variable nothing changes.

use std::io::Write as _;
use std::sync::OnceLock;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Mode {
    Off,
    Report(String),
    Strict,
}

/// The mode, read once from `QUARZ_BY_NAME`.
pub fn mode() -> &'static Mode {
    static MODE: OnceLock<Mode> = OnceLock::new();
    MODE.get_or_init(|| match std::env::var("QUARZ_BY_NAME") {
        Ok(v) if v == "strict" => Mode::Strict,
        Ok(v) => match v.strip_prefix("report:") {
            Some(path) if !path.is_empty() => Mode::Report(path.to_string()),
            _ => Mode::Off,
        },
        Err(_) => Mode::Off,
    })
}

/// Whether events are reported (`report:<path>`).
pub fn reporting() -> bool {
    matches!(mode(), Mode::Report(_))
}

/// Whether a site is a compile error (`strict`).
pub fn strict() -> bool {
    matches!(mode(), Mode::Strict)
}

/// Appends one event, made of `fields` (name, value) as a JSON object, to
/// the report file. Nothing outside `report:` mode; a failed write is
/// ignored (the count is a measurement, never the program's behaviour).
pub fn report(fields: &[(&str, &str)]) {
    let Mode::Report(path) = mode() else {
        return;
    };
    let mut line = String::from("{");
    for (i, (k, v)) in fields.iter().enumerate() {
        if i > 0 {
            line.push(',');
        }
        line.push_str(&json_string(k));
        line.push(':');
        line.push_str(&json_string(v));
    }
    line.push_str("}\n");
    if let Ok(mut f) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
    {
        let _ = f.write_all(line.as_bytes());
    }
}

fn json_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    #[test]
    fn a_field_is_escaped_as_json() {
        assert_eq!(super::json_string("a\"b\\c\nd"), "\"a\\\"b\\\\c\\nd\"");
    }
}
