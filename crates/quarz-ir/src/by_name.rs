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
//! the generator, in every lowering (a program's, the REPL's, a `static`
//! statement's); `check` lowers only the `static` statements, so strict
//! counts what `run`, `build`, `ir` and `test` lower. Without the
//! variable nothing changes; any other value is an error at start-up.

use std::io::Write as _;
use std::sync::OnceLock;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Mode {
    Off,
    /// `report:<path>`, the path made absolute at start-up (a program
    /// changing its directory does not split the report).
    Report(String),
    Strict,
}

/// The mode `QUARZ_BY_NAME` says, or why it says none: unset is `Off`;
/// `strict`; `report:<path>` with a path that opens for appending; any
/// other value is an error (a typo must not read as "no sites").
pub fn parse(value: Option<&str>) -> Result<Mode, String> {
    let Some(v) = value else {
        return Ok(Mode::Off);
    };
    if v == "strict" {
        return Ok(Mode::Strict);
    }
    let Some(path) = v.strip_prefix("report:") else {
        return Err(format!(
            "QUARZ_BY_NAME={v:?}: expected `strict` or `report:<path>` (#1333's count)"
        ));
    };
    if path.is_empty() {
        return Err("QUARZ_BY_NAME=report: needs a path".to_string());
    }
    let abs = std::path::absolute(path).map_err(|e| format!("QUARZ_BY_NAME: {path}: {e}"))?;
    std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(&abs)
        .map_err(|e| format!("QUARZ_BY_NAME: cannot append to {}: {e}", abs.display()))?;
    Ok(Mode::Report(abs.to_string_lossy().into_owned()))
}

/// The mode, read once from `QUARZ_BY_NAME`. A process that has not
/// checked it at start-up (`check_env`), a test harness, takes a bad
/// value as `Off`.
pub fn mode() -> &'static Mode {
    MODE.get_or_init(|| parse(std::env::var("QUARZ_BY_NAME").ok().as_deref()).unwrap_or(Mode::Off))
}

static MODE: OnceLock<Mode> = OnceLock::new();

/// Reads `QUARZ_BY_NAME` at the command's start: its mode, or the message
/// of a value that says none, which the command reports and exits with.
pub fn check_env() -> Result<(), String> {
    let mode = parse(std::env::var("QUARZ_BY_NAME").ok().as_deref())?;
    let _ = MODE.set(mode);
    Ok(())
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
/// ignored (the count is a measurement, never the program's behaviour;
/// the path was opened at start-up).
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
    use super::{parse, Mode};

    /// An unknown value, or a report path that does not open, is an error,
    /// not "off" (#1382's review).
    #[test]
    fn a_bad_value_is_an_error() {
        assert_eq!(parse(None), Ok(Mode::Off));
        assert_eq!(parse(Some("strict")), Ok(Mode::Strict));
        for bad in [
            "bogus",
            "STRICT",
            "strict ",
            "report:",
            "report:/nonexistent/dir/x.jsonl",
        ] {
            assert!(parse(Some(bad)).is_err(), "{bad}");
        }
        let dir = std::env::temp_dir();
        assert!(parse(Some(&format!("report:{}", dir.display()))).is_err());
    }

    #[test]
    fn a_field_is_escaped_as_json() {
        assert_eq!(super::json_string("a\"b\\c\nd"), "\"a\\\"b\\\\c\\nd\"");
    }
}
