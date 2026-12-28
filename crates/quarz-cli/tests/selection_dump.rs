//! The selection dump (`QUARZ_DUMP_CALLS`, `selection_dump.rs` in
//! quarz-types, #2227): what each call of a checked program resolved
//! to, which `tools/check-diff.sh --calls` compares between two builds
//! of the checker.
//!
//! The programs in `selection_dump/` have the kinds of records their
//! headers do not list as missing; a program's `.calls` is the dump's lines about the program itself (not
//! the prelude's, which change with it), derived by hand from what each
//! call names, with the place of a prelude's method left out.

use std::path::{Path, PathBuf};
use std::process::Command;

fn dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/selection_dump")
}

/// `text` without the offsets after `@<prelude>:`.
fn without_prelude_offsets(text: &str) -> String {
    const MARK: &str = "@<prelude>:";
    let mut out = String::new();
    let mut rest = text;
    while let Some(i) = rest.find(MARK) {
        out.push_str(&rest[..i]);
        out.push_str("@<prelude>");
        rest = rest[i + MARK.len()..].trim_start_matches(|c: char| c.is_ascii_digit());
    }
    out + rest
}

/// `quarz check NAME.qz` in `selection_dump/` with the dump asked for:
/// whether the program checks, and the dump's lines about the program.
fn dump(name: &str) -> (bool, String) {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("selection_dump_{name}.calls"));
    let _ = std::fs::remove_file(&path);
    let file = format!("{name}.qz");
    let out = Command::new(env!("CARGO_BIN_EXE_quarz"))
        .arg("check")
        .arg(&file)
        .current_dir(dir())
        .env("QUARZ_NO_CACHE", "1")
        .env("QUARZ_DUMP_CALLS", &path)
        .output()
        .expect("run quarz");
    let all = std::fs::read_to_string(&path).expect("the dump");
    let _ = std::fs::remove_file(&path);
    // The lines are in the order of the files, then of the spans.
    let mut sorted: Vec<(&str, u32, u32)> = Vec::new();
    for line in all.lines() {
        let mut fields = line.split('\t');
        let (Some(f), Some(span)) = (fields.next(), fields.next()) else {
            panic!("a line without its fields: {line}");
        };
        if f != "?" {
            let (start, end) = span.split_once("..").expect("a span");
            sorted.push((f, start.parse().unwrap(), end.parse().unwrap()));
        }
    }
    for pair in sorted.windows(2) {
        assert!(
            pair[0].0 != pair[1].0 || (pair[0].1, pair[0].2) <= (pair[1].1, pair[1].2),
            "out of order: {pair:?}"
        );
    }
    let own: String = all
        .lines()
        .filter(|l| l.split('\t').next() == Some(file.as_str()))
        .map(|l| format!("{l}\n"))
        .collect();
    assert!(
        all.lines().any(|l| l.starts_with("<prelude>\t")),
        "the prelude's calls are in the dump"
    );
    (out.status.success(), without_prelude_offsets(&own))
}

fn expected(name: &str) -> String {
    std::fs::read_to_string(dir().join(format!("{name}.calls"))).expect("the expected dump")
}

#[test]
fn an_accepted_programs_calls_are_dumped() {
    let (ok, calls) = dump("accepted");
    assert!(ok);
    assert_eq!(calls, expected("accepted"));
}

#[test]
fn a_refused_programs_calls_are_dumped() {
    let (ok, calls) = dump("refused");
    assert!(!ok);
    assert_eq!(calls, expected("refused"));
}

/// A program refused at its declarations has no dump, the standard
/// library set it starts from being made by a check of its own or not.
#[test]
fn a_program_refused_at_its_declarations_has_no_dump() {
    let tmp = Path::new(env!("CARGO_TARGET_TMPDIR"));
    for (name, text) in [
        ("plain", "class A < Nope\nend\n"),
        ("set", "require \"test\"\nclass A < Nope\nend\n"),
    ] {
        let source = tmp.join(format!("selection_dump_declarations_{name}.qz"));
        std::fs::write(&source, text).unwrap();
        let path = tmp.join(format!("selection_dump_declarations_{name}.calls"));
        let _ = std::fs::remove_file(&path);
        let out = Command::new(env!("CARGO_BIN_EXE_quarz"))
            .arg("check")
            .arg(&source)
            .env("QUARZ_NO_CACHE", "1")
            .env("QUARZ_DUMP_CALLS", &path)
            .output()
            .expect("run quarz");
        assert!(!out.status.success());
        assert!(
            !path.exists(),
            "{name}: a dump of a program refused at its declarations"
        );
        let _ = std::fs::remove_file(&source);
    }
}
