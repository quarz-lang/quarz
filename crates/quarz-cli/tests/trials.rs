//! The checker's trials leave nothing: the programs in `trials/` are a
//! matrix of the sites where a check is tried and undone (an overload's
//! candidate, a kept fit, the passes of a call on a type not known yet,
//! a literal typed alone, an operator's probe, a `for` as `each` calls,
//! `super`, a union receiver's pass) by what the check undone writes (a
//! variable declared, a narrowing, a `new`, a spread block parameter, an
//! empty literal, a `!` call rebinding, a symbol given as a variant).
//!
//! The rule: a discarded check leaves nothing. Each program behaves as
//! if only the checks that are kept had been made, which is its `.out`,
//! and the trials' oracle (`QUARZ_VERIFY_TRIALS`, `trial_oracle.rs` in
//! quarz-types) finds the checker's state after each undo as it was
//! where the trial began.
//!
//! A program's header names the sites it must reach (`# sites: A; B`,
//! the oracle's names) and the cells it skips. One with a `# check only`
//! line ends in errors or is about a warning: its `.out` is what `quarz
//! check` reports. One with a `# keeps a lazy body` line has trials the
//! oracle does not compare.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// The leaks the oracle knows and lists without failing, each an open
/// issue; any other number is a leak that came back.
const KNOWN_LEAKS: [u32; 0] = [];

const ORACLE: &str = "trial oracle: ";

fn dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/trials")
}

/// `quarz COMMAND NAME`, run in `trials/` (a diagnostic then names the
/// file as the `.out` does).
fn quarz(command: &str, name: &str, oracle: bool) -> Output {
    let mut c = Command::new(env!("CARGO_BIN_EXE_quarz"));
    c.arg(command)
        .arg(name)
        .current_dir(dir())
        .env("QUARZ_NO_CACHE", "1")
        .env_remove("QUARZ_VERIFY_TRIALS");
    if oracle {
        c.env("QUARZ_VERIFY_TRIALS", "list");
    }
    c.output().expect("run quarz")
}

/// The number after `known leak #` in an oracle's line.
fn leak_number(line: &str) -> Option<u32> {
    let rest = line.split("known leak #").nth(1)?;
    let digits: String = rest.chars().take_while(char::is_ascii_digit).collect();
    digits.parse().ok()
}

/// What is wrong with one program, as lines; none when it passes.
fn failures_of(name: &str) -> Vec<String> {
    let mut failures = Vec::new();
    let path = dir().join(name);
    let source = std::fs::read_to_string(&path).unwrap();
    let header: Vec<&str> = source
        .lines()
        .take_while(|l| l.starts_with('#'))
        .map(|l| l.trim_start_matches('#').trim())
        .collect();
    let check_only = header.contains(&"check only");
    // (A trial that kept a lazily checked body is not compared.)
    let keeps_lazy_body = header.contains(&"keeps a lazy body");
    let sites: Vec<&str> = header
        .iter()
        .filter_map(|l| l.strip_prefix("sites:"))
        .flat_map(|l| l.split(';'))
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .collect();
    if sites.is_empty() {
        failures.push("no `# sites:` line in the header".to_string());
    }
    let want = match std::fs::read_to_string(path.with_extension("out")) {
        Ok(want) => want,
        Err(e) => {
            failures.push(format!("no .out: {e}"));
            return failures;
        }
    };

    // The check, under the oracle.
    let checked = quarz("check", name, true);
    let stderr = String::from_utf8_lossy(&checked.stderr);
    let (oracle, diagnostics): (Vec<&str>, Vec<&str>) =
        stderr.lines().partition(|l| l.starts_with(ORACLE));
    for line in &oracle {
        let not_compared = line.contains("not compared") && !keeps_lazy_body;
        if line.contains("left changed") || not_compared {
            failures.push(format!("the oracle: {line}"));
        }
        if line.contains("known leak")
            && !leak_number(line).is_some_and(|n| KNOWN_LEAKS.contains(&n))
        {
            failures.push(format!("a leak that is not in KNOWN_LEAKS: {line}"));
        }
    }
    for site in &sites {
        let prefix = format!("{ORACLE}{site}:");
        if !oracle.iter().any(|l| l.starts_with(&prefix)) {
            failures.push(format!("the site `{site}` is not reached"));
        }
    }

    if check_only {
        let mut got = String::from_utf8_lossy(&checked.stdout).into_owned();
        for line in &diagnostics {
            got.push_str(line);
            got.push('\n');
        }
        if got != want {
            failures.push(format!(
                "`quarz check` reports\n{got}and the .out is\n{want}"
            ));
        }
        return failures;
    }
    // (`a_kept_lazy_bodys_builder_record_survives_the_discard` has its one
    // warning.)
    if !checked.status.success() || name != WARNS && !diagnostics.is_empty() {
        failures.push(format!(
            "`quarz check` ({}) reports\n{}",
            checked.status,
            diagnostics.join("\n")
        ));
    }

    // The run, as any program's.
    let ran = quarz("run", name, false);
    if !ran.status.success() {
        failures.push(format!(
            "`quarz run` failed ({}): {}",
            ran.status,
            String::from_utf8_lossy(&ran.stderr)
        ));
    }
    let got = String::from_utf8_lossy(&ran.stdout);
    if got != want {
        failures.push(format!("`quarz run` prints\n{got}and the .out is\n{want}"));
    }
    failures
}

#[test]
fn a_discarded_check_leaves_nothing() {
    let mut names: Vec<String> = std::fs::read_dir(dir())
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .filter(|n| n.ends_with(".qz"))
        .collect();
    names.sort();
    assert!(!names.is_empty(), "no program in {}", dir().display());
    let mut report = String::new();
    for name in &names {
        for failure in failures_of(name) {
            report.push_str(&format!("{name}: {failure}\n"));
        }
    }
    assert!(report.is_empty(), "\n{report}");
}

/// The one program that is right and has a warning.
const WARNS: &str = "drain_lazy.qz";

/// The warning of `drain_lazy.qz`, which `check` and a run print once
/// (#2280): the record a kept lazy body wrote survives the discard
/// around it.
#[test]
fn a_kept_lazy_bodys_builder_record_survives_the_discard() {
    for command in ["check", "run"] {
        let out = quarz(command, WARNS, false);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success()
                && stderr.matches("warning:").count() == 1
                && stderr
                    .contains("drain_lazy.qz:23:3: warning: this copies the builder's contents"),
            "{command}: {stderr}"
        );
    }
}
