//! #1344 (decided 2026-12-04, R-type′): the probes of the designs reviewed
//! on quarz#1345, of #1344's evidence and of #1407's review
//! (`refute1407_*`), with the verdict the rule gives each
//! (`union_tables/verdicts.txt`: file, `refused` or `accepted`, and a note:
//! what main did with the probe as written, and for the five sound
//! programs the rule refuses, the accepted cost and its issue). A probe
//! that fails on main is refused. An accepted one runs: exit 0 with no
//! uncaught error under `QUARZ_VERIFY=1`, except `refute1407_t1.qz`, whose
//! last line raises its own `IndexError` (an empty array's `[0]`), and
//! prints what the `.out` beside it says (checked by hand, #1479).

use std::path::Path;
use std::process::Command;

/// Whether a program printed `want`, an `.out`'s text, in which a line
/// `<hash>` stands for an object's identity hash (any integer: it changes
/// with the allocator and the build).
fn same_output(got: &str, want: &str) -> bool {
    got.lines().count() == want.lines().count()
        && got
            .lines()
            .zip(want.lines())
            .all(|(g, w)| g == w || (w == "<hash>" && g.parse::<i64>().is_ok()))
}

/// The programs that run and print a wrong value on main, with the issue
/// that fixes them: no `.out` pins what they print until it does (#1479).
const WRONG_OUTPUT: &[(&str, u32)] = &[
    ("refute1345b_s1.qz", 1642),
    ("product/ext__interp__param.qz", 1642),
];

#[test]
fn every_union_table_probe_has_its_verdict() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/union_tables");
    let verdicts = std::fs::read_to_string(dir.join("verdicts.txt")).unwrap();
    let cases: Vec<(String, String)> = verdicts
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| {
            let mut f = l.split('\t');
            (f.next().unwrap().to_string(), f.next().unwrap().to_string())
        })
        .collect();
    assert!(cases.len() >= 406, "{} cases", cases.len());
    let wrong: Vec<String> = std::thread::scope(|s| {
        let chunks: Vec<_> = cases.chunks(cases.len().div_ceil(8)).collect();
        let handles: Vec<_> = chunks
            .into_iter()
            .map(|chunk| {
                let dir = &dir;
                s.spawn(move || {
                    let mut wrong = Vec::new();
                    for (file, verdict) in chunk {
                        let out = Command::new(env!("CARGO_BIN_EXE_quarz"))
                            .args(["check", file])
                            .current_dir(dir)
                            .env("QUARZ_NO_CACHE", "1")
                            .output()
                            .unwrap();
                        let err = String::from_utf8_lossy(&out.stderr);
                        let refused = !out.status.success() && err.contains("error:");
                        let ok = match verdict.as_str() {
                            // (A refused probe prints nothing to pin: an
                            // `.out` beside it is stale.)
                            "refused" => refused && !dir.join(file.replace(".qz", ".out")).exists(),
                            "accepted" if out.status.success() => {
                                let run = Command::new(env!("CARGO_BIN_EXE_quarz"))
                                    .args(["run", file])
                                    .current_dir(dir)
                                    .env("QUARZ_NO_CACHE", "1")
                                    .env("QUARZ_VERIFY", "1")
                                    .output()
                                    .unwrap();
                                let err = String::from_utf8_lossy(&run.stderr);
                                let ran = if file == "refute1407_t1.qz" {
                                    err.contains("IndexError")
                                } else {
                                    run.status.success()
                                };
                                // (What it prints, checked by hand, #1479;
                                // not yet for the probes of `WRONG_OUTPUT`.)
                                let out = dir.join(file.replace(".qz", ".out"));
                                if !WRONG_OUTPUT.iter().any(|(f, _)| f == file) {
                                    let want = std::fs::read_to_string(&out)
                                        .unwrap_or_else(|_| panic!("{file}: no {}", out.display()));
                                    let got = String::from_utf8_lossy(&run.stdout);
                                    if ran && !same_output(&got, &want) {
                                        wrong.push(format!(
                                            "{file}: printed\n{got}expected\n{want}"
                                        ));
                                    }
                                }
                                ran
                            }
                            "accepted" => false,
                            v => panic!("{file}: verdict {v}"),
                        };
                        if !ok {
                            wrong.push(format!("{file}: expected {verdict}\n{err}"));
                        }
                    }
                    wrong
                })
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|h| h.join().unwrap())
            .collect()
    });
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// #1344's product corpus (`union_tables/product`, from its `gen.py`): how
/// the members' methods differ (an unconditional extension, a conditional
/// one, one a conditional extension's include brings, an override, a
/// module's method) × where the table is (a call, implicit `self`,
/// `&:name`, interpolation, `!`, an operator, a compound assignment) ×
/// which members (a superclass and its subclass at tied arguments, a type
/// parameter, three members two of which share a method). Each program runs
/// its members' values and the confusing one (a `Q[String]` held as a
/// `P[String]`): refused, or run to its end with no internal error and no
/// violated fact (`QUARZ_VERIFY=1`), printing what the `.out` beside it
/// says. (The implicit-`self` programs whose
/// method is an extension's, made by name and not found on main, #1422,
/// run since #1333's tables dispatch them.)
#[test]
fn every_product_program_is_refused_or_runs() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/union_tables/product");
    let mut files: Vec<String> = std::fs::read_dir(&dir)
        .unwrap()
        .filter_map(|e| {
            let n = e.unwrap().file_name().to_string_lossy().into_owned();
            n.ends_with(".qz").then_some(n)
        })
        .collect();
    files.sort();
    assert!(files.len() >= 90, "{} programs", files.len());
    let wrong: Vec<String> = std::thread::scope(|s| {
        let chunks: Vec<_> = files.chunks(files.len().div_ceil(8)).collect();
        let handles: Vec<_> = chunks
            .into_iter()
            .map(|chunk| {
                let dir = &dir;
                s.spawn(move || {
                    let mut wrong = Vec::new();
                    for file in chunk {
                        let check = Command::new(env!("CARGO_BIN_EXE_quarz"))
                            .args(["check", file])
                            .current_dir(dir)
                            .env("QUARZ_NO_CACHE", "1")
                            .output()
                            .unwrap();
                        let out = dir.join(file.replace(".qz", ".out"));
                        if !check.status.success() {
                            // (A refused program prints nothing to pin.)
                            if out.exists() {
                                wrong.push(format!("{file}: refused, with a stale .out"));
                            }
                            continue;
                        }
                        let run = Command::new(env!("CARGO_BIN_EXE_quarz"))
                            .args(["run", file])
                            .current_dir(dir)
                            .env("QUARZ_NO_CACHE", "1")
                            .env("QUARZ_VERIFY", "1")
                            .output()
                            .unwrap();
                        let err = String::from_utf8_lossy(&run.stderr);
                        if !run.status.success()
                            || err.contains("internal error")
                            || err.contains("QIR fact")
                        {
                            wrong.push(format!("{file}: accepted and failed\n{err}"));
                        } else {
                            // (What it prints, derived from `gen.py`'s
                            // table, #1479; not yet for `WRONG_OUTPUT`'s.)
                            if WRONG_OUTPUT
                                .iter()
                                .any(|(f, _)| *f == format!("product/{file}"))
                            {
                                continue;
                            }
                            let want = std::fs::read_to_string(&out)
                                .unwrap_or_else(|_| panic!("{file}: no {}", out.display()));
                            let got = String::from_utf8_lossy(&run.stdout);
                            if !same_output(&got, &want) {
                                wrong.push(format!("{file}: printed\n{got}expected\n{want}"));
                            }
                        }
                    }
                    wrong
                })
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|h| h.join().unwrap())
            .collect()
    });
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
