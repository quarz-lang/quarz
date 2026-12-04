//! #1344 (decided 2026-12-04, R-type′): the probes of the designs reviewed
//! on quarz#1345, of #1344's evidence and of #1407's review
//! (`refute1407_*`), with the verdict the rule gives each
//! (`union_tables/verdicts.txt`: file, `refused` or `accepted`, and a note:
//! what main did with the probe as written, and for the five sound
//! programs the rule refuses, the accepted cost and its issue). A probe
//! that fails on main is refused. An accepted one runs: exit 0 with no
//! uncaught error under `QUARZ_VERIFY=1`, except `refute1407_t1.qz`, whose
//! last line raises its own `IndexError` (an empty array's `[0]`).

use std::path::Path;
use std::process::Command;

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
                            "refused" => refused,
                            "accepted" if out.status.success() => {
                                let run = Command::new(env!("CARGO_BIN_EXE_quarz"))
                                    .args(["run", file])
                                    .current_dir(dir)
                                    .env("QUARZ_NO_CACHE", "1")
                                    .env("QUARZ_VERIFY", "1")
                                    .output()
                                    .unwrap();
                                let err = String::from_utf8_lossy(&run.stderr);
                                if file == "refute1407_t1.qz" {
                                    err.contains("IndexError")
                                } else {
                                    run.status.success()
                                }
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
/// violated fact (`QUARZ_VERIFY=1`). Except the implicit-`self` programs
/// whose method is an extension's, made by name and not found (#1422, the
/// same on main): listed, and each must still fail so, until #1422.
#[test]
fn every_product_program_is_refused_or_runs() {
    let known_1422 = [
        "ext__self__param.qz",
        "ext__self__subsup.qz",
        "ext__self__three.qz",
        "override__self__three.qz",
    ];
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
                        if !check.status.success() {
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
                        if known_1422.contains(&file.as_str()) {
                            if run.status.success() || !err.contains("undefined method `tj`") {
                                wrong.push(format!("{file}: #1422's failure changed\n{err}"));
                            }
                            continue;
                        }
                        if !run.status.success()
                            || err.contains("internal error")
                            || err.contains("QIR fact")
                        {
                            wrong.push(format!("{file}: accepted and failed\n{err}"));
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
