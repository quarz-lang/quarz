//! #1490 (decided 2026-12-05, (ii-b)): a call's arguments are typed in
//! their written order, a literal's elements too; only the shape of an
//! argument that waits for its parameter's type is typed per candidate.
//! The probes of #1511's three reviews (the second's, where a name was
//! taken, prefixed `r2_`; the third's, on a union receiver's members and a
//! block pass written before other arguments, #1548, `r3_`), with the verdict each gets (`argument_order/
//! verdicts.txt`: file, `refused` or `accepted`, then what main did with
//! it). A refused one is ill-typed in written order (main ran most of them
//! into a type error or a fact violation). An accepted one runs: exit 0
//! with no uncaught error under `QUARZ_VERIFY=1`, except `c03.qz`, whose
//! last line raises its own `IndexError` (an empty array's `[0]`).

use std::path::Path;
use std::process::Command;

#[test]
fn every_argument_order_probe_has_its_verdict() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/argument_order");
    let verdicts = std::fs::read_to_string(dir.join("verdicts.txt")).unwrap();
    let cases: Vec<(String, String)> = verdicts
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| {
            let mut f = l.split('\t');
            (f.next().unwrap().to_string(), f.next().unwrap().to_string())
        })
        .collect();
    assert_eq!(cases.len(), 206);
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
                                if file == "c03.qz" {
                                    err.contains("IndexError")
                                } else {
                                    run.status.success()
                                }
                            }
                            _ => false,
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
