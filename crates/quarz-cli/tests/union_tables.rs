//! #1344 (decided 2026-12-03): the probes of the four designs reviewed on
//! quarz#1345 and of the rule's evidence, with the verdict the rule gives
//! each (`union_tables/verdicts.txt`: file, `refused` or `accepted`, and a
//! note: what main did, and for the seven sound programs it refuses, the
//! accepted cost and #1396). A refused probe is one a class-tested table
//! could not tell at run time (it failed on main when given the value
//! named in #1344's evidence); an accepted one runs as on main.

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
    assert!(cases.len() > 280, "{} cases", cases.len());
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
                            "accepted" => out.status.success(),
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
