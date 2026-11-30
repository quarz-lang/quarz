---
name: perf-measure
description: Measure Quarz's performance: instruction and cycle counts with perf stat, a baseline build of the previous commit, compiled-program benchmarks (bench/), start-up with callgrind, and the comparison with other languages. Load before taking any measurement, before writing numbers into a commit message, an issue or a pull request, and when two builds show different cycles for the same instructions.
---

# Performance work

- Pin to one core (`taskset -c N`) and count with
  `perf stat -e instructions:u`, and cycles for the real effect. On a
  hybrid CPU, pin to a performance core and read its (`cpu_core`) line.
  When several sessions share the machine, measurements go one at a
  time on the core kept free for them.
- Compare against a build of the previous commit (for a branch of
  several commits, the commit it is based on, not whatever main is now)
  in a separate `git worktree` with its own `CARGO_TARGET_DIR` (and
  `QUARZ_RT_LIB=<that target>/release/libquarz_vm.a` for its AOT
  builds).
- Measure compiled programs built by an installed or directly run
  `quarz` (`target/release/quarz build`, as `bench/` does), or with
  `QUARZ_AOT_OPT=2`: through `cargo run` they are compiled at -O0.
- One loop per shape measured, with nothing chosen inside the measured
  loop: a `mode == "..."` chain in the loop charges every row for the
  comparisons before its branch. A loop that grows what it measures (an
  array pushed to on every round) measures the growth.
- Include a variant that should gain nothing: when it moves too, the
  difference is not the change's.
- Compiled benchmarks in `bench/` take 20–200 ms (start-up is about
  1 ms of that): still short enough that AOT cycles can differ by
  several percent between builds with identical instruction counts
  (code layout): identical instructions with different cycles is not a
  regression in itself.
- For start-up, and to attribute a difference to a function, use
  `valgrind --tool=callgrind` (with line tables): sampling
  misattributes short runs.
- `bench/compare/run.sh` compares with Go, Rust, Crystal, Spinel and
  Ruby; its README records the versions and the latest results.
- Write the numbers with what they are: the command, the core, the
  base commit, instructions and cycles, and how many runs agreed. A
  regression of `quarz run` accepted for a soundness fix is measured,
  recorded in the pull request and filed as a `performance` issue.
