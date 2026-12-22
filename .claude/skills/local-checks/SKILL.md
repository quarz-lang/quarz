---
name: local-checks
description: Which checks a change to Quarz runs locally before a commit or a pull request, which test binary covers which area, and what the tests' environment is (fixtures and .out files, QUARZ_THREADS, QUARZ_AOT_OPT, the caches, QUARZ_VERIFY, the copy counts, check-diff, a cog's own tests). Load before committing or pushing a change, before choosing which tests to run, when adding or changing a test or a fixture, and when a test fails only in CI or only compiled.
---

# Local checks and tests

## 1. Before committing

```sh
cargo build                     # before cargo test: the AOT tests link target/debug/libquarz_vm.a
cargo test                      # the full suite: CI's; locally, the binaries section 2 names
cargo clippy --all-targets -- -D warnings
cargo fmt --all -- --check
cargo +<rust-version> check --workspace --all-targets   # the MSRV in Cargo.toml
```

CI runs clippy and rustfmt with the latest stable, whose lints can be
newer than a local stable: check with that release (`cargo +<version>`)
when the local one is older.

Long commands and waits (tests, builds, CI): the `long-jobs` skill.

## 2. Which case a change is

The full `cargo test` is CI's in every case; CI must be green before the
pull request leaves draft. A red CI job is reproduced locally with the
binary that failed, not with the suite. The pull request says which case
it was.

In every case, when the text of an existing diagnostic changes, the old
text is grepped for in the tests, the fixtures and their expected
outputs, and the binaries whose files quote it run too.

1. **A change confined to one standard-library module** (`std/<name>.qz`,
   its own natives file, Cargo and the std module list, plus what a
   shared file gains that only the new module reaches: the `register`
   line and feature-off stubs in `natives/mod.rs`, a new exception class
   in `interp.rs`) runs locally: `cargo build` with the feature on and
   off, that module's tests in `std/test/` interpreted and compiled
   (`tests/std.rs`), its doc examples, clippy, rustfmt and the MSRV
   check.
   - A change of a signature or a doc comment in std also runs
     `cargo test -p quarz-cli --test doc` (the API as text).
   - A std test that subscribes to something process-wide (`Trace`)
     binds its own mark, and is run as CI runs it:
     `quarz test --parallel=8 std/test` (every std test in one process).
   - The crypto-off build goes before the final `cargo build`: it
     overwrites `libquarz_vm.a`, and the compiled tests then fail to
     link.
2. **A small checker fix that only refuses more programs or changes a
   diagnostic** (a new or tightened check in `quarz-types`, with its
   tests, touching no other crate) runs locally the area's binaries
   (`cargo test -p quarz-cli --test diagnostics` and
   `cargo test -p quarz-types`), `tools/check-diff.sh` (section 4),
   clippy, rustfmt and the MSRV check.
3. **Any other change that alters a path existing programs run** (an
   edited function or match arm in a shared file, `value.rs`, the
   checker, lowering or the IR passes) runs locally `cargo build`, the
   test binaries of its areas, each named in the pull request, clippy,
   rustfmt and the MSRV check. Its areas are the rows of section 3's
   table that the changed files belong to, and a row whose tests the
   change was written to affect: not every row a program could pass
   through, which for the checker or the lowering is all of them; a checker change
   also runs `tools/check-diff.sh` (section 4), once for each head that
   changes behaviour.
   - Not every binary of `quarz-cli`: the others are CI's,
     whose jobs run side by side (the whole suite in about twenty
     minutes, where `--test build` alone takes over an hour locally).
     Push the draft first, so that CI runs beside the local checks, and
     reproduce a red job locally with that one binary.
   - `--test build` and `--test std` run locally only for a change to
     `quarz-aot` or to the runtime compiled programs call (`quarz-vm`,
     `value.rs` included); a std module's change is case 1, with that
     module's tests alone. For any other change they are CI's.
     Once CI is green for the head, they are not run locally, and a run
     still going is stopped: CI ran the same tests on the same commit.
   - A cog's own tests run only when a public signature or behaviour
     the cogs use changes, and never beside another run of them.
   - A rule changed in the middle of a pull request reruns the same
     binaries, not only the edited tests, with those of an area the new
     rule adds (`build` and `std` as above: not where CI is green for
     the new head).
   - The pull request says `local: <the binaries>; the rest by CI run
     <N>`, never "the full gate". CI's test steps must take what main's
     take on a runner of the same speed (compare the `Build` step's
     duration).

CI's `Test (std-1)` job also runs quarz.dev's guide examples
(`scripts/check_guide.qz`) with the branch's `quarz` and reports failing
blocks as a warning in its summary, without failing the pull request: a
change that breaks one on purpose is followed by a quarz.dev pull
request updating it, opened beside this one.

## 3. The test binary for each area

| Area | Binary |
|---|---|
| the language and standard library (interpreted and compiled) | `cargo test -p quarz-cli --test std` |
| codegen and the runtime compiled programs call | `--test build` |
| fixtures on the VM | `--test builtins` |
| the checker | `--test diagnostics` and `cargo test -p quarz-types` (its `tests/check.rs`) |
| lowering and the IR passes | `--test copies` and `--test verify` (`std` and `build` by CI) |
| scheduling | `--test threads` |
| the REPL | `--test repl` |

- Run a binary under `timeout`, and compare its duration with the
  usual one: a hang once went unnoticed for most of an hour.
- The binaries that compile programs link `target/debug/libquarz_vm.a`,
  which only `cargo build` refreshes: build after a change to
  `quarz-vm`.
- A second `git worktree` rebuilds its own `target/`;
  `CARGO_TARGET_DIR=<main checkout>/target` there reuses the
  dependencies, but the two checkouts then overwrite each other's
  `quarz` and runtime library (`cargo build` after each switch), cargo
  runs on one target directory wait for each other's lock, and
  measurements keep a separate one (the `perf-measure` skill). After
  moving a `target/` between worktrees, `cargo clean -p` the workspace
  crates: the std sources are included by their old paths.
- Do not edit or build in a worktree while a background chain runs
  there.
- Remove a stray `examples/shapes` that tests leave.

## 4. Fixtures and what a change adds

- `crates/quarz-cli/tests/fixtures/**/*.qz` with `.out` files: the VM's
  output must match, and the build tests compile every fixture and
  example with both backends and compare against the VM. Regenerate an
  `.out` only after checking the new output by hand.
- New tests go where their area's are, not at the end of a file
  (`diagnostics.rs` is grouped by area); after resolving a conflict in a
  test file, `git diff origin/main -- <file> | grep '^-'` is empty.
- **A change to one of the relations of "One computation per relation"**
  (CLAUDE.md) adds or extends a matrix fixture over the axes it touches
  (target: class, generic class, abstract class, module; path: own
  include, a superclass's include, an extension of the class, of a
  superclass, of an included module, a subclass of each; arguments:
  none, concrete, a parameter, an inference variable; scope: where the
  extension is active, elsewhere, another cog; backend: VM and
  compiled), whose expected output is derived from the rules, not from
  running the code; the fixture's header lists the cells it skips. The
  pull request names the axes.
- **A checker change** runs `quarz check` over every tracked `.qz` file
  and the cogs with the branch's binary and with main's, and the pull
  request lists the programs newly refused or newly accepted:
  `tools/check-diff.sh target/debug/quarz-main target/debug/quarz
  [COG_DIR...]` prints them, with main's binary built in a second clone
  or `git worktree` with its own `CARGO_TARGET_DIR` and copied there.
- **A cog's own tests** (`quarz test` in rotor, divider, bezel, ...)
  start `quarz` themselves, for the fixtures they check (`exec
  "${QUARZ:-quarz}" check`). Run them with a binary built here by its
  full path, `<target>/debug/quarz test`: `quarz test` and `quarz run`
  set `QUARZ` to the running binary when it is unset (#877), so the
  fixtures are checked by the branch's `quarz` with nothing on `PATH`.
  Do not leave a `QUARZ` in the environment that names another binary:
  it is kept as given. A failure is compared with main's build of the
  same profile on the same test before it is read as the branch's: a
  debug build misses timing bounds a release build keeps (bezel's
  `test_large_forms_are_linear`).

## 5. The tests' environment (`.cargo/config.toml`)

- `QUARZ_THREADS=1` for `cargo test` (and `cargo run`), so tasks' output
  order is deterministic; the default is one worker per CPU.
  `tests/threads.rs` runs `tests/threads/*.qz` with four workers:
  programs there must print the same whatever the scheduling.
- `QUARZ_AOT_OPT=0` for `cargo test` and `cargo run` (clang's level for
  compiled programs, 0 to 3; the default is 2), a local run
  before a pull request goes ready included. CI runs with 2, and a
  compiled-code bug that shows only under optimization is CI's to find:
  run the failing binary with `QUARZ_AOT_OPT=2` (`cargo test --test
  build` or `--test std`) locally only when debugging such a CI failure.
- The checker keeps each file's results between runs (docs/05 §2) under
  `QUARZ_CACHE_DIR`, which `.cargo/config.toml` points at
  `target/quarz-cache` for `cargo test`; `QUARZ_NO_CACHE=1` turns it
  off. A change to what the checker records, or to the key
  (`cache::interface`, `cache::cogs`), must give the same output with
  the cache off, on the first run and on the second: run the area's
  binaries twice, the second with a warm `target/quarz-cache`, and `rm -rf` it
  after a change to the encoding without a new build id.
- `quarz build` keeps the objects clang makes under the same directory
  (`target/quarz-cache/objects` for `cargo test`), keyed by each
  partition's text, clang and its flags: a change to `gen.rs` needs
  nothing, as it reaches an object only through the text; one to what an
  object depends on outside the text bumps `objcache::KEY_VERSION`. A
  stale object is ruled out by `QUARZ_NO_CACHE=1` or by removing
  `objects/`.
- `QUARZ_VERIFY=moves` makes the interpreter check the facts compiled
  code trusts and the moves; a debug build checks the facts by default
  (`QUARZ_VERIFY=0` turns that off) and runs the QIR verifier after each
  lowering pass (`QUARZ_VERIFY_IR=0` turns it off): a violation is a bug
  in the checker or a pass, to fix there, not by loosening the check
  (docs/05 §3).
- `tests/copies.rs`: loops meant to update collections in place must
  copy nothing (`QUARZ_COUNT_COPIES=1` prints the count at exit, on the
  VM and in compiled programs). A regression there makes a loop
  quadratic with unchanged output, which no other test sees.
