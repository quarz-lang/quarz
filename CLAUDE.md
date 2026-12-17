# Working on Quarz

Code, comments, commit messages and the docs are in English.

## Layout

A Rust workspace, front end to back ends:

- `quarz-syntax` (lexer, parser, AST) → `quarz-types` (declaration,
  checking; the prelude is `std/prelude.qz`) → `quarz-lower` (AST → QIR,
  then the QIR passes) → `quarz-vm` (interpreter and the runtime that
  compiled code calls) or `quarz-aot` (one generator, `gen.rs`, behind a
  `Builder` trait, for LLVM IR text compiled by clang).
- `quarz-vm-jspi` is `quarz-vm` with its `jspi` feature on wasm, the
  runtime of `--js` modules (`libquarz_vm_jspi.a`): built for wasm in a
  cargo invocation of its own, and not in `default-members`.
- `quarz-ir` is QIR itself, with `live.rs` (liveness, last reads, moves).
- `quarz-cli` is the `quarz` command and the integration tests.
- `docs/0N-*.md` describe the language and implementation.
- `crates/CLAUDE.md` holds the invariants of the Rust code that are easy
  to break; it is loaded when a file there is read or edited.

## Designs

A design (in `docs/`, an issue, or one given in the conversation) may be
wrong. When something in it looks doubtful (a bug, a contradiction, a
weaker guarantee than it claims, a better option), do not implement it as
written, nor depart from it on your own: ask the user first, saying what
is in doubt and why.

## What to load, and when

The rules of each activity are in a skill: load it before the activity,
every time. The bullets after the table are the rules that cannot wait
for a skill to be loaded; they do not replace one.

| When | Skill |
|---|---|
| before committing or pushing a change (which checks it runs locally); choosing which tests to run; adding or changing a test or a fixture; a test that fails only in CI or only compiled | `local-checks` |
| a branch's first commit; opening, describing or updating a pull request (a rebase, a force-push, a changed body); asking for a review, doing one or receiving its findings; marking a pull request ready; after one is merged or closed | `pull-requests` |
| filing an issue; recording a decision on one; finding a bug outside the pull request's scope | `issues` |
| starting or waiting for a long command (tests, builds, CI) | `long-jobs` |
| taking a measurement; writing numbers into a message; two builds with different cycles for the same instructions | `perf-measure` |
| creating a cog | `new-cog` |

What holds whatever the activity:

- `cargo build` before `cargo test` (the AOT tests link
  `target/debug/libquarz_vm.a`), then clippy
  (`--all-targets -- -D warnings`), rustfmt (`--all -- --check`) and the
  MSRV check. The full `cargo test` is CI's, which must be green before a
  pull request leaves draft; what a change runs locally depends on its
  case (`local-checks`: one std module's own tests; the checker's
  binaries for a small checker fix; otherwise the binaries of the areas
  it belongs to, named one by one, never every binary of `quarz-cli`), and the
  pull request says which case it was and which binaries ran.
- Every pull request opens as a draft, and its diff is reviewed by an
  agent other than its author before it leaves draft, against
  `.claude/review-checklist.md`; once it is ready, every change is
  reviewed before it is pushed. Fix the findings that need no decision
  from the user; keep the ones that do (a change of the language or its
  specification, a trade-off, more scope), go on, and ask about them
  together when the work is done. When two review rounds of one pull
  request have each found a soundness hole, stop patching and report the
  holes and the options to the user.
- A bug found while implementing or reviewing that is outside the pull
  request's scope is filed as an issue that says which pull request
  found it, not fixed in that pull request nor left in a comment.
- Stage files by explicit path. A commit message says what changed and
  why, with measured numbers for performance work. No `Claude-Session:`
  line in a commit message, no Claude session URL in a pull request's
  description.
- When a pull request is merged or closed, remove what it left behind at
  once (its worktree and target directory, its branches, the scratch
  directories): `pull-requests`, section 6.
- Never print secrets (tokens, credentials). Leave credential commands to
  the user (`! command`) unless they ask.
- Regenerate a fixture's `.out` only after checking the new output by
  hand. A violation the verifiers report (`QUARZ_VERIFY`, the QIR
  verifier) is a bug in the checker or a pass, to fix there, not by
  loosening the check.
- A native's declaration in `std/*.qz` names, in its result or block
  type, every class whose values the native makes (beyond the literals'
  classes and exceptions): `quarz_ir::shake` drops the methods of a class
  it thinks has no values, in compiled programs only. The other
  invariants of the Rust code are in `crates/CLAUDE.md`.
- A cog defines no version constant (`Foo::VERSION`): its version is
  `Cog.toml`'s, and a fetched cog's is its tag's (docs/10).

## One computation per relation

- A semantic relation is computed by one function: subtyping
  (`World::is_subtype`), the ancestors and the method resolution order on
  both sides (`World::ancestors`, `class_side`), the override relation,
  conformance and its witnesses, signature equality, what a run-time
  type test can see (`check_testable`), block parameter binding, object
  layout (`quarz_ir::field_slots`). New code calls that function; it
  never re-derives the relation from the declarations, nor mirrors
  another crate's version by hand. A new variant of an existing
  predicate (`may_...`, `..._at_run_time`, a second `same_signature`)
  needs the user's approval, with the reason the existing one cannot be
  called.
- The runtime reads what the lowering ships in `RtWorld`; it never
  recomputes a relation from the declarations. A missing entry is an
  internal error, not a fallback rule.
- A compile-time check guards a run-time behaviour of the same scope: a
  behaviour that is global at run time (dynamic dispatch, conformance
  witnesses, constructors) is checked wherever the program can reach it
  (subclasses, module targets, other cogs), not only where an extension
  is active; a lexically scoped check guards only lexically scoped
  behaviour (extension methods under `using`).
- An approximation says so in its doc comment, with the direction of its
  error and the issue that makes it exact. One that accepts more than
  the exact rule is a soundness hole: it is not written without the
  user's decision.
- A fix that replaces a computation deletes the replaced one in the same
  pull request.
- A change to one of these relations starts with a short note agreed
  with the user before coding: which function decides the relation,
  which table the lowering ships, which readers switch to it, and what
  is deleted. It adds or extends a matrix fixture over the axes it
  touches (`local-checks`, section 4).
