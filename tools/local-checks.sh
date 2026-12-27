#!/usr/bin/env bash
# Runs the local checks of a change: decides them from the files that
# differ from origin/main (committed, staged, unstaged and untracked) by
# the table below, `row`, which is their one definition. CI runs the
# whole suite; these are the tests nearest the change.
#
#   tools/local-checks.sh [--list] [--main-quarz PATH] [--extra WHAT=REASON]... [--diff RANGE]
#
#   --list             print the checks with their reasons and run nothing
#   --main-quarz PATH  main's `quarz`, for tools/check-diff.sh when the
#                      checker or the parser changed (default:
#                      target/debug/quarz-main)
#   --extra WHAT=WHY   a check the table does not give, with its reason,
#                      which the result shows: a test binary of quarz-cli
#                      (`repl`), one test of one (`build:name_of_test`),
#                      or a crate (`-p quarz-ir`)
#   --diff RANGE       the files of a git range (`A..B`) instead of the
#                      working tree's; with --list only
#
# The whole of `--test build` and `--test std` never runs here, for any
# change: they are CI's (each takes 8 to 17 minutes on a developer's
# machine). One named test of them does, with --extra, to reproduce a CI
# failure, but not the ones that go through every fixture, example or
# standard test: run the failing program itself with `quarz build` or
# `quarz test`. A standard module's own tests and examples run through
# `quarz test`.
#
# A changed file no row covers is an error: add its row. Each step runs
# under `timeout` (LOCAL_CHECKS_TIMEOUT seconds, default 1200) and writes
# its output to local-checks/ in the target directory; a failed step does not stop the
# others, but for `cargo build`. It checks the checkout it is called in
# and uses CARGO_TARGET_DIR. CPUs: run the script itself under
# `taskset`/`nice`. Exits 1 when a step failed, 2 on an error (a usage
# error, a file with no row, no binary of main's).

set -euo pipefail

fail() {
  echo "local-checks: $*" >&2
  exit 2
}

list=false
range=
main_quarz=
extras=()
while [ $# -gt 0 ]; do
  case $1 in
    --list) list=true ;;
    --main-quarz | --extra | --diff)
      [ $# -ge 2 ] || fail "$1 needs a value"
      case $1 in
        --main-quarz)
          [ -n "$2" ] || fail "--main-quarz needs a path"
          main_quarz=$(realpath -m -- "$2")
          ;;
        --extra) extras+=("$2") ;;
        --diff)
          [ -n "$2" ] || fail "--diff needs a range"
          range=$2
          ;;
      esac
      shift
      ;;
    -h | --help)
      sed -n '2,/^$/s/^# \{0,1\}//p' "$0"
      exit 0
      ;;
    *) fail "unknown argument: $1" ;;
  esac
  shift
done
[ -z "$range" ] || $list || fail "--diff goes with --list"

top=$(git rev-parse --show-toplevel) || fail "not in a git checkout"
cd "$top"
[ -d crates/quarz-cli ] || fail "$top is not a checkout of quarz"
target=${CARGO_TARGET_DIR:-target}
main_quarz=${main_quarz:-$target/debug/quarz-main}

# --- the changed files ----------------------------------------------------

# (Both paths of a renamed file; a deleted one too.)
if [ -n "$range" ]; then
  files=$(git -c core.quotePath=off diff --name-only --no-renames "$range") || fail "no such range: $range"
  diff_of() { git diff --no-renames "$range" -- "$1"; }
else
  base=$(git merge-base origin/main HEAD) || fail "no origin/main"
  tracked=$(git -c core.quotePath=off diff --name-only --no-renames "$base")
  untracked=$(git -c core.quotePath=off ls-files --others --exclude-standard)
  files=$(printf '%s\n%s\n' "$tracked" "$untracked" | sed '/^$/d' | sort -u)
  # (An untracked file is all new.)
  diff_of() {
    if git ls-files --error-unmatch -- "$1" > /dev/null 2>&1 || [ ! -e "$1" ]; then
      git diff --no-renames "$base" -- "$1"
    else
      sed 's/^/+/' -- "$1"
    fi
  }
fi

# --- the table ------------------------------------------------------------

# The checks, in the order found, each once: "KIND WHAT", and why.
checks=()
declare -A why=()
add() { # KIND WHAT REASON
  local key="$1 $2"
  if [ -z "${why[$key]:-}" ]; then
    checks+=("$key")
    why[$key]=$3
  elif [[ "; ${why[$key]}; " != *"; $3; "* ]]; then
    why[$key]+="; $3"
  fi
}
cli() { # BINARY... : test binaries of quarz-cli, for the file `f`
  local b
  for b in "$@"; do add cli "$b" "$f"; done
}
crate() { add crate "$1" "$f"; }

# `std/test/` files of a standard module: its own, and those named after
# it (`http` has http_client_test.qz, ...).
module_tests() {
  local t found=false
  for t in std/test/"$1"_test.qz std/test/"$1"_*_test.qz; do
    [ -e "$t" ] || continue
    add qz "$t" "$f"
    found=true
  done
  # (A module deleted with its tests has none.)
  $found || [ ! -e "$f" ] || fail "no test in std/test/ for the module of $f: add its row"
}

code=false     # any file cargo builds or the binary includes
by_ci=()       # what only CI runs, to say so
unknown=()
row() {
  f=$1
  case $f in
    # Text, and files no Rust test reads (but one).
    crates/*/tests/*.md | std/*.md | examples/*.md) code=true ;;&
    formal/quarz-core/known/init_nothing_paths.qz) by_ci+=("$f"); return ;;
    docs/* | .claude/* | formal/* | bench/* | LICENSE* | .gitignore | .gitattributes) return ;;
    crates/CLAUDE.md | crates/*/README.md | [!/]*.md)
      case $f in crates/*/tests/* | std/* | examples/*) ;; *) return ;; esac ;;&
    # (A unit test compares its arguments with the ones the build uses.)
    tools/wasm-run.sh) crate quarz-aot; code=true; by_ci+=("$f (wasm)"); return ;;
    .github/* | tools/*) by_ci+=("$f"); return ;;
  esac
  code=true
  case $f in
    # What only wasm builds and runs.
    crates/quarz-vm/src/natives/js.rs | crates/quarz-vm/src/natives/wasm/* | crates/quarz-vm/src/wasm_sp.s | crates/quarz-vm/src/native_bt_wasm.rs | crates/quarz-vm-jspi/* | crates/quarz-wasm-harness/* | crates/quarz-aot/src/glue.mjs | crates/quarz-cli/tests/wasm/* | crates/quarz-cli/tests/wasm_cog/* | std/js.qz)
      by_ci+=("$f (wasm)") ;;
    # The checker, and the parser before it: a program newly refused or
    # accepted shows in check-diff. (Not for a change of their tests.)
    crates/quarz-types/tests/* | crates/quarz-types/src/check/*_tests.rs) crate quarz-types ;;
    crates/quarz-syntax/src/parser_tests.rs) crate quarz-syntax ;;
    crates/quarz-types/src/witness_net.rs)
      crate quarz-types; cli witness_net diagnostics trials; add check-diff - "$f" ;;
    crates/quarz-types/*)
      crate quarz-types; cli diagnostics trials; add check-diff - "$f" ;;
    crates/quarz-syntax/src/doc.rs) crate quarz-syntax; cli doc ;;
    # (quarz-types' tests too: they parse the source strings they check,
    # which check-diff does not see, #2111.)
    crates/quarz-syntax/*)
      crate quarz-syntax; crate quarz-types; cli grammar diagnostics; add check-diff - "$f" ;;
    # The lowering and the IR passes. (`run` pins where values are
    # finalized on both back ends, which a pass can move, #2064.)
    crates/quarz-lower/src/seed.rs)
      crate quarz-lower; cli verify copies run; add std-set - "$f" ;;
    crates/quarz-lower/src/func/quote.rs) crate quarz-lower; cli verify copies run quoted ;;
    crates/quarz-lower/*) crate quarz-lower; cli verify copies run ;;
    crates/quarz-ir/*) crate quarz-ir; cli verify copies run ;;
    # The generator of compiled code (`copies` compiles its programs).
    crates/quarz-aot/*) crate quarz-aot; cli copies ;;
    # The runtime: the scheduler and its natives, the natives of one
    # module, and the rest.
    crates/quarz-vm/src/sched.rs | crates/quarz-vm/src/coro.rs | crates/quarz-vm/src/task_local.rs | crates/quarz-vm/src/transfer.rs | crates/quarz-vm/src/epoll.rs | crates/quarz-vm/src/natives/concurrency.rs)
      crate quarz-vm; cli threads builtins ;;
    crates/quarz-vm/src/natives/process.rs | crates/quarz-vm/src/natives/signal.rs) crate quarz-vm; cli process ;;
    crates/quarz-vm/src/natives/tls*.rs) crate quarz-vm; cli tls; module_tests tls ;;
    crates/quarz-vm/src/natives/crypto.rs) crate quarz-vm; module_tests crypto ;;
    crates/quarz-vm/src/natives/digest.rs) crate quarz-vm; module_tests digest ;;
    crates/quarz-vm/src/natives/json.rs) crate quarz-vm; module_tests json ;;
    crates/quarz-vm/src/natives/time.rs) crate quarz-vm; module_tests time ;;
    crates/quarz-vm/src/natives/net.rs) crate quarz-vm; module_tests socket ;;
    crates/quarz-vm/src/natives/io.rs) crate quarz-vm; module_tests io ;;
    crates/quarz-vm/src/natives/bytes*.rs) crate quarz-vm; cli builtins; module_tests bytes ;;
    crates/quarz-vm/src/natives/string.rs | crates/quarz-vm/src/natives/text.rs) crate quarz-vm; cli builtins; module_tests string ;;
    crates/quarz-vm/src/natives/collections.rs | crates/quarz-vm/src/natives/enumerable.rs) crate quarz-vm; cli builtins copies; module_tests collection ;;
    crates/quarz-vm/src/natives/numeric.rs | crates/quarz-vm/src/natives/math.rs) crate quarz-vm; cli builtins; module_tests numeric ;;
    crates/quarz-vm/src/native_ext.rs | crates/quarz-vm/src/ffi*.rs) crate quarz-vm; cli native ;;
    crates/quarz-vm/*) crate quarz-vm; cli builtins copies run ;;
    crates/quarz-ext/*) crate quarz-ext; cli native ;;
    crates/quarz-ext-macros/*) cli native ;;
    crates/quarz-cog/*) crate quarz-cog; cli cogs ;;
    # The command.
    crates/quarz-cli/src/repl.rs | crates/quarz-cli/src/session.rs | crates/quarz-cli/src/highlight.rs | crates/quarz-cli/src/complete.rs) cli repl ;;
    crates/quarz-cli/src/doc.rs | crates/quarz-cli/src/doc/*) cli doc; add cli-unit - "$f" ;;
    crates/quarz-cli/src/test.rs) cli testing ;;
    crates/quarz-cli/src/cog.rs) cli cogs ;;
    crates/quarz-cli/src/native.rs) cli native; add cli-unit - "$f" ;;
    crates/quarz-cli/src/tree.rs) cli tree ;;
    crates/quarz-cli/src/static_run.rs | crates/quarz-cli/src/expand.rs) cli static static_expr generate ;;
    crates/quarz-cli/src/std_set.rs) add std-set - "$f" ;;
    crates/quarz-cli/src/*) cli run ;;
    # The tests themselves.
    crates/quarz-cli/tests/build.rs | crates/quarz-cli/tests/std.rs) by_ci+=("$f") ;;
    crates/quarz-cli/tests/common/*) cli builtins diagnostics verify ;;
    crates/quarz-cli/tests/fixtures/tls/*) cli tls; add qz std/test/http_client_test.qz "$f" ;;
    crates/quarz-cli/tests/fixtures/*) cli builtins ;;
    crates/quarz-cli/tests/doc_cmd/*) cli doc ;;
    crates/quarz-cli/tests/test_cmd/*) cli testing ;;
    crates/quarz-cli/tests/http/*) cli http_client ;;
    crates/quarz-cli/tests/*)
      local b=${f#crates/quarz-cli/tests/}
      b=${b%%/*}
      b=${b%.rs}
      if [ -e "crates/quarz-cli/tests/$b.rs" ]; then
        cli "$b"
      elif [ -e "$f" ]; then
        unknown+=("$f")
      fi ;;
    # The standard library and its tests.
    std/prelude.qz)
      add crate-test "quarz-types std_words" "$f"
      cli builtins
      add examples prelude "$f"
      module_tests collection; module_tests string; module_tests numeric ;;
    std/test/fixtures/crypto/*) module_tests crypto ;;
    std/test/fixtures/*) by_ci+=("$f") ;;
    std/test/*_test.qz) if [ -e "$f" ]; then add qz "$f" "$f"; fi ;;
    std/*.qz)
      add cli diagnostics:the_standard_librarys_override_words_are_valid "$f"
      local m=${f#std/}
      m=${m%.qz}
      module_tests "$m"
      if [ -e "$f" ]; then add examples "$m" "$f"; fi
      case $m in tls) cli tls ;; http) cli http_client ;; test) cli testing ;; esac ;;
    examples/*) cli examples ;;
    editors/*) cli grammar ;;
    # Cargo's files: the build and the lints.
    Cargo.toml | Cargo.lock | .cargo/* | rust-toolchain* | crates/quarz-cli/Cargo.toml | crates/quarz-cli/build.rs) ;;
    *) unknown+=("$f") ;;
  esac
  # A signature or a comment of the standard library is also the API as
  # text; the modules behind a feature must build without it.
  case $f in
    std/test/*) ;;
    std/*.qz)
      # (Read whole: under pipefail, `grep -q` ending first would make
      # `git diff` fail.)
      if diff_of "$f" | grep -E '^[+-][[:space:]]*(#|(native |abstract |override |private |protected |static |public )*def )' > /dev/null; then
        add cli doc "a signature or comment of $f"
      fi ;;
  esac
  case $f in
    std/crypto.qz | std/tls.qz | std/digest.qz | crates/quarz-vm/src/natives/crypto.rs | crates/quarz-vm/src/natives/tls*.rs | crates/quarz-vm/src/natives/digest.rs | crates/quarz-vm/src/natives/mod.rs)
      # (`check` writes no libquarz_vm.a, which the compiled tests link.)
      add no-features quarz-vm "$f" ;;
  esac
}

while IFS= read -r file; do
  [ -z "$file" ] || row "$file"
done <<< "$files"

if [ ${#unknown[@]} -gt 0 ]; then
  printf 'local-checks: no row of the table covers %s\n' "${unknown[@]}" >&2
  fail "add the row in tools/local-checks.sh"
fi

# The tests of a binary of quarz-cli that a plain run makes, by name.
tests_of() {
  awk '/^#\[test\]/ { t = 1; ignored = 0; next }
       t && /^#\[ignore/ { ignored = 1 }
       t && match($0, /^fn [A-Za-z0-9_]+/) { if (!ignored) print substr($0, 4, RLENGTH - 3); t = 0 }' \
    "crates/quarz-cli/tests/$1.rs"
}

extra_notes=()
for x in ${extras[@]+"${extras[@]}"}; do
  what=${x%%=*}
  reason=${x#*=}
  [[ $x != *$'\n'* ]] || fail "--extra's reason is one line"
  { [ "$what" != "$x" ] && [ -n "$what" ] && [ -n "$reason" ]; } || fail "--extra needs WHAT=REASON: $x"
  case $what in
    build | std) fail "the whole of --test $what is CI's: name one test, --extra '$what:TEST=REASON'" ;;
    build:examples_compile_and_match_the_vm | build:builtins_match_the_vm | build:top_level_fixtures_match_the_vm | std:on_the_vm | std:compiled | std:in_parallel | std:std_test_holds_its_tests | std:the_standard_librarys_examples_and_links)
      fail "${what#*:} goes through every program of its kind: run the one that failed, with \`quarz build\` or \`quarz test\` (--release for compiled)" ;;
    "-p quarz-cli") fail "-p quarz-cli runs every binary: name one" ;;
    "-p "*)
      [ -d "crates/${what#-p }" ] || fail "no crate ${what#-p }"
      add crate "${what#-p }" "--extra" ;;
    *)
      [ -e "crates/quarz-cli/tests/${what%%:*}.rs" ] || fail "no test binary ${what%%:*} in quarz-cli"
      if [[ $what == *:* ]]; then
        [[ ${what#*:} =~ ^[A-Za-z0-9_]+$ ]] || fail "not a test's name: ${what#*:}"
        tests_of "${what%%:*}" | grep -x "${what#*:}" > /dev/null ||
          fail "no test ${what#*:} (or an ignored one) in crates/quarz-cli/tests/${what%%:*}.rs"
      fi
      add cli "$what" "--extra" ;;
  esac
  extra_notes+=("$what: $reason")
  code=true
done

# --- the list ---------------------------------------------------------------

if ! $code; then
  # (The text of the skill and of CLAUDE.md included.)
  echo "No file the build or a local test reads changed: nothing runs locally."
  if [ ${#by_ci[@]} -gt 0 ]; then printf 'by CI: %s\n' "${by_ci[@]}"; fi
  echo "local: none; the rest by CI run <N>"
  exit 0
fi

# What a check runs, as words; `label` is its name in the pull request.
command_of() {
  local kind=${1%% *} what=${1#* }
  case $kind in
    cli)
      label="${what%%:*}"
      cmd=(cargo test -p quarz-cli --test "${what%%:*}")
      if [ "$what" != "${what#*:}" ]; then
        cmd+=(-- --exact "${what#*:}")
        label+=" (${what#*:})"
      fi ;;
    cli-unit) label="quarz-cli's unit tests"; cmd=(cargo test -p quarz-cli --lib --bins) ;;
    crate) label=$what; cmd=(cargo test -p "$what") ;;
    crate-test) label=${what#* }; cmd=(cargo test -p "${what% *}" --test "${what#* }") ;;
    std-set)
      # (The tests of the sets std_set.rs keeps, by their names.)
      label="std (the sets' tests)"
      mapfile -t names < <(tests_of std | grep -E '_sets?_')
      # (With no name, cargo would run the whole of --test std.)
      [ ${#names[@]} -gt 0 ] || fail "no test of the sets (*_set_*) in crates/quarz-cli/tests/std.rs"
      cmd=(cargo test -p quarz-cli --test std -- --exact "${names[@]}") ;;
    qz) label=$(basename "$what" .qz); cmd=("$target/debug/quarz" test "$what") ;;
    examples) label="examples of $what"; cmd=("$target/debug/quarz" test "--std=$what") ;;
    check-diff) label=check-diff; cmd=(tools/check-diff.sh "$main_quarz" "$target/debug/quarz") ;;
    no-features) label="$what without features"; cmd=(cargo check -p "$what" --no-default-features) ;;
  esac
}

msrv=$(sed -n 's/^rust-version = "\(.*\)"/\1/p' Cargo.toml)
echo "Local checks of $(printf '%s\n' "$files" | grep -c .) changed files:"
echo "  cargo build, clippy, rustfmt, the MSRV check ($msrv): every change"
for c in ${checks[@]+"${checks[@]}"}; do
  command_of "$c"
  # (The first two that ask for it; the reasons of --extra come after.)
  reason=${why[$c]}
  n=$(awk -F'; ' '{print NF}' <<< "$reason")
  if [ "$n" -gt 2 ]; then
    reason="$(awk -F'; ' '{print $1 "; " $2}' <<< "$reason"); and $((n - 2)) more"
  fi
  echo "  $label: $reason"
done
if [ ${#extra_notes[@]} -gt 0 ]; then
  printf '  --extra %s\n' "${extra_notes[@]}"
fi
if [ ${#by_ci[@]} -gt 0 ]; then
  echo "  by CI only: ${by_ci[*]}"
fi
echo "  by CI only: the whole of --test build and --test std"
if $list; then exit 0; fi

# --- the run ------------------------------------------------------------------

if [ -n "${why[check-diff -]:-}" ] && [ ! -x "$main_quarz" ]; then
  fail "the checker changed and there is no $main_quarz: build main's quarz in a worktree with its own CARGO_TARGET_DIR and give it with --main-quarz (tools/check-diff.sh)"
fi

out=$target/local-checks
rm -rf "$out"
mkdir -p "$out"
limit=${LOCAL_CHECKS_TIMEOUT:-1200}
# The environment `cargo test` gives its programs (.cargo/config.toml),
# for the steps that run `quarz` itself. (As with cargo, a variable the
# environment has keeps its value.)
test_env=()
while IFS= read -r v; do
  n=${v%%=*}
  [ -n "${!n:-}" ] || test_env+=("$v")
done < <(sed -nE 's/^(QUARZ_[A-Z_]*) = "(.*)"$/\1=\2/p' .cargo/config.toml)
[ -n "${QUARZ_CACHE_DIR:-}" ] || test_env+=("QUARZ_CACHE_DIR=$PWD/target/quarz-cache")
failed=()
passed=()
step() { # LABEL COMMAND...
  local name=$1 log status=0 start=$SECONDS
  shift
  log="$out/$(tr -c 'A-Za-z0-9_\n-' _ <<< "$name").log"
  timeout -k 10 "$limit" "$@" > "$log" 2>&1 || status=$?
  if [ "$name" = check-diff ] && [ $status -eq 1 ] &&
    tail -1 "$log" | grep -E '^check-diff: [0-9]+ checked, .* 0 newly or no longer timed out or crashed' > /dev/null; then
    # (Verdicts differ, which a change of the checker may intend. A run
    # that newly crashes or times out is a failure.)
    passed+=("check-diff (with differences)")
    echo "ran     check-diff: verdicts differ: list them in the pull request ($log)"
    tail -1 "$log" | sed 's/^/        /'
  elif [ $status -eq 0 ]; then
    passed+=("$name")
    echo "ok      $name ($((SECONDS - start)) s)"
  else
    failed+=("$name")
    # (137: killed, 10 s after a TERM it ignored.)
    case $status in 124 | 137) name+=" (timed out after $limit s)" ;; esac
    echo "FAILED  $name (exit $status, $((SECONDS - start)) s): $log"
    grep -E '^error|panicked at|^test .*FAILED' "$log" | head -5 | sed 's/^/        /' || true
  fi
  return 0
}

echo
step rustfmt cargo fmt --all -- --check
step build cargo build
if [ ${#failed[@]} -gt 0 ] && [ "${failed[-1]}" = build ]; then
  echo "local-checks: the build failed: nothing else runs" >&2
  exit 1
fi
step clippy cargo clippy --all-targets -- -D warnings
for c in ${checks[@]+"${checks[@]}"}; do
  command_of "$c"
  if [ "${c%% *}" = qz ] || [ "${c%% *}" = examples ]; then
    step "$label" env "${test_env[@]}" "${cmd[@]}"
    step "$label compiled" env "${test_env[@]}" "${cmd[@]:0:2}" --release "${cmd[@]:2}"
  else
    step "$label" "${cmd[@]}"
  fi
done
step "MSRV" cargo "+$msrv" check --workspace --all-targets

echo
if [ ${#failed[@]} -gt 0 ]; then
  echo "FAILED: $(printf '%s, ' "${failed[@]}" | sed 's/, $//')"
  exit 1
fi
# (The build is every other step's; the head's newest CI run, if there is
# one.)
run=$(gh run list --workflow ci.yml --commit "$(git rev-parse HEAD)" --limit 1 --json databaseId -q '.[0].databaseId' 2> /dev/null || true)
if [ -n "$(git status --porcelain)" ]; then run=; fi
if [ ${#extra_notes[@]} -gt 0 ]; then
  printf 'extra: %s\n' "${extra_notes[@]}"
fi
echo "local: $(printf '%s\n' "${passed[@]}" | grep -vx build | paste -sd, | sed 's/,/, /g'); the rest by CI run ${run:-<N>}"
