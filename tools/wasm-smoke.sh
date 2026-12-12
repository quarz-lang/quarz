#!/bin/bash
# Run Quarz programs with `quarz` built for wasm32-wasip1, under wasmtime
# (#1679): tests/threads' fixtures, against their `.out`, but for those
# the target cannot run, and the wasm harness's programs, against their
# `.wasm.out`. (The paths go to wasmtime through WASMTIME_FLAGS, split at
# spaces: a checkout path with a space is not supported.)
#
#   tools/wasm-smoke.sh path/to/quarz.wasm
set -u
module=$(realpath "$1")
root=$(cd "$(dirname "$0")/.." && pwd)
run="$root/tools/wasm-run.sh"
# What the target does not have (docs/04 §7): TCP listeners (WASI's std
# refuses them), processes and `Task.blocking` (NotImplementedError).
skip="close_under_writer http http_early_shutdown shared_readers processes task_local"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
pass=0
fail=0
check() { # name, dir, file, expected output, expected status
  local name=$1 dir=$2 file=$3 want=$4 status=$5 code
  WASMTIME_FLAGS="--dir $dir::/p" "$run" "$module" run "/p/$file" > "$out/got" 2> "$out/err"
  code=$?
  if [ "$code" = "$status" ] && { [ -z "$want" ] || cmp -s "$out/got" "$want"; }; then
    pass=$((pass + 1))
  else
    fail=$((fail + 1))
    echo "FAIL $name: exit $code (want $status)"
    [ -n "$want" ] && diff "$want" "$out/got" | head -10
    grep -v '^ *[0-9]*: *0x' "$out/err" | head -5
  fi
}
threads="$root/crates/quarz-cli/tests/threads"
for f in "$threads"/*.qz; do
  b=$(basename "$f" .qz)
  case " $skip " in *" $b "*) continue ;; esac
  case $b in
    exit) check "$b" "$threads" "$b.qz" /dev/null 7 ;;
    deadlock)
      check "$b" "$threads" "$b.qz" "" 1
      grep -q DeadlockError "$out/err" || { fail=$((fail + 1)); echo "FAIL deadlock: no DeadlockError"; } ;;
    *) check "$b" "$threads" "$b.qz" "$threads/$b.out" 0 ;;
  esac
done
programs="$root/crates/quarz-wasm-harness/programs"
for f in "$programs"/*.qz; do
  b=$(basename "$f" .qz)
  check "$b" "$programs" "$b.qz" "$programs/$b.wasm.out" 0
done
# The interpreter's waits at any depth its stack allows fit in the
# Asyncify buffer (#1727: its plain recursion is the tightest case).
wasm="$root/crates/quarz-cli/tests/wasm"
check deep_wait "$wasm" deep_wait.qz "$wasm/deep_wait.out" 0
echo "wasm smoke: $pass passed, $fail failed"
[ "$fail" = 0 ]
