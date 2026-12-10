#!/bin/bash
# Compile Quarz programs for wasm32-wasip1 with `quarz build --target
# wasm32-wasip1` and run them under wasmtime, and with `--js` under Node
# (tools/wasm-node.mjs) (#1680): the fixtures named
# `wasm_*.qz`, against their `.out` (which the VM's output and the native
# build's match too, tests/build.rs), and tests/threads' `channels`, whose
# tasks suspend in compiled code. Needs wasi-sdk (WASI_SDK_PATH),
# Binaryen's wasm-opt, wasmtime, Node (23.5 or later, for its module
# hooks) and the runtime built for the target
# (`cargo build --release -p quarz-vm --target wasm32-wasip1
# --no-default-features --features crypto`).
#
#   tools/wasm-build-smoke.sh path/to/host/quarz
set -u
quarz=$(realpath "$1")
root=$(cd "$(dirname "$0")/.." && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
pass=0
fail=0
check() { # name, how it ran, exit code, expected output
  if [ "$3" = 0 ] && cmp -s "$out/got" "$4"; then
    pass=$((pass + 1))
  else
    fail=$((fail + 1))
    echo "FAIL $1 ($2): exit $3"
    diff "$4" "$out/got" | head -10
    head -5 "$out/err"
  fi
}
for f in "$root"/crates/quarz-cli/tests/fixtures/wasm_*.qz "$root"/crates/quarz-cli/tests/threads/channels.qz; do
  b=$(basename "$f" .qz)
  for js in "" --js; do
    how=${js:-wasmtime}
    if ! "$quarz" build --target wasm32-wasip1 $js "$f" -o "$out/$b.wasm" > "$out/build" 2>&1; then
      fail=$((fail + 1))
      echo "FAIL $b ($how): the build failed"
      head -20 "$out/build"
      continue
    fi
    if [ -z "$js" ]; then
      wasmtime run -W max-wasm-stack=4194304 "$out/$b.wasm" > "$out/got" 2> "$out/err"
    else
      node "$root/tools/wasm-node.mjs" "$out/$b.mjs" > "$out/got" 2> "$out/err"
    fi
    check "$b" "$how" $? "${f%.qz}.out"
  done
done
echo "wasm-build-smoke: $pass passed, $fail failed"
[ "$fail" = 0 ] && [ "$pass" -gt 0 ]
