#!/bin/bash
# Compile Quarz programs for wasm32-wasip1 with `quarz build --target
# wasm32-wasip1` and run them under wasmtime (#1680): the fixtures named
# `wasm_*.qz`, against their `.out` (which the VM's output and the native
# build's match too, tests/build.rs), and tests/threads' `channels`, whose
# tasks suspend in compiled code. Needs wasi-sdk (WASI_SDK_PATH),
# Binaryen's wasm-opt and wasmtime, and the runtime built for the target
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
for f in "$root"/crates/quarz-cli/tests/fixtures/wasm_*.qz "$root"/crates/quarz-cli/tests/threads/channels.qz; do
  b=$(basename "$f" .qz)
  if ! "$quarz" build --target wasm32-wasip1 "$f" -o "$out/$b.wasm" > "$out/build" 2>&1; then
    fail=$((fail + 1))
    echo "FAIL $b: the build failed"
    head -20 "$out/build"
    continue
  fi
  wasmtime run -W max-wasm-stack=4194304 "$out/$b.wasm" > "$out/got" 2> "$out/err"
  code=$?
  if [ "$code" = 0 ] && cmp -s "$out/got" "${f%.qz}.out"; then
    pass=$((pass + 1))
  else
    fail=$((fail + 1))
    echo "FAIL $b: exit $code"
    diff "${f%.qz}.out" "$out/got" | head -10
    head -5 "$out/err"
  fi
done
echo "wasm-build-smoke: $pass passed, $fail failed"
[ "$fail" = 0 ] && [ "$pass" -gt 0 ]
