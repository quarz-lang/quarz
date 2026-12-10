#!/bin/sh
# The cargo runner of wasm32-wasip1 (.cargo/config.toml): apply Binaryen's
# Asyncify pass to the module, which coro.rs's task switching needs, then
# run it under wasmtime (#1679). Needs wasm-opt and wasmtime on PATH.
#
#   tools/wasm-run.sh module.wasm [args...]
set -eu
module=$1
shift
out="${module%.wasm}.asyncify.wasm"
# quarz_coro_suspend starts an unwind (the add-list makes it and its
# callers instrumented); quarz_coro_switch stops it, so it is not
# instrumented; no import suspends (crates/quarz-vm/src/coro.rs).
wasm-opt -g -O1 --enable-bulk-memory --enable-nontrapping-float-to-int \
  --enable-sign-ext --enable-mutable-globals \
  --asyncify \
  --pass-arg=asyncify-ignore-imports \
  --pass-arg=asyncify-addlist@quarz_coro_suspend \
  --pass-arg=asyncify-removelist@quarz_coro_switch \
  "$module" -o "$out"
exec wasmtime run "$out" "$@"
