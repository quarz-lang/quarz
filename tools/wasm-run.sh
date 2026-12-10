#!/bin/sh
# The cargo runner of wasm32-wasip1 (.cargo/config.toml): apply Binaryen's
# Asyncify pass to the module, which coro.rs's task switching needs, then
# run it under wasmtime (#1679). Needs wasm-opt and wasmtime on PATH.
#
#   tools/wasm-run.sh module.wasm [args...]
#
# The transformed module is kept beside the input (`.asyncify.wasm`) and
# reused while it is newer than the input and than this script (the
# pass's arguments). WASMTIME_FLAGS adds flags to wasmtime's (a `--dir`
# for the program's files), split at spaces.
set -eu
module=$1
shift
out="${module%.wasm}.asyncify.wasm"
# quarz_coro_suspend starts an unwind (the add-list makes it and its
# callers instrumented); quarz_coro_switch stops it, so it is not
# instrumented; no import suspends (crates/quarz-vm/src/coro.rs).
if [ ! "$out" -nt "$module" ] || [ ! "$out" -nt "$0" ]; then
  wasm-opt -g -O1 --enable-bulk-memory --enable-nontrapping-float-to-int \
    --enable-sign-ext --enable-mutable-globals \
    --asyncify \
    --pass-arg=asyncify-ignore-imports \
    --pass-arg=asyncify-addlist@quarz_coro_suspend \
    --pass-arg=asyncify-removelist@quarz_coro_switch \
    "$module" -o "$out"
fi
# (A 4 MiB stack for the engine's frames: the interpreter's depth limit
# is set for V8's, about 1 MiB, and wasmtime's frames are larger;
# coro::Depth.)
# shellcheck disable=SC2086
exec wasmtime run -W max-wasm-stack=4194304 ${WASMTIME_FLAGS:-} "$out" "$@"
