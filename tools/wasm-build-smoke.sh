#!/bin/bash
# Compile Quarz programs for wasm32-wasip1 with `quarz build --target
# wasm32-wasip1` and run them, against the output the VM gives (#1680):
# - the fixtures named `wasm_*.qz` and tests/threads' `channels` (whose
#   tasks suspend in compiled code), under wasmtime and, built with
#   `--js`, under Node (tools/wasm-node.mjs);
# - the fixtures tools/wasm-fixtures.txt lists, under wasmtime;
# - an application with a cog without natives (tests/wasm_cog), whose
#   cog it fetches from a git repository it makes, under wasmtime.
# Each is compared with its `.out`, which the VM's output matches: the
# test binaries check it for the fixtures (tests/builtins.rs,
# tests/threads.rs), and this script for the cog's application, which
# it also runs with `quarz run` against the same file. Needs wasi-sdk
# (WASI_SDK_PATH), Binaryen's wasm-opt, wasmtime, git, Node (23.5 or
# later, for its module hooks) and the runtime built for the target
# (`cargo build --release -p quarz-vm --target wasm32-wasip1
# --no-default-features --features crypto`).
#
#   tools/wasm-build-smoke.sh path/to/host/quarz
set -u
quarz=$(realpath "$1")
root=$(cd "$(dirname "$0")/.." && pwd)
tests=$root/crates/quarz-cli/tests
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
pass=0
fail=0
check() { # name, how it ran, exit code, expected output, expected exit code
  if [ "$3" = "$5" ] && cmp -s "$out/got" "$4"; then
    pass=$((pass + 1))
  else
    fail=$((fail + 1))
    echo "FAIL $1 ($2): exit $3, expected $5"
    diff "$4" "$out/got" | head -10
    head -5 "$out/err"
  fi
}
# Build the program (a file, or the application in the current directory
# when it is empty) and run it: name, file, --js or nothing, expected
# output, expected exit code.
one() {
  local how=${3:-wasmtime}
  if ! "$quarz" build --target wasm32-wasip1 $3 $2 -o "$out/$1.wasm" > "$out/build" 2>&1; then
    fail=$((fail + 1))
    echo "FAIL $1 ($how): the build failed"
    head -20 "$out/build"
    return
  fi
  if [ -z "$3" ]; then
    wasmtime run -W max-wasm-stack=4194304 "$out/$1.wasm" < /dev/null > "$out/got" 2> "$out/err"
  else
    node "$root/tools/wasm-node.mjs" "$out/$1.mjs" < /dev/null > "$out/got" 2> "$out/err"
  fi
  check "$1" "$how" $? "$4" "$5"
}
for f in "$tests"/fixtures/wasm_*.qz "$tests"/threads/channels.qz; do
  b=$(basename "$f" .qz)
  for js in "" --js; do
    one "$b" "$f" "$js" "${f%.qz}.out" 0
  done
done
list=$root/tools/wasm-fixtures.txt
[ -f "$list" ] || { echo "FAIL: no $list"; exit 1; }
# (The list on descriptor 3: a program reading its standard input must
# not take the rest of the list.)
while read -r path code <&3; do
  case $path in '' | '#'*) continue ;; esac
  f=$tests/$path
  one "$(basename "$f" .qz)" "$f" "" "${f%.qz}.out" "${code:-0}"
done 3< "$list"
# The cog: ../greet as a tagged git repository, the application
# depending on it by that tag.
cp -R "$tests/wasm_cog/greet" "$tests/wasm_cog/app" "$out/"
git -C "$out/greet" init -q
git -C "$out/greet" add Cog.toml src/greet.qz
git -C "$out/greet" -c user.name=wasm -c user.email=wasm@example.com commit -qm greet
git -C "$out/greet" tag v0.2.0
printf '[cog]\nname = "app"\nversion = "0.1.0"\n\n[dependencies]\nGreet = { git = "file://%s/greet", tag = "v0.2.0" }\n' "$out" > "$out/app/Cog.toml"
cd "$out/app" || exit 1
export QUARZ_CACHE=$out/cache
one wasm_cog "" "" "$tests/wasm_cog/app.out" 0
"$quarz" run < /dev/null > "$out/got" 2> "$out/err"
check wasm_cog "quarz run" $? "$tests/wasm_cog/app.out" 0
echo "wasm-build-smoke: $pass passed, $fail failed"
[ "$fail" = 0 ] && [ "$pass" -gt 0 ]
