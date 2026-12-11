#!/bin/bash
# Check that the wasm runtime library defines every native symbol the
# host's registries name (#1712): `quarz build` takes a native's symbol
# from the host build (quarz-vm's default features), so one the target's
# library lacks (a native not built there, a feature it is built
# without) fails to link a program that calls it. Such a native must be
# a stub there that raises NotImplementedError, under its own symbol.
# Needs wasi-sdk's llvm-nm (WASI_SDK_PATH).
#
#   tools/wasm-native-symbols.sh target/wasm32-wasip1/release/libquarz_vm.a
set -u
lib=$1
root=$(cd "$(dirname "$0")/.." && pwd)
nm=${WASI_SDK_PATH:-/opt/wasi-sdk}/bin/llvm-nm
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
# (For the host: without a target from the environment, which would list
# that target's symbols. The repository's .cargo/config.toml sets none.)
(cd "$root" && env -u CARGO_BUILD_TARGET cargo run -q -p quarz-vm --example native_symbols) > "$out/host" || {
  echo "FAIL: listing the host's native symbols"
  exit 1
}
if [ ! -s "$out/host" ]; then
  echo "FAIL: no native symbols listed for the host"
  exit 1
fi
"$nm" --defined-only -j "$lib" 2> "$out/nm.err" | grep -E '^qz(n|f|fc|o)\.' | LC_ALL=C sort -u > "$out/wasm"
if [ ! -s "$out/wasm" ]; then
  echo "FAIL: no native symbols in $lib"
  head -5 "$out/nm.err"
  exit 1
fi
LC_ALL=C sort -u "$out/host" -o "$out/host"
LC_ALL=C comm -23 "$out/host" "$out/wasm" > "$out/missing"
if [ -s "$out/missing" ]; then
  echo "FAIL: native symbols the host names that $lib does not define:"
  cat "$out/missing"
  exit 1
fi
echo "wasm-native-symbols: all $(wc -l < "$out/host") host symbols defined"
