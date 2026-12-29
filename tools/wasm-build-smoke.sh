#!/bin/bash
# Compile Quarz programs for wasm32-wasip1 with `quarz build --target
# wasm32-wasip1` and run them, against the output the VM gives (#1680):
# - the fixtures named `wasm_*.qz` and tests/threads' `channels` (whose
#   tasks suspend in compiled code), under wasmtime and, built with
#   `--js`, under Node (tools/wasm-node.mjs);
# - tests/wasm/trap_flush.qz, built with `--js`, under Node;
# - the programs of tests/wasm that serve (`JS.serve`), built with
#   `--js`, given requests by tools/wasm-fetch.mjs;
# - a module that fails to initialize, under a built glue;
# - the fixtures tools/wasm-fixtures.txt lists, under wasmtime and,
#   built with `--js`, under Node, but those given a variable (the glue
#   gives a program no environment: they are the Asyncify runtime's
#   test devices);
# - tests/wasm/deep_wait.qz built at -O0 (QUARZ_AOT_OPT=0), under
#   wasmtime;
# - an application with a cog without natives (tests/wasm_cog), whose
#   cog it fetches from a git repository it makes, under wasmtime.
# They are built in parallel, a program that several cells run once, then
# run one at a time. Each is compared with its `.out`, which the VM's output matches: the test binaries
# check it for the fixtures (tests/builtins.rs, tests/threads.rs), and
# this script for the cog's application, which it also runs with
# `quarz run` against the same file; tests/wasm's fixtures are wasm
# only, their `.out` what this target prints. Needs wasi-sdk
# (WASI_SDK_PATH), Binaryen's wasm-opt, wasmtime, git, Node (25 or
# later, for JSPI, which `--js` modules switch tasks with, #1682) and the
# two runtimes built for the target with the `test-hooks` feature, as
# CI's wasm job builds them, for the panic test of
# tests/wasm/panic_flush.qz and the overrun of
# tests/wasm/asyncify_overrun.qz, each in a cargo invocation of its own
# (`cargo build --release -p quarz-vm --target wasm32-wasip1
# --no-default-features --features crypto,test-hooks`, then the same
# with `-p quarz-vm-jspi` and without `--no-default-features`).
#
# WASM_SMOKE_SHARD=k/n runs one of n parts, as CI's jobs do, each cell in
# exactly one: the cells of one build together, and the builds dealt out
# in turn, those with the Asyncify pass (which take about three to four times
# as long) apart from the others, so that each part has its share of both.
#
#   tools/wasm-build-smoke.sh path/to/host/quarz
set -u
quarz=$(realpath "$1")
shard=${WASM_SMOKE_SHARD:-1/1}
[[ $shard =~ ^([1-9])/([1-9])$ ]] && [ "${BASH_REMATCH[1]}" -le "${BASH_REMATCH[2]}" ] ||
  { echo "FAIL: WASM_SMOKE_SHARD=$shard is not k/n"; exit 1; }
part=${BASH_REMATCH[1]} parts=${BASH_REMATCH[2]}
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
# The programs, one per line of $out/specs, separated by `|`: name (each
# its own; a build's files are named after the first cell that runs it),
# how it runs (wasmtime, wasmtime-O0 for a build at -O0, --js, or fetch for a `--js`
# build given requests), source (a file, or empty for the application in
# the directory given next), directory, expected output, expected exit
# code, a variable `NAME=VALUE` for the program (wasmtime), options for
# Node (--js), the requests (fetch: tools/wasm-fetch.mjs's arguments),
# or nothing.
add() { printf '%s|%s|%s|%s|%s|%s|%s\n' "$1" "$2" "$3" "$4" "$5" "$6" "${7:-}" >> "$out/specs"; }
: > "$out/specs"
for f in "$tests"/fixtures/wasm_*.qz "$tests"/threads/channels.qz; do
  b=$(basename "$f" .qz)
  add "$b" wasmtime "$f" "$root" "${f%.qz}.out" 0
  add "$b-js" --js "$f" "$root" "${f%.qz}.out" 0
done
# A trap the runtime does not see (the engine's stack exhausted), under
# the glue: what the program printed before it is written out (#1722).
# (A small stack for Node, so that the engine's runs out well before the
# runtime's shadow stack does, which raises SystemStackError instead:
# Node's default holds about 31,000 of its frames, the main task's
# shadow stack 13,000 (#1695); 200 KB holds about 6,000. Measured under
# Asyncify; under JSPI, whose main task runs on an engine stack of its
# own, `--stack-size` still bounds it: the cell traps.)
add trap_flush-js --js "$tests/wasm/trap_flush.qz" "$root" "$tests/wasm/trap_flush.out" 134 --stack-size=200
# The JS bridge (#1681): there under the glue (and a program left
# waiting on a promise that never settles ending with 70), and every
# method raising NotImplementedError in a WASI module, which has none.
add js_bridge-js --js "$tests/wasm/js_bridge.qz" "$root" "$tests/wasm/js_bridge.out" 0
add js_never-js --js "$tests/wasm/js_never.qz" "$root" "$tests/wasm/js_never.out" 70
add js_unavailable wasmtime "$tests/wasm/js_unavailable.qz" "$root" "$tests/wasm/js_unavailable.out" 0
# Serving (`JS.serve`, #1681), through the glue's pool of instances:
# requests to the handler, reused instances and new ones; the pool at
# its cap (503 at once, or served after a wait); an abort and a timeout
# (504); a body written past the time an event has after its response;
# the idle memory limit; a top level that leaves a task (one
# event per instance); the two ways an event ends its instance; a
# program that does not serve (its top level once); a top level that
# raises (500, run again on the next request); a request aborted, or
# timed out, while its instance's top level runs; a program that does
# not serve, its top level longer than the timeout, then with it off.
s=$tests/wasm
add js_serve-fetch fetch "$s/js_serve.qz" "$root" "$s/js_serve.out" 0 \
  "/hello /await /after /raise /request /promise /nested /rebind /in-event /slow,/hello /hello /left /hello"
add js_serve-busy fetch "$s/js_serve.qz" "$root" "$s/js_serve-busy.out" 0 "--env QUARZ_MAX_INSTANCES=1 --env QUARZ_BUSY_WAIT=0 /slow,/hello"
add js_serve-body fetch "$s/js_serve.qz" "$root" "$s/js_serve-body.out" 0 "--faster 20 /body,/hello@2000 /long-after,/hello@2400 /body-raise,/hello@2400"
add js_serve-wait fetch "$s/js_serve.qz" "$root" "$s/js_serve-wait.out" 0 "--env QUARZ_MAX_INSTANCES=1 /slow,/hello"
add js_serve-abort fetch "$s/js_serve.qz" "$root" "$s/js_serve-abort.out" 0 "/wait!500 /hello"
add js_serve-timeout fetch "$s/js_serve.qz" "$root" "$s/js_serve-timeout.out" 0 "--env QUARZ_REQUEST_TIMEOUT=1000 /wait /hello"
add js_serve-memory fetch "$s/js_serve.qz" "$root" "$s/js_serve-memory.out" 0 "--env QUARZ_IDLE_MEMORY_LIMIT=1KiB /hello /hello"
add js_serve_left-fetch fetch "$s/js_serve_left.qz" "$root" "$s/js_serve_left.out" 0 "/hello /hello"
add js_serve_end-exit fetch "$s/js_serve_end.qz" "$root" "$s/js_serve_end-exit.out" 0 "/exit /hello"
add js_serve_end-deadlock fetch "$s/js_serve_end.qz" "$root" "$s/js_serve_end-deadlock.out" 0 "/deadlock /hello"
add js_slow_top-abort fetch "$s/js_slow_top.qz" "$root" "$s/js_slow_top-abort.out" 0 "/a!10 /b"
add js_slow_top-timeout fetch "$s/js_slow_top.qz" "$root" "$s/js_slow_top-timeout.out" 0 "--env QUARZ_REQUEST_TIMEOUT=30 /a"
add js_once-fetch fetch "$s/js_once.qz" "$root" "$s/js_once.out" 0 "/a /b"
add js_long-timeout fetch "$s/js_long.qz" "$root" "$s/js_long-timeout.out" 0 "--env QUARZ_REQUEST_TIMEOUT=50 /a"
add js_long-off fetch "$s/js_long.qz" "$root" "$s/js_long-off.out" 0 "--env QUARZ_REQUEST_TIMEOUT=off /a /b"
add js_fail-fetch fetch "$s/js_fail.qz" "$root" "$s/js_fail.out" 0 "/a /b"
# Built at -O0 (whose frames need several times the buffer of -O1's and
# above, #1727): its tasks get the whole area as their buffer, and waits
# at every depth still end with SystemStackError, not the buffer's abort.
add deep_wait-O0 wasmtime-O0 "$tests/wasm/deep_wait.qz" "$root" "$tests/wasm/deep_wait.out" 0
list=$root/tools/wasm-fixtures.txt
[ -f "$list" ] || { echo "FAIL: no $list"; exit 1; }
while read -r path code env; do
  case $path in '' | '#'*) continue ;; esac
  f=$tests/$path
  add "$(basename "$f" .qz)" wasmtime "$f" "$root" "${f%.qz}.out" "${code:-0}" "$env"
  [ -n "$env" ] || add "$(basename "$f" .qz)-js" --js "$f" "$root" "${f%.qz}.out" "${code:-0}"
done < "$list"
# The cog: ../greet as a tagged git repository, the application
# depending on it by that tag.
cp -R "$tests/wasm_cog/greet" "$tests/wasm_cog/app" "$out/"
git -C "$out/greet" init -q
git -C "$out/greet" add Cog.toml src/greet.qz
git -C "$out/greet" -c user.name=wasm -c user.email=wasm@example.com commit -qm greet
git -C "$out/greet" tag v0.2.0
printf '[cog]\nname = "app"\nversion = "0.1.0"\n\n[dependencies]\nGreet = { git = "file://%s/greet", tag = "v0.2.0" }\n' "$out" > "$out/app/Cog.toml"
export QUARZ_CACHE=$out/cache
add wasm_cog wasmtime "" "$out/app" "$tests/wasm_cog/app.out" 0
dup=$(cut -d'|' -f1 "$out/specs" | sort | uniq -d)
[ -z "$dup" ] || { echo "FAIL: programs listed twice: $dup"; exit 1; }
# This part's cells, the others dropped from the list.
all=$(wc -l < "$out/specs")
declare -A part_of
asyncify=0 js=0
while IFS='|' read -r name how src dir rest; do
  kind=$how
  [ "$how" = fetch ] && kind=--js
  key="$kind|$src|$dir"
  if [ -z "${part_of[$key]:-}" ]; then
    if [ "$kind" = --js ]; then
      part_of[$key]=$((js % parts + 1)) js=$((js + 1))
    else
      part_of[$key]=$((asyncify % parts + 1)) asyncify=$((asyncify + 1))
    fi
  fi
  [ "${part_of[$key]}" != "$part" ] || printf '%s|%s|%s|%s|%s\n' "$name" "$how" "$src" "$dir" "$rest"
done < "$out/specs" > "$out/part"
mv "$out/part" "$out/specs"
echo "wasm-build-smoke: part $shard, $(wc -l < "$out/specs") of $all cells"
mine() { [ -n "${built[$1]:-}" ]; } # whether this part has the cell $1

# Build them all, as many at a time as there are CPUs (a build is mostly
# wasm-opt, on one thread: with the Asyncify pass but for `--js`), each's
# status in NAME.rc. The cells that differ only in how the program is run
# (the requests, the variables, the options for Node) share one build
# (#1958): `built` has the name of each cell's.
build() { # name, how, source, directory
  local js= opt=
  [ "$2" = --js ] || [ "$2" = fetch ] && js=--js
  [ "$2" = wasmtime-O0 ] && opt=QUARZ_AOT_OPT=0
  (cd "$4" && env $opt "$quarz" build --target wasm32-wasip1 $js $3 -o "$out/$1.wasm") < /dev/null > "$out/$1.build" 2>&1
  echo $? > "$out/$1.rc"
}
par=$(nproc 2> /dev/null || echo 2)
started=$SECONDS
declare -A first built
while IFS='|' read -r name how src dir _ _ _; do
  kind=$how
  [ "$how" = fetch ] && kind=--js
  key="$kind|$src|$dir"
  built[$name]=${first[$key]:-$name}
  [ -z "${first[$key]:-}" ] || continue
  first[$key]=$name
  while [ "$(jobs -rp | wc -l)" -ge "$par" ]; do wait -n; done
  build "$name" "$how" "$src" "$dir" &
done < "$out/specs"
wait
echo "wasm-build-smoke: built ${#first[@]} programs for $(wc -l < "$out/specs") cells, $par at a time, in $((SECONDS - started)) s"

# Run them, one at a time, with no standard input (the specs stay on
# descriptor 3).
while IFS='|' read -r name how _ _ expected code env <&3; do
  b=${built[$name]}
  if [ "$(cat "$out/$b.rc" 2> /dev/null)" != 0 ]; then
    fail=$((fail + 1))
    echo "FAIL $name ($how): the build failed"
    head -20 "$out/$b.build"
    continue
  fi
  if [ "$how" = wasmtime ] || [ "$how" = wasmtime-O0 ]; then
    wasmtime run -W max-wasm-stack=4194304 ${env:+--env "$env"} "$out/$b.wasm" < /dev/null 3<&- > "$out/got" 2> "$out/err"
  elif [ "$how" = fetch ]; then
    node "$root/tools/wasm-fetch.mjs" "$out/$b.mjs" $env < /dev/null 3<&- > "$out/got" 2> "$out/err"
  else
    node $env "$root/tools/wasm-node.mjs" "$out/$b.mjs" < /dev/null 3<&- > "$out/got" 2> "$out/err"
  fi
  check "$name" "$how" $? "$expected" "$code"
done 3< "$out/specs"
# A module that fails to initialize (its `_initialize` traps), under a
# built glue: the program ends with 70 and says why, on Node as on a
# Worker, whose later requests answer with that end (#1735). (A module
# of one function: the type `() -> ()`, exported as `_initialize`, its
# body `unreachable`, which the message must name: the trap in
# `_initialize`, not a failure of the glue's before or after it.)
if mine trap_flush-js; then # (whose glue it takes)
printf '\0asm\1\0\0\0\1\4\1\x60\0\0\3\2\1\0\7\x0f\1\x0b_initialize\0\0\n\5\1\3\0\0\x0b' > "$out/initfail.wasm"
sed 's|"\./trap_flush-js\.wasm"|"./initfail.wasm"|' "$out/trap_flush-js.mjs" > "$out/initfail.mjs"
# (The driver passes for a Worker, so that the first request starts the
# program, as on workerd; the exit code is then the driver's.)
cat > "$out/initfail-worker.mjs" << 'END'
Object.defineProperty(globalThis, "navigator", { value: { userAgent: "Cloudflare-Workers" } });
const { default: glue, finished } = await import("./initfail.mjs");
for (let i = 0; i < 2; i++) {
  const r = await glue.fetch(new Request("http://localhost/"), {}, {});
  console.log(`${r.status} ${(await r.text()).trim()}`);
}
process.exitCode = await finished;
END
if ! grep -q '"\./initfail\.wasm"' "$out/initfail.mjs"; then
  fail=$((fail + 1))
  echo "FAIL initfail: the glue's import of its module was not found"
else
  : > "$out/initfail.out"
  node "$root/tools/wasm-node.mjs" "$out/initfail.mjs" < /dev/null > "$out/got" 2> "$out/err"
  rc=$?
  grep -q '^quarz: the program could not start: .*unreachable' "$out/err" || echo "(no message)" >> "$out/got"
  check initfail-js node $rc "$out/initfail.out" 70
  printf '200 exit 70\n200 exit 70\n' > "$out/initfail-worker.out"
  node "$root/tools/wasm-node.mjs" "$out/initfail-worker.mjs" < /dev/null > "$out/got" 2> "$out/err"
  rc=$?
  grep -q '^quarz: the program could not start: .*unreachable' "$out/err" || echo "(no message)" >> "$out/got"
  check initfail-fetch node $rc "$out/initfail-worker.out" 70
fi
fi
# The cog's application on the VM too, against the same output.
if mine wasm_cog; then
  cd "$out/app" || exit 1
  "$quarz" run < /dev/null > "$out/got" 2> "$out/err"
  check wasm_cog "quarz run" $? "$tests/wasm_cog/app.out" 0
fi
echo "wasm-build-smoke: $pass passed, $fail failed"
[ "$fail" = 0 ] && [ "$pass" -gt 0 ]
