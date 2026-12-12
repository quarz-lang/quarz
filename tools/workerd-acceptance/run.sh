#!/bin/bash
# #1681's acceptance on a local workerd: revision 6's probes (a)-(d),
# P1, P2's short case and P4, and the request timeout, against a Quarz
# program built with `--js` (accept.qz) and served by the glue's pool. Not in CI (a workerd job is
# a follow-up); run it after a change to the glue or the runtime's
# serving, and for a new workerd or compatibility date.
#
#   tools/workerd-acceptance/run.sh path/to/quarz path/to/workerd
#
# Ports: 18796 and 18797 (PORT and PORT1 override them). It takes about
# 10 s.
set -u
quarz=$(realpath "$1")
workerd=$(realpath "$2")
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
[ -n "${KEEP:-}" ] && echo "out: $out"
wpid=
trap '[ -n "$wpid" ] && kill "$wpid" 2> /dev/null; [ -n "${KEEP:-}" ] || rm -rf "$out"' EXIT
port=${PORT:-18796}
port1=${PORT1:-18797}
"$quarz" build --target wasm32-wasip1 --js "$here/accept.qz" -o "$out/accept.wasm" > "$out/build.log" 2>&1 || {
  cat "$out/build.log"
  exit 1
}
cp "$here/up.mjs" "$out/"
sed "s/@PORT@/$port/; s/@PORT1@/$port1/" "$here/config.capnp" > "$out/config.capnp"
(cd "$out" && exec "$workerd" serve config.capnp --verbose) > "$out/workerd.log" 2>&1 &
wpid=$!
for _ in $(seq 100); do
  curl -s -o /dev/null "http://127.0.0.1:$port/ready" && curl -s -o /dev/null "http://127.0.0.1:$port1/ready" && break
  sleep 0.1
done
pass=0
fail=0
# name, expected, got
check() {
  if [ "$2" = "$3" ]; then
    pass=$((pass + 1))
  else
    fail=$((fail + 1))
    printf 'FAIL %s\n  expected: %s\n  got:      %s\n' "$1" "$2" "$3"
  fi
}
get() { curl -s -w ' %{http_code}' --max-time 20 "http://127.0.0.1:$1$2"; }

# (Each port's readiness probe was its first instance's first request.)
# (d): an idle instance entered again by each request, its promises
# awaited in that request: the same instance, its count going on.
a=$(get $port /await)
b=$(get $port /await)
check "(d) sequential requests on one instance" "awaited 2 200 awaited 3 200" "$a $b"
# (a), (c), (d): 20 requests at once, in one isolate, each awaiting a
# promise made in its own request: all answered (8 instances at most,
# the others polling for one).
pids=()
for k in $(seq 20); do
  get $port /await > "$out/answer-c$k" &
  pids+=($!)
done
wait "${pids[@]}"
ok=$(grep -l ' 200$' "$out"/answer-c* | wc -l)
check "(c) 20 requests at once" 20 "$ok"
# (b): with a cap of 1, requests at once never wait on another
# request's promise: each polls on its own timer and is served.
pids=()
for k in $(seq 4); do
  get $port1 /await > "$out/answer-b$k" &
  pids+=($!)
done
wait "${pids[@]}"
ok=$(grep -l ' 200$' "$out"/answer-b* | wc -l)
check "(b) 4 requests at once on one instance" 4 "$ok"
# The request timeout (60 s by default, 2 s on `one`): a handler that
# waits on a promise that never settles answers 504, and its instance is
# freed: the next request, at the cap of 1, is served.
check "timeout: a hung event answers 504" "Gateway Timeout
 504" "$(get $port1 /hang)"
check "timeout: the instance is freed" " 200" "$(get $port1 /await | sed 's/^awaited [0-9]*//')"
# P1: a subrequest through a service binding.
check "P1 service binding" "up said pong 200" "$(get $port /up)"
# P2 (short): JS.wait_until's task runs after the response.
check "P2 after the response" "queued 200" "$(get $port /after)"
for _ in $(seq 50); do grep -q 'after ran' "$out/workerd.log" && break; sleep 0.1; done
check "P2 the task ran" 1 "$(grep -c 'after ran' "$out/workerd.log")"
# P4: a subrequest's settlement gets in while another task is busy.
check "P4 settled while busy" "settled while busy: true 200" "$(get $port /busy)"
# (a): no continuation was cancelled for crossing requests.
check "(a) no cancelled continuation" 0 "$(grep -c 'unlikely to run safely\|different request' "$out/workerd.log")"
check "no request ended as hung" 0 "$(grep -ci 'hung\|never resolve' "$out/workerd.log")"

echo "workerd-acceptance: $pass passed, $fail failed"
[ "$fail" = 0 ] || { echo "--- workerd.log (last 30 lines)"; tail -30 "$out/workerd.log"; }
[ "$fail" = 0 ]
