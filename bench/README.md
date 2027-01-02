# Benchmarks

Small programs used to profile the interpreter and compiled code; `fib`, `loop`, `collections`, `objects`, `strings` and `dispatch` take 20–125 ms each compiled (`quarz build`) and up to seconds interpreted. Run them with a release build:

```sh
cargo build --release
for b in fib loop collections objects strings; do
  /usr/bin/time -f "$b %es" ./target/release/quarz run bench/$b.qz
done
```

| Program | What it measures |
| --- | --- |
| `fib.qz` | method calls and integer arithmetic (`fib(37)`) |
| `loop.qz` | `while` loops, local variables and `+=` (120 M iterations) |
| `collections.qz` | `Array`/`Hash` building, `map`/`select`/`reduce` with blocks |
| `comprehension.qz` | `for` over two ranges with a guard, one that keeps few elements and one that keeps half (#320) |
| `objects.qz` | object construction, field access and dynamic dispatch |
| `strings.qz` | string concatenation, interpolation and splitting |
| `dispatch.qz` | calls to a method three classes override (45 M dispatched calls) |
| `toplevel_calls.qz` | calls of a top-level `def` from 4 tasks (12M calls), with `QUARZ_THREADS` workers |
| `tak.qz` | recursive calls: the Takeuchi function `tak(3n, 2n, n)`, `n` from the command line (`quarz run bench/tak.qz 10`) |
| `sort_objects.qz` | `sort`/`min`/`max` of 200k objects comparable by their own `<=>` (every comparison a dispatched `Comparable#<=>`, #599) |
| `startup.qz` | one line printed: the start-up every other row includes |
| `calls.qz` | one call path at a time (a native through `native!`/`fast!`/`owned!`, a block called by a native or by Quarz code, `iter.rs` loops, static and dynamic calls, `new`, keywords, defaults): `calls.sh [--vm]` prints instructions per operation, compiled and interpreted (#984) |

`compare/` holds the same programs in Go, Rust, Crystal and Ruby (which Spinel also compiles) and a script that times all of them side by side; see `compare/README.md` for the latest numbers.
