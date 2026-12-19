#!/bin/sh
# The differential test (README.md): each program in corpus/, and every
# fixture and example, checked by `quarz check --tree` and then by the
# model. A program the model disagrees on fails the run; one outside the
# model's range is counted. QUARZ is the `quarz` binary (default: the
# workspace's debug build).
set -u
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
quarz=${QUARZ:-$root/target/debug/quarz}
# (Made absolute when given as a relative path: a section below checks
# from a temporary directory. A bare name is looked up on PATH there too.)
case $quarz in /*) ;; */*) quarz=$(cd "$(dirname "$quarz")" && pwd)/${quarz##*/} ;; esac
# The fixtures keep the unsupported form of #1899 (an include in a bounded
# extension) as the tests have it (.cargo/config.toml).
export QUARZ_UNSUPPORTED_BOUNDED_INCLUDE=1
conf=$here/.lake/build/bin/conformance
agree=0 out=0 bad=0 forged=0 refused=0
err=$(mktemp)
# Whether the checker refuses a program: `quarz check --tree` exits with
# status 1 and an `error:` line on its standard error, no other way (a
# crash, a missing binary and a signal are not refusals). Leaves the
# tree in `tree` and the status in `st`.
refuses() {
  tree=$("$quarz" check --tree "$1" 2>"$err"); st=$?
  [ "$st" -eq 1 ] && grep -q 'error:' "$err"
}
for f in "$here"/corpus/*.qz $(find "$root/crates/quarz-cli/tests/fixtures" "$root/examples" -name '*.qz' | sort); do
  # (A fixture the checker refuses is not a program: skipped. Any other
  # failure of `quarz` fails the run.)
  if refuses "$f"; then
    # The corpus checks, by design.
    case $f in "$here"/corpus/*) bad=$((bad + 1)); echo "${f#$root/}: does not check" ;; esac
    continue
  elif [ "$st" -ne 0 ]; then
    bad=$((bad + 1)); echo "${f#$root/}: quarz check exited with status $st"
    continue
  fi
  r=$(printf '%s' "$tree" | "$conf")
  case $r in
    agrees) agree=$((agree + 1)) ;;
    "out of range"*) out=$((out + 1)) ;;
    *) bad=$((bad + 1)); echo "${f#$root/}: $r" ;;
  esac
  # The corpus is in range, by design.
  case $f in "$here"/corpus/*) case $r in "out of range"*) bad=$((bad + 1)); echo "${f#$root/}: $r" ;; esac ;; esac
done
# known/: programs the model is known to disagree on, each naming its
# issue. They are reported, not counted: one that stops disagreeing says
# so, to be moved to corpus/.
for f in "$here"/known/*.qz; do
  [ -e "$f" ] || continue
  if refuses "$f"; then
    # (Reported, not failed: the pull request that fixes the checker
    # moves it, README.)
    echo "${f#$root/}: no longer disagrees (the checker refuses it): move it"
    continue
  elif [ "$st" -ne 0 ]; then
    bad=$((bad + 1)); echo "${f#$root/}: quarz check exited with status $st"
    continue
  fi
  r=$(printf '%s' "$tree" | "$conf")
  case $r in
    disagrees*) echo "${f#$root/}: known disagreement ($(grep -o 'quarz#[0-9]*' "$f" | head -1))" ;;
    *) echo "${f#$root/}: no longer disagrees (${r:-no answer}): move it" ;;
  esac
done
# targets/: one program per kind of type a run-time test can name (README,
# the allow-list), each saying on its first line what the translator must
# answer: `agrees`, or the reason it is out of range. (And programs kept
# whole for a later stage, with the reason they are out of range now.)
# `# expect: refused`: a program the Rust checker must refuse
# (`refuses` above), which was a known disagreement until the checker's
# fix; counted apart. Any other failure of `quarz` fails the run.
for f in "$here"/targets/*.qz; do
  want=$(sed -n '1s/^# expect: //p' "$f")
  if refuses "$f"; then
    r=refused
  elif [ "$st" -ne 0 ]; then
    r="quarz check exited with status $st"
  else
    r=$(printf '%s' "$tree" | "$conf" | head -1)
  fi
  if [ -n "$want" ] && [ "$r" = "$want" ]; then
    case $r in agrees) agree=$((agree + 1)) ;; refused) refused=$((refused + 1)) ;; *) out=$((out + 1)) ;; esac
  else
    bad=$((bad + 1)); echo "${f#$root/}: ${r:-does not check}, expected: $want"
  fi
done
# A program's file named like a standard library module's (`<std:conf>.qz`)
# is the program's, translated as any other: which unit is a module's is
# the tree's `std` field, not its name (quarz#1818). Written here, not kept
# in the tree: a checkout may refuse `<` and `:` in a file name. Each case:
# the file's text, the main file's, and the answer. An out-of-range method
# there is out of range, called from the main file or not (dropped, the
# call made the model disagree, and a unit nothing called agreed unread);
# an in-range one called agrees. And a real module the program requires
# is still dropped, as the prelude is: `json` as a program's unit is out
# of range.
tmp=$(mktemp -d)
std_named() { # TEXT MAIN WANT
  rm -f "$tmp"/*.qz
  [ -n "$1" ] && printf '%s\n' "$1" > "$tmp/<std:conf>.qz"
  printf '%s\n' "$2" > "$tmp/main.qz"
  # (Checked from its directory: a unit's name is its path as given, so
  # only there does it begin `<std:`, as the name test read it.)
  cd "$tmp" || exit 1
  if refuses main.qz || [ "$st" -ne 0 ]; then
    r="quarz check exited with status $st"
  else
    r=$(printf '%s' "$tree" | "$conf" | head -1)
  fi
  cd "$here" || exit 1
  if [ "$r" = "$3" ]; then
    case $r in agrees) agree=$((agree + 1)) ;; *) out=$((out + 1)) ;; esac
  else
    bad=$((bad + 1)); echo "std-named units: main \`$2\`: ${r:-no answer}, expected: $3"
  fi
}
twice='def twice(n: Int = 1, &blk: (Int) -> Int) -> Int = blk.call(n) + blk.call(n)'
blocked="out of range: a parameter with a default in a method with a block"
std_named "$twice" 'require_relative "<std:conf>"
puts twice(2) { |x| x }' "$blocked"
std_named "$twice" 'require_relative "<std:conf>"
puts 1' "$blocked"
std_named 'def double(n: Int) -> Int = n + n' 'require_relative "<std:conf>"
puts double(2)' agrees
std_named '' 'require "json"
puts 1' agrees
rm -rf "$tmp"
# forged/: programs the Rust checker refuses, which so give no tree, as
# trees forged from accepted ones (`# forge: FROM TO`, forge.py): the
# program as written must agree, and its forged tree must get the answer
# its `# expect:` line says (a hole the model must not agree on).
for f in "$here"/forged/*.qz; do
  [ -e "$f" ] || continue
  want=$(sed -n 's/^# expect: //p' "$f" | head -1)
  args=$(sed -n 's/^# forge: //p' "$f" | head -1)
  tree=$("$quarz" check --tree "$f" 2>/dev/null)
  plain=$(printf '%s' "$tree" | "$conf" | head -1)
  # shellcheck disable=SC2086
  r=$(printf '%s' "$tree" | python3 "$here/forged/forge.py" $args | "$conf" | head -1)
  case $plain:$r in
    agrees:"$want"*) [ -n "$want" ] && forged=$((forged + 1)) || bad=$((bad + 1)) ;;
    *) bad=$((bad + 1)); echo "${f#$root/}: as written: ${plain:-does not check}; forged: ${r:-no tree}, expected: $want" ;;
  esac
done
echo "forged: $forged trees answer as expected"
# chain/: which method a call on a union receiver runs. Each `# run:`
# line of a program there is an expression, evaluated after the
# program's definitions by the run time (`puts` of it) and by the
# model's evaluator on the translated program (`conformance --run`):
# the two must print the same.
# order/: the same for which of a class's ancestors' methods a call
# runs (a module an extension includes among them), and which
# `initialize` a `super` reaches.
runs() { # DIR table|any: prints how many cases ran as the model's
  n=0 # (run in a subshell, by `$(…)`: the names are its own)
  tmp=$(mktemp -d)
  for f in "$here/$1"/*.qz; do
    [ -e "$f" ] || continue
    grep -v '^# run: ' "$f" > "$tmp/defs.qz"
    sed -n 's/^# run: //p' "$f" > "$tmp/cases"
    while IFS= read -r e; do
      { cat "$tmp/defs.qz"; printf '%s\n' "$e"; } > "$tmp/model.qz"
      { cat "$tmp/defs.qz"; printf 'puts(%s)\n' "$e"; } > "$tmp/run.qz"
      tree=$("$quarz" check --tree "$tmp/model.qz" 2>/dev/null)
      m=$(printf '%s' "$tree" | "$conf" --run | head -1)
      r=$(QUARZ_NO_CACHE=1 "$quarz" run "$tmp/run.qz" 2>&1 < /dev/null | head -1)
      # (In chain/, a case is a call by a table: the tree has one.)
      if [ -n "$m" ] && [ "$m" = "$r" ] &&
          { [ "$2" = any ] || ! printf '%s' "$tree" | grep -q '"union_calls": *{}'; }; then
        n=$((n + 1))
      else
        echo "${f#$root/}: $e: the model gives ${m:-nothing}, the run $r" >&2
        echo bad >> "$tmp/bad"
      fi
    done < "$tmp/cases"
  done
  [ -e "$tmp/bad" ] && n="$n bad"
  rm -rf "$tmp"
  echo "$n"
}
chain=$(runs chain table)
case $chain in *bad) bad=$((bad + 1)); chain=${chain% bad} ;; esac
[ "$chain" -gt 0 ] || { bad=$((bad + 1)); echo "chain: no case ran"; }
echo "chain: $chain calls on a union receiver run the method the model's chain runs"
order=$(runs order any)
case $order in *bad) bad=$((bad + 1)); order=${order% bad} ;; esac
[ "$order" -gt 0 ] || { bad=$((bad + 1)); echo "order: no case ran"; }
echo "order: $order calls run the method the model's lookup runs"
# The run time's tests of arrays against the model's (README, what is
# trusted): the program `elements qz` prints, run, must answer each test
# as `elements expect` says.
elems=$here/.lake/build/bin/elements
tmp=$(mktemp -d)
"$elems" qz > "$tmp/elements.qz" && "$elems" expect > "$tmp/expect" &&
  QUARZ_NO_CACHE=1 "$quarz" run "$tmp/elements.qz" > "$tmp/out" 2>&1
if cmp -s "$tmp/out" "$tmp/expect" && [ -s "$tmp/expect" ]; then
  echo "elements: $(wc -l < "$tmp/expect") tests of arrays answer as the model says"
else
  bad=$((bad + 1)); echo "elements: the run time's tests of arrays differ from the model's"
  diff "$tmp/out" "$tmp/expect" | head -20
fi
rm -rf "$tmp"
# The native-compared classes (README, the test of a range): the
# translator's list is the classes of std all of whose `<=>` are
# natives (by the top-level declaration each `def <=>` is in; one in an
# extension is not the class's own), and ranges of them answer the test
# for any value without an error (ranges/native_compared.qz).
listed=$(sed -n '/^def nativeCompared/,/^$/p' "$here/QuarzCore/Conformance.lean" | grep -o '"[A-Za-z]*"' | tr -d '"' | sort | tr '\n' ' ')
found=$(awk '
  /^(class|data|enum|module|extension) / { kind = $1; name = $2; sub(/[^A-Za-z_:].*/, "", name) }
  /^ *(native )?def <=>/ && kind != "extension" && kind != "module" {
    if ($0 ~ /native def/) { if (!(name in seen)) seen[name] = 1 } else seen[name] = 0
  }
  END { for (n in seen) if (seen[n]) print n }' "$root"/std/*.qz | sort | tr '\n' ' ')
if [ -n "$listed" ] && [ "$listed" = "$found" ]; then
  if ran=$(QUARZ_NO_CACHE=1 QUARZ_THREADS=1 "$quarz" run "$here/ranges/native_compared.qz" 2>&1); then
    echo "ranges: the native-compared classes are std's ($listed), and their ranges answer any value"
  else
    bad=$((bad + 1)); echo "ranges: a range of a native-compared class fails on a value:"; printf '%s\n' "$ran" | tail -3
  fi
else
  bad=$((bad + 1)); echo "ranges: nativeCompared is [$listed], std's classes with native <=> only are [$found]"
fi
rm -f "$err"
[ "$refused" -eq 0 ] || echo "refused: $refused programs the checker refuses, as their targets expect"
echo "conformance: $agree agree, $out out of range, $bad disagree"
[ "$bad" -eq 0 ]
