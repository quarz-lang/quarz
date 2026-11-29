#!/usr/bin/env bash
# Differential fuzz of extension conformance: random programs (classes,
# modules, scoped and top-level extensions, abstract methods and methods
# with a body, overloads, methods of another result type) run with two
# quarz binaries, whose answers are compared.
#
#   tools/fuzz-extensions/run.sh OLD_QUARZ NEW_QUARZ [COUNT] [FIRST_SEED]
#
# For each seed and each generator (gen1.py: one extension per
# conformance; gen2.py: a module brought through a second extension;
# gen3.py: the witness record's rarer rules, #536 step 3: generic targets
# under different arguments, an extension's own method below a
# conformance, an own include whose only method of the name has another
# result type, two conformances to one module up a chain; gen4.py: an
# extension's class-side conformance, #669: the witness of a module's
# class method among the extension's own, the target's own, its own
# includes, the extension's includes and a superclass's; gen5.py: an
# abstract class's requirements implemented further up, by an include or
# by the subclass, called by name and through the abstract type; gen6.py:
# an abstract class's requirement whose implementation is not the first
# method of the name by arity, called through the abstract type), the
# program is run on the interpreter with each binary (QUARZ_NO_CACHE=1,
# QUARZ_THREADS=1, QUARZ_VERIFY=moves, a timeout of 60 seconds) and the
# two outputs (stdout and stderr together) and exit statuses are
# compared. A difference is any difference; the programs that differ are
# kept in OUT (default: a new temporary directory) as SEED.GEN.qz with
# both outputs, and listed. Prints a summary line:
#
#   fuzz-extensions: N programs, D differ, V violations with OLD, W with NEW
#
# Each program goes through words.py first, which says `override` where
# its methods replace a body (#552), from the program's own declarations.
# A method the model leaves undecided (a widened parameter, a type
# parameter, a default; at most four per program, the rest counted as
# skipped) is checked in both variants with NEW: their errors must differ
# by exactly one error at its `def`, the word's, and the right variant is
# kept (an implementation of abstract methods only may take either, with
# the same errors). The variant without a needed word stops at that
# declaration error, before the bodies: the body errors only the other
# variant reaches are accepted there when OLD, not requiring the word,
# reports them too (counted as "past a stopped check"). A program with a
# method past the cap is not compared between OLD and NEW. A word error
# in NEW's output on the decided program is
# a disagreement between the model and the checker. A program words.py
# cannot parse, an oracle failure and a disagreement each fail the run,
# printed with the program's line and the checker's error.
#
# (a violation: "internal error", "QIR fact violated", a panic or a
# TypeError in the output: the checker accepted a program that broke a
# guarantee; an assertion of NEW alone, an oracle's say, is a difference
# too). Exits 1 when anything differs, 0 otherwise, 2 on a usage error.
# FUZZ_GENS picks the generators (default: all six). COUNT is the
# number of seeds per generator (default 1000); runs go in
# parallel, FUZZ_JOBS at once (default: the number of CPUs).
#
# To compare a branch with main: build main in a second worktree with its
# own CARGO_TARGET_DIR and pass its target/debug/quarz as OLD_QUARZ.
set -euo pipefail

if [ "$#" -lt 2 ]; then
  echo "usage: tools/fuzz-extensions/run.sh OLD_QUARZ NEW_QUARZ [COUNT] [FIRST_SEED]" >&2
  exit 2
fi
old=$(readlink -f "$1")
new=$(readlink -f "$2")
count=${3:-1000}
first=${4:-1}
here=$(cd "$(dirname "$0")" && pwd)
out=${OUT:-$(mktemp -d)}
jobs_n=${FUZZ_JOBS:-$(nproc)}
[ -x "$old" ] && [ -x "$new" ] || { echo "fuzz-extensions: a binary cannot be run" >&2; exit 2; }
mkdir -p "$out"

one() {
  local gen=$1 seed=$2 old=$3 new=$4 here=$5 out=$6
  local dir
  dir=$(mktemp -d)
  python3 "$here/$gen.py" "$seed" > "$dir/raw.qz"
  # The `override` words, from the program's own declarations (#552,
  # words.py); a form it does not know fails the run.
  local und
  if ! und=$(python3 -I "$here/words.py" decide "$dir/raw.qz" "$dir/p.qz" 2>"$dir/words.err"); then
    echo "fuzz-extensions: $gen $seed: $(cat "$dir/words.err")" >&2
    rm -rf "$dir"
    echo "$gen $seed 0 0 0 0 0 0 0 1 0"
    return
  fi
  # Each undecided method, varied alone: the two variants' errors differ
  # by exactly one error at its `def`, the word's (missing in the variant
  # without it, or nothing replaced in the one with it). The variant
  # without that error is kept.
  # (Compared without columns: the word moves the rest of its line.)
  local werr='write `override def`|inherits no method `[^`]*` to replace|replaces no inherited method'
  local nund=0 checked=0 skipped=0 ofail=0 line
  set +e
  # (The lines words.py names to check, and those past the cap, which keep
  # no word and are no disagreement.)
  local lines skips
  lines=$(grep -v '^skip:' <<<"$und" || true)
  skips=$(sed -n 's/^skip://p' <<<"$und")
  for line in $lines; do
    nund=$((nund + 1))
  done
  for line in $skips; do
    skipped=$((skipped + 1))
  done
  nund=$((nund + skipped))
  local optional masked=0
  for line in $lines; do
    optional=0
    case $line in opt:*) optional=1; line=${line#opt:} ;; abs:*) optional=2; line=${line#abs:} ;; esac
    checked=$((checked + 1))
    python3 -I "$here/words.py" toggle "$dir/p.qz" "$line" "$dir/v.qz"
    (cd "$dir" && cp p.qz a.qz && QUARZ_NO_CACHE=1 QUARZ_THREADS=1 timeout 60 "$new" check a.qz 2>&1 | grep ': error: ' | sed -e 's/^a\.qz:/p.qz:/' -e 's/^\(p\.qz:[0-9]*\):[0-9]*:/\1:/' | sort > a.err)
    (cd "$dir" && cp v.qz b.qz && QUARZ_NO_CACHE=1 QUARZ_THREADS=1 timeout 60 "$new" check b.qz 2>&1 | grep ': error: ' | sed -e 's/^b\.qz:/p.qz:/' -e 's/^\(p\.qz:[0-9]*\):[0-9]*:/\1:/' | sort > b.err)
    local only_a only_b
    only_a=$(comm -23 "$dir/a.err" "$dir/b.err")
    only_b=$(comm -13 "$dir/a.err" "$dir/b.err")
    local wordon
    wordon=$(sed -n "${line}p" "$dir/v.qz" | grep -c 'override def')
    # (`a` is p.qz, `b` the variant; `wordon` says whether `b` has the word.)
    local missing nothing
    if [ "$wordon" = 1 ]; then missing=$only_a; nothing=$only_b; else missing=$only_b; nothing=$only_a; fi
    local ok=0
    local here_word
    here_word=$(grep "^p.qz:$line:" "$dir/a.err" | grep -Ec "$werr")
    if [ "$optional" != 0 ] && [ -z "$missing" ] && [ -z "$nothing" ] && [ "$here_word" = 0 ]; then
      # (An implementation of abstract methods only: both variants are
      # valid, their errors the same and neither the word's.)
      ok=1
    elif [ "$optional" = 1 ]; then
      ok=0
    elif [ "$optional" = 2 ] && [ -n "$missing" ]; then
      # (Over abstract methods only, the word is never missing.)
      ok=0
    elif [ -n "$missing" ] && [ -z "$nothing" ] && [ "$(wc -l <<<"$missing")" = 1 ] \
      && grep -q "^p.qz:$line:" <<<"$missing" && grep -q 'write `override def`' <<<"$missing"; then
      ok=1
      [ "$wordon" = 1 ] && cp "$dir/v.qz" "$dir/p.qz"
    elif [ "$optional" = 0 ] && [ -n "$missing" ] && [ "$(wc -l <<<"$missing")" = 1 ] \
      && grep -q "^p.qz:$line:" <<<"$missing" && grep -q 'write `override def`' <<<"$missing" \
      && ! grep -q "^p.qz:$line:" <<<"$nothing" && ! grep -Eq "$werr" <<<"$nothing"; then
      # The missing word is a declaration error, which stops the check
      # before the bodies: the variant with the word shows body errors
      # the other one never reached. Only when OLD does not require the
      # word does it tell: its check of the variant without the word must
      # report each of them.
      local wo old_err
      if [ "$wordon" = 1 ]; then wo=a.qz; else wo=b.qz; fi
      old_err=$(cd "$dir" && QUARZ_NO_CACHE=1 QUARZ_THREADS=1 timeout 60 "$old" check "$wo" 2>&1 | grep ': error: ' | sed -e "s/^$wo:/p.qz:/" -e 's/^\(p\.qz:[0-9]*\):[0-9]*:/\1:/' | sort)
      if grep -q "^p.qz:$line:.*write \`override def\`" <<<"$old_err" || [ -z "$(comm -23 <(echo "$nothing") <(echo "$old_err"))" ]; then
        ok=1
        masked=$((masked + 1))
        [ "$wordon" = 1 ] && cp "$dir/v.qz" "$dir/p.qz"
      fi
    elif [ -z "$missing" ] && [ -n "$nothing" ] && [ "$(wc -l <<<"$nothing")" = 1 ] \
      && grep -q "^p.qz:$line:" <<<"$nothing" && grep -Eq 'inherits no method|replaces no inherited method' <<<"$nothing"; then
      ok=1
      [ "$wordon" = 0 ] && cp "$dir/v.qz" "$dir/p.qz"
    fi
    if [ "$ok" = 0 ]; then
      ofail=$((ofail + 1))
      {
        echo "== oracle: $gen seed $seed, line $line: $(sed -n "${line}p" "$dir/p.qz")"
        echo "-- only without the word:"; echo "${missing:-(none)}"
        echo "-- only with the word:"; echo "${nothing:-(none)}"
      } >> "$out/$seed.$gen.oracle"
      cp "$dir/p.qz" "$out/$seed.$gen.qz"
    fi
  done
  local oo on so sn
  oo=$(cd "$dir" && QUARZ_NO_CACHE=1 QUARZ_THREADS=1 QUARZ_VERIFY=moves timeout 60 "$old" run p.qz 2>&1); so=$?
  on=$(cd "$dir" && QUARZ_NO_CACHE=1 QUARZ_THREADS=1 QUARZ_VERIFY=moves timeout 60 "$new" run p.qz 2>&1); sn=$?
  set -e
  local viol='internal error|QIR fact|panicked|^TypeError'
  local vo=0 vn=0 same=1
  grep -Eq "$viol" <<<"$oo" && vo=1
  grep -Eq "$viol" <<<"$on" && vn=1
  # A word error in NEW's output on the decided program: the model and the
  # checker disagree (a bug in one of them).
  local disagree=0 found
  found=$(grep -E "$werr" <<<"$on" || true)
  for line in $skips; do
    found=$(grep -v "^p\.qz:$line:" <<<"$found" || true)
  done
  if [ -n "$found" ]; then
    disagree=1
    cp "$dir/p.qz" "$out/$seed.$gen.qz"
    while read -r e; do
      local l
      l=$(sed -n 's/^p\.qz:\([0-9]*\):.*/\1/p' <<<"$e")
      echo "== disagreement: $gen seed $seed: ${l:+line $l: $(sed -n "${l}p" "$dir/p.qz")}"
      echo "   checker: $e"
    done <<<"$found" >> "$out/$seed.$gen.disagree"
  fi
  # (A program with a method past the cap keeps it without the word, which
  # NEW refuses where it replaces a body: OLD and NEW are not compared.)
  if [ "$skipped" -gt 0 ]; then
    :
  elif [ "$oo" != "$on" ] || [ "$so" != "$sn" ]; then
    same=0
    cp "$dir/p.qz" "$out/$seed.$gen.qz"
    printf '%s\n[exit %s]\n' "$oo" "$so" > "$out/$seed.$gen.old"
    printf '%s\n[exit %s]\n' "$on" "$sn" > "$out/$seed.$gen.new"
  fi
  rm -rf "$dir"
  echo "$gen $seed $same $vo $vn $nund $checked $skipped $ofail $disagree $masked"
}
export -f one

export FZ_OLD="$old" FZ_NEW="$new" FZ_HERE="$here" FZ_OUT="$out"
results=$(for gen in ${FUZZ_GENS:-gen1 gen2 gen3 gen4 gen5 gen6}; do
  seq "$first" $((first + count - 1)) | sed "s/^/$gen /"
done | xargs -P "$jobs_n" -n 2 bash -c 'one "$1" "$2" "$FZ_OLD" "$FZ_NEW" "$FZ_HERE" "$FZ_OUT"' _)

total=$(wc -l <<<"$results")
differ=$(awk '$3 == 0' <<<"$results" | wc -l)
vold=$(awk '$4 == 1' <<<"$results" | wc -l)
vnew=$(awk '$5 == 1' <<<"$results" | wc -l)
awk '$3 == 0 { print "differs: " $2 "." $1 }' <<<"$results" | sort -n
cat "$out"/*.oracle "$out"/*.disagree 2>/dev/null || true
# Per generator: programs, undecided methods, pairs checked, skipped by
# the cap, oracle failures, disagreements (and failures to parse, which
# count as disagreements).
awk '{ p[$1]++; u[$1] += $6; c[$1] += $7; s[$1] += $8; o[$1] += $9; d[$1] += $10; m[$1] += $11 }
  END { for (g in p) printf "  %s: %d programs, %d undecided, %d checked (%d past a stopped check), %d skipped by the cap (their programs not compared), %d oracle failures, %d disagreements\n", g, p[g], u[g], c[g], m[g], s[g], o[g], d[g] }' <<<"$results" | sort
ofail=$(awk '{ n += $9 } END { print n + 0 }' <<<"$results")
disagree=$(awk '{ n += $10 } END { print n + 0 }' <<<"$results")
echo "fuzz-extensions: $total programs, $differ differ, $vold violations with OLD, $vnew with NEW, $ofail oracle failures, $disagree disagreements (kept in $out)"
[ "$differ" -eq 0 ] && [ "$ofail" -eq 0 ] && [ "$disagree" -eq 0 ]
