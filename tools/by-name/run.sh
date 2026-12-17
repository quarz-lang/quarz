#!/usr/bin/env bash
# Counts the calls still made by name (#1333's plan, step 2) over a fixed
# corpus, with no behaviour changed:
#
#   tools/by-name/run.sh QUARZ OUT_DIR [COG_DIR...]
#
# QUARZ is the `quarz` binary to measure; every part runs it with
# QUARZ_BY_NAME=report:OUT_DIR/<part>.jsonl and QUARZ_NO_CACHE=1 (a unit
# read back from the checker's cache is not lowered again, which would
# hide its sites). Each program is given by its absolute path, so the
# report names files without collisions. Then summarize.py prints the
# count per part and category, and exits non-zero when a part did not run.
# The parts:
#
#   a      every tracked `.qz` program of this repository outside std/ and
#          this corpus, run (`quarz run`, stdin empty, 60 s each), and the
#          standard library's tests (`quarz test std/test`);
#   b-NAME each cog in COG_DIRs (a directory with a Cog.toml and a test/
#          directory, the DIR itself or one level down: a cog's `cli/`),
#          through its own tests (`quarz test` there, which lowers its
#          library and starts `quarz` for its fixtures: the variable
#          reaches them);
#   c      the review corpora of #1366 (corpus/refute1366, refute1366b):
#          the hand-written probes run, the `st/` ones checked (their
#          static statements run at check time, the one lowering `check`
#          makes), the line lists of refute1366 expanded on their
#          prologues, refute1366b's generators run;
#   d      gen.py's programs, run.
#
# Each program's outcome goes to OUT_DIR/<part>.outcomes (ok, refused,
# raised, timeout, panic), each `quarz test`'s exit status to
# OUT_DIR/<part>.status, and the parts expected to OUT_DIR/parts.expected.
set -u
QUARZ=${1:?usage: run.sh QUARZ OUT_DIR [COG_DIR...]}
OUT=${2:?usage: run.sh QUARZ OUT_DIR [COG_DIR...]}
shift 2
if [ ! -x "$QUARZ" ] || [ -d "$QUARZ" ]; then
  echo "run.sh: $QUARZ is not an executable" >&2
  exit 2
fi
QUARZ=$(cd "$(dirname "$QUARZ")" && pwd)/$(basename "$QUARZ")
mkdir -p "$OUT" || exit 2
OUT=$(cd "$OUT" && pwd)
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
rm -f "$OUT"/*.jsonl "$OUT"/*.status "$OUT"/*.outcomes "$OUT"/parts.expected
# (The corpus keeps the unsupported form of #1899, as the tests do,
# .cargo/config.toml.)
export QUARZ_NO_CACHE=1 QUARZ_THREADS=1 QUARZ_UNSUPPORTED_BOUNDED_INCLUDE=1
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT

# run_one PART COMMAND FILE: runs `quarz COMMAND FILE` from FILE's
# directory, FILE by its absolute path, and records its outcome.
run_one() {
  local part=$1 cmd=$2 file
  file=$(cd "$(dirname "$3")" && pwd)/$(basename "$3")
  (cd "$(dirname "$file")" && QUARZ_BY_NAME="report:$OUT/$part.jsonl" timeout 60 "$QUARZ" "$cmd" "$file" < /dev/null > /dev/null 2> "$TMP/err")
  local code=$? outcome
  if [ $code -eq 0 ]; then
    outcome=ok
  elif [ $code -eq 124 ]; then
    outcome=timeout
  elif grep -q "panicked\|internal error" "$TMP/err"; then
    outcome=panic
  elif grep -q ": error:" "$TMP/err"; then
    outcome=refused
  else
    outcome=raised
  fi
  printf '%s\t%s\n' "$outcome" "$file" >> "$OUT/$part.outcomes"
}

printf 'a\nc\nd\n' >> "$OUT/parts.expected"

# a: the repository's programs and the standard library's tests.
cd "$ROOT"
git ls-files '*.qz' | grep -v '^std/' | grep -v '^tools/by-name/' | while read -r f; do
  run_one a run "$ROOT/$f"
done
(cd "$ROOT" && QUARZ_BY_NAME="report:$OUT/a.jsonl" timeout 3600 "$QUARZ" test std/test < /dev/null > /dev/null 2>&1)
echo "quarz test std/test: $?" >> "$OUT/a.status"

# b: the cogs, through their tests.
for d in "$@"; do
  for c in "$d" "$d"/*/; do
    c=${c%/}
    [ -f "$c/Cog.toml" ] && [ -d "$c/test" ] || continue
    name=$(basename "$d")
    [ "$c" != "$d" ] && name="$name-$(basename "$c")"
    echo "b-$name" >> "$OUT/parts.expected"
    (cd "$c" && QUARZ_BY_NAME="report:$OUT/b-$name.jsonl" timeout 3600 "$QUARZ" test < /dev/null > /dev/null 2>&1)
    echo "quarz test: $?" >> "$OUT/b-$name.status"
  done
done

# c: the review corpora.
C=$HERE/corpus
for f in "$C"/refute1366/*.qz "$C"/refute1366b/*.qz; do
  run_one c run "$f"
done
run_one c run "$C/refute1366b/mf/main.qz"
for f in "$C"/refute1366/st/*.qz "$C"/refute1366b/st/*.qz; do
  [ "$(basename "$f")" = tbl.qz ] && continue
  run_one c check "$f"
done
for list in "$C"/refute1366/lists/*.txt; do
  name=$(basename "$list" .txt)
  n=0
  while IFS= read -r line; do
    [ -z "$line" ] && continue
    n=$((n + 1))
    f="$TMP/l-$name-$n.qz"
    { cat "$C/refute1366/lists/$name.prologue.qz"; printf '%s\n' "$line" | sed 's/;;/\n/g'; } > "$f"
    run_one c run "$f"
  done < "$list"
done
G=$C/refute1366b/gen
mkdir -p "$TMP/dead" "$TMP/dead2" "$TMP/gen"
python3 -I "$G/deadgen.py" "$TMP/dead" > /dev/null
python3 -I "$G/dead2gen.py" "$TMP/dead2" > /dev/null
for s in g1 g2 g3; do python3 -I "$G/gen.py" "$TMP/gen/" "$G/$s.py" > /dev/null; done
for f in "$TMP"/dead/*.qz "$TMP"/dead2/*.qz "$TMP"/gen/*.qz; do
  run_one c run "$f"
done

# d: the generator.
mkdir -p "$TMP/d"
python3 -I "$HERE/gen.py" "$TMP/d" > /dev/null
for f in "$TMP"/d/*.qz; do
  run_one d run "$f"
done

python3 -I "$HERE/summarize.py" "$OUT"
