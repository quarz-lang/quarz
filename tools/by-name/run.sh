#!/usr/bin/env bash
# Counts the calls still made by name (#1333's plan, step 2) over a fixed
# corpus, with no behaviour changed:
#
#   tools/by-name/run.sh QUARZ OUT_DIR [COG_DIR...]
#
# QUARZ is the `quarz` binary to measure (by its full path); every part
# runs it with QUARZ_BY_NAME=report:OUT_DIR/<part>.jsonl and
# QUARZ_NO_CACHE=1 (a unit read back from the checker's cache is not
# lowered again, which would hide its sites). Then summarize.py prints the
# count per part and category. The parts:
#
#   a      every tracked `.qz` program of this repository outside std/ and
#          this corpus, run (`quarz run`, from its directory, stdin empty,
#          60 s each), and the standard library's tests (`quarz test
#          std/test`);
#   b-NAME each cog in COG_DIRs (a directory with a Cog.toml and a test/
#          directory, the DIR itself or one level down: a cog's `cli/`),
#          through its own tests (`quarz test` there, which lowers its
#          library and starts `quarz` for its fixtures: the variable
#          reaches them);
#   c      the review corpora of #1366 (corpus/refute1366, refute1366b):
#          the hand-written probes run, the `st/` ones checked (their
#          static statements run at check time), the line lists of
#          refute1366 expanded on their prologues, refute1366b's
#          generators run;
#   d      gen.py's programs, run.
#
# A part whose report holds no `lowered` line did not run, and
# summarize.py says so instead of counting it as zero.
set -u
QUARZ=${1:?usage: run.sh QUARZ OUT_DIR [COG_DIR...]}
OUT=${2:?usage: run.sh QUARZ OUT_DIR [COG_DIR...]}
shift 2
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
mkdir -p "$OUT"
rm -f "$OUT"/*.jsonl "$OUT"/*.status
export QUARZ_NO_CACHE=1 QUARZ_THREADS=1
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT

run_one() { # report file, command dir, args...
  local report=$1 dir=$2
  shift 2
  (cd "$dir" && QUARZ_BY_NAME="report:$report" timeout 60 "$QUARZ" "$@" < /dev/null > /dev/null 2>&1)
}

# a: the repository's programs and the standard library's tests.
cd "$ROOT"
git ls-files '*.qz' | grep -v '^std/' | grep -v '^tools/by-name/' | while read -r f; do
  run_one "$OUT/a.jsonl" "$(dirname "$f")" run "$(basename "$f")"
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
    (cd "$c" && QUARZ_BY_NAME="report:$OUT/b-$name.jsonl" timeout 3600 "$QUARZ" test < /dev/null > /dev/null 2>&1)
    echo "quarz test: $?" >> "$OUT/b-$name.status"
  done
done

# c: the review corpora.
C=$HERE/corpus
for f in "$C"/refute1366/*.qz "$C"/refute1366b/*.qz; do
  run_one "$OUT/c.jsonl" "$(dirname "$f")" run "$(basename "$f")"
done
run_one "$OUT/c.jsonl" "$C/refute1366b/mf" run main.qz
for f in "$C"/refute1366/st/*.qz "$C"/refute1366b/st/*.qz; do
  [ "$(basename "$f")" = tbl.qz ] && continue
  run_one "$OUT/c.jsonl" "$(dirname "$f")" check "$(basename "$f")"
done
for list in "$C"/refute1366/lists/*.txt; do
  name=$(basename "$list" .txt)
  n=0
  while IFS= read -r line; do
    [ -z "$line" ] && continue
    n=$((n + 1))
    f="$TMP/l-$name-$n.qz"
    { cat "$C/refute1366/lists/$name.prologue.qz"; printf '%s\n' "$line" | sed 's/;;/\n/g'; } > "$f"
    run_one "$OUT/c.jsonl" "$TMP" run "$(basename "$f")"
  done < "$list"
done
G=$C/refute1366b/gen
mkdir -p "$TMP/dead" "$TMP/dead2" "$TMP/gen"
python3 -I "$G/deadgen.py" "$TMP/dead" > /dev/null
python3 -I "$G/dead2gen.py" "$TMP/dead2" > /dev/null
for s in g1 g2 g3; do python3 -I "$G/gen.py" "$TMP/gen/" "$G/$s.py" > /dev/null; done
for f in "$TMP"/dead/*.qz "$TMP"/dead2/*.qz "$TMP"/gen/*.qz; do
  run_one "$OUT/c.jsonl" "$(dirname "$f")" run "$(basename "$f")"
done

# d: the generator.
mkdir -p "$TMP/d"
python3 -I "$HERE/gen.py" "$TMP/d" > /dev/null
for f in "$TMP"/d/*.qz; do
  run_one "$OUT/d.jsonl" "$TMP/d" run "$(basename "$f")"
done

python3 -I "$HERE/summarize.py" "$OUT"
