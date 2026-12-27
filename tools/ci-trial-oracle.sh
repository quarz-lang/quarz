#!/bin/sh
# The trials' oracle in CI (#1999): `quarz check` under
# `QUARZ_VERIFY_TRIALS=1` over the fixtures, the union tables, the
# argument-order programs, the trials' rows and the examples, when the
# change touches the checker's trials (`crates/quarz-types/src/check.rs`
# or `check/`), on a pull request and on a push alike (a push compares
# the commit with its first parent). Any other change skips it: the
# oracle reads nothing else.
#
# The oracle panics (exit 101) where a check that was given up left
# something behind that its table does not list (`trial_oracle.rs`). A
# program the checker refuses exits 1, which is no failure here: many
# fixtures are refused on purpose. Anything else (a panic, a signal, a
# timeout) fails the step, with the program's name and its last lines.
#
# usage: tools/ci-trial-oracle.sh [--always] [QUARZ]
# `--always` skips the decision (for a local run); QUARZ defaults to
# target/debug/quarz. The checkout must have the commit's first parent
# (`fetch-depth: 2`).
set -eu
always=false
if [ "${1:-}" = --always ]; then
  always=true
  shift
fi
quarz=${1:-target/debug/quarz}
if [ "$always" = false ]; then
  # (`git diff` on its own first: in a pipeline its failure would be
  # lost. Where the parent is missing, the oracle runs.)
  if files=$(git diff --name-only --no-renames HEAD^1 HEAD); then
    if ! printf '%s\n' "$files" |
      grep -q -E '^crates/quarz-types/src/(check\.rs$|check/)'; then
      echo "The checker's trials did not change: the oracle is not run."
      exit 0
    fi
  fi
fi
log=$(mktemp -d)
trap 'rm -rf "$log"' EXIT
git ls-files \
  'crates/quarz-cli/tests/fixtures/*.qz' \
  'crates/quarz-cli/tests/union_tables/*.qz' \
  'crates/quarz-cli/tests/argument_order/*.qz' \
  'crates/quarz-cli/tests/trials/*.qz' \
  'examples/*.qz' > "$log/files"
# One process per file, as many at a time as there are CPUs; a failure
# leaves a file named after the program's number in the list.
export QUARZ_VERIFY_TRIALS=1 QUARZ_NO_CACHE=1
# shellcheck disable=SC2016
nl -ba -w1 -s' ' "$log/files" | xargs -P "$(nproc)" -L 1 sh -c '
  out=$(timeout 300 "$0" check "$3" 2>&1) && exit 0
  code=$?
  [ "$code" -eq 1 ] && exit 0
  { echo "$3: exit $code"; printf "%s\n" "$out" | tail -n 15; } > "$1/fail.$2"
  exit 0
' "$quarz" "$log"
count=$(wc -l < "$log/files")
if ls "$log"/fail.* > /dev/null 2>&1; then
  cat "$log"/fail.*
  echo "trial oracle: $(ls "$log"/fail.* | wc -l) of $count programs failed"
  exit 1
fi
echo "trial oracle: $count programs, no difference outside the oracle's table"
