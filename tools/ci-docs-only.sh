#!/bin/sh
# Whether a CI job's steps run: writes `run=true` or `run=false` to
# `$GITHUB_OUTPUT`. Every event but a pull request runs them. A pull
# request that changes only documentation does not: a file under
# `docs/`, or a `.md` outside `crates/`, `std/` and `examples/` (the
# top-level ones, `bench/`, `formal/`, `.claude/`); a `.md` under those
# three may be a test's input (`tests/doc_cmd/app/README.md`). Any other
# file needs the job. `--no-renames` lists a renamed file by both of its
# paths, so a move out of `docs/` into code counts. The checkout must
# have the merge commit's first parent (`fetch-depth: 2`).
set -eu
if [ "${GITHUB_EVENT_NAME:-}" != pull_request ]; then
  echo "run=true" >> "$GITHUB_OUTPUT"
  exit 0
fi
# (`git diff` on its own first: in a pipeline its failure would be lost,
# and an empty list would skip the job.)
files=$(git diff --name-only --no-renames HEAD^1 HEAD) || {
  echo "run=true" >> "$GITHUB_OUTPUT"
  exit 0
}
code=$(printf '%s\n' "$files" | awk '
  /^docs\// { next }
  /\.md$/ && !/^(crates|std|examples)\// { next }
  { print }')
if [ -n "$code" ]; then
  echo "run=true" >> "$GITHUB_OUTPUT"
else
  echo "Only documentation changed: this job's steps are not run."
  echo "run=false" >> "$GITHUB_OUTPUT"
fi
