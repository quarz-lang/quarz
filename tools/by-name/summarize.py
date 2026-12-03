#!/usr/bin/env python3
"""Summarizes the reports of tools/by-name/run.sh (#1333's count).

    tools/by-name/summarize.py OUT_DIR

Reads OUT_DIR/<part>.jsonl (one JSON object per line, `quarz_ir::by_name`)
and prints, per part:
- how many lowerings ran and how many files they saw (a part that lowered
  nothing is said so, never read as zero);
- the sites the lowering made by name, distinct by (file, line, name,
  category), counted per category;
- the calls the run time resolved by name, per path, and how many of them
  have no lowering-time site at their line (their own category:
  "run-time only"; through `call_named`, an `&:name` or `.:name` made at
  a site and called from a native's block has the native's frame, not
  the site's).
Then the totals per category over every part, and the sites themselves.
"""
import collections
import glob
import json
import os
import sys


def load(path):
    rows = []
    with open(path, errors="replace") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                rows.append(json.loads(line))
            except json.JSONDecodeError:
                pass
    return rows


def site_key(file, line):
    return (os.path.basename(file), str(line))


def main():
    out = sys.argv[1]
    totals = collections.Counter()
    all_sites = []
    for path in sorted(glob.glob(os.path.join(out, "*.jsonl"))):
        part = os.path.basename(path)[: -len(".jsonl")]
        rows = load(path)
        lowered = [r for r in rows if r.get("kind") == "lowered"]
        files = sum(int(r.get("files", "0")) for r in lowered)
        sites = {
            (r["file"], r["line"], r["name"], r["why"])
            for r in rows
            if r.get("kind") == "site"
        }
        lines_with_site = {site_key(f, l) for (f, l, _, _) in sites}
        calls = [r for r in rows if r.get("kind") == "call"]
        orphan = collections.Counter()
        for c in calls:
            at = c.get("at", "")
            # `file:line:in name`
            parts = at.split(":")
            key = site_key(parts[0], parts[1]) if len(parts) >= 2 else ("", "")
            if key not in lines_with_site:
                orphan[c.get("path", "")] += 1
        by_why = collections.Counter(w for (_, _, _, w) in sites)
        by_path = collections.Counter(c.get("path", "") for c in calls)
        print(f"== {part}")
        if not lowered:
            print("  NOTHING LOWERED: this part did not run")
        print(f"  lowerings {len(lowered)}, files seen {files}")
        print(f"  sites {len(sites)}: " + ", ".join(f"{k} {v}" for k, v in by_why.most_common()))
        print(
            f"  calls {len(calls)}: "
            + ", ".join(f"{k} {v}" for k, v in by_path.most_common())
            + "; with no site at their frame's line: "
            + (", ".join(f"{k} {v}" for k, v in orphan.most_common()) or "0")
        )
        status = os.path.join(out, part + ".status")
        if os.path.exists(status):
            print("  exit statuses: " + open(status).read().strip().replace("\n", ", "))
        for k, v in by_why.items():
            totals[k] += v
        for k, v in orphan.items():
            totals[f"run-time only via {k} (calls)"] += v
        all_sites.extend((part,) + s for s in sorted(sites))
    print("== total sites by category")
    for k, v in totals.most_common():
        print(f"  {k}: {v}")
    print("== sites")
    for part, f, l, n, w in all_sites:
        print(f"  {part}\t{w}\t{f}:{l}\t{n}")


if __name__ == "__main__":
    main()
