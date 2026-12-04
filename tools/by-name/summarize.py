#!/usr/bin/env python3
"""Summarizes the reports of tools/by-name/run.sh (#1333's count).

    tools/by-name/summarize.py OUT_DIR

Reads OUT_DIR/parts.expected and, per part, <part>.jsonl (one JSON object
per line, `quarz_ir::by_name`), <part>.outcomes and <part>.status, and
prints per part:
- the programs run and their outcomes (ok, refused, raised, timeout,
  panic), and each `quarz test`'s exit status;
- how many lowerings ran and how many files they saw;
- the sites the lowering made by name, distinct by (file, line, column,
  name, category), counted per category;
- the calls the run time resolved by name, per path, and how many of them
  have no site at their frame's line ("run-time only"; through
  `call_named`, an `&:name` or `.:name` made at a site and called from a
  native's block has the native's frame, not the site's);
- for the generator's part (d), per statement shape: programs accepted,
  refused, and with sites.
Then the totals per category, and the sites themselves.

Exits 1 when an expected part has no report (NOT RUN) or lowered nothing,
or when a report has lines that do not parse: a part that did not run
must never read as zero.
"""
import collections
import json
import os
import sys


def load(path):
    rows, bad = [], 0
    with open(path, errors="replace") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                rows.append(json.loads(line))
            except json.JSONDecodeError:
                bad += 1
    return rows, bad


def read_lines(path):
    if not os.path.exists(path):
        return []
    with open(path) as f:
        return [l.rstrip("\n") for l in f if l.strip()]


def shape_of(path):
    """gen.py names its programs `<pair>__<shape>.qz` or `dead__<shape>.qz`."""
    name = os.path.basename(path)[: -len(".qz")]
    return name.split("__", 1)[1] if "__" in name else name


def main():
    out = sys.argv[1]
    expected = read_lines(os.path.join(out, "parts.expected"))
    if not expected:
        print("NO parts.expected: run.sh did not run")
        return 1
    failed = False
    totals = collections.Counter()
    all_sites = []
    for part in expected:
        path = os.path.join(out, part + ".jsonl")
        print(f"== {part}")
        if not os.path.exists(path):
            print("  NOT RUN: no report")
            failed = True
            continue
        rows, bad = load(path)
        if bad:
            print(f"  {bad} LINES THAT DO NOT PARSE")
            failed = True
        outcomes = [l.split("\t", 1) for l in read_lines(os.path.join(out, part + ".outcomes"))]
        if outcomes:
            c = collections.Counter(o for o, _ in outcomes)
            print(f"  programs {len(outcomes)}: " + ", ".join(f"{k} {v}" for k, v in c.most_common()))
        for s in read_lines(os.path.join(out, part + ".status")):
            print(f"  {s}")
        lowered = [r for r in rows if r.get("kind") == "lowered"]
        files = sum(int(r.get("files", "0")) for r in lowered)
        if not lowered:
            print("  NOTHING LOWERED")
            failed = True
        print(f"  lowerings {len(lowered)}, files seen {files}")
        sites = {
            (r["file"], r["line"], r.get("col", ""), r["name"], r["why"])
            for r in rows
            if r.get("kind") == "site"
        }
        lines_with_site = {(f, l) for (f, l, _, _, _) in sites}
        calls = [r for r in rows if r.get("kind") == "call" and r.get("path") != "dead-reached"]
        traps = [r for r in rows if r.get("kind") == "call" and r.get("path") == "dead-reached"]
        orphan = collections.Counter()
        for c in calls:
            # `file:line:in name`
            parts = c.get("at", "").rsplit(":in ", 1)[0].rsplit(":", 1)
            key = (parts[0], parts[1]) if len(parts) == 2 else ("", "")
            if key not in lines_with_site:
                orphan[c.get("path", "")] += 1
        made_dead = {
            (r["file"], r["line"], r.get("col", ""), r["name"], r["why"])
            for r in rows
            if r.get("kind") == "trap"
        }
        by_why = collections.Counter(s[4] for s in sites)
        dead_why = collections.Counter(s[4] for s in made_dead)
        by_path = collections.Counter(c.get("path", "") for c in calls)
        print(f"  sites {len(sites)}: " + ", ".join(f"{k} {v}" for k, v in by_why.most_common()))
        print(
            f"  calls {len(calls)}: "
            + ", ".join(f"{k} {v}" for k, v in by_path.most_common())
            + "; with no site at their frame's line: "
            + (", ".join(f"{k} {v}" for k, v in orphan.most_common()) or "0")
        )
        print(
            f"  never made (traps) {len(made_dead)}: "
            + ", ".join(f"{k} {v}" for k, v in dead_why.most_common())
        )
        print(f"  never-reached calls reached: {len(traps)}")
        if traps:
            failed = True
        for t in traps:
            print(f"    {t.get('name')} on {t.get('class')} at {t.get('at')}")
        if part == "d" and outcomes:
            with_sites = {s[0] for s in sites}
            shapes = collections.defaultdict(collections.Counter)
            for o, f in outcomes:
                shapes[shape_of(f)]["accepted" if o == "ok" else "refused" if o == "refused" else o] += 1
                if f in with_sites:
                    shapes[shape_of(f)]["with sites"] += 1
            for shape, c in sorted(shapes.items()):
                note = "  (refused everywhere)" if c["accepted"] == 0 else ""
                print(f"    {shape}: " + ", ".join(f"{k} {v}" for k, v in sorted(c.items())) + note)
        for k, v in by_why.items():
            totals[k] += v
        for k, v in dead_why.items():
            totals[f"never made: {k}"] += v
        totals["never-reached calls reached"] += len(traps)
        for k, v in orphan.items():
            totals[f"run-time only via {k} (calls)"] += v
        all_sites.extend((part,) + s for s in sorted(sites))
    print("== total sites by category")
    for k, v in totals.most_common():
        print(f"  {k}: {v}")
    print("== sites")
    for part, f, l, col, n, w in all_sites:
        print(f"  {part}\t{w}\t{f}:{l}:{col}\t{n}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
