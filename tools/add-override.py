#!/usr/bin/env python3
"""Insert `override` where #552 will require it.

A migration aid, not a language tool: it goes when the word becomes
required (the checker's error then lists the sites).

Usage:
    QUARZ_LIST_OVERRIDES=/tmp/sites.tsv quarz check ...   # and quarz test ...
    tools/add-override.py ROOT /tmp/sites.tsv

ROOT is the checkout whose files are edited. A site in a file outside it is
skipped: a dependency's (cog cache), a temporary file, or the standard
library's when ROOT is not the quarz repository. In the quarz
repository, `<prelude>` is `std/prelude.qz` and `<std:NAME>` is
`std/NAME.qz`.

Each line of the listing names a source, the line and column of a method's
`def`, `def` or `def_method`, the method and what it replaces. For `def`,
`override ` is inserted before the `def` at that column, so a visibility
written before it stays first (`private override def`). A `def_method`
line is printed, not edited: the word there is `override: true` in the
call, by hand. A `doc_def` line (a doc example's, at its line in the
comment that holds it) has no column: the line's one `def` gets the word.

The script checks that the text at each column is `def`, and refuses the
whole file otherwise, so that a stale listing changes nothing.
"""

import os
import re
import sys


def source_path(root, name):
    if name == "<prelude>":
        name = "std/prelude.qz"
    elif name.startswith("<std:") and name.endswith(">"):
        name = "std/" + name[5:-1] + ".qz"
    elif name.startswith("<"):
        return None
    path = os.path.realpath(name if os.path.isabs(name) else os.path.join(root, name))
    root = os.path.realpath(root)
    if os.path.commonpath([path, root]) != root or not os.path.isfile(path):
        return None
    return path


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    root, listing = sys.argv[1], sys.argv[2]
    sites = {}
    by_hand = set()
    with open(listing) as f:
        for line in f:
            parts = line.rstrip("\n").split("\t")
            if len(parts) < 5:
                continue
            name, row, col, kind, method = parts[:5]
            path = source_path(root, name)
            if path is None:
                continue
            if kind == "def_method":
                by_hand.add((os.path.relpath(path, root), int(row), method))
                continue
            # A doc example's `def`, in a comment: no column, the one
            # `def` of the line (`doc_def`).
            sites.setdefault(path, set()).add((int(row), 0 if kind == "doc_def" else int(col)))
    edited = 0
    failed = False
    for path, places in sorted(sites.items()):
        with open(path) as f:
            lines = f.read().split("\n")
        ok = True
        resolved = set()
        for row, col in places:
            text = lines[row - 1]
            if col == 0:
                found = [m.start() + 1 for m in re.finditer(r"(?<![\w.])def\s", text)]
                if len(found) != 1:
                    print(f"{os.path.relpath(path, root)}:{row}: a doc example's line without exactly one `def`: file left as it was", file=sys.stderr)
                    ok = False
                    continue
                col = found[0]
            resolved.add((row, col))
            # (Columns count characters from 1.)
            if text[col - 1 : col + 2] != "def":
                print(f"{os.path.relpath(path, root)}:{row}:{col}: no `def` there: file left as it was", file=sys.stderr)
                ok = False
        if not ok:
            failed = True
            continue
        # Right to left within a line, so columns stay valid.
        for row, col in sorted(resolved, reverse=True):
            text = lines[row - 1]
            lines[row - 1] = text[: col - 1] + "override " + text[col - 1 :]
            edited += 1
        with open(path, "w") as f:
            f.write("\n".join(lines))
    for rel, row, method in sorted(by_hand):
        print(f"{rel}:{row}: {method}: give its def_method `override: true` by hand")
    print(f"{edited} `override` inserted in {len(sites)} files", file=sys.stderr)
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
