#!/usr/bin/env python3
"""Forge a tree the Rust checker would never print (README, forged/).

usage: forge.py FROM TO < tree.json > forged.json

Every call the checker resolved to the method named FROM is made a call
of the method named TO: the call's recorded target and the name the node
carries. The program then says what one the Rust checker refuses would
say, had the checker accepted it. Fails when nothing was changed.
"""
import json
import sys

frm, to = sys.argv[1], sys.argv[2]
tree = json.load(sys.stdin)
ids = {}
for m in tree["methods"]:
    if m.get("name") in (frm, to):
        if m["name"] in ids:
            sys.exit(f"forge: two methods named {m['name']}")
        ids[m["name"]] = m["id"]
if frm not in ids or to not in ids:
    sys.exit(f"forge: no method {frm} or {to}")
targets = 0
for call in tree["calls"].values():
    if call.get("t") == "method" and call.get("method") == ids[frm]:
        call["method"] = ids[to]
        targets += 1
nodes = 0


def walk(x):
    global nodes
    if isinstance(x, dict):
        if x.get("name") == frm and "recv" in x and "has_parens" in x:
            x["name"] = to
            nodes += 1
        for v in x.values():
            walk(v)
    elif isinstance(x, list):
        for v in x:
            walk(v)


for d in tree["definitions"]:
    walk(d.get("def"))
walk(tree.get("main"))
if targets == 0 or nodes != targets:
    sys.exit(f"forge: {targets} targets, {nodes} nodes changed")
json.dump(tree, sys.stdout)
