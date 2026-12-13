#!/usr/bin/env python3
"""Forge a tree the Rust checker would never print (README, forged/).

usage: forge.py FROM TO < tree.json > forged.json
       forge.py table swap|reverse|drop < tree.json > forged.json
       forge.py bounds drop < tree.json > forged.json
       forge.py targs FROM=TO|drop < tree.json > forged.json
       forge.py tbounds drop < tree.json > forged.json
       forge.py when noelse|literal < tree.json > forged.json
       forge.py overrides drop|none|swap|class < tree.json > forged.json
       forge.py witness drop|self|other|missing|twice|class|none < tree.json > forged.json
       forge.py groups add < tree.json > forged.json
       forge.py extension CLASS < tree.json > forged.json
       forge.py opid other < tree.json > forged.json
       forge.py selfty METHOD=CLASS|@FIELD=CLASS|.FIELD=CLASS < tree.json > forged.json

Every call the checker resolved to the method named FROM is made a call
of the method named TO: the call's recorded target and the name the node
carries. The program then says what one the Rust checker refuses would
say, had the checker accepted it. Fails when nothing was changed.
"""
import json
import sys

frm, to = sys.argv[1], sys.argv[2]
tree = json.load(sys.stdin)
if frm == "selfty":
    # `selfty METHOD=CLASS`: in the signature (parameters, block, result)
    # of every method named METHOD, the class CLASS without arguments is
    # written `Self`: a signature the checker refuses where `Self` then
    # stands other than covariantly (quarz#1767), or against a class
    # parameter's variance (quarz#1777). `selfty @FIELD=CLASS`: the same
    # in the type of every field named FIELD, and in its accessors';
    # `selfty .FIELD=CLASS`: in its accessors' alone (the field as it is).
    name, cls = to.split("=")
    ids = [c["id"] for c in tree["classes"] if c["name"] == cls]
    if len(ids) != 1:
        sys.exit("forge: selfty class")
    me = {"t": "param", "id": tree["self_param"]}
    n = 0

    def swap(x):
        global n
        if isinstance(x, dict):
            if x.get("t") == "class" and x.get("id") == ids[0] and not x.get("args"):
                n += 1
                return dict(me)
            return {k: swap(v) for k, v in x.items()}
        if isinstance(x, list):
            return [swap(v) for v in x]
        return x

    if name.startswith("@") or name.startswith("."):
        f = name[1:]
        for c in tree["classes"]:
            for fl in c.get("fields", []):
                if fl["name"] == f and name.startswith("@"):
                    fl["type"] = swap(fl["type"])
        for m in tree["methods"]:
            if m.get("synth", "None") != "None" and f'"{f}"' in m["synth"]:
                m["params"] = swap(m["params"])
                m["ret"] = swap(m["ret"])
    else:
        for m in tree["methods"]:
            if m["name"] == name:
                for k in ("params", "block", "ret"):
                    m[k] = swap(m[k])
    if n == 0:
        sys.exit("forge: selfty changed nothing")
    json.dump(tree, sys.stdout)
    sys.exit(0)
if frm == "table":
    # `table swap`: the methods of each table's first two entries change
    # places (a member's value runs another member's method); `table
    # reverse`: each table's entries in the opposite order (a superclass
    # tested before its subclass); `table drop`: each table without its
    # last entry (a member no test is for). `union_calls`, format 9.
    tables = [t for t in tree["union_calls"].values() if len({e["method"] for e in t}) > 1]
    if not tables:
        sys.exit("forge: no table")
    for t in tables:
        if to == "swap":
            t[0]["method"], t[1]["method"] = t[1]["method"], t[0]["method"]
        elif to == "reverse":
            t.reverse()
        elif to == "drop":
            t.pop()
        else:
            sys.exit(f"forge: table {to}")
    json.dump(tree, sys.stdout)
    sys.exit(0)
if frm == "groups":
    # `groups add`: every table's classes recorded as native groups
    # (`union_groups`: the entry stands for the class's natives of the
    # name, not for the method it names).
    if to != "add" or not tree["union_calls"]:
        sys.exit("forge: groups")
    tree["union_groups"] = {
        k: [e["type"]["id"] for e in t if isinstance(e.get("type"), dict) and "id" in e["type"]]
        for k, t in tree["union_calls"].items()
    }
    json.dump(tree, sys.stdout)
    sys.exit(0)
if frm == "witness":
    # `witness drop`: the tree without its witness record; `witness
    # self`: each row's witness made the abstract method itself (a row
    # the checker never prints: nothing with a body runs for it).
    if to == "drop":
        del tree["witnesses"]
    elif to == "self" and tree["witnesses"]:
        for w in tree["witnesses"]:
            w["witness"] = w["requirement"]
    elif to == "other" and tree["witnesses"]:
        # The first row's witness made another row's (a method that
        # exists, of the name, and is not the one that runs).
        first = tree["witnesses"][0]
        first["witness"] = next(
            w["witness"] for w in tree["witnesses"] if w["witness"] not in (None, first["witness"])
        )
    elif to == "missing" and tree["witnesses"]:
        # Without the first row's class's rows.
        c = tree["witnesses"][0]["class"]
        tree["witnesses"] = [w for w in tree["witnesses"] if w["class"] != c]
    elif to == "twice" and tree["witnesses"]:
        # Every row twice (the same facts: nothing changes).
        tree["witnesses"] = tree["witnesses"] + tree["witnesses"]
    elif to == "none" and tree["witnesses"]:
        # Every row without its witness (as an abstract class's).
        for w in tree["witnesses"]:
            w["witness"] = None
    elif to == "class" and tree["witnesses"]:
        # The first row said of another row's class.
        first = tree["witnesses"][0]
        first["class"] = next(w["class"] for w in tree["witnesses"] if w["class"] != first["class"])
    else:
        sys.exit(f"forge: witness {to}")
    json.dump(tree, sys.stdout)
    sys.exit(0)
if frm == "overrides":
    # `overrides drop`: the tree without the field; `overrides none`:
    # without its rows; `overrides swap`: each row's two methods
    # exchanged; `overrides class`: each row said of the first class.
    if to == "drop":
        del tree["overrides"]
    elif to == "none" and tree["overrides"]:
        tree["overrides"] = []
    elif to == "swap" and tree["overrides"]:
        for r in tree["overrides"]:
            r["by"], r["overridden"] = r["overridden"], r["by"]
    elif to == "class" and tree["overrides"]:
        for r in tree["overrides"]:
            r["class"] = tree["classes"][0]["id"]
    else:
        sys.exit(f"forge: overrides {to}")
    json.dump(tree, sys.stdout)
    sys.exit(0)
if frm == "when":
    # `when noelse`: every `case/when` without its `else`, and said to
    # cover its subject in the checker's record (`covering_cases`), so
    # the arms must cover it; `when literal`: every class item made the literal `1`
    # (a test that narrows nothing, before an arm checked as narrowed).
    if to not in ("noelse", "literal"):
        sys.exit(f"forge: when {to}")
    int_id = next(c["id"] for c in tree["classes"] if c["name"] == "Int")
    n = 0

    def walk(x):
        global n
        if isinstance(x, dict):
            case = x["kind"].get("Case") if isinstance(x.get("kind"), dict) else None
            if case is not None:
                if to == "noelse" and case["els"] is not None:
                    # (And the checker's record says it covers.)
                    case["els"] = None
                    tree["covering_cases"].append(x["id"])
                    n += 1
                if to == "literal":
                    for w in case["whens"]:
                        for c in w["conds"]:
                            e = c["Positional"]
                            if isinstance(e["kind"], dict) and "Const" in e["kind"]:
                                e["kind"] = {"Int": {"base": 10, "digits": "1", "value": 1}}
                                tree["node_types"][str(e["id"])] = {"t": "class", "id": int_id, "args": []}
                                tree["const_targets"].pop(str(e["id"]), None)
                                n += 1
            for v in x.values():
                walk(v)
        elif isinstance(x, list):
            for v in x:
                walk(v)

    walk(tree)
    if n == 0:
        sys.exit("forge: no case/when to change")
    json.dump(tree, sys.stdout)
    sys.exit(0)
if frm == "opid":
    # `opid other`: each compound assignment's operator node (`op_id`,
    # format 15) made the node of another call the checker resolved to
    # another arithmetic method (`x += 2` read as the `-` of an `x - 1`
    # elsewhere in the program). `||=`, `&&=` have no operator call.
    if to != "other":
        sys.exit(f"forge: opid {to}")
    calls = tree["calls"]
    names = {m["id"]: m["name"] for m in tree["methods"]}
    changed = 0

    def walk_opid(x):
        global changed
        if isinstance(x, dict):
            if "op_id" in x and "reader_id" in x and x.get("op") not in ("OrOr", "AndAnd"):
                mine = calls.get(str(x["op_id"]), {}).get("method")
                for k, c in calls.items():
                    m = c.get("method")
                    if c.get("t") == "method" and m != mine and names.get(m) in ("+", "-", "*"):
                        x["op_id"] = int(k)
                        changed += 1
                        break
            for v in x.values():
                walk_opid(v)
        elif isinstance(x, list):
            for v in x:
                walk_opid(v)

    walk_opid(tree["units"])
    walk_opid(tree["definitions"])
    if changed == 0:
        sys.exit("forge: no op-assign moved")
    json.dump(tree, sys.stdout)
    sys.exit(0)
if frm == "extension":
    # `extension C`: every extension that includes modules, declared in
    # the file of the class named C and not C's, made an extension of C:
    # its modules leave its class's `ancestors` and come in front of C's
    # superclass in C's (a module's method in front of a superclass's
    # that the checker never compared it with as an override).
    cs = [c for c in tree["classes"] if c["name"] == to]
    if not cs:
        sys.exit(f"forge: no class {to}")
    c = cs[0]
    by_id = {k["id"]: k for k in tree["classes"]}
    n = 0
    for e in tree["extensions"]:
        if e["file"] != c["file"] or not e["includes"] or e["target"] == c["id"]:
            continue
        old = by_id[e["target"]]
        mods = [i["id"] for i in e["includes"]]
        moved = [a for a in old["ancestors"] if a["id"] in mods]
        old["ancestors"] = [a for a in old["ancestors"] if a["id"] not in mods]
        c["ancestors"][1:1] = moved
        e["target"] = c["id"]
        n += 1
    if n == 0:
        sys.exit("forge: no extension to move")
    json.dump(tree, sys.stdout)
    sys.exit(0)
if frm == "bounds":
    # `bounds drop`: every extension's type parameters without their
    # bounds (a conditional extension's methods as if for every
    # instantiation of the class).
    if to != "drop":
        sys.exit(f"forge: bounds {to}")
    n = 0
    for e in tree["extensions"]:
        for p in e["type_params"]:
            if p["bounds"]:
                p["bounds"] = []
                n += 1
    if n == 0:
        sys.exit("forge: no bound")
    json.dump(tree, sys.stdout)
    sys.exit(0)
if frm == "targs":
    # `targs A=B`: every call's type argument that is the class named A
    # made the class named B (a generic method called with a type the
    # checker did not give it); `targs drop`: the calls without their
    # type arguments (the translator must not guess them).
    n = 0
    if to == "drop":
        for call in tree["calls"].values():
            if call.pop("type_args", None):
                n += 1
    else:
        a, b = to.split("=")
        ids = {c["name"]: c["id"] for c in tree["classes"] if c["name"] in (a, b)}
        if a not in ids or b not in ids:
            sys.exit(f"forge: no class {a} or {b}")
        for call in tree["calls"].values():
            for ta in call.get("type_args", []):
                t = ta["type"]
                if t.get("t") == "class" and t.get("id") == ids[a] and not t.get("args"):
                    t["id"] = ids[b]
                    n += 1
    if n == 0:
        sys.exit("forge: no type argument")
    json.dump(tree, sys.stdout)
    sys.exit(0)
if frm == "tbounds":
    # `tbounds drop`: every method's own type parameters without their
    # bounds (a body typed for `U <: C` as if for every `U`).
    if to != "drop":
        sys.exit(f"forge: tbounds {to}")
    n = 0
    for m in tree["methods"]:
        for p in m.get("type_params", []):
            if p["bounds"]:
                p["bounds"] = []
                n += 1
    if n == 0:
        sys.exit("forge: no bound")
    json.dump(tree, sys.stdout)
    sys.exit(0)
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
walk(tree["units"])
if targets == 0 or nodes != targets:
    sys.exit(f"forge: {targets} targets, {nodes} nodes changed")
json.dump(tree, sys.stdout)
