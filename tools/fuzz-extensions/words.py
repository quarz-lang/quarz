#!/usr/bin/env python3
"""Say `override` where a generated fuzz program's methods replace a body
(#552), from the program's own declarations, never by asking the checker.

Usage:
  words.py decide IN OUT     writes OUT with the decided words; prints the
                             line numbers (1-based) of the undecided methods,
                             `opt:N` for one that may say the word or not
                             (it implements only abstract methods), `abs:N`
                             for one that may be such or an overload (the
                             abstract methods' pairs undecided), at most
                             CAP, then `skip:N` for each one left over
  words.py toggle IN LINE OUT  writes OUT with the word on LINE flipped

The generators (gen1.py ... gen6.py) emit one line-structured subset:
`class`/`abstract class`/`module`/`extension` lines, `include` lines and
`def` lines, nested by two spaces. The program's declared hierarchy is
rebuilt from them: each class's superclass and own includes, each module's
includes (an extension's includes and own methods are no part of it: a pair
that arises only through an extension is no override, docs/01 §3), and the
methods each declares, with a body or `abstract`.

A method of a class or module, not `initialize`, not in an extension, gets
the word when it replaces a method with a body above it, by the pairing
rule as far as this model is sure of it:
- the same positional parameter types as such a method: word;
- a different number of positional parameters, or a parameter whose type
  is a concrete class unrelated to the other's: another overload, no word;
- no method of the name with a body above it: no word.
Anything else is undecided (a parameter widened to `Object` or to a
superclass, a type parameter, a default, a union, a keyword): run.sh checks
both variants of each such method against each other (the two differ by
exactly one error at that `def`, the word's), which is the test of the
override relation on exactly the pairs the model leaves open.

An `abstract def` that replaces a body is a re-abstraction:
`abstract override def`.
"""
import re
import sys

CAP = 4

# What a program's class inherits with a body without declaring it: the
# methods of `Object` (instance side) and of `Type` (class side) the
# generators may name.
BUILTIN_INSTANCE = {"to_s": ([], "String"), "inspect": ([], "String"), "hash": ([], "Int")}
BUILTIN_CLASS = {"name": ([], "String"), "to_s": ([], "String")}
CONCRETE = {"String", "Int", "Bool", "Float", "Object", "Symbol", "Nil"}

HEAD = re.compile(r"^(\s*)(abstract\s+)?(class|module|extension)\s+([A-Z]\w*)(\[[^\]]*\])?(\s*<\s*([A-Z][\w:]*)(\[[^\]]*\])?)?")
INCLUDE = re.compile(r"^(\s*)include\s+([A-Z][\w:]*)")
DEF = re.compile(r"^(\s*)((?:private|protected|public)\s+)?(abstract\s+)?(override\s+)?def\s+(self\.)?([\w?!=<>+\-*/\[\]]+)")


def split_params(text):
    """The parameter list after a method's name, as written: `(x: Int, y: String = "a")`."""
    if not text.startswith("("):
        return [], text
    depth, i = 0, 0
    for i, c in enumerate(text):
        if c in "([":
            depth += 1
        elif c in ")]":
            depth -= 1
            if depth == 0:
                break
    inner, rest = text[1:i], text[i + 1:]
    parts, cur, depth = [], "", 0
    for c in inner:
        if c in "([":
            depth += 1
        elif c in ")]":
            depth -= 1
        if c == "," and depth == 0:
            parts.append(cur.strip())
            cur = ""
        else:
            cur += c
    if cur.strip():
        parts.append(cur.strip())
    return parts, rest


class Unknown(Exception):
    pass


FIELD = re.compile(r"^\s*@\w+\s*:")


def parse(lines):
    decls = {}  # name -> {"kind", "sup", "includes", "params"(type params), "methods": [...]}
    stack = []  # (indent, name or None for a non-declaration block)
    methods = []
    for no, line in enumerate(lines, 1):
        if not line.strip():
            continue
        indent = len(line) - len(line.lstrip())
        m = HEAD.match(line)
        d = DEF.match(line)
        if m or d:
            while stack and stack[-1][0] >= indent:
                stack.pop()
        if m and stack and stack[-1][1][0] == "method":
            raise Unknown(f"line {no}: a declaration in a method: {line.strip()!r}")
        if m:
            name, kind = m.group(4), m.group(3)
            tparams = [p.strip().split()[0] for p in (m.group(5) or "[]")[1:-1].split(",") if p.strip()]
            if kind == "extension":
                stack.append((indent, ("ext", name)))
                continue
            decls.setdefault(name, {"kind": kind, "sup": m.group(7), "includes": [], "tparams": tparams})
            stack.append((indent, ("decl", name)))
            continue
        if stack and stack[-1][0] >= indent and line.strip() == "end":
            continue
        # (Pop what this line ends: a line no deeper than a block is
        # outside it.)
        while stack and stack[-1][0] >= indent:
            stack.pop()
        i = INCLUDE.match(line)
        in_decl = bool(stack) and stack[-1][1][0] in ("decl", "ext")
        if i and in_decl:
            if stack[-1][1][0] == "decl":
                decls[stack[-1][1][1]]["includes"].append(i.group(2))
            continue
        if not d:
            # Directly in a class, module or extension, only the forms
            # the model knows: anything else would fall outside it.
            if in_decl and not FIELD.match(line):
                raise Unknown(f"line {no}: {line.strip()!r}")
            continue
        owner = stack[-1][1] if stack and len(d.group(1)) > stack[-1][0] else None
        after = line[d.end():]
        params, rest = split_params(after)
        res = re.match(r"\s*->\s*([^=;]+)", rest)
        methods.append({
            "line": no,
            "owner": owner,
            "abstract": bool(d.group(3)),
            "word": bool(d.group(4)),
            "class_side": bool(d.group(5)),
            "name": d.group(6),
            "params": params,
            "result": res.group(1).strip() if res else None,
        })
        # A method's own lines are deeper than the method; a later
        # declaration pops it with the rest.
        stack.append((len(d.group(1)), ("method", None)))
    return decls, methods


def ancestors(decls, name, seen=None):
    """The declared ancestry above `name`: own includes (and theirs), then
    the superclass's, nearest first."""
    seen = seen if seen is not None else set()
    out = []
    d = decls.get(name)
    if not d:
        return out
    for inc in d["includes"]:
        if inc not in seen:
            seen.add(inc)
            out.append(inc)
            out += ancestors(decls, inc, seen)
    sup = d["sup"]
    if sup and sup not in seen:
        seen.add(sup)
        out.append(sup)
        out += ancestors(decls, sup, seen)
    return out


def class_chain(decls, name):
    out, sup = [], decls.get(name, {}).get("sup")
    while sup and sup not in out:
        out.append(sup)
        sup = decls.get(sup, {}).get("sup")
    return out


def param_type(p):
    """A positional parameter's type, or None when the model is unsure
    of it (a default, a keyword, a splat, a block)."""
    if "=" in p or p.startswith(("*", "&")) or ":" not in p:
        return None
    name, t = p.split(":", 1)
    if not re.match(r"^@?\w+$", name.strip()):
        return None
    return t.strip()


def concrete(decls, t):
    return t in CONCRETE or (t in decls and not decls[t]["tparams"] and decls[t]["kind"] == "class")


def subclass_of(decls, a, b):
    return a == b or b == "Object" or b in class_chain(decls, a)


def pair(decls, mine, other):
    """'override', 'overload' or None (undecided) for `mine` over `other`."""
    mp, op = mine["params"], other["params"]
    mt = [param_type(p) for p in mp]
    ot = [param_type(p) for p in op]
    if None in mt or None in ot:
        return None
    if len(mt) != len(ot):
        return "overload"
    for a, b in zip(mt, ot):
        if a == b:
            continue
        if not (concrete(decls, a) and concrete(decls, b)):
            return None
        if subclass_of(decls, b, a):
            return None  # widened: the pairing rule's case the oracle checks
        if not subclass_of(decls, a, b):
            return "overload"
        return "overload"  # narrowed: takes fewer calls
    return "override"


def decide(decls, methods, m):
    """True (word), False (no word) or None (undecided) for method `m`."""
    if m["owner"] is None or m["owner"][0] != "decl" or m["name"] == "initialize":
        return False
    owner = m["owner"][1]
    if m["class_side"]:
        above = class_chain(decls, owner)
        builtin = BUILTIN_CLASS
    else:
        above = ancestors(decls, owner)
        builtin = BUILTIN_INSTANCE
    candidates = [
        o for o in methods
        if o is not m and o["owner"] and o["owner"][0] == "decl" and o["owner"][1] in above
        and o["name"] == m["name"] and o["class_side"] == m["class_side"]
    ]
    bodies = [o for o in candidates if not o["abstract"]]
    # Only abstract methods of the name above, in the whole declared
    # ancestry (modules' class methods too), and none of `Object`'s or
    # `Type`'s: an implementation, which may say the word or not.
    everywhere = [
        o for o in methods
        if o is not m and o["owner"] and o["owner"][0] == "decl"
        and o["owner"][1] in ancestors(decls, owner)
        and o["name"] == m["name"] and o["class_side"] == m["class_side"]
    ]
    if everywhere and all(o["abstract"] for o in everywhere) and m["name"] not in builtin:
        verdicts = [pair(decls, m, o) for o in everywhere]
        if "override" in verdicts:
            return "optional"
        if None in verdicts:
            return "abstract"
        return False
    if decls[owner]["kind"] == "module" and m["name"] in builtin:
        return None
    # (A class method of an included module: the class side's conformance,
    # docs/01 §7, which this model does not follow.)
    if m["class_side"] and any(
        o is not m and o["class_side"] and o["name"] == m["name"] and o["owner"]
        and o["owner"][1] in ancestors(decls, owner) and o["owner"][1] not in above
        for o in methods
    ):
        return None
    # (`Object`'s or `Type`'s method stays among those replaced whatever
    # stands between: a re-abstraction does not hide it.)
    if m["name"] in builtin:
        params, result = builtin[m["name"]]
        bodies.append({"params": [f"p: {t}" for t in params], "result": result, "abstract": False})
    verdicts = [pair(decls, m, o) for o in bodies]
    if "override" in verdicts:
        return True
    if None in verdicts:
        return None
    return False


def with_word(line, on):
    """`line` with the word or without it: after the visibility and
    `abstract` (`private abstract override def`)."""
    d = DEF.match(line)
    if bool(d.group(4)) == on:
        return line
    if not on:
        return line[: d.start(4)] + line[d.end(4) :]
    at = d.end(3) if d.group(3) else d.end(2) if d.group(2) else len(d.group(1))
    return line[:at] + "override " + line[at:]


def main():
    mode = sys.argv[1]
    lines = open(sys.argv[2]).read().split("\n")
    try:
        run(mode, lines)
    except Unknown as e:
        print(f"words.py: {sys.argv[2]}: a form the model does not know, {e}", file=sys.stderr)
        sys.exit(3)


def run(mode, lines):
    if mode == "toggle":
        n = int(sys.argv[3])
        d = DEF.match(lines[n - 1])
        lines[n - 1] = with_word(lines[n - 1], not d.group(4))
        open(sys.argv[4], "w").write("\n".join(lines))
        return
    if mode != "decide":
        raise SystemExit("usage: words.py decide IN OUT | toggle IN LINE OUT")
    decls, methods = parse(lines)
    undecided = []
    for m in methods:
        v = decide(decls, methods, m)
        if v in (None, "optional", "abstract"):
            undecided.append({None: "", "optional": "opt ", "abstract": "abs "}[v] + str(m["line"]))
            v = False
        lines[m["line"] - 1] = with_word(lines[m["line"] - 1], v)
    open(sys.argv[3], "w").write("\n".join(lines))
    for n in undecided[:CAP]:
        print(n.replace(" ", ":"))
    for n in undecided[CAP:]:
        print("skip:" + n.split(" ")[-1])


if __name__ == "__main__":
    main()
