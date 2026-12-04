"""#1344's product corpus (#1407's review): how the members' methods differ
x where the table is x which members, generated. Each program defines the
members, the methods of the kind, one site using them, and runs it with
the members' values and with the confusing one (a `Q[String]` held as a
`P[String]`, or an `Int`-argument instance held at `String`). The verdict
test (`../../union_tables.rs`) checks every program: refused, or run to
its end with no internal error. Usage: gen.py OUT_DIR."""
import os, sys

out = sys.argv[1]
os.makedirs(out, exist_ok=True)

BASE = '''class P[T]
  @v: T
  def initialize(@v: T); end
  def v -> T = @v
end
class Q[T] < P[T]
end
def up(q: Q[String]) -> P[String] = q
'''

# How the members' methods differ: (name, declarations for method NAME,
# with SIG as its signature tail and BODYQ/BODYP as the Q and P bodies).
KINDS = {
    "ext": "extension P[T]\n  def NAME SIG = BODYP\nend\nextension Q[T]\n  def NAME SIG = BODYQ\nend\n",
    "condext": "extension P[T]\n  def NAME SIG = BODYP\nend\nextension Q[T <: Int]\n  def NAME SIG = BODYQI\nend\n",
    "incl": "module Tg\n  abstract def val -> Int\n  def NAME SIG = BODYTG\nend\nextension P[T]\n  def NAME SIG = BODYP\nend\nextension Q[T <: Int]\n  include Tg\n  def val -> Int = @v + 1\nend\n",
    # (The class's own method and a subclass's override: dispatch.)
    "override": "",
    "module": "module Mo[T]\n  abstract def v -> T\n  def NAME SIG = BODYP\nend\nextension P[T]\n  include Mo[T]\nend\nextension Q[T <: Int]\n  def NAME SIG = BODYQI\nend\n",
}
BASE_OVERRIDE = '''class P[T]
  @v: T
  def initialize(@v: T); end
  def v -> T = @v
  def NAME SIG = BODYP
end
class Q[T] < P[T]
  override def NAME SIG = BODYQ
end
def up(q: Q[String]) -> P[String] = q
'''

# Where the table is: (name, method name, signature, value expression for a
# member value `x`, a result to print). BODYs give a String. (`.:name` on a
# union receiver is refused whatever the methods: no table, so no site.)
SITES = {
    "call": ("tj", "-> String", "x.tj"),
    "self": ("tj", "-> String", "on(x) { tj }"),
    "symproc": ("tj", "-> String", "[x].map(&:tj)[0]"),
    "interp": ("to_s", "-> String", "\"#{x}\""),
    "not": ("!", "-> String", "(!x).to_s"),
    "operator": ("+", "(o: Int) -> String", "x + 1"),
    "compound": ("w", "-> Int", "(y = x; y.w += 1; \"ok\")"),
}
PRE = {
    "self": "def on[U](x: U, &b: U.() -> String) -> String = x.instance_exec(&b)\n",
}

def bodies(site):
    # (Longest placeholder first: `BODYQI` before `BODYQ`.)
    if site == "compound":
        return [("BODYQI", "@v + 1"), ("BODYTG", "val + 1"), ("BODYP", "1"), ("BODYQ", "2")]
    return [("BODYQI", '"Q #{@v + 1}"'), ("BODYTG", '"Tg #{val + 1}"'), ("BODYP", '"P"'), ("BODYQ", '"Q"')]

def fill(src, site):
    name, sig, _ = SITES[site]
    for k, v in bodies(site):
        src = src.replace(k, v)
    joined = name + (sig if sig.startswith("(") else " " + sig)
    return src.replace("NAME SIG", joined)

def methods(kind, site):
    src = KINDS[kind]
    if site == "compound":
        # (A reader of each kind, and a writer every member has.)
        src = src + "extension P[T]\n  def w=(n: Int) -> Int = n\nend\n"
    return fill(src, site)

# Which members: (name, parameter type, values, the confusing value).
MEMBERS = {
    "subsup": ("Q[Int] | P[String]", ["Q.new(1)", 'P.new("p")'], 'up(Q.new("s"))'),
    "param": ("A | Q[Int]", ["Q.new(1)", 'P.new("p")'], 'up(Q.new("s"))'),  # A <: P[String]
    "three": ("Q[Int] | P[String] | Int", ["Q.new(1)", 'P.new("p")', "7"], 'up(Q.new("s"))'),
}

n = 0
for kind in KINDS:
    for site in SITES:
        for mem, (ty, values, confusing) in MEMBERS.items():
            name, sig, expr = SITES[site]
            base = fill(BASE_OVERRIDE, site) if kind == "override" else BASE
            if kind == "override" and name == "to_s":
                # (P's own replaces `Object`'s: an override too.)
                base = base.replace("  def " + name, "  override def " + name, 1)
            src = base + methods(kind, site) + PRE.get(site, "")
            # (An `Int` member's own `+`, `!` or `to_s` would be Int's.)
            if mem == "three" and site in ("operator", "not", "interp"):
                continue
            if mem == "three":
                # (`Int` answers too: the third member, with its own.)
                body = {"compound": "self", "not": '"I"', "operator": '"I"'}.get(site, '"I"')
                if site == "compound":
                    src += "extension Int\n  def w -> Int = 3\n  def w=(n: Int) -> Int = n\nend\n"
                elif site == "interp":
                    pass
                else:
                    src += "extension Int\n  def " + name + (sig if sig.startswith("(") else " " + sig) + " = \"I\"\nend\n"
            tparams = "[A <: P[String]]" if mem == "param" else ""
            src += f"def f{tparams}(x: {ty}) -> String = {expr}\n"
            call = "f[P[String]]" if mem == "param" else "f"
            for val in values + [confusing]:
                src += f"puts {call}({val})\n"
            fname = f"{kind}__{site}__{mem}.qz"
            open(os.path.join(out, fname), "w").write(src)
            n += 1


# A module member against a class or tuple member, both orders (#1407's
# review: a tuple ran `extension Enumerable[T <: String]#to_s` in an
# interpolation): a conditional extension of `Enumerable` (tied) beside
# `Array`'s own or an unconditional extension's method, at each site.
MOD_SITES = {
    "call": ("tj", "-> String", "x.tj", True),
    "interp": ("to_s", "-> String", "\"#{x}\"", False),
    "not": ("!", "-> String", "(!x).to_s", True),
    "operator": ("+", "(o: Int) -> String", "x + 1", True),
}
MOD_MEMBERS = {
    "modtuple": "Enumerable[String] | [Int, Int]",
    "tuplemod": "[Int, Int] | Enumerable[String]",
    "modarray": "Enumerable[String] | Array[Int]",
    "arraymod": "Array[Int] | Enumerable[String]",
}
for site, (name, sig, expr, array_own) in MOD_SITES.items():
    for mem, ty in MOD_MEMBERS.items():
        joined = name + (sig if sig.startswith("(") else " " + sig)
        src = "extension Enumerable[T <: String]\n  def " + joined + " = \"ES #{self.map { |s| s.size }.sum}\"\nend\n"
        if array_own:
            src += "extension Array[T]\n  def " + joined + " = \"A\"\nend\n"
        src += f"def f(x: {ty}) -> String = {expr}\n"
        src += "t: [Int, Int] = [1, 2]\nputs f(t)\n" if "tuple" in mem else "a: Array[Int] = [1, 2]\nputs f(a)\n"
        src += 'es: Enumerable[String] = ["ab", "c"]\nputs f(es)\nputs f(Set["xyz"])\n'
        open(os.path.join(out, f"enumerable__{site}__{mem}.qz"), "w").write(src)
        n += 1
print(n)

