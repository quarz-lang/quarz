#!/usr/bin/env python3
"""Programs whose calls the lowering may still make by name (#1333's count).

    tools/by-name/gen.py OUT_DIR

Writes `<pair>__<shape>.qz` programs into OUT_DIR, deterministically: a
statement shape run in a block checked once per type of what it is given
(`u(i).each do |x| ... end` over `Array[P] | Array[Q]`), the shape whose
checks may record different methods, for each receiver pair; and
`dead__<shape>.qz` programs with a call on a dead path. summarize.py
prints, per shape, how many programs the checker accepted and how many
have sites, and names a shape refused everywhere.

What #1366's review corpora (part c) already cover is not repeated: they
hold dead contexts, compound assignments on variables, conflicts, `&:name`,
union receivers and unresolved calls by the hundred. This generator adds
receivers of every pair kind for the shapes the corpora have few of: a
compound assignment's reader and writer on an attribute and an index
(classes of the program's own: `Hash` is immutable and refuses `h[k] +=`),
`.:name`, and `&.`. A multiple assignment's writer (`o.v, z = 1, 2`) is
not generated: the checker refuses an attribute target there ("unsupported
target in multiple assignment"), so that category has no accepted program.
The `ext` shape (two extensions' `tot` on `Array[Int] | Array[String]`) is
refused everywhere by design ("cannot tell at run time which `tot` to
call"): it stays to show that refusal.
"""
import os
import sys

DECLS = '''class A
  var @v: Int = 0
  def v -> Int = @v
  def v=(n: Int) -> Int = @v = n
  def [](i: Int) -> Int = @v + i
  def []=(i: Int, n: Int) -> Int = @v = n
  def m(x: Int) -> Int = x + 1
  def +(o: A) -> A = A.new
  override def to_s -> String = "A"
end
class B
  var @v: Int = 0
  def v -> Int = @v
  def v=(n: Int) -> Int = @v = n * 2
  def [](i: Int) -> Int = @v - i
  def []=(i: Int, n: Int) -> Int = @v = n * 2
  def m(x: Int) -> Int = x + 2
  def m(x: String) -> Int = 3
  def +(o: B) -> B = B.new
  override def to_s -> String = "B"
end
extension Array[T <: Int]
  def tot -> Int = sum
end
extension Array[T <: String]
  def tot -> Int = size
end
'''

# Receiver pairs: (name, P, Q, a value of P, a value of Q).
PAIRS = [
    ("user", "A", "B", "A.new", "B.new"),
    ("ints_floats", "Int", "Float", "1", "2.5"),
    ("ints_strings", "Int", "String", "1", '"s"'),
    ("user_native", "A", "Int", "A.new", "1"),
    ("arrays", "Array[Int]", "Array[String]", "[1]", '["s"]'),
    ("nilable", "Int?", "Float", "nil", "1.5"),
]

# Statement shapes on `x`; `pairs` restricts a shape to the pairs it is
# written for (None: every pair).
STMTS = [
    ("call", "p x.to_s", None),
    ("call_arg", "p x.m(1)", ["user", "user_native"]),
    ("op", "p(x + x)", None),
    ("op_lit", "p(x + 1)", ["ints_floats", "user_native"]),
    ("not", "p !x", None),
    ("safe", "p x&.to_s", None),
    ("sym_proc", "p [x].map(&:to_s)", None),
    ("method_ref", "f = x.:to_s\n  p f.call", None),
    ("compound_var", "y = x\n  y += x\n  p y", None),
    ("compound_attr", "x.v += 1\n  p x.v", ["user"]),
    ("compound_index", "x[1] += 1\n  p x[1]", ["user"]),
    ("ext", "p x.tot", ["arrays"]),
    ("string_fmt", 'p("%s|" % x)', None),
    ("eq", "p(x == x)", None),
    ("and", "p(x && x)", None),
]

# Dead contexts: a call on a path the checker's records show is never
# reached.
DEAD = [
    ("and", "x: Int? = nil\nif x.nil?\n  p(x && x.abs)\nend\n"),
    ("safe", "x: Int? = nil\nif x.nil?\n  p x&.abs\nend\n"),
    ("block", "x: Array[Int]? = nil\nif x.nil?\n  p(x && x.map { |e| e + 1 })\nend\n"),
    ("sym", "x: Array[Int]? = nil\nif x.nil?\n  p(x && x.map(&:abs))\nend\n"),
    ("after_raise", "def f(x: Int) -> Int\n  raise \"no\"\n  x.abs\nend\nbegin\n  p f(1)\nrescue => e\n  p e.message\nend\n"),
]


# Dead forms in a block checked once per type, where another check of the
# block is live (#1391's review): the receiver's type varies, so the form
# is never taken as dead, and a call by name in its arguments or block is
# made. `foo` is an implicit call on `self` whose checks find different
# methods (`P`'s and `Q`'s): a call by name, inside the argument (`ARG`) or
# the block (`BLK`).
VARIED_DECLS = '''class P
  def foo -> String = "P"
end
class Q
  def foo -> String = "Q"
end
type PQ = P | Q
def onu(x: PQ, &b: PQ.() -> String) -> String = x.instance_exec(&b)
class A
  def take(n: String) -> String = "A:#{n}"
  def blk(&b: () -> String) -> String = b.call
end
class B
  def take(n: String) -> String = "B:#{n}"
  def blk(&b: () -> String) -> String = b.call
end
'''

# (name, the union's members in order, the values for i = 0 and 1)
VARIED_UNIONS = [
    ("a_nil", "Array[A] | Array[Nil]", "[A.new]", "[nil]"),
    ("nil_a", "Array[Nil] | Array[A]", "[nil]", "[A.new]"),
    ("a_b", "Array[A] | Array[B]", "[A.new]", "[B.new]"),
    ("b_a", "Array[B] | Array[A]", "[B.new]", "[A.new]"),
]

# Dead forms on `x`, with `CALL` the call that would be dead.
VARIED_FORMS = [
    ("safe", "p x&.CALL"),
    ("and", "p(x && x.CALL)"),
    ("if", "if x\n        p x.CALL\n      end"),
    ("nil_p", "p(x.nil? ? \"n\" : x.CALL)"),
    ("unless", "unless x.nil?\n        p x.CALL\n      end"),
    ("is_a", "if x.is_a?(A)\n        p x.CALL\n      end"),
]

VARIED_CALLS = [("arg", "take(foo)"), ("blk", "blk { foo }")]


def main():
    out = sys.argv[1]
    os.makedirs(out, exist_ok=True)
    n = 0
    for pname, p, q, a, b in PAIRS:
        for sname, stmt, only in STMTS:
            if only is not None and pname not in only:
                continue
            src = DECLS
            src += f"def u(i: Int) -> Array[{p}] | Array[{q}] = i > 0 ? [{a}] : [{b}]\n"
            for i in (0, 1):
                src += f"u({i}).each do |x|\n  {stmt}\nend\n"
            with open(os.path.join(out, f"{pname}__{sname}.qz"), "w") as f:
                f.write(src)
            n += 1
    for uname, union, a, b in VARIED_UNIONS:
        for fname, form in VARIED_FORMS:
            # (`&.` and `&&` read a value that may be nil: the unions with
            # `Nil`; `is_a?` narrows `B` away.)
            for cname, call in VARIED_CALLS:
                stmt = form.replace("CALL", call)
                src = VARIED_DECLS
                src += f"def pk(i: Int) -> {union} = i == 0 ? {a} : {b}\n"
                src += "[P.new, Q.new].each do |v|\n  pq: PQ = v\n  2.times do |i|\n"
                src += "    puts onu(pq) {\n      pk(i).each do |x|\n"
                src += f"      {stmt}\n"
                src += "      end\n      \"done\"\n    }\n  end\nend\n"
                with open(os.path.join(out, f"varied_{uname}__{fname}_{cname}.qz"), "w") as f:
                    f.write(src)
                n += 1
    for dname, body in DEAD:
        with open(os.path.join(out, f"dead__{dname}.qz"), "w") as f:
            f.write(DECLS + body)
        n += 1
    print(n)


if __name__ == "__main__":
    main()
