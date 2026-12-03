#!/usr/bin/env python3
"""Programs whose calls the lowering may still make by name (#1333's count).

    tools/by-name/gen.py OUT_DIR

Writes one `.qz` program per (receiver pair, statement) into OUT_DIR,
deterministically. Each runs a statement in a block checked once per
type of what it is given (`u(i).each do |x| ... end` over `Array[P] |
Array[Q]`), the shape whose checks may record different methods, and in
a dead context (`x` narrowed to `Nil`). Programs the checker refuses are
written too: they count as refused, and lower nothing.
"""
import os
import sys

DECLS = '''class A
  var @v: Int = 0
  def v -> Int = @v
  def v=(n: Int) -> Int = @v = n
  def m(x: Int) -> Int = x + 1
  def +(o: A) -> A = A.new
  override def to_s -> String = "A"
end
class B
  var @v: Int = 0
  def v -> Int = @v
  def v=(n: Int) -> Int = @v = n
  def m(x: Int) -> Int = x + 2
  def m(x: String) -> Int = 3
  def +(o: B) -> B = B.new
  override def to_s -> String = "B"
end
module Tot
  abstract def tot -> Int
end
extension Array[T <: Int]
  def tot -> Int = sum
end
extension Array[T <: String]
  def tot -> Int = size
end
class Box
  var @v: Int = 0
  var @w: Float = 0.5
  def v -> Int = @v
  def v=(n: Int) -> Int = @v = n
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

# Statements on `x`, each a by-name shape when the checks disagree.
STMTS = [
    ("call", "p x.to_s"),
    ("call_arg", "p x.m(1)"),
    ("op", "p(x + x)"),
    ("op_lit", "p(x + 1)"),
    ("not", "p !x"),
    ("safe", "p x&.to_s"),
    ("sym_proc", "p [x].map(&:to_s)"),
    ("method_ref", "f = x.:to_s\n  p f.call"),
    ("compound_var", "y = x\n  y += x\n  p y"),
    ("compound_attr", "o = Box.new\n  o.v += 1\n  p o.v"),
    ("compound_index", "h = {x => 1}\n  h[x] += 1\n  p h"),
    ("multi_attr", "o = Box.new\n  o.v, z = 1, x\n  p o.v, z"),
    ("ext", "p x.tot"),
    ("string_fmt", 'p("%s|" % x)'),
    ("eq", "p(x == x)"),
    ("and", "p(x && x)"),
]

# Dead contexts: a call the checker types on a `Nil`-narrowed value.
DEAD = [
    ("dead_and", "x: Int? = nil\nif x.nil?\n  p(x && x.abs)\nend\n"),
    ("dead_safe", "x: Int? = nil\nif x.nil?\n  p x&.abs\nend\n"),
    ("dead_block", "x: Array[Int]? = nil\nif x.nil?\n  p(x && x.map { |e| e + 1 })\nend\n"),
    ("dead_sym", "x: Array[Int]? = nil\nif x.nil?\n  p(x && x.map(&:abs))\nend\n"),
    ("dead_after_raise", "def f(x: Int) -> Int\n  raise \"no\"\n  x.abs\nend\nbegin\n  p f(1)\nrescue => e\n  p e.message\nend\n"),
]


def main():
    out = sys.argv[1]
    os.makedirs(out, exist_ok=True)
    n = 0
    for pname, p, q, a, b in PAIRS:
        for sname, stmt in STMTS:
            src = DECLS
            src += f"def u(i: Int) -> Array[{p}] | Array[{q}] = i > 0 ? [{a}] : [{b}]\n"
            for i in (0, 1):
                src += f"u({i}).each do |x|\n  {stmt}\nend\n"
            with open(os.path.join(out, f"{pname}_{sname}.qz"), "w") as f:
                f.write(src)
            n += 1
    for dname, body in DEAD:
        with open(os.path.join(out, f"{dname}.qz"), "w") as f:
            f.write(DECLS + body)
        n += 1
    print(n)


if __name__ == "__main__":
    main()
