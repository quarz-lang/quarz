import QuarzCore.Conformance

/-!
What the model assumes of the run time's tests of arrays (design §24, the
README's trust section): a test of an array against an `Array` or a tuple
type answers as `≤` does on the type the array is known by, the one that
stands for what it holds (`principal`). This is not a theorem: the model
keeps no elements. `elements qz` prints a Quarz program testing each
literal below against each target, `elements expect` what the model says
of each; `conformance.sh` runs the first with `quarz` and compares.
-/

open QuarzCore QuarzCore.Conformance

/-- A literal: what an array may hold here. -/
inductive Lit where
  | int | str | nil | flt | sym
  | arr (es : List Lit)
  deriving Inhabited

/-- The classes every translated program starts with (`Object`, `Array`
at `arrIdx`, the tuple types' right after), then `Symbol`. -/
def classes : ClassTable := baseClasses ++ [⟨"Symbol", some 0, [], [], [], [], .cls⟩]

def symIdx : Nat := baseClasses.length

/-- The type a value is known by: an array of up to `tupMax` elements the
tuple of its elements' types, a longer one (no tuple type of its length)
the `Array` of their union, an empty one `Array[Nothing]`. -/
partial def principal : Lit → Atom
  | .int => .int
  | .str => .str
  | .nil => .nil
  | .flt => .float
  | .sym => .cls symIdx []
  | .arr es =>
    let ts := es.map principal
    if 1 ≤ ts.length && ts.length ≤ tupMax then .cls (arrIdx + ts.length) (ts.map ([·]))
    else .cls arrIdx [ts.eraseDups]

partial def Lit.qz : Lit → String
  | .int => "1"
  | .str => "\"a\""
  | .nil => "nil"
  | .flt => "1.5"
  | .sym => ":s"
  | .arr es => "[" ++ ", ".intercalate (es.map Lit.qz) ++ "]"

mutual
partial def atomQz : Atom → String
  | .nil => "Nil"
  | .bool => "Bool"
  | .int => "Int"
  | .str => "String"
  | .float => "Float"
  | .param _ => "?"
  | .cls 0 _ => "Object"
  | .cls k ts =>
    if k == symIdx then "Symbol"
    else if k == arrIdx then s!"Array[{tyQz (ts.headD [])}]"
    else "[" ++ ", ".intercalate (ts.map tyQz) ++ "]"
partial def tyQz (t : Ty) : String := if t.isEmpty then "Nothing" else " | ".intercalate (t.map atomQz)
end

def arrT (t : Ty) : Atom := .cls arrIdx [t]
def tup (ts : List Ty) : Atom := .cls (arrIdx + ts.length) ts

/-- The values: by length (none to seven elements, past the longest
tuple type), by the kind of each element, nested. -/
def lits : List Lit :=
  [.arr [], .arr [.int], .arr [.str], .arr [.int, .int], .arr [.int, .str], .arr [.str, .int],
   .arr [.int, .nil], .arr [.flt, .int], .arr [.sym, .sym], .arr [.int, .int, .int],
   .arr [.int, .str, .int], .arr [.int, .int, .int, .int], .arr [.int, .str, .int, .str],
   .arr [.int, .int, .int, .int, .int, .int, .int], .arr [.int, .str, .int, .int, .int, .int, .nil],
   .arr [.arr []], .arr [.arr [.int]], .arr [.arr [.int], .arr [.str]], .arr [.arr [.int, .int], .arr []],
   .arr [.arr [.int, .str], .int], .arr [.arr [.arr [.int]]], .int, .str, .nil]

/-- The targets: arrays and tuples of types the run time tests. -/
def targets : List Atom :=
  [arrT [.int], arrT [.str], arrT [.int, .str], arrT [.int, .cls symIdx []], arrT [.int, .nil], arrT [.float],
   arrT [.cls 0 []], tup [[.int]], tup [[.int], [.int]], tup [[.int], [.str]], tup [[.int], [.cls 0 []]],
   tup [[.cls 0 []], [.cls 0 []]], tup [[.int, .str], [.int, .str]], tup [[.int], [.int], [.int]],
   arrT [arrT [.int]], arrT [arrT [.int, .str]], arrT [tup [[.int], [.int]]], tup [[arrT [.int]], [arrT [.str]]],
   tup [[tup [[.int], [.str]]], [.int]], arrT [arrT [arrT [.int]]], arrT [arrT [.cls 0 []], .int],
   -- (`Nothing`: only an empty array is one of it.)
   arrT [], tup [[.int], []], arrT [arrT []]]

/-- The values with the types their locals are declared at: the type the
value is known by, or, for every other array, `Array[Object]`, and for an
empty one also `Array[String]`: types the run time does not see. -/
def cases : List (Lit × String) :=
  (lits.zipIdx.map fun (l, j) =>
    let wide := match l with | .arr (_ :: _) => j % 2 == 1 | _ => false
    (l, if wide then "Array[Object]" else atomQz (principal l))) ++
  [(.arr [], "Array[String]"), (.arr [], "Array[Object]")]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["qz"] =>
    for (t, i) in targets.zipIdx do
      IO.println s!"type T{i} = {atomQz t}"
      IO.println s!"def c{i}(o: Object) -> Bool = o.is_a?(T{i})"
    for ((l, decl), j) in cases.zipIdx do
      -- (Through a local, as an empty literal has no type as an
      -- `Object`.)
      IO.println s!"v{j}: {decl} = {l.qz}"
      for (_, i) in targets.zipIdx do
        IO.println s!"puts c{i}(v{j})"
    return 0
  | ["expect"] =>
    for (l, _) in cases do
      for t in targets do
        unless t.elemChecked elemsIdx do
          IO.eprintln s!"a target the run time does not test: {atomQz t}"
          return 1
        IO.println (toString ((principal l).le classes [] t))
    return 0
  | _ =>
    IO.eprintln "usage: elements qz | expect"
    return 1
