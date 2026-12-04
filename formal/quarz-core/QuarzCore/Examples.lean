/-
Small programs, checked and run (`lake build` runs the `#guard`s).
-/

import QuarzCore.Program
import QuarzCore.Semantics

namespace QuarzCore.Examples

def object : Class := ⟨"Object", none, [], [], [], [], .cls⟩

/-- No built-in method returns. -/
def noPrim : Oracle := { val := fun _ _ _ => none }

/-- `x: Int? = nil; if x then x else 0 end`, the read in the `then`
branch annotated `Int`. -/
def narrowed : Program :=
  ⟨[object], [], ⟨0, "<main>", [], [.int, .nil], none, [("x", [.int, .nil])],
    .seq (.assign "x" .nil) (.ite (.var "x" [.int, .nil]) (.var "x" [.int]) (.int 0)), none, []⟩, [], []⟩

#guard narrowed.check
#guard match run narrowed noPrim 100 with | .ok (.int 0) _ => true | _ => false

/-- The same read, but not narrowed: annotating it `Int` is rejected. -/
def unnarrowed : Program :=
  ⟨[object], [], ⟨0, "<main>", [], [.int, .nil], none, [("x", [.int, .nil])],
    .seq (.assign "x" .nil) (.var "x" [.int]), none, []⟩, [], []⟩

#guard !unnarrowed.check
-- (Run anyway, the read is stuck: the value is `nil`.)
#guard match run unnarrowed noPrim 100 with | .stuck => true | _ => false

/-- A class whose `==` says yes to `nil` (09b19e3): `c == nil` does not
narrow `c`, of a class type. -/
def eqClass : Class := ⟨"E", some 0, [], [], [], [], .cls⟩

def eqMethod : Method :=
  ⟨1, "==", [("o", [.cls 0 []])], [.bool], none, [("o", [.cls 0 []])], .tru, none, []⟩

def equalNil (ann : Ty) : Program :=
  ⟨[object, eqClass], [eqMethod], ⟨0, "<main>", [], [.cls 1 [], .nil], none, [("c", [.cls 1 [], .nil])],
    .seq (.assign "c" (.new 1 [] []))
      (.ite (.eqNil (.var "c" [.cls 1 [], .nil])) (.var "c" ann) .nil), none, []⟩, [], []⟩

#guard (equalNil [.cls 1 [], .nil]).check
#guard !(equalNil [.nil]).check
#guard match run (equalNil [.nil]) noPrim 100 with | .stuck => true | _ => false

/-- A loop un-narrows what it assigns: `x` may be `nil` again at the
test (docs/02 §6). -/
def loop (ann : Ty) : Program :=
  ⟨[object], [], ⟨0, "<main>", [], [.nil], none, [("x", [.int, .nil])],
    .seq (.assign "x" (.int 1))
      (.while (.var "x" ann) (.assign "x" .nil)), none, []⟩, [], []⟩

#guard (loop [.int, .nil]).check
#guard !(loop [.int]).check

/-! `initialize` and definite assignment (docs/01 §3). Class 1 has `@x:
Int` (to be assigned) and `@lbl: String = "p"`; `initialize(v: Int)`
runs `body`. -/

def initClass (extra : List Field := []) : Class :=
  ⟨"P", some 0, [⟨"x", [.int], false, none⟩, ⟨"lbl", [.str], false, some 0⟩] ++ extra, [], [], [], .cls⟩

def initMethod (body : Expr) : Method :=
  ⟨1, "initialize", [("v", [.int])], [.nil], none, [("v", [.int])], body, none, []⟩

def getx : Method := ⟨1, "getx", [], [.int], none, [], .field "x" [.int], none, []⟩

def setx : Method := ⟨1, "setx", [], [.int], none, [], .setField "x" (.int 1), none, []⟩

def initProg (body : Expr) (main : Expr := .call (.new 1 [] [.int 3]) "getx" [] [])
    (extra : List Method := []) (fields : List Field := []) (defaults : List Expr := [.str "p"]) :
    Program :=
  ⟨[object, initClass fields], [initMethod body, getx] ++ extra,
    ⟨0, "<main>", [], [.nil, .bool, .int, .str, .cls 0 []], none, [], main, none, []⟩, defaults, []⟩

def assignX : Expr := .setField "x" (.var "v" [.int])

-- Assigned, then `self` used: fine, and `new` gives a made object.
#guard (initProg (.seq assignX (.call .self "getx" [] []))).check
#guard match run (initProg (.seq assignX (.call .self "getx" [] []))) noPrim 100 with
  | .ok (.int 3) _ => true | _ => false
-- A field with a default may be read before; one to assign may not.
#guard (initProg (.seq (.field "lbl" [.str]) assignX)).check
#guard !(initProg (.seq (.field "x" [.int]) assignX)).check
-- No `self` before every field is set, nor a `return`; none unassigned.
#guard !(initProg (.seq (.call .self "getx" [] []) assignX)).check
#guard !(initProg (.seq (.ret .nil) assignX)).check
#guard !(initProg .nil).check
-- Assigned on one branch only: not set after the `if`.
#guard !(initProg (.ite (.prim "c" [] [] [.bool]) assignX .nil)).check
#guard (initProg (.ite (.prim "c" [] [] [.bool]) assignX assignX)).check
-- A default reads only the fields before it that hold a value.
#guard !(initProg assignX (fields := [⟨"y", [.int], false, some 1⟩])
  (defaults := [.str "p", .field "x" [.int]])).check
#guard (initProg assignX (fields := [⟨"n", [.str], false, some 1⟩])
  (defaults := [.str "p", .field "lbl" [.str]])).check
-- An immutable field is assigned only in `initialize`, which no call reaches.
#guard !(initProg assignX (extra := [setx])).check
#guard !(initProg assignX (main := .call (.new 1 [] [.int 3]) "initialize" [] [.int 4])).check

/-- A class with only `var @a: Int = default`, and `geta`. -/
def defaultProg (default : Expr) : Program :=
  ⟨[object, ⟨"Q", some 0, [⟨"a", [.int], true, some 0⟩], [], [], [], .cls⟩],
    [⟨1, "geta", [], [.int], none, [], .field "a" [.int], none, []⟩],
    ⟨0, "<main>", [], [.nil, .bool, .int, .str, .cls 0 []], none, [], .call (.new 1 [] []) "geta" [] [], none, []⟩,
    [default], []⟩

-- A default never uses the object, even once it has set every field.
#guard (defaultProg (.seq (.setField "a" (.int 1)) (.int 2))).check
#guard !(defaultProg (.seq (.setField "a" (.int 1)) (.call .self "geta" [] []))).check

/-! ### `super` in `initialize`

P has `@x : Int`, assigned by its `initialize`, which then calls `who`;
C < P has `@y : Int` and overrides `who` to read it. -/

def superProg (body : Expr) : Program :=
  ⟨[object, ⟨"P", some 0, [⟨"x", [.int], false, none⟩], [], [], [], .cls⟩, ⟨"C", some 1, [⟨"y", [.int], false, none⟩], [], [], [], .cls⟩],
    [⟨1, "initialize", [("v", [.int])], [.nil], none, [("v", [.int])],
        .seq (.setField "x" (.var "v" [.int])) (.call .self "who" [] []), none, []⟩,
     ⟨1, "who", [], [.int], none, [], .field "x" [.int], none, []⟩,
     ⟨2, "initialize", [("w", [.int])], [.nil], none, [("w", [.int])], body, none, []⟩,
     ⟨2, "who", [], [.int], none, [], .field "y" [.int], none, []⟩],
    ⟨0, "<main>", [], [.nil, .bool, .int, .str, .cls 0 []], none, [], .call (.new 2 [] [.int 5]) "who" [] [], none, []⟩, [], []⟩

def assignY : Expr := .setField "y" (.var "w" [.int])

-- Its own field first, then `super`: P's `initialize` calls C's `who`,
-- which reads `@y`, already set.
#guard (superProg (.seq assignY (.superInit 1 [.int 2]))).check
#guard match run (superProg (.seq assignY (.superInit 1 [.int 2]))) noPrim 100 with
  | .ok (.int 5) _ => true | _ => false
-- After `super`, the object may be used.
#guard (superProg (.seq assignY (.seq (.superInit 1 [.int 2]) (.call .self "who" [] [])))).check
-- `super` before its own field, `self` before `super`, no `super` (the
-- inherited field never set), `super` into another class, or in a block:
-- all rejected.
#guard !(superProg (.seq (.superInit 1 [.int 2]) assignY)).check
#guard !(superProg (.seq assignY (.seq .self (.superInit 1 [.int 2])))).check
#guard !(superProg assignY).check
#guard !(superProg (.seq assignY (.superInit 0 []))).check
#guard !(superProg (.seq assignY (.callBlk .self "who" [] [] [] (.superInit 1 [.int 2])))).check
-- `super` twice is fine; in a loop, or after a `return` path, the
-- inherited field is not set at the end.
#guard (superProg (.seq assignY (.seq (.superInit 1 [.int 2]) (.superInit 1 [.int 3])))).check
#guard !(superProg (.seq assignY (.while (.prim "c" [] [] [.bool]) (.superInit 1 [.int 2])))).check
#guard !(superProg (.seq assignY (.seq (.ite (.prim "c" [] [] [.bool]) (.ret .nil) .nil)
  (.superInit 1 [.int 2])))).check

/-! ### Generics (G1a)

Box[T] with an immutable `@v : T`; IntBox < Box[Int], overriding `get`;
Pair[S, T], whose `swap` makes a `Pair[T, S]`. -/

def boxProg (body : Expr) (locals : List (String × Ty) := []) : Program :=
  ⟨[object,
    ⟨"Box", some 0, [⟨"v", [.param 0], false, none⟩], [.inv], [], [], .cls⟩,
    ⟨"IntBox", some 1, [], [], [[.int]], [], .cls⟩,
    ⟨"Pair", some 0, [⟨"a", [.param 0], false, none⟩, ⟨"b", [.param 1], false, none⟩], [.inv, .inv], [], [], .cls⟩],
   [⟨1, "get", [], [.param 0], none, [], .field "v" [.param 0], none, []⟩,
    ⟨1, "initialize", [("v", [.param 0])], [.nil], none, [("v", [.param 0])],
      .setField "v" (.var "v" [.param 0]), none, []⟩,
    ⟨2, "get", [], [.int], none, [], .field "v" [.int], none, []⟩,
    ⟨3, "swap", [], [.cls 3 [[.param 1], [.param 0]]], none, [],
      .new 3 [[.param 1], [.param 0]] [.field "b" [.param 1], .field "a" [.param 0]], none, []⟩,
    ⟨3, "initialize", [("a", [.param 0]), ("b", [.param 1])], [.nil], none,
      [("a", [.param 0]), ("b", [.param 1])],
      .seq (.setField "a" (.var "a" [.param 0])) (.setField "b" (.var "b" [.param 1])), none, []⟩],
   ⟨0, "<main>", [], [.nil, .bool, .int, .str, .cls 0 []], none, locals, body, none, []⟩, [], []⟩

-- `Box[Int].new(3).get` is an `Int`; `IntBox.new(4).get` runs the
-- override, reading the inherited field at `Int`.
#guard (boxProg (.call (.new 1 [[.int]] [.int 3]) "get" [] [])).check
#guard match run (boxProg (.call (.new 1 [[.int]] [.int 3]) "get" [] [])) noPrim 100 with
  | .ok (.int 3) _ => true | _ => false
#guard (boxProg (.call (.new 2 [] [.int 4]) "get" [] [])).check
#guard match run (boxProg (.call (.new 2 [] [.int 4]) "get" [] [])) noPrim 100 with
  | .ok (.int 4) _ => true | _ => false
-- `Pair[Int, Str].new(1, "a").swap.swap`: a `Pair[Int, Str]` again.
#guard (boxProg (.assign "p" (.call (.call (.new 3 [[.int], [.str]] [.int 1, .str "a"]) "swap" [] []) "swap" [] []))
  [("p", [.cls 3 [[.int], [.str]], .nil])]).check
#guard !(boxProg (.assign "p" (.call (.new 3 [[.int], [.str]] [.int 1, .str "a"]) "swap" [] []))
  [("p", [.cls 3 [[.int], [.str]], .nil])]).check
#guard match run (boxProg (.call (.call (.new 3 [[.int], [.str]] [.int 1, .str "a"]) "swap" [] []) "swap" [] []))
    noPrim 100 with
  | .ok (.obj _) _ => true | _ => false
-- Ill-typed arguments, the wrong number of type arguments, a `Str` box
-- where an `Int` one is declared: rejected.
#guard !(boxProg (.new 1 [[.int]] [.str "x"])).check
#guard !(boxProg (.new 1 [] [.int 1])).check
#guard (boxProg (.assign "b" (.new 1 [[.int]] [.int 1])) [("b", [.cls 1 [[.int]]])]).check
#guard !(boxProg (.assign "b" (.new 1 [[.str]] [.str "x"])) [("b", [.cls 1 [[.int]]])]).check
-- Invariant: an `IntBox` is a `Box[Int]`, not a `Box[Object]`.
#guard (boxProg (.assign "b" (.new 2 [] [.int 1])) [("b", [.cls 1 [[.int]]])]).check
#guard !(boxProg (.assign "b" (.new 2 [] [.int 1])) [("b", [.cls 1 [[.cls 0 []]]])]).check
-- `is_a?(Box[Int])` on an `Object` cannot be checked at run time; on a
-- `Box[Int]?` it can, as can `is_a?(IntBox)` on anything. (A local is
-- read only once assigned: here from a built-in call of its type.)
def withLocal (x : String) (t : Ty) (body : Expr) : Expr := .seq (.assign x (.prim "h" [] [] t)) body
#guard !(boxProg (withLocal "o" [.cls 0 []] (.isA (.var "o" [.cls 0 []]) (.cls 1 [[.int]])))
  [("o", [.cls 0 []])]).check
#guard (boxProg (withLocal "b" [.cls 1 [[.int]], .nil] (.isA (.var "b" [.cls 1 [[.int]], .nil]) (.cls 1 [[.int]])))
  [("b", [.cls 1 [[.int]], .nil])]).check
#guard (boxProg (withLocal "o" [.cls 0 []] (.isA (.var "o" [.cls 0 []]) (.cls 2 [])))
  [("o", [.cls 0 []])]).check
-- The test of the class alone (a union call's table: design §28): of an
-- `Object`, `IntBox` (true: an `IntBox`); no meet with `Box` (its
-- argument is not known), nor a test of `Object`. Of a `Box[Int]?`,
-- `IntBox`: `IntBox`, with `nil` left on the false side.
#guard (boxProg (withLocal "o" [.cls 0 []] (.ite (.isC (.var "o" [.cls 0 []]) 2)
    (.call (.var "o" [.cls 2 []]) "get" [] []) .nil)) [("o", [.cls 0 []])]).check
#guard !(boxProg (withLocal "o" [.cls 0 []] (.isC (.var "o" [.cls 0 []]) 1)) [("o", [.cls 0 []])]).check
#guard !(boxProg (withLocal "o" [.cls 0 []] (.isC (.var "o" [.cls 0 []]) 0)) [("o", [.cls 0 []])]).check
#guard (boxProg (withLocal "b" [.cls 1 [[.int]], .nil] (.ite (.isC (.var "b" [.cls 1 [[.int]], .nil]) 2)
    (.call (.var "b" [.cls 2 []]) "get" [] []) (.var "b" [.cls 1 [[.int]], .nil])))
  [("b", [.cls 1 [[.int]], .nil])]).check
#guard !(boxProg (withLocal "b" [.cls 1 [[.int]], .nil] (.ite (.isC (.var "b" [.cls 1 [[.int]], .nil]) 1)
    .nil (.var "b" [.cls 1 [[.int]]]))) [("b", [.cls 1 [[.int]], .nil])]).check
#guard (boxProg (withLocal "b" [.cls 1 [[.int]], .nil] (.ite (.isC (.var "b" [.cls 1 [[.int]], .nil]) 1)
    (.call (.var "b" [.cls 1 [[.int]]]) "get" [] []) (.var "b" [.nil]))) [("b", [.cls 1 [[.int]], .nil])]).check
-- A local of the class's type narrowed by the test: an `IntBox` below
-- it; `Box` without its argument is no test.
#guard (boxProg (withLocal "b" [.cls 1 [[.int]], .nil] (.ite (.isA (.var "b" [.cls 1 [[.int]], .nil]) (.cls 2 []))
    (.call (.var "b" [.cls 2 []]) "get" [] []) .nil)) [("b", [.cls 1 [[.int]], .nil])]).check
#guard !(boxProg (withLocal "b" [.cls 1 [[.int]], .nil] (.isA (.var "b" [.cls 1 [[.int]], .nil]) (.cls 1 [])))
  [("b", [.cls 1 [[.int]], .nil])]).check
-- A `Box[Str]` is never an `IntBox`: the test's true side has none
-- (and an `IntBox` from a `Box[Int]`).
#guard isATrue (boxProg .nil).classes [.cls 1 [[.str]], .nil] (.cls 2 []) == []
#guard isATrue (boxProg .nil).classes [.cls 1 [[.int]]] (.cls 2 []) == [.cls 2 []]
#guard isATrue (boxProg .nil).classes [.cls 1 [[.param 0]]] (.cls 2 []) == [.cls 2 []]

/-! ### Variance (G1b)

OBox[out T] with `@v : T` and `get`; Cell[T] (invariant) with
`var @v : T` and `set`; Sink[in T] with `put(x: T)`. -/

def varClasses : ClassTable :=
  [object,
   ⟨"OBox", some 0, [⟨"v", [.param 0], false, none⟩], [.co], [], [], .cls⟩,
   ⟨"Cell", some 0, [⟨"v", [.param 0], true, none⟩], [.inv], [], [], .cls⟩,
   ⟨"Sink", some 0, [], [.contra], [], [], .cls⟩]

def varProg (body : Expr) (locals : List (String × Ty) := []) (extra : List Method := []) : Program :=
  ⟨varClasses,
   [⟨1, "get", [], [.param 0], none, [], .field "v" [.param 0], none, []⟩,
    ⟨1, "initialize", [("v", [.param 0])], [.nil], none, [("v", [.param 0])],
      .setField "v" (.var "v" [.param 0]), none, []⟩,
    ⟨2, "get", [], [.param 0], none, [], .field "v" [.param 0], none, []⟩,
    ⟨2, "set", [("x", [.param 0])], [.param 0], none, [("x", [.param 0])],
      .seq (.setField "v" (.var "x" [.param 0])) (.var "x" [.param 0]), none, []⟩,
    ⟨2, "initialize", [("v", [.param 0])], [.nil], none, [("v", [.param 0])],
      .setField "v" (.var "v" [.param 0]), none, []⟩,
    ⟨3, "put", [("x", [.param 0])], [.nil], none, [("x", [.param 0])], .nil, none, []⟩] ++ extra,
   ⟨0, "<main>", [], [.nil, .bool, .int, .str, .cls 0 []], none, locals, body, none, []⟩, [], []⟩

-- Covariant: an `OBox[Int]` is an `OBox[Int?]` and an `OBox[Object]`;
-- what it gives is then an `Int?`.
#guard (varProg (.assign "b" (.new 1 [[.int]] [.int 1])) [("b", [.cls 1 [[.int, .nil]]])]).check
#guard (varProg (.assign "b" (.new 1 [[.int]] [.int 1])) [("b", [.cls 1 [[.cls 0 []]]])]).check
#guard (varProg (.seq (.assign "b" (.new 1 [[.int]] [.int 1])) (.assign "x" (.call (.var "b" [.cls 1 [[.int, .nil]]]) "get" [] [])))
  [("b", [.cls 1 [[.int, .nil]]]), ("x", [.int, .nil])]).check
#guard match run (varProg (.seq (.assign "b" (.new 1 [[.int]] [.int 1])) (.call (.var "b" [.cls 1 [[.int, .nil]]]) "get" [] []))
    [("b", [.cls 1 [[.int, .nil]]])]) noPrim 100 with
  | .ok (.int 1) _ => true | _ => false
-- but not the other way.
#guard !(varProg (.assign "b" (.new 1 [[.int, .nil]] [.int 1])) [("b", [.cls 1 [[.int]]])]).check
-- Invariant: a `Cell[Int]` is no `Cell[Object]` (its `set` would take a
-- `Str`), but a `Cell[Int | Nil]` is a `Cell[Nil | Int]`.
#guard !(varProg (.assign "c" (.new 2 [[.int]] [.int 1])) [("c", [.cls 2 [[.cls 0 []]]])]).check
#guard (varProg (.assign "c" (.new 2 [[.int, .nil]] [.int 1])) [("c", [.cls 2 [[.nil, .int]]])]).check
-- Contravariant: a `Sink[Object]` is a `Sink[Int]`, not the other way.
#guard (varProg (.assign "k" (.new 3 [[.cls 0 []]] [])) [("k", [.cls 3 [[.int]]])]).check
#guard !(varProg (.assign "k" (.new 3 [[.int]] [])) [("k", [.cls 3 [[.cls 0 []]]])]).check
-- The variance check: a covariant parameter taken by a method, or a
-- contravariant one given back, is rejected.
#guard !(varProg .nil [] [⟨1, "put", [("x", [.param 0])], [.nil], none, [("x", [.param 0])], .nil, none, []⟩]).check
#guard !(varProg .nil [] [⟨3, "back", [], [.param 0, .nil], none, [], .nil, none, []⟩]).check
-- `is_a?(OBox[Object])` holds of every `OBox`: checkable from `Object`;
-- `is_a?(Cell[Object])` is not.
#guard (varProg (withLocal "o" [.cls 0 []] (.isA (.var "o" [.cls 0 []]) (.cls 1 [[.cls 0 []]])))
  [("o", [.cls 0 []])]).check
#guard !(varProg (withLocal "o" [.cls 0 []] (.isA (.var "o" [.cls 0 []]) (.cls 2 [[.cls 0 []]])))
  [("o", [.cls 0 []])]).check
-- The model's range: a superclass's arguments take no arguments.
#guard !(Program.wfClasses ⟨varClasses ++ [⟨"Deep", some 1, [], [], [[.cls 1 [[.int]]]], [], .cls⟩],
  [], ⟨0, "<main>", [], [.nil], none, [], .nil, none, []⟩, [], []⟩)
#guard (Program.wfClasses ⟨varClasses ++ [⟨"IntOBox", some 1, [], [], [[.int, .nil]], [], .cls⟩],
  [], ⟨0, "<main>", [], [.nil], none, [], .nil, none, []⟩, [], []⟩)

/-! ### Bounds (G1c)

Shp with `@n : Int` and `sides -> Int`; Sq < Shp; Hold[T <: Shp] with
`@v : T`, `get -> T`, `shape -> Shp` (`@v` given back at the bound) and
`sides -> Int` (`@v.sides`, the bound's method). -/

def boundClasses : ClassTable :=
  [object,
   ⟨"Shp", some 0, [⟨"n", [.int], false, none⟩], [], [], [], .cls⟩,
   ⟨"Sq", some 1, [], [], [], [], .cls⟩,
   ⟨"Hold", some 0, [⟨"v", [.param 0], false, none⟩], [.inv], [], [[.cls 1 []]], .cls⟩]

def boundProg (body : Expr) (locals : List (String × Ty) := []) (extra : List Method := []) : Program :=
  ⟨boundClasses,
   [⟨1, "initialize", [("n", [.int])], [.nil], none, [("n", [.int])], .setField "n" (.var "n" [.int]), none, []⟩,
    ⟨1, "sides", [], [.int], none, [], .int 0, none, []⟩,
    ⟨2, "sides", [], [.int], none, [], .int 4, none, []⟩,
    ⟨3, "initialize", [("v", [.param 0])], [.nil], none, [("v", [.param 0])],
      .setField "v" (.var "v" [.param 0]), none, []⟩,
    ⟨3, "get", [], [.param 0], none, [], .field "v" [.param 0], none, []⟩,
    ⟨3, "shape", [], [.cls 1 []], none, [], .field "v" [.param 0], none, []⟩,
    ⟨3, "sides", [], [.int], none, [], .call (.field "v" [.param 0]) "sides" [] [], none, []⟩] ++ extra,
   ⟨0, "<main>", [], [.nil, .bool, .int, .str, .cls 0 []], none, locals, body, none, []⟩, [], []⟩

-- `Hold[Sq].new(Sq.new(1)).sides` runs `Sq#sides` through the bound.
#guard (boundProg (.call (.new 3 [[.cls 2 []]] [.new 2 [] [.int 1]]) "sides" [] [])).check
#guard match run (boundProg (.call (.new 3 [[.cls 2 []]] [.new 2 [] [.int 1]]) "sides" [] [])) noPrim 100 with
  | .ok (.int 4) _ => true | _ => false
-- An argument outside the bound is rejected at `new`.
#guard !(boundProg (.new 3 [[.int]] [.int 1])).check
-- Without the bound, `@v.sides` and giving `@v` back as a `Shp` are not
-- allowed.
def unboundHold : Class := ⟨"Hold", some 0, [⟨"v", [.param 0], false, none⟩], [.inv], [], [], .cls⟩
#guard !(Program.check { boundProg .nil with classes := boundClasses.set 3 unboundHold })

/-! ### A method with bounds of its own

`Cell[T]` (invariant), `SubCell[T] < Cell[T]`, `Other`; `Cell#inc`, a
conditional extension's method (`extension Cell[T <: Int]`): its body
gives `@v` as an `Int`, which holds only under the bound; a call checks
the bound on the receiver's arguments. -/

def mbClasses : ClassTable :=
  [object,
   ⟨"Cell", some 0, [⟨"v", [.param 0], false, none⟩], [.inv], [], [], .cls⟩,
   ⟨"SubCell", some 1, [], [.inv], [[.param 0]], [], .cls⟩,
   ⟨"Other", some 0, [], [], [], [], .cls⟩]

def mbInc (bounds : Option (List Ty)) (owner : Nat := 1) (name : String := "inc") : Method :=
  ⟨owner, name, [], [.int], none, [], .field "v" [.int], bounds, []⟩

def mbProg (body : Expr) (inc : List Method := [mbInc (some [[.int]])]) (classes : ClassTable := mbClasses) :
    Program :=
  ⟨classes,
   [⟨1, "initialize", [("v", [.param 0])], [.nil], none, [("v", [.param 0])],
      .setField "v" (.var "v" [.param 0]), none, []⟩] ++ inc,
   ⟨0, "<main>", [], [.nil, .bool, .int, .str, .cls 0 []], none, [], body, none, []⟩, [], []⟩

-- `Cell[Int].new(1).inc` checks and gives 1; so does a `SubCell[Int]`.
#guard (mbProg (.call (.new 1 [[.int]] [.int 1]) "inc" [] [])).check
#guard match run (mbProg (.call (.new 1 [[.int]] [.int 1]) "inc" [] [])) noPrim 100 with
  | .ok (.int 1) _ => true | _ => false
#guard (mbProg (.call (.new 2 [[.int]] [.int 1]) "inc" [] [])).check
-- A `Cell[String]` is outside the bound: the call is refused.
#guard !(mbProg (.call (.new 1 [[.str]] [.str "a"]) "inc" [] [])).check
#guard !(mbProg (.call (.new 2 [[.str]] [.str "a"]) "inc" [] [])).check
#guard !(mbProg (.call (.new 1 [[.int, .str]] [.int 1]) "inc" [] [])).check
-- Without its bound the body is refused (`@v` is a `T`, not an `Int`).
#guard !(mbProg .nil [mbInc none]).check
-- A method with bounds is the only one of its name: not with another in
-- a subclass (which would run for a `SubCell` whatever the call
-- checked), nor in an unrelated class, nor twice in its own.
#guard !(mbProg .nil [mbInc (some [[.int]]), ⟨2, "inc", [], [.int], none, [], .int 0, none, []⟩]).check
#guard !(mbProg .nil [mbInc (some [[.int]]), ⟨3, "inc", [], [.int], none, [], .int 0, none, []⟩]).check
#guard !(mbProg .nil [mbInc (some [[.int]]), mbInc (some [[.int]])]).check
-- (The same two methods without bounds are an override, and check.)
#guard (mbProg .nil [⟨1, "inc", [], [.int], none, [], .int 1, none, []⟩,
  ⟨2, "inc", [], [.int], none, [], .int 0, none, []⟩]).check
-- Not `initialize` nor `==`, which run without a call's check.
#guard !(mbProg .nil [⟨1, "==", [("o", [.cls 0 []])], [.bool], none, [("o", [.cls 0 []])], .tru, some [[.int]], []⟩]).check
#guard (mbProg .nil [⟨1, "==", [("o", [.cls 0 []])], [.bool], none, [("o", [.cls 0 []])], .tru, none, []⟩]).check
#guard (mbProg .nil []).check
#guard !(Program.check { mbProg .nil [] with methods :=
  [⟨1, "initialize", [("v", [.param 0])], [.nil], none, [("v", [.param 0])],
    .setField "v" (.var "v" [.param 0]), some [[.int]], []⟩] })
-- Not of a class with a variant parameter, and no more bounds than the
-- class has parameters.
def mbCoClasses : ClassTable := mbClasses.set 1
  ⟨"Cell", some 0, [⟨"v", [.param 0], false, none⟩], [.co], [], [], .cls⟩
#guard !(mbProg .nil [⟨1, "one", [], [.int], none, [], .int 1, some [[.int]], []⟩] mbCoClasses).check
#guard (mbProg .nil [⟨1, "one", [], [.int], none, [], .int 1, none, []⟩] mbCoClasses).check
#guard !(mbProg .nil [mbInc (some [[.int], [.int]])]).check
#guard !(mbProg .nil [⟨3, "tag", [], [.int], none, [], .int 0, some [[.int]], []⟩]).check
#guard (mbProg .nil [⟨3, "tag", [], [.int], none, [], .int 0, none, []⟩]).check

/-! ### `data` (P1)

DP(n: Int), final, `== nil` narrowing it; DQ defines `==`, which keeps
it from narrowing. -/

def dataClasses : ClassTable :=
  [object,
   ⟨"DP", some 0, [⟨"n", [.int], false, none⟩], [], [], [], .data⟩,
   ⟨"DQ", some 0, [], [], [], [], .data⟩]

def dataProg (body : Expr) (locals : List (String × Ty) := []) (cls : ClassTable := dataClasses) : Program :=
  ⟨cls,
   [⟨1, "initialize", [("n", [.int])], [.nil], none, [("n", [.int])], .setField "n" (.var "n" [.int]), none, []⟩,
    ⟨1, "n", [], [.int], none, [], .field "n" [.int], none, []⟩,
    ⟨2, "==", [("o", [.nil, .bool, .cls 0 []])], [.bool], none, [("o", [.nil, .bool, .cls 0 []])], .tru, none, []⟩],
   ⟨0, "<main>", [], [.nil, .bool, .int, .str, .cls 0 []], none, locals, body, none, []⟩, [], []⟩

-- `p == nil` narrows a `DP?`: `p.n` in the false branch.
#guard (dataProg (withLocal "p" [.cls 1 [], .nil]
  (.ite (.eqNil (.var "p" [.cls 1 [], .nil])) (.int 0) (.call (.var "p" [.cls 1 []]) "n" [] [])))
  [("p", [.cls 1 [], .nil])]).check
-- Not a `DQ?`, whose `==` is its own.
#guard !(dataProg (withLocal "q" [.cls 2 [], .nil]
  (.ite (.eqNil (.var "q" [.cls 2 [], .nil])) (.var "q" [.nil]) .nil))
  [("q", [.cls 2 [], .nil])]).check
-- Nothing subclasses a `data` type.
#guard !(dataProg .nil [] (dataClasses ++ [⟨"Sub", some 1, [], [], [], [], .cls⟩])).check

/-! ### `enum` and `case/in` (P2)

En with variants V1(n: Int) and V2; `case e in V1 … in V2 … end` as the
translator writes it: tests, the rest `absurd` (accepted only where no
value gets). -/

def enumClasses : ClassTable :=
  [object,
   ⟨"En", some 0, [], [], [], [], .enumC⟩,
   ⟨"V1", some 1, [⟨"n", [.int], false, none⟩], [], [], [], .variant⟩,
   ⟨"V2", some 1, [], [], [], [], .variant⟩]

def enumProg (body : Expr) (locals : List (String × Ty) := []) (cls : ClassTable := enumClasses) : Program :=
  ⟨cls,
   [⟨2, "initialize", [("n", [.int])], [.nil], none, [("n", [.int])], .setField "n" (.var "n" [.int]), none, []⟩],
   ⟨0, "<main>", [], [.nil, .bool, .int, .str, .cls 0 []], none, locals, body, none, []⟩, [], []⟩

def caseBoth : Expr := .seq (.assign "e" (.new 3 [] []))
  (.ite (.isA (.var "e" [.cls 1 []]) (.cls 2 [])) (.int 1)
    (.ite (.isA (.var "e" [.cls 1 []]) (.cls 3 [])) (.int 2) .absurd))

-- Covering both variants: the `absurd` branch is dead, accepted.
#guard (enumProg caseBoth [("e", [.cls 1 []])]).check
#guard match run (enumProg caseBoth [("e", [.cls 1 []])]) noPrim 100 with
  | .ok (.int 2) _ => true | _ => false
-- Missing one: rejected.
#guard !(enumProg (.seq (.assign "e" (.new 3 [] []))
  (.ite (.isA (.var "e" [.cls 1 []]) (.cls 2 [])) (.int 1) .absurd)) [("e", [.cls 1 []])]).check
-- No object of the enum itself, and nothing below a variant.
#guard !(enumProg (.new 1 [] [])).check
#guard !(enumProg .nil [] (enumClasses ++ [⟨"W", some 2, [], [], [], [], .cls⟩])).check

/-! ### `rescue` and `ensure`

Exception < Object, MyErr < Exception. -/

def excClasses : ClassTable :=
  [object, ⟨"Exception", some 0, [], [], [], [], .cls⟩, ⟨"MyErr", some 1, [], [], [], [], .cls⟩]

def excProg (body : Expr) : Program :=
  ⟨excClasses, [], ⟨0, "<main>", [], [.nil, .bool, .int, .str, .cls 0 []], none,
    [("e", [.cls 1 []]), ("r", [.int, .nil])], body, none, []⟩, [], []⟩

def raiseMy : Expr := .raise (.new 2 [] [])

-- Raised, rescued: the handler runs.
#guard (excProg (.seq (.rescue raiseMy "e" (.assign "r" (.int 1)) (.assign "r" (.int 2)))
  (.var "r" [.int]))).check
#guard match run (excProg (.seq (.rescue raiseMy "e" (.assign "r" (.int 1)) (.assign "r" (.int 2)))
    (.var "r" [.int]))) noPrim 100 with
  | .ok (.int 1) _ => true | _ => false
-- Only exceptions are raised.
#guard !(excProg (.raise (.str "x"))).check
-- The handler sees what the body assigns un-narrowed: `r` may be `nil`.
#guard !(excProg (.seq (.assign "r" (.int 1))
  (.rescue (.seq (.assign "r" .nil) raiseMy) "e" (.var "r" [.int]) .nil))).check
-- After `ensure`, what it assigns as at its end.
#guard (excProg (.seq (.assign "r" .nil) (.seq (.ensure (.assign "r" .nil) (.assign "r" (.int 3)))
  (.var "r" [.int])))).check
#guard match run (excProg (.seq (.assign "r" .nil) (.seq (.ensure (.assign "r" .nil) (.assign "r" (.int 3)))
    (.var "r" [.int])))) noPrim 100 with
  | .ok (.int 3) _ => true | _ => false
-- An exception through `ensure`: it runs, the exception goes on.
#guard match run (excProg (.rescue (.ensure raiseMy (.assign "r" (.int 4))) "e" (.var "r" [.int, .nil]) .nil))
    noPrim 100 with
  | .ok (.int 4) _ => true | _ => false

/-! ### Lambdas (design §13.8, §13.10)

Proc1[in A, out R] at 1. -/

def procClasses : ClassTable :=
  [object, ⟨"Proc1", some 0, [], [.contra, .co], [], [], .proc⟩]

def procProg (body : Expr) (locals : List (String × Ty)) (cls : ClassTable := procClasses) : Program :=
  ⟨cls, [], ⟨0, "<main>", [], [.nil, .bool, .int, .str, .cls 0 []], none, locals, body, none, []⟩, [], []⟩

def incr : Expr := .lambda [("x", [.int])] [] [.int] (.var "x" [.int])

-- Made, called: the argument comes back.
#guard (procProg (.seq (.assign "f" incr) (.callProc (.var "f" [.cls 1 [[.int], [.int]]]) [.int 4]))
  [("f", [.cls 1 [[.int], [.int]]])]).check
#guard match run (procProg (.seq (.assign "f" incr) (.callProc (.var "f" [.cls 1 [[.int], [.int]]]) [.int 4]))
    [("f", [.cls 1 [[.int], [.int]]])]) noPrim 100 with
  | .ok (.int 4) _ => true | _ => false
-- An argument of another type: rejected.
#guard !(procProg (.seq (.assign "f" incr) (.callProc (.var "f" [.cls 1 [[.int], [.int]]]) [.str "a"]))
  [("f", [.cls 1 [[.int], [.int]]])]).check
-- Assigning a local of the method (pinned, C1).
#guard (procProg (.seq (.assign "n" (.int 1)) (.assign "f" (.lambda [("x", [.int])] [] [.int]
    (.seq (.assign "n" (.var "x" [.int])) (.int 0)))))
  [("n", [.int, .nil]), ("f", [.cls 1 [[.int], [.int]]])]).check
-- A local of the method read as narrowed where the lambda is made:
-- rejected (it may run when the local holds another value).
#guard !(procProg (.seq (.assign "n" (.int 1)) (.assign "f" (.lambda [("x", [.int])] [] [.int]
    (.var "n" [.int]))))
  [("n", [.int, .nil]), ("f", [.cls 1 [[.int], [.int]]])]).check
#guard (procProg (.seq (.assign "n" (.int 1)) (.assign "f" (.lambda [("x", [.int])] [] [.int, .nil]
    (.var "n" [.int, .nil]))))
  [("n", [.int, .nil]), ("f", [.cls 1 [[.int], [.int, .nil]]])]).check
-- A procedures' class must take its parameters in and give its result out.
#guard !(procProg incr [] [object, ⟨"Proc1", some 0, [], [.co, .co], [], [], .proc⟩]).check

/-! `break` and `next` in `while` (design §17). The top level with
locals `x: Int?` and `y: Int`; `b` a built-in `Bool`. -/

def loopProg (body : Expr) (ret : Ty := [.int, .nil]) : Program :=
  ⟨[object], [], ⟨0, "<main>", [], ret, none, [("x", [.int, .nil]), ("y", [.int])], body, none, []⟩, [], []⟩

def someBool : Expr := .prim "b" [] [] [.bool]

/-- `x = nil; while true; x = 1 if b; break if x; end; x`: after the loop
`x` is what it is at the `break`, an `Int`. -/
def breakJoin (ann : Ty) : Expr :=
  .seq (.assign "x" .nil)
    (.seq (.while .tru (.seq (.ite someBool (.assign "x" (.int 1)) .nil)
        (.ite (.var "x" [.int, .nil]) (.brk .nil) .nil)))
      (.var "x" ann))

#guard (loopProg (breakJoin [.int])).check
-- (Without the `break`'s narrowing, `nil` too: `Int` is rejected.)
#guard !(loopProg (.seq (.assign "x" .nil) (.seq (.while someBool (.assign "x" (.int 1)))
  (.var "x" [.int])))).check

-- `y = 1; while b; next if b; y = 2; end; y`: `y` stays an `Int`.
#guard (loopProg (.seq (.assign "y" (.int 1)) (.seq (.while someBool
  (.seq (.ite someBool (.nxt .nil) .nil) (.assign "y" (.int 2)))) (.var "y" [.int])))).check

-- `break` and `next` outside a loop, and in a block or `ensure` body in
-- one: rejected.
#guard !(loopProg (.brk .nil)).check
#guard !(loopProg (.nxt .nil)).check
#guard !(loopProg (.while someBool (.ensure (.brk .nil) .nil))).check

-- `break v`: the loop's value, `nil` where the test is false.
#guard (loopProg (.while someBool (.ite someBool (.brk (.int 1)) .nil)) [.int, .nil]).check
#guard !(loopProg (.while someBool (.ite someBool (.brk (.int 1)) .nil)) [.int]).check
-- (`while true`: only the breaks' values.)
#guard (loopProg (.while .tru (.ite someBool (.brk (.int 1)) .nil)) [.int]).check
#guard !(loopProg (.while .tru (.ite someBool (.brk (.str "a")) .nil)) [.int]).check
-- `while true` without a `break`: no value, so any result type.
#guard (loopProg (.while .tru .nil) [.str]).check
#guard !(loopProg (.while someBool .nil) [.str]).check

-- A built-in returning `Nothing` ends the path: `x` is an `Int` after
-- `exit if x.nil?`.
#guard (loopProg (.seq (.assign "x" .nil) (.seq (.ite (.isNil (.var "x" [.int, .nil]))
  (.prim "exit" [] [] []) .nil) (.var "x" [.int])))).check

/-! `next v` in a block (design §17.7): the block's value, of its result
type. `A#sum(n) { |Int| -> Int }` reads what the block gives as an `Int`. -/

def sumProg (blk : Expr) : Program :=
  ⟨[object, ⟨"A", some 0, [], [], [], [], .cls⟩],
    [⟨1, "sum", [("n", [.int])], [.int], some ⟨[[.int]], [.int]⟩, [("n", [.int]), ("t", [.int])],
      .seq (.assign "t" (.yield [.var "n" [.int]])) (.var "t" [.int]), none, []⟩],
    ⟨0, "<main>", [], [.int], none, [("k", [.int])], .callBlk (.new 1 [] []) "sum" [] [.int 3] ["k"] blk, none, []⟩, [], []⟩

#guard (sumProg (.seq (.ite someBool (.nxt (.int 1)) .nil) (.var "k" [.int]))).check
#guard !(sumProg (.seq (.ite someBool (.nxt (.str "s")) .nil) (.var "k" [.int]))).check
#guard match run (sumProg (.seq (.nxt (.int 5)) (.var "k" [.int]))) noPrim 100 with
  | .ok (.int 5) _ => true | _ => false

end QuarzCore.Examples
