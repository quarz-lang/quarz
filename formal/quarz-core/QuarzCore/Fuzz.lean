/-
Random testing before proving (design §5): programs made at random over
a fixed class table and methods, the top level random. Each one `check`
accepts must never get stuck when run (`lake exe fuzz`).
-/

import Plausible
import QuarzCore.Program
import QuarzCore.Semantics

namespace QuarzCore.Fuzz

open Plausible

/-- Object; A < Object with an immutable `@a : Int?` and a `var @v :
Str`; B < A; E < Object, whose `==` says yes to anything; D < A with an
immutable `@c : Int` to assign, its `initialize` generated (`super`).
Generic: Box[T] with an immutable `@v : T` and a `var @w : T?`;
IntBox < Box[Int]; Pair[S, T] with `@a : S` and `@b : T`; OBox[out T]
with `@v : T`, `get` and `each` (yields `@v`); Cell[T] with `var @v : T`
and `set`; Sink[in T] with `put(x: T)`; IntOBox < OBox[Int], overriding
`get`; AHold[T <: A] with `@v : T` and `ag`, calling `get` through the
bound; data DPt(n: Int); data DEq whose `==` says yes to anything;
enum Sh with variants Ci(r: Int) and Pt; Arr[out T], built in, and
Tup2[out A, out B] below Arr[A | B] (a tuple type's class: design §24);
SBox[T] < Box[T], with `sget -> T` and `one -> Int` (the classes of a
union call's table: design §28). -/
def classes : ClassTable :=
  [⟨"Object", none, [], [], [], [], .cls⟩,
   ⟨"A", some 0, [⟨"a", [.int, .nil], false, none⟩, ⟨"v", [.str], true, none⟩], [], [], [], .cls⟩,
   ⟨"B", some 1, [], [], [], [], .cls⟩,
   ⟨"E", some 0, [], [], [], [], .cls⟩,
   ⟨"D", some 1, [⟨"c", [.int], false, none⟩], [], [], [], .cls⟩,
   ⟨"Box", some 0, [⟨"v", [.param 0], false, none⟩, ⟨"w", [.param 0, .nil], true, none⟩], [.inv], [], [], .cls⟩,
   ⟨"IntBox", some 5, [], [], [[.int]], [], .cls⟩,
   ⟨"Pair", some 0, [⟨"a", [.param 0], false, none⟩, ⟨"b", [.param 1], false, none⟩], [.inv, .inv], [], [], .cls⟩,
   ⟨"OBox", some 0, [⟨"v", [.param 0], false, none⟩], [.co], [], [], .cls⟩,
   ⟨"Cell", some 0, [⟨"v", [.param 0], true, none⟩], [.inv], [], [], .cls⟩,
   ⟨"Sink", some 0, [], [.contra], [], [], .cls⟩,
   ⟨"IntOBox", some 8, [], [], [[.int]], [], .cls⟩,
   ⟨"AHold", some 0, [⟨"v", [.param 0], false, none⟩], [.inv], [], [[.cls 1 []]], .cls⟩,
   ⟨"DPt", some 0, [⟨"n", [.int], false, none⟩], [], [], [], .data⟩,
   ⟨"DEq", some 0, [], [], [], [], .data⟩,
   ⟨"Sh", some 0, [], [], [], [], .enumC⟩,
   ⟨"Ci", some 15, [⟨"r", [.int], false, none⟩], [], [], [], .variant⟩,
   ⟨"Pt", some 15, [], [], [], [], .variant⟩,
   ⟨"Proc0", some 0, [], [.co], [], [], .proc⟩,
   ⟨"Proc1", some 0, [], [.contra, .co], [], [], .proc⟩,
   ⟨"Arr", some 0, [], [.co], [], [], .builtin⟩,
   ⟨"Tup2", some 20, [], [.co, .co], [[.param 0, .param 1]], [], .builtin⟩,
   ⟨"SBox", some 5, [], [.inv], [[.param 0]], [], .cls⟩]

/-- The atoms of random types and `is_a?` tests (`Box` without its
argument is ill formed: the checker rejects a test of it). -/
def atoms : List Atom :=
  [.nil, .bool, .int, .str, .float, .cls 0 [], .cls 1 [], .cls 2 [], .cls 3 [], .cls 4 [],
   .cls 5 [[.int]], .cls 5 [[.str]], .cls 5 [], .cls 6 [], .cls 7 [[.int], [.str]],
   .cls 8 [[.cls 0 []]], .cls 8 [[.int]], .cls 9 [[.cls 0 []]], .cls 9 [[.int]],
   .cls 10 [[.int]], .cls 11 []]

def methods : List Method :=
  [ -- A#get -> Int?: reads and narrows its field.
    ⟨1, "get", [], [.int, .nil], none, [],
      .ite (.field "a" [.int, .nil]) (.field "a" [.int]) .nil, none, []⟩,
    -- B#get: an override.
    ⟨2, "get", [], [.int], none, [], .int 7, none, []⟩,
    -- A#each(n: Int) { |Int| }: yields twice.
    ⟨1, "each", [("n", [.int])], [.nil], some ⟨[[.int]], [.int, .nil, .bool, .str, .cls 0 []]⟩,
      [("n", [.int])], .seq (.yield [.var "n" [.int]]) (.seq (.yield [.int 2]) .nil), none, []⟩,
    -- A#safe_each(n: Int) { |Int| }: yields, rescuing what the block
    -- raises (the block may stop anywhere: after the call, what it
    -- assigns is un-narrowed).
    ⟨1, "safe_each", [("n", [.int])], [.nil], some ⟨[[.int]], [.int, .nil, .bool, .str, .cls 0 []]⟩,
      [("n", [.int]), ("ex", [.cls 0 []])], .rescue (.yield [.var "n" [.int]]) "ex" .nil .nil, none, []⟩,
    -- A#sum(n: Int) { |Int| -> Int }: what the block gives, read as an
    -- `Int` (a block's `next v`, design §17.7).
    ⟨1, "sum", [("n", [.int])], [.int], some ⟨[[.int]], [.int]⟩,
      [("n", [.int]), ("t", [.int])], .seq (.assign "t" (.yield [.var "n" [.int]])) (.var "t" [.int]), none, []⟩,
    -- A#set(s: Str): assigns the var field.
    ⟨1, "set", [("s", [.str])], [.str], none, [("s", [.str])], .setField "v" (.var "s" [.str]), none, []⟩,
    ⟨3, "==", [("o", [.nil, .bool, .cls 0 []])], [.bool], none, [("o", [.nil, .bool, .cls 0 []])], .tru, none, []⟩,
    -- A#initialize(a: Int?, v: Str): sets both (B inherits it), then
    -- calls `get`, which D overrides to read the field it sets before
    -- `super`.
    ⟨1, "initialize", [("a", [.int, .nil]), ("v", [.str])], [.nil], none,
      [("a", [.int, .nil]), ("v", [.str])],
      .seq (.setField "a" (.var "a" [.int, .nil]))
        (.seq (.setField "v" (.var "v" [.str])) (.call .self "get" [] [])), none, []⟩,
    -- Box#get -> T; Box#put(x: T) -> T?: assigns the var field;
    -- Box#initialize(v: T).
    ⟨5, "get", [], [.param 0], none, [], .field "v" [.param 0], none, []⟩,
    -- Box#inc -> Int, for `T <: Int` only (a method with bounds of its
    -- own): its body reads `@v` as an `Int`.
    ⟨5, "inc", [], [.int], none, [], .field "v" [.int], some [[.int]], []⟩,
    ⟨5, "put", [("x", [.param 0])], [.param 0, .nil], none, [("x", [.param 0])],
      .seq (.setField "w" (.var "x" [.param 0])) (.field "w" [.param 0, .nil]), none, []⟩,
    ⟨5, "initialize", [("v", [.param 0])], [.nil], none, [("v", [.param 0])],
      .setField "v" (.var "v" [.param 0]), none, []⟩,
    -- IntBox#get -> Int: an override reading the inherited field at `Int`.
    ⟨6, "get", [], [.int], none, [], .field "v" [.int], none, []⟩,
    -- Pair#swap -> Pair[T, S], naming the class's parameters in `new`.
    ⟨7, "swap", [], [.cls 7 [[.param 1], [.param 0]]], none, [],
      .new 7 [[.param 1], [.param 0]] [.field "b" [.param 1], .field "a" [.param 0]], none, []⟩,
    ⟨7, "initialize", [("a", [.param 0]), ("b", [.param 1])], [.nil], none,
      [("a", [.param 0]), ("b", [.param 1])],
      .seq (.setField "a" (.var "a" [.param 0])) (.setField "b" (.var "b" [.param 1])), none, []⟩,
    -- OBox#get -> T; OBox#initialize(v: T).
    ⟨8, "get", [], [.param 0], none, [], .field "v" [.param 0], none, []⟩,
    ⟨8, "initialize", [("v", [.param 0])], [.nil], none, [("v", [.param 0])],
      .setField "v" (.var "v" [.param 0]), none, []⟩,
    -- OBox#each { |T| }: yields `@v` (a block's parameter: a positive
    -- position).
    ⟨8, "each", [], [.nil], some ⟨[[.param 0]], [.int, .nil, .bool, .str, .cls 0 []]⟩, [],
      .seq (.yield [.field "v" [.param 0]]) .nil, none, []⟩,
    -- Sink#put(x: T); IntOBox#get -> Int, reading the inherited field.
    ⟨10, "put", [("x", [.param 0])], [.nil], none, [("x", [.param 0])], .nil, none, []⟩,
    ⟨11, "get", [], [.int], none, [], .field "v" [.int], none, []⟩,
    -- AHold#ag -> Int?: `@v.get`, `@v` a `T <: A`; AHold#initialize(v: T).
    ⟨12, "ag", [], [.int, .nil], none, [], .call (.field "v" [.param 0]) "get" [] [], none, []⟩,
    ⟨12, "initialize", [("v", [.param 0])], [.nil], none, [("v", [.param 0])],
      .setField "v" (.var "v" [.param 0]), none, []⟩,
    -- DPt's generated `initialize`; DEq#==.
    ⟨13, "initialize", [("n", [.int])], [.nil], none, [("n", [.int])], .setField "n" (.var "n" [.int]), none, []⟩,
    ⟨13, "n", [], [.int], none, [], .field "n" [.int], none, []⟩,
    ⟨16, "initialize", [("r", [.int])], [.nil], none, [("r", [.int])], .setField "r" (.var "r" [.int]), none, []⟩,
    ⟨16, "r", [], [.int], none, [], .field "r" [.int], none, []⟩,
    ⟨14, "==", [("o", [.nil, .bool, .cls 0 []])], [.bool], none, [("o", [.nil, .bool, .cls 0 []])], .tru, none, []⟩,
    -- Cell#get -> T; Cell#set(x: T) -> T; Cell#initialize(v: T).
    ⟨9, "get", [], [.param 0], none, [], .field "v" [.param 0], none, []⟩,
    ⟨9, "set", [("x", [.param 0])], [.param 0], none, [("x", [.param 0])],
      .seq (.setField "v" (.var "x" [.param 0])) (.var "x" [.param 0]), none, []⟩,
    ⟨9, "initialize", [("v", [.param 0])], [.nil], none, [("v", [.param 0])],
      .setField "v" (.var "v" [.param 0]), none, []⟩,
    -- SBox#sget -> T (its signature tied to the class's argument);
    -- SBox#one -> Int (right for every instance).
    ⟨22, "sget", [], [.param 0], none, [], .field "v" [.param 0], none, []⟩,
    ⟨22, "one", [], [.int], none, [], .int 1, none, []⟩,
    -- Methods with type parameters of their own (design §27), numbered
    -- after the class's. Box#idt[U](x: U) -> U; Box#pairw[U](x: U) ->
    -- Pair[T, U], naming both; Box#mapb[U] { |T| -> U } -> OBox[U].
    ⟨5, "idt", [("x", [.param 1])], [.param 1], none, [("x", [.param 1])], .var "x" [.param 1], none, [[.cls 0 []]]⟩,
    ⟨5, "pairw", [("x", [.param 1])], [.cls 7 [[.param 0], [.param 1]]], none, [("x", [.param 1])],
      .new 7 [[.param 0], [.param 1]] [.field "v" [.param 0], .var "x" [.param 1]], none, [[.cls 0 []]]⟩,
    ⟨5, "mapb", [], [.cls 8 [[.param 1]]], some ⟨[[.param 0]], [.param 1]⟩, [("t", [.param 1])],
      .seq (.assign "t" (.yield [.field "v" [.param 0]])) (.new 8 [[.param 1]] [.var "t" [.param 1]]),
      none, [[.cls 0 []]]⟩,
    -- A#aget[U <: A](x: U) -> Int?, calling `get` through the bound;
    -- B#aget[U](x: U) -> Int, an override with a wider bound.
    ⟨1, "aget", [("x", [.param 0])], [.int, .nil], none, [("x", [.param 0])],
      .call (.var "x" [.param 0]) "get" [] [], none, [[.cls 1 []]]⟩,
    ⟨2, "aget", [("x", [.param 0])], [.int], none, [("x", [.param 0])], .int 5, none, [[.cls 0 []]]⟩,
    -- E#deep[U](x: U, a: Int?, b: Int?) -> Object: calls itself at
    -- `OBox[U]` (each call at another type: no finite set of instances
    -- covers it), once for each of `a` and `b` given.
    ⟨3, "deep", [("x", [.param 0]), ("a", [.int, .nil]), ("b", [.int, .nil])], [.cls 0 []], none,
      [("x", [.param 0]), ("a", [.int, .nil]), ("b", [.int, .nil])],
      .ite (.isNil (.var "a" [.int, .nil])) (.var "x" [.param 0])
        (.call .self "deep" [[.cls 8 [[.param 0]]]]
          [.new 8 [[.param 0]] [.var "x" [.param 0]], .var "b" [.int, .nil], .nil]),
      none, [[.cls 0 []]]⟩,
    -- E#mkl[U](x: U) -> () -> U: a lambda capturing a value of the
    -- method's parameter (its frame's type arguments with it).
    ⟨3, "mkl", [("x", [.param 0])], [.cls 18 [[.param 0]]], none, [("x", [.param 0])],
      .lambda [] [] [.param 0] (.var "x" [.param 0]), none, [[.cls 0 []]]⟩,
    -- Pair#bsum[U <: A](x: U) -> Int?, for `A <: Int` only: bounds of
    -- its own for the class's first parameter, and a parameter of its
    -- own after the class's two.
    ⟨7, "bsum", [("x", [.param 2])], [.int, .nil], none, [("x", [.param 2])],
      .call (.var "x" [.param 2]) "get" [] [], some [[.int]], [[.cls 1 []]]⟩ ]

/-- The top level's locals. -/
def locals : List (String × Ty) :=
  [("x", [.int, .nil]), ("y", [.cls 1 [], .nil]), ("z", [.bool, .nil, .int]), ("e", [.cls 3 [], .nil]),
   ("k", [.int]), ("o", [.cls 0 []]), ("f", [.float, .nil]),
   ("bi", [.cls 5 [[.int]], .nil]), ("bs", [.cls 5 [[.str]]]), ("ib", [.cls 6 [], .nil]),
   ("p", [.cls 7 [[.int], [.str]], .nil]),
   ("oi", [.cls 8 [[.int]], .nil]), ("oo", [.cls 8 [[.cls 0 []]], .nil]),
   ("ci", [.cls 9 [[.int]], .nil]), ("co", [.cls 9 [[.cls 0 []]], .nil]),
   ("si", [.cls 10 [[.int]], .nil]),
   ("ah", [.cls 12 [[.cls 2 []]], .nil]), ("ae", [.cls 12 [[.cls 3 []]], .nil]),
   ("dp", [.cls 13 [], .nil]), ("de", [.cls 14 [], .nil]),
   ("sh", [.cls 15 []]), ("cc", [.cls 16 []]), ("ex", [.cls 0 []]),
   ("pf", [.cls 18 [[.nil]]]), ("pg", [.cls 19 [[.int], [.int, .nil]]]),
   ("xs", [.cls 20 [[.int]], .nil]), ("ys", [.cls 20 [[.int, .nil]], .nil]),
   ("ua", [.cls 20 [[.int, .str]], .cls 1 [], .nil]),
   ("ub", [.cls 22 [[.int]], .cls 5 [[.str]], .nil])]

def genTy : Gen Ty := do
  let n ← Gen.choose Nat 0 3 (by omega)
  let mut t : Ty := []
  for _ in [0:n.val] do
    t := (← Gen.elements atoms (by decide)) :: t
  return t

def genAtom : Gen Atom := Gen.elements atoms (by decide)

def genVar : Gen String := Gen.elements (locals.map (·.1)) (by decide)

/-- A union call's table tested by the class alone (design §28): an `SBox[Int] |
Box[Str]` holding an `SBox[Int]` or an `SBox[Str]` (which is a `Box[Str]`),
tested against `SBox`. Where the test is true the value is an `SBox[Int] |
SBox[Str]`: `one` is right for both (accepted); `sget` gives an `Int | Str`
(rejected where an `Int` is wanted, accepted as an `Object`); the read as an
`SBox[Int]` alone is rejected (the `SBox[Str]` gets there). Where it is
false the value is a `Box[Str]` or `nil`. -/
def genClassTest : Gen Expr := do
  -- (An assignment narrows the local to the value's type: the
  -- `SBox[Str]` gets there through a read as a `Box[Str]`, and the
  -- union through a branch or a built-in call.)
  let viaBs (e : Expr) : Expr := .seq (.assign "bs" e) (.assign "ub" (.var "bs" [.cls 5 [[.str]]]))
  let mk ← Gen.elements [viaBs (.new 22 [[.str]] [.str "s"]), viaBs (.new 5 [[.str]] [.str "t"]),
    .ite (.prim "b" [] [] [.bool]) (viaBs (.new 22 [[.str]] [.str "s"]))
      (.assign "ub" (.new 22 [[.int]] [.int 1])),
    .seq (.assign "bs" (.new 22 [[.str]] [.str "s"]))
      (.assign "ub" (.prim "h" [] [] [.cls 22 [[.int]], .cls 5 [[.str]], .nil])),
    .assign "ub" (.new 22 [[.int]] [.int 1])] (by simp)
  let ub := Expr.var "ub" [.cls 22 [[.int]], .cls 5 [[.str]], .nil]
  let meet : Ty := [.cls 22 [[.int]], .cls 22 [[.str]]]
  let use ← Gen.elements
    [Expr.ite (.isC ub 22) (.assign "k" (.call (.var "ub" meet) "one" [] [])) .nil,
     .ite (.isC ub 22) (.assign "k" (.call (.var "ub" meet) "sget" [] [])) .nil,
     .ite (.isC ub 22) (.assign "o" (.call (.var "ub" meet) "sget" [] [])) .nil,
     .ite (.isC ub 22) (.assign "k" (.call (.var "ub" [.cls 22 [[.int]]]) "sget" [] [])) .nil,
     .ite (.isC ub 22) (.assign "k" (.call (.var "ub" [.cls 22 [[.int]]]) "one" [] [])) .nil,
     .ite (.isC ub 22) .nil (.ite (.isNil (.var "ub" [.cls 5 [[.str]], .nil])) .nil
       (.assign "bs" (.var "ub" [.cls 5 [[.str]]]))),
     .ite (.isC ub 22) .nil (.assign "x" (.var "ub" [.nil])),
     -- (The superclass's test: everything but `nil` passes.)
     .ite (.isC ub 5) (.assign "o" (.call (.var "ub" [.cls 22 [[.int]], .cls 5 [[.str]]]) "get" [] []))
       (.assign "x" (.var "ub" [.nil])),
     .ite (.isC ub 5) (.assign "k" (.call (.var "ub" [.cls 22 [[.int]], .cls 5 [[.str]]]) "get" [] [])) .nil,
     -- (An unrelated class: no value passes; the true side is dead.)
     .ite (.isC ub 1) .absurd .nil] (by simp)
  return .seq mk use

mutual

/-- An expression, `d` levels deep at most. A read's annotation is
mostly its local's declared type, sometimes a random one (most of those
the checker rejects, which is the point). -/
partial def genExpr : Nat → Gen Expr
  | 0 => do
    let x ← genVar
    let t := (locals.find? (·.1 == x)).map (·.2) |>.getD []
    Gen.oneOfWithDefault (pure .nil)
      [pure .nil, pure .tru, pure (.int 1), pure (.str "s"), pure (.flt "0.5"), pure (.var x t),
       do return .var x (← genTy), pure (.new 1 [] [.int 1, .str "v"]), pure (.new 2 [] [.nil, .str "w"]),
       pure (.new 3 [] []), pure (.new 4 [] [.int 4]),
       pure (.new 5 [[.int]] [.int 1]), pure (.new 5 [[.str]] [.str "s"]), pure (.new 6 [] [.int 2]),
       pure (.new 7 [[.int], [.str]] [.int 1, .str "a"]),
       -- Ill typed, the wrong number of type arguments: rejected.
       pure (.new 5 [[.int]] [.str "x"]), pure (.new 5 [] [.int 1])]
  | d + 1 => do
    let sub := genExpr d
    let x ← genVar
    let t := (locals.find? (·.1 == x)).map (·.2) |>.getD []
    -- A read narrowed as a test would narrow it: the tests' types.
    let narrowed ← Gen.elements [t, Ty.remove t .nil, Ty.keep t [.nil], Ty.keep t [.nil, .bool],
      t.filter (·.le classes [] (.cls 1 [])), [.int], [.cls 1 []],
      t.filter (·.le classes [] (.cls 5 [[.int]])), [.cls 6 []]] (by simp)
    Gen.frequency (pure .nil)
      [(3, genExpr 0),
       (2, return .var x narrowed),
       (3, do return .assign x (← sub)),
       (3, do return .seq (← sub) (← sub)),
       (4, do return .ite (← genTest d) (← sub) (← sub)),
       (1, do return .while (← genTest d) (← sub)),
       -- `break` and `next` (design §17): where the loop ends, where the
       -- next pass starts (outside a loop, rejected).
       (1, do return .while (← genTest d) (.seq (← sub) (.ite (← genTest d) (.brk (← sub)) (← sub)))),
       (1, do return .while (← genTest d) (.seq (.ite (← genTest d) (.nxt .nil) (← sub)) (← sub))),
       (1, do return .seq (.while .tru (.seq (← sub) (.ite (← genTest d) (.brk .nil) .nil))) (← sub)),
       -- A read right after a loop left by its `break`s: what they say.
       (2, do
         let l := Expr.while (← genTest d) (.seq (← sub) (.ite (← genTest d) (.brk .nil) (← sub)))
         return .seq l (.var x narrowed)),
       (2, do
         let l := Expr.while .tru (.seq (← sub) (.ite (← genTest d) (.brk (← sub)) (← sub)))
         return .seq l (.var x narrowed)),
       (1, do return .brk (← sub)),
       -- A loop's value (its `break`s'), read right after.
       (2, do
         let l := Expr.while (← genTest d) (.ite (← genTest d) (.brk (← sub)) (← sub))
         return .seq (.assign x l) (.var x narrowed)),
       (1, do return .nxt (← sub)),
       (2, do return .call (← sub) "get" [] []),
       (1, do return .call (← sub) "set" [] [.str "t"]),
       (1, do return .call (← sub) "put" [] [.int 1]),
       (1, do return .call (← sub) "put" [] [.str "q"]),
       (1, do return .call (← sub) "swap" [] []),
       -- Flows between the boxes: a `Box[Str]` into the `Box[Int]?` local,
       -- what a box gives into the `Int` local (the arguments' soundness).
       (2, do return .assign "bi" (← sub)),
       (2, do return .assign "ib" (← sub)),
       (2, do return .assign "k" (.call (← sub) "get" [] [])),
       (2, do return .callBlk (← sub) "each" [] [.int 3] ["k"] (← sub)),
       (2, do
         let body := Expr.seq (.ite (← genTest d) (.nxt (← sub)) .nil) (← sub)
         return .callBlk (.new 1 [] [.int 1, .str "v"]) "sum" [] [.int 3] ["k"] body),
       (1, pure (.raise (.str "boom"))),
       -- `rescue`, its exception in `ex` (this table has no `Exception`:
       -- any value is one), and `ensure`.
       (2, do return .rescue (← sub) "ex" (← sub) (← sub)),
       (1, do return .ensure (← sub) (← sub)),
       (1, pure (.raise (.var "ex" [.cls 0 []]))),
       -- The body changes `x`, then raises (or a built-in call does): the
       -- handler must not see `x` as before.
       (1, pure (.seq (.assign "x" (.int 1)) (.rescue (.seq (.assign "x" .nil) (.raise (.str "boom")))
         "ex" (.assign "x" (.var "x" [.int])) .nil))),
       (1, pure (.seq (.assign "x" (.int 1)) (.ensure (.seq (.assign "x" .nil) (.raise (.str "boom")))
         (.assign "x" (.var "x" [.int]))))),
       -- Procedures: a lambda that changes `x`, called later; one taking an
       -- `Int`; `x` read after a call (which may run one).
       (1, pure (.assign "pf" (.lambda [] [] [.nil] (.assign "x" .nil)))),
       (1, pure (.assign "pg" (.lambda [("lq", [.int])] [] [.int, .nil] (.var "lq" [.int])))),
       -- Lambdas C0 accepts: reading `x` as declared into an own local;
       -- giving `nil`; then called after `x` changed.
       (2, pure (.seq (.assign "x" (.int 1)) (.assign "pf" (.lambda [] [("lk", [.int, .nil])] [.nil]
         (.seq (.assign "lk" (.var "x" [.int, .nil])) .nil))))),
       (1, pure (.assign "pf" (.lambda [] [] [.nil] .nil))),
       (1, pure (.assign "pg" (.lambda [("lq", [.int])] [] [.int, .nil] (.var "x" [.int, .nil])))),
       (2, pure (.seq (.assign "x" (.int 1)) (.seq (.assign "pg" (.lambda [("lq", [.int])] [] [.int, .nil]
         (.var "x" [.int, .nil]))) (.seq (.assign "x" .nil)
         (.assign "x" (.callProc (.var "pg" [.cls 19 [[.int], [.int, .nil]]]) [.int 1])))))),
       (1, pure (.callProc (.var "pf" [.cls 18 [[.nil]]]) [])),
       (1, do return .assign "x" (.callProc (.var "pg" [.cls 19 [[.int], [.int, .nil]]]) [← sub])),
       (2, pure (.seq (.assign "pf" (.lambda [] [] [.nil] (.assign "x" .nil)))
         (.seq (.assign "x" (.int 1)) (.seq (.callProc (.var "pf" [.cls 18 [[.nil]]]) [])
         (.assign "k" (.var "x" [.int])))))),
       -- A lambda reading `x` as narrowed where it is made, run after `x`
       -- changed.
       (2, pure (.seq (.assign "x" (.int 1)) (.seq (.assign "pf" (.lambda [] [("lk", [.int])] [.nil]
         (.seq (.assign "lk" (.var "x" [.int])) .nil))) (.seq (.assign "x" .nil)
         (.callProc (.var "pf" [.cls 18 [[.nil]]]) []))))),
       (1, pure (.seq (.assign "x" (.int 1)) (.seq (.call (.var "y" [.cls 1 []]) "get" [] [])
         (.assign "k" (.var "x" [.int]))))),
       -- A block that changes `x` and raises, rescued by the method: `x`
       -- is not as the block's end has it.
       (1, do return .seq (.assign "x" (.int 1)) (.seq (.callBlk (.new 1 [] [.int 1, .str "v"]) "safe_each" [] [.int 3] ["k"]
         (.seq (.assign "x" .nil) (.seq (.raise (.str "boom")) (.assign "x" (.int 2)))))
         (.assign "x" (.var "x" [.int])))),
       (2, do return .prim "f" [] [] (← genTy)),
       -- `x || 0`, and an assignment's test narrowing its local.
       (1, pure (.assign "k" (.or (.var "x" [.int, .nil]) (.int 0)))),
       (1, pure (.assign "x" (.and (.var "z" [.bool, .nil, .int]) (.var "x" [.int, .nil])))),
       (1, pure (.ite (.assign "x" (.prim "f" [] [] [.int, .nil])) (.assign "k" (.var "x" [.int]))
         (.assign "x" (.var "x" [.nil])))),
       (1, pure (.ite (.assign "x" (.prim "f" [] [] [.int, .nil])) .nil (.assign "k" (.var "x" [.int])))),
       (1, pure (.seq (.assign "z" (.or (.prim "f" [] [] [.bool, .nil]) (.int 0)))
         (.assign "k" (.var "z" [.int])))),
       -- Arrays (design §14): made by built-in calls, covariant, their
       -- elements read.
       (1, return .assign "xs" (.prim "arr" [.int 1] [[.int]] [.cls 20 [[.int]]])),
       (1, return .assign "ys" (.prim "arr" [.nil] [[.int, .nil]] [.cls 20 [[.int, .nil]]])),
       (1, pure (.seq (.assign "xs" (.prim "arr" [] [] [.cls 20 [[.int]]]))
         (.assign "ys" (.var "xs" [.cls 20 [[.int]]])))),
       (1, pure (.seq (.assign "xs" (.prim "arr" [] [] [.cls 20 [[.int]]]))
         (.assign "k" (.prim "at" [.var "xs" [.cls 20 [[.int]]]] [[.cls 20 [[.int]]]] [.int])))),
       (1, pure (.assign "ys" (.prim "push" [.var "ys" [.cls 20 [[.int, .nil]], .nil]]
         [[.cls 20 [[.int, .nil]], .nil]] [.cls 20 [[.int, .nil]]]))),
       (1, return .assign "o" (.prim "h" [] [] [.cls 0 []])),
       (1, do return .prim "g" [← sub] [[.nil, .bool, .int, .str, .cls 0 []]] [.int, .nil]),
       (2, do return .and (← sub) (← sub)),
       (2, do return .or (← sub) (← sub)),
       (1, do return .not (← sub))]
/-- A test of a local, mostly. -/
partial def genTest (d : Nat) : Gen Expr := do
  let x ← genVar
  let t := (locals.find? (·.1 == x)).map (·.2) |>.getD []
  let r := Expr.var x t
  Gen.frequency (pure r)
    [(2, pure r), (2, pure (.isNil r)), (2, do return .isA r (← genAtom)), (2, pure (.eqNil r)),
     -- A test of the class alone (of `Object`, of a class that is none:
     -- rejected).
     (1, do return .isC r (← Gen.elements [0, 1, 2, 5, 6, 11, 15, 16, 20, 21, 22, 40] (by decide))),
     (1, pure (.neNil r)), (1, pure (.eqTrue r)), (1, pure (.eqFalse r)),
     (2, do return .not (← genTest d)), (1, do return .and (← genTest d) (← genTest d)),
     (1, do return .or (← genTest d) (← genTest d)), (1, genExpr d)]

/-- A body for `D#initialize(c: Int)`: assigning `@c`, `super` (with
fitting arguments or not), uses of the object, in any order; most orders
the checker rejects. -/
partial def genInit : Nat → Gen Expr
  | 0 => Gen.elements [.nil, .setField "c" (.var "c" [.int]), .superInit 1 [.var "c" [.int], .str "s"],
      .superInit 1 [.nil, .str "t"], .superInit 1 [.str "u"], .call .self "get" [] [], .self,
      .field "c" [.int], .field "a" [.int, .nil]] (by simp)
  | d + 1 => do
    let sub := genInit d
    Gen.frequency (pure .nil)
      [(4, genInit 0),
       (4, do return .seq (← sub) (← sub)),
       (2, do return .ite (.prim "b" [] [] [.bool]) (← sub) (← sub)),
       (1, do return .while (.prim "b" [] [] [.bool]) (← sub)),
       (1, do return .callBlk .self "each" [] [.int 1] ["k"] (← sub)),
       (1, pure (.raise (.str "boom"))),
       (1, do return .ret (← sub))]

/-- Uses of the boxes: boxes made and assigned to the box locals (of the
right argument or not), what they give assigned to the `Int` local, the
locals read, tests of them; most orders the checker rejects, and the
rest must not get stuck: a `Box[Str]` read as a `Box[Int]` would. -/
partial def genBox : Nat → Gen Expr
  | 0 => Gen.frequency (pure .nil)
      [(3, pure (.assign "bi" (.new 5 [[.int]] [.int 1]))), (3, pure (.assign "bi" (.new 5 [[.str]] [.str "s"]))),
       (1, pure (.assign "bs" (.new 5 [[.str]] [.str "s"]))), (1, pure (.assign "bi" (.var "bs" [.cls 5 [[.str]]]))),
       (2, pure (.assign "ib" (.new 6 [] [.int 2]))), (2, pure (.assign "bi" (.var "ib" [.cls 6 []]))),
       (3, pure (.assign "x" (.call (.var "bi" [.cls 5 [[.int]]]) "get" [] []))),
       (1, pure (.assign "x" (.call (.var "ib" [.cls 6 []]) "get" [] []))),
       -- `inc` on a `Box[Int]` and an `IntBox`; on a `Box[String]`
       -- (rejected: outside the method's bound).
       (1, pure (.assign "x" (.call (.var "bi" [.cls 5 [[.int]]]) "inc" [] []))),
       (3, pure (.seq (.assign "bi" (.new 5 [[.int]] [.int 1]))
         (.assign "x" (.call (.var "bi" [.cls 5 [[.int]]]) "inc" [] [])))),
       (2, pure (.ite (.isNil (.var "bi" [.cls 5 [[.int]], .nil])) .nil
         (.assign "x" (.call (.var "bi" [.cls 5 [[.int]]]) "inc" [] [])))),
       (2, pure (.seq (.assign "ib" (.new 6 [] [.int 2]))
         (.assign "x" (.call (.var "ib" [.cls 6 []]) "inc" [] [])))),
       (1, pure (.assign "x" (.call (.var "bs" [.cls 5 [[.str]]]) "inc" [] []))),
       (3, pure (.seq (.assign "bs" (.new 5 [[.str]] [.str "s"]))
         (.assign "x" (.call (.var "bs" [.cls 5 [[.str]]]) "inc" [] [])))),
       (1, pure (.assign "x" (.call (.var "bi" [.cls 5 [[.int]]]) "put" [] [.int 3]))),
       (1, pure (.call (.var "bs" [.cls 5 [[.str]]]) "put" [] [.str "q"])),
       (1, pure (.call (.var "bs" [.cls 5 [[.str]]]) "put" [] [.int 1])),
       (1, pure (.var "x" [.int, .nil])), (1, pure (.var "bi" [.cls 5 [[.int]], .nil])),
       -- A union call's table tested by the class alone (`genClassTest`).
       (2, genClassTest),
       -- Of an `Object`: an `A` if of class `A`; no meet with a generic
       -- class (rejected). Of an array or an `A`: the array is dropped.
       (1, pure (.seq (.assign "y" (.new 2 [] [.nil, .str "w"])) (.seq (.assign "o" (.var "y" [.cls 0 []]))
         (.ite (.isC (.var "o" [.cls 0 []]) 1) (.assign "y" (.var "o" [.cls 1 []])) .nil)))),
       -- (The union from a branch: an assignment of an array would
       -- narrow the local to it. An `IntOBox` of an `OBox[Int]`,
       -- a class without parameters below a covariant one.)
       (1, pure (.seq (.assign "y" (.new 2 [] [.nil, .str "w"]))
         (.seq (.ite (.prim "b" [] [] [.bool]) (.assign "ua" (.prim "arr" [] [] [.cls 20 [[.int, .str]]]))
             (.assign "ua" (.var "y" [.cls 1 []])))
           (.ite (.isC (.var "ua" [.cls 20 [[.int, .str]], .cls 1 [], .nil]) 1)
             (.assign "y" (.var "ua" [.cls 1 []])) (.var "ua" [.cls 20 [[.int, .str]]]))))),
       (1, pure (.seq (.assign "oi" (.new 11 [] [.int 4]))
         (.seq (.assign "oi" (.prim "h" [] [] [.cls 8 [[.int]], .nil]))
           (.ite (.isC (.var "oi" [.cls 8 [[.int]], .nil]) 11)
             (.assign "x" (.call (.var "oi" [.cls 11 []]) "get" [] [])) .nil)))),
       (1, pure (.assign "p" (.new 7 [[.int], [.str]] [.int 1, .str "a"]))),
       (1, pure (.assign "p" (.call (.call (.var "p" [.cls 7 [[.int], [.str]]]) "swap" [] []) "swap" [] []))),
       (1, pure (.assign "p" (.call (.var "p" [.cls 7 [[.int], [.str]]]) "swap" [] []))),
       (1, pure (.ite (.isA (.var "bi" [.cls 5 [[.int]], .nil]) (.cls 6 []))
         (.assign "x" (.call (.var "bi" [.cls 6 []]) "get" [] [])) .nil)),
       (1, pure (.ite (.isNil (.var "bi" [.cls 5 [[.int]], .nil])) .nil
         (.assign "x" (.call (.var "bi" [.cls 5 [[.int]]]) "get" [] [])))),
       -- Variance: an `OBox[Int]` read as an `OBox[Object]`; a `Cell[Int]`
       -- assigned where a `Cell[Object]` is (rejected unless the order is
       -- wrong), a `Str` set through it, the `Cell[Int]` read back.
       (2, pure (.assign "oi" (.new 8 [[.int]] [.int 1]))), (2, pure (.assign "oo" (.var "oi" [.cls 8 [[.int]], .nil]))),
       (1, pure (.assign "oo" (.new 8 [[.str]] [.str "o"]))),
       (2, pure (.ite (.isNil (.var "oi" [.cls 8 [[.int]], .nil])) .nil
         (.assign "x" (.call (.var "oi" [.cls 8 [[.int]]]) "get" [] [])))),
       (2, pure (.assign "ci" (.new 9 [[.int]] [.int 1]))),
       (2, pure (.ite (.isNil (.var "co" [.cls 9 [[.cls 0 []]], .nil])) .nil
         (.call (.var "co" [.cls 9 [[.cls 0 []]]]) "set" [] [.str "s"]))),
       (2, pure (.ite (.isNil (.var "ci" [.cls 9 [[.int]], .nil])) .nil
         (.assign "x" (.call (.var "ci" [.cls 9 [[.int]]]) "get" [] []))))]
  | d + 1 => do
    let sub := genBox d
    Gen.frequency (pure .nil)
      [(3, genBox 0),
       (6, do return .seq (← sub) (← sub)),
       (2, do return .ite (.prim "b" [] [] [.bool]) (← sub) (← sub)),
       (1, do return .while (.prim "b" [] [] [.bool]) (← sub)),
       (1, do return .ite (← genTest 1) (← sub) (← sub))]

end

/-- Steps of the variance scenario: boxes and cells made, seen through a
wider argument, written through it, read back at the narrow one. Only
a sound order of the arguments keeps a `Str` out of a `Cell[Int]`. -/
def varSteps : List Expr :=
  [.assign "ci" (.new 9 [[.int]] [.int 1]),
   .assign "co" (.var "ci" [.cls 9 [[.int]], .nil]),
   .ite (.isNil (.var "co" [.cls 9 [[.cls 0 []]], .nil])) .nil
     (.call (.var "co" [.cls 9 [[.cls 0 []]]]) "set" [] [.str "s"]),
   .ite (.isNil (.var "ci" [.cls 9 [[.int]], .nil])) .nil
     (.assign "x" (.call (.var "ci" [.cls 9 [[.int]]]) "get" [] [])),
   .assign "oi" (.new 8 [[.int]] [.int 1]),
   .assign "oo" (.var "oi" [.cls 8 [[.int]], .nil]),
   .assign "oi" (.var "oo" [.cls 8 [[.cls 0 []]], .nil]),
   .ite (.isNil (.var "oi" [.cls 8 [[.int]], .nil])) .nil
     (.assign "x" (.call (.var "oi" [.cls 8 [[.int]]]) "get" [] [])),
   -- Accepted writes and calls through wider views: a `Cell[Object]` set
   -- to a `Str`; an `OBox[Int]` or an `IntOBox` seen as an
   -- `OBox[Object]`, its `get` and `each` run there; a `Sink[Object]`
   -- seen as a `Sink[Int]`.
   .assign "co" (.new 9 [[.cls 0 []]] [.int 1]),
   .assign "oo" (.new 11 [] [.int 3]),
   .assign "oi" (.new 11 [] [.int 4]),
   .ite (.isNil (.var "oo" [.cls 8 [[.cls 0 []]], .nil])) .nil
     (.assign "o" (.call (.var "oo" [.cls 8 [[.cls 0 []]]]) "get" [] [])),
   .ite (.isNil (.var "oo" [.cls 8 [[.cls 0 []]], .nil])) .nil
     (.callBlk (.var "oo" [.cls 8 [[.cls 0 []]]]) "each" [] [] ["o"] .nil),
   .ite (.isNil (.var "oi" [.cls 8 [[.int]], .nil])) .nil
     (.callBlk (.var "oi" [.cls 8 [[.int]]]) "each" [] [] ["k"] (.assign "x" (.var "k" [.int]))),
   .assign "si" (.new 10 [[.cls 0 []]] []),
   .ite (.isNil (.var "si" [.cls 10 [[.int]], .nil])) .nil
     (.call (.var "si" [.cls 10 [[.int]]]) "put" [] [.int 1]),
   -- Bounds: an `AHold[B]` (B < A) and its `ag`; an `AHold[E]` (E is no
   -- `A`) made, which the bound check rejects, and its `ag`.
   .assign "ah" (.new 12 [[.cls 2 []]] [.new 2 [] [.nil, .str "w"]]),
   .ite (.isNil (.var "ah" [.cls 12 [[.cls 2 []]], .nil])) .nil
     (.assign "x" (.call (.var "ah" [.cls 12 [[.cls 2 []]]]) "ag" [] [])),
   .assign "ae" (.new 12 [[.cls 3 []]] [.new 3 [] []]),
   .ite (.isNil (.var "ae" [.cls 12 [[.cls 3 []]], .nil])) .nil
     (.assign "x" (.call (.var "ae" [.cls 12 [[.cls 3 []]]]) "ag" [] [])),
   -- `data`: `== nil` narrows a DPt (final), not a DEq (its own `==`).
   .assign "dp" (.new 13 [] [.int 2]),
   .ite (.eqNil (.var "dp" [.cls 13 [], .nil])) (.var "dp" [.nil])
     (.assign "x" (.call (.var "dp" [.cls 13 []]) "n" [] [])),
   .assign "de" (.new 14 [] []),
   .ite (.eqNil (.var "de" [.cls 14 [], .nil])) (.var "de" [.nil]) .nil,
   -- `case/in` on an enum, as the translator writes it: covering both
   -- variants (the rest `absurd`), or one only (rejected), or with a
   -- capture.
   .assign "sh" (.new 16 [] [.int 3]),
   .assign "sh" (.new 17 [] []),
   -- An `Sh` from a built-in call: of the enum's type, not narrowed; then
   -- a `case` covering one variant (rejected) or both.
   .assign "sh" (.prim "sh" [] [] [.cls 15 []]),
   .seq (.assign "sh" (.new 17 [] [])) (.seq (.assign "sh" (.prim "sh" [] [] [.cls 15 []]))
     (.ite (.isA (.var "sh" [.cls 15 []]) (.cls 16 [])) (.assign "x" .nil) .absurd)),
   .seq (.assign "sh" (.new 17 [] [])) (.seq (.assign "sh" (.prim "sh" [] [] [.cls 15 []]))
     (.ite (.isA (.var "sh" [.cls 15 []]) (.cls 16 [])) (.assign "x" .nil)
       (.ite (.isA (.var "sh" [.cls 15 []]) (.cls 17 [])) (.assign "x" (.int 1)) .absurd))),
   .ite (.isA (.var "sh" [.cls 15 []]) (.cls 16 [])) (.assign "x" .nil)
     (.ite (.isA (.var "sh" [.cls 15 []]) (.cls 17 [])) (.assign "x" (.int 0)) .absurd),
   .ite (.isA (.var "sh" [.cls 15 []]) (.cls 16 [])) (.assign "x" .nil) .absurd,
   .ite (.isA (.var "sh" [.cls 15 []]) (.cls 16 []))
     (.seq (.assign "cc" (.var "sh" [.cls 16 []])) (.assign "x" (.call (.var "cc" [.cls 16 []]) "r" [] [])))
     (.ite (.isA (.var "sh" [.cls 15 []]) (.cls 17 [])) .nil .absurd),
   -- Tests the run time decides on an array's elements (design §24): an
   -- `Arr[Int | Str] | A | nil` holding an array (known by any type below
   -- the declared one: the oracle's choice) or an `A`, tested against
   -- `Arr[Int]` and `Tup2[Int, Int]`. Where it is true the value is read
   -- as the target (accepted), or as an `A` (rejected: an array of `Int`s
   -- gets there); where it is false as what it was but `nil` (accepted),
   -- or as an `A` (rejected).
   .assign "ua" (.prim "arr" [] [] [.cls 20 [[.int, .str]]]),
   .assign "ua" (.new 1 [] [.nil, .str "s"]),
   .seq (.assign "ua" (.prim "arr" [] [] [.cls 20 [[.int, .str]]]))
     (.ite (.isA (.var "ua" [.cls 20 [[.int, .str]], .cls 1 [], .nil]) (.cls 20 [[.int]]))
       (.assign "xs" (.var "ua" [.cls 20 [[.int]]])) .nil),
   .seq (.assign "ua" (.prim "arr" [] [] [.cls 20 [[.int, .str]]]))
     (.ite (.isA (.var "ua" [.cls 20 [[.int, .str]], .cls 1 [], .nil]) (.cls 20 [[.int]]))
       (.assign "y" (.var "ua" [.cls 1 []])) .nil),
   .seq (.assign "ua" (.prim "arr" [] [] [.cls 20 [[.int, .str]]]))
     (.ite (.isA (.var "ua" [.cls 20 [[.int, .str]], .cls 1 [], .nil]) (.cls 21 [[.int], [.int]]))
       (.assign "xs" (.var "ua" [.cls 21 [[.int], [.int]]])) .nil),
   .seq (.assign "ua" (.prim "arr" [] [] [.cls 20 [[.int, .str]]]))
     (.ite (.isA (.var "ua" [.cls 20 [[.int, .str]], .cls 1 [], .nil]) (.cls 21 [[.int], [.int]]))
       (.assign "y" (.var "ua" [.cls 1 []])) .nil),
   -- (A target that only overlaps the member, `Arr[Int | Float]`: an
   -- array of `Int`s is both, quarz#1372.)
   .seq (.assign "ua" (.prim "arr" [] [] [.cls 20 [[.int, .str]]]))
     (.ite (.isA (.var "ua" [.cls 20 [[.int, .str]], .cls 1 [], .nil]) (.cls 20 [[.int, .float]]))
       (.seq (.var "ua" [.cls 20 [[.int, .float]]]) .nil) .nil),
   .seq (.assign "ua" (.prim "arr" [] [] [.cls 20 [[.int, .str]]]))
     (.ite (.isA (.var "ua" [.cls 20 [[.int, .str]], .cls 1 [], .nil]) (.cls 20 [[.int, .float]]))
       (.assign "y" (.var "ua" [.cls 1 []])) .nil),
   .ite (.isNil (.var "ua" [.cls 20 [[.int, .str]], .cls 1 [], .nil])) .nil
     (.ite (.isA (.var "ua" [.cls 20 [[.int, .str]], .cls 1 []]) (.cls 20 [[.int]])) .nil
       (.seq (.var "ua" [.cls 20 [[.int, .str]], .cls 1 []]) .nil)),
   .ite (.isNil (.var "ua" [.cls 20 [[.int, .str]], .cls 1 [], .nil])) .nil
     (.ite (.isA (.var "ua" [.cls 20 [[.int, .str]], .cls 1 []]) (.cls 20 [[.int]])) .nil
       (.assign "y" (.var "ua" [.cls 1 []])))]

/-- Steps calling the methods with type parameters of their own, each
right in any order. -/
def tpSteps : List Expr :=
  let bi : Expr := .var "bi" [.cls 5 [[.int]]]
  let nb (e : Expr) : Expr := .ite (.isNil (.var "bi" [.cls 5 [[.int]], .nil])) .nil e
  [.assign "bi" (.new 5 [[.int]] [.int 1]),
   nb (.assign "x" (.call bi "idt" [[.int]] [.int 3])),
   nb (.assign "x" (.call bi "idt" [[.int, .nil]] [.nil])),
   nb (.assign "o" (.call bi "idt" [[.cls 5 [[.int]]]] [bi])),
   nb (.assign "p" (.call bi "pairw" [[.str]] [.str "s"])),
   .ite (.isNil (.var "p" [.cls 7 [[.int], [.str]], .nil])) .nil
     (.assign "o" (.call (.var "p" [.cls 7 [[.int], [.str]]]) "swap" [] [])),
   nb (.assign "oi" (.callBlk bi "mapb" [[.int]] [] ["k"] (.var "k" [.int]))),
   nb (.assign "oo" (.callBlk bi "mapb" [[.cls 0 []]] [] ["k"] (.str "s"))),
   .ite (.isNil (.var "oi" [.cls 8 [[.int]], .nil])) .nil
     (.assign "x" (.call (.var "oi" [.cls 8 [[.int]]]) "get" [] [])),
   .assign "y" (.new 2 [] [.nil, .str "w"]),
   .assign "y" (.new 1 [] [.int 2, .str "w"]),
   .ite (.isNil (.var "y" [.cls 1 [], .nil])) .nil
     (.assign "x" (.call (.var "y" [.cls 1 []]) "aget" [[.cls 2 []]] [.new 2 [] [.int 1, .str "v"]])),
   .ite (.isNil (.var "y" [.cls 1 [], .nil])) .nil
     (.assign "x" (.call (.var "y" [.cls 1 []]) "aget" [[.cls 1 []]] [.var "y" [.cls 1 []]])),
   -- Through subclasses with another number of class parameters
   -- (`IntBox < Box[Int]`, `SBox[T] < Box[T]`).
   .assign "x" (.call (.new 6 [] [.int 1]) "idt" [[.int]] [.int 2]),
   .assign "p" (.call (.new 6 [] [.int 1]) "pairw" [[.str]] [.str "s"]),
   .assign "o" (.call (.new 22 [[.str]] [.str "s"]) "pairw" [[.int]] [.int 1]),
   .assign "oi" (.callBlk (.new 22 [[.str]] [.str "s"]) "mapb" [[.int]] [] ["o"] (.int 2)),
   -- A lambda made in a generic method, run after it returned.
   .ite (.isNil (.var "e" [.cls 3 [], .nil])) .nil
     (.seq (.assign "pf" (.call (.var "e" [.cls 3 []]) "mkl" [[.nil]] [.nil]))
       (.assign "x" (.callProc (.var "pf" [.cls 18 [[.nil]]]) []))),
   -- Bounds for the class's parameter and a parameter of its own.
   .ite (.isNil (.var "p" [.cls 7 [[.int], [.str]], .nil])) .nil
     (.assign "x" (.call (.var "p" [.cls 7 [[.int], [.str]]]) "bsum" [[.cls 2 []]] [.new 2 [] [.nil, .str "w"]])),
   .assign "e" (.new 3 [] []),
   .ite (.isNil (.var "e" [.cls 3 [], .nil])) .nil
     (.assign "o" (.call (.var "e" [.cls 3 []]) "deep" [[.int]] [.int 1, .int 1, .int 1])),
   .ite (.isNil (.var "e" [.cls 3 [], .nil])) .nil
     (.assign "o" (.call (.var "e" [.cls 3 []]) "deep" [[.cls 3 []]] [.var "e" [.cls 3 []], .int 1, .nil]))]

/-- What those steps read, assigned (a local is read once assigned). -/
def tpPre (use : Expr) : Expr :=
  .seq (.assign "bi" (.new 5 [[.int]] [.int 1])) (.seq (.assign "y" (.new 2 [] [.nil, .str "w"]))
    (.seq (.assign "e" (.new 3 [] [])) (.seq (.assign "p" .nil) (.seq (.assign "oi" .nil) use))))

/-- A call of one of them with a random type argument and a random
argument (most are refused; one accepted must run). -/
def genTpCall : Gen Expr := do
  let t ← genTy
  let a ← genExpr 2
  let bi : Expr := .var "bi" [.cls 5 [[.int]]]
  let e : Expr := .var "e" [.cls 3 []]
  Gen.elements
    [.assign "o" (.call bi "idt" [t] [a]),
     .assign "o" (.call bi "pairw" [t] [a]),
     .assign "o" (.callBlk bi "mapb" [t] [] ["k"] a),
     .assign "x" (.call (.new 2 [] [.nil, .str "w"]) "aget" [t] [a]),
     .assign "o" (.call e "deep" [t] [a, .int 1, .nil]),
     .assign "o" (.call e "mkl" [t] [a])] (by simp)

/-- `n` of those steps, in a random order; one sequence in three ends
with a call with a random type argument. -/
def genTpSeq : Nat → Gen Expr
  | 0 => do
    if (← Gen.choose Nat 0 2 (by omega)).val == 0 then genTpCall else pure .nil
  | n + 1 => do return .seq (← Gen.elements tpSteps (by simp [tpSteps])) (← genTpSeq n)

/-- `n` steps of the variance scenario, in a random order. -/
def genVarSeq : Nat → Gen Expr
  | 0 => pure .nil
  | n + 1 => do return .seq (← Gen.elements varSteps (by simp [varSteps])) (← genVarSeq n)

/-- Built-in methods answering at random (seeded by the fuel left): a
value of one of the type's atoms, an existing object for a class (an
exception if there is none). -/
def oracle : Oracle where
  val := fun n s t =>
  match t[n % (t.length + 1)]? with
  | some .nil => some .nil
  -- (Not `n`'s own parity: a type of one atom is answered at even `n`
  -- only, and `b` would never be false.)
  | some .bool => some (.bool (n / 2 % 2 == 0))
  | some .int => some (.int n)
  | some .str => some (.str "o")
  | some .float => some (.flt "1.5")
  -- `Object` holds every value.
  | some (.cls 0 []) => some (match n % 6 with
    | 0 => .nil
    | 1 => .bool false
    | 2 => .int 3
    | 3 => .str "p"
    | 4 => .flt "2.5"
    | _ => .obj 0)
  | some (.cls k as) =>
    (s.objs.zipIdx.find? fun (_, l) => s.hasType classes (.obj l) [.cls k as]).map fun (_, l) => .obj l
  -- A type parameter: no value here.
  | some (.param _) => none
  | none => none
  -- A built-in call of an array type makes one, known by a type below
  -- it: an empty one's, its first element type's alone, a pair's of that,
  -- or the type asked for; one of a tuple's, a tuple.
  fresh := fun n _ t =>
    match t with
    | [.cls 20 [e]] => some (match n % 4 with
      | 0 => (20, [[]])
      | 1 => (20, [e.take 1])
      | 2 => if e.isEmpty then (20, [e]) else (21, [e.take 1, e.take 1])
      | _ => (20, [e]))
    | [.cls 21 ts] => some (21, ts)
    | _ => none

def program (body : Expr) (init : Expr := .seq (.setField "c" (.var "c" [.int])) (.superInit 1 [.nil, .str "d"])) :
    Program :=
  ⟨classes, methods ++ [⟨4, "initialize", [("c", [.int])], [.nil], none, [("c", [.int]), ("k", [.int])], init, none, []⟩,
    ⟨4, "get", [], [.int], none, [], .field "c" [.int], none, []⟩],
    ⟨0, "<main>", [], [.nil, .bool, .int, .str, .cls 0 []], none, locals, body, none, []⟩, [], [20, 21]⟩

/-! Methods with type parameters of their own (design §27): the shapes
accepted, with what they give, and the ones refused. -/
section OwnParams
private def bi : Expr := .var "bi" [.cls 5 [[.int]]]
private def tp (use : Expr) (extra : List Method := []) : Program :=
  let P := program (tpPre use)
  { P with methods := P.methods ++ extra }
private def y : Expr := .var "y" [.cls 2 []]
-- Every step of the scenario alone.
#guard tpSteps.all fun st => (tp st).check
-- `idt[Int](3)` is 3; `pairw[Str]` a `Pair[Int, Str]`; `mapb[Int]` an
-- `OBox[Int]` of what the block gives.
#guard (tp (.assign "k" (.call bi "idt" [[.int]] [.int 3]))).check
#guard match run (tp (.assign "k" (.call bi "idt" [[.int]] [.int 3]))) oracle 100 with
  | .ok (.int 3) _ => true | _ => false
#guard (tp (.assign "p" (.call bi "pairw" [[.str]] [.str "s"]))).check
#guard (tp (.seq (.assign "oi" (.callBlk bi "mapb" [[.int]] [] ["k"] (.int 9)))
  (.assign "k" (.call (.var "oi" [.cls 8 [[.int]]]) "get" [] [])))).check
#guard match run (tp (.seq (.assign "oi" (.callBlk bi "mapb" [[.int]] [] ["k"] (.int 9)))
  (.assign "k" (.call (.var "oi" [.cls 8 [[.int]]]) "get" [] [])))) oracle 100 with
  | .ok (.int 9) _ => true | _ => false
-- The override runs, whatever the bound the call was checked with.
#guard match run (tp (.assign "x" (.call (.var "y" [.cls 1 []]) "aget" [[.cls 2 []]] [y]))) oracle 100 with
  | .ok (.int 5) _ => true | _ => false
-- Through a subclass with no class parameter; a lambda of the method's
-- parameter run after the call; bounds of both kinds, and each refused
-- alone.
#guard match run (tp (.assign "k" (.call (.new 6 [] [.int 1]) "idt" [[.int]] [.int 2]))) oracle 100 with
  | .ok (.int 2) _ => true | _ => false
#guard match run (tp (.callProc (.call (.var "e" [.cls 3 []]) "mkl" [[.int]] [.int 7]) [])) oracle 100 with
  | .ok (.int 7) _ => true | _ => false
-- (A `() -> Int` is not the `() -> Nil` that `pf` holds.)
#guard !(tp (.assign "pf" (.call (.var "e" [.cls 3 []]) "mkl" [[.int]] [.int 7]))).check
#guard (tp (.seq (.assign "p" (.new 7 [[.int], [.str]] [.int 1, .str "a"]))
  (.assign "x" (.call (.var "p" [.cls 7 [[.int], [.str]]]) "bsum" [[.cls 2 []]] [.new 2 [] [.nil, .str "w"]])))).check
#guard !(tp (.seq (.assign "p" (.new 7 [[.int], [.str]] [.int 1, .str "a"]))
  (.assign "x" (.call (.var "p" [.cls 7 [[.int], [.str]]]) "bsum" [[.cls 3 []]] [.new 3 [] []])))).check
#guard !(tp (.call (.new 7 [[.str], [.str]] [.str "b", .str "a"]) "bsum" [[.cls 2 []]] [.new 2 [] [.nil, .str "w"]])).check
-- The call of itself at another type each time: accepted, and two
-- calls deep it gives an `OBox[OBox[Int]]`; never stuck at any fuel.
#guard (tp (.call (.var "e" [.cls 3 []]) "deep" [[.int]] [.int 1, .int 1, .int 1])).check
#guard match run (tp (.call (.var "e" [.cls 3 []]) "deep" [[.int]] [.int 1, .int 1, .int 1])) oracle 100 with
  | .ok (.obj l) s => s.hasType classes (.obj l) [.cls 8 [[.cls 8 [[.int]]]]]
      && !s.hasType classes (.obj l) [.cls 8 [[.int]]]
  | _ => false
#guard (List.range 40).all fun fuel =>
  match run (tp (.call (.var "e" [.cls 3 []]) "deep" [[.int]] [.int 1, .int 1, .int 1])) oracle fuel with
  | .stuck => false | _ => true
-- Another number of type arguments; one to a method that takes none.
#guard !(tp (.call bi "idt" [] [.int 3])).check
#guard !(tp (.call bi "idt" [[.int], [.int]] [.int 3])).check
#guard !(tp (.call bi "get" [[.int]] [])).check
-- A type argument out of its bound (also below a bound the override
-- widens: the call is checked against the method the receiver's type has).
#guard !(tp (.call (.var "y" [.cls 1 []]) "aget" [[.cls 3 []]] [.new 3 [] []])).check
#guard !(tp (.call (.var "y" [.cls 1 []]) "aget" [[.int]] [.int 1])).check
#guard (tp (.call y "aget" [[.int]] [.int 1])).check
-- An argument, a result, not of the type argument's type.
#guard !(tp (.call bi "idt" [[.int]] [.str "s"])).check
#guard !(tp (.assign "k" (.call bi "idt" [[.int, .nil]] [.nil]))).check
#guard !(tp (.assign "p" (.call bi "pairw" [[.int]] [.int 1]))).check
#guard !(tp (.assign "oi" (.callBlk bi "mapb" [[.int]] [] ["k"] (.str "s")))).check
-- A type argument naming a parameter where there is none.
#guard !(tp (.call bi "idt" [[.param 0]] [.int 3])).check
-- (That alone: nothing else of the call reads the type argument.)
#guard !(tp (.callBlk bi "mapb" [[.param 0]] [] ["k"] (.prim "ab" [] [] []))).check
#guard (tp (.callBlk bi "mapb" [[.int]] [] ["k"] (.prim "ab" [] [] []))).check
-- A body using its parameter as a concrete type, either way.
#guard !(tp .nil [⟨5, "bad", [("x", [.param 1])], [.int], none, [("x", [.param 1])], .var "x" [.param 1], none,
  [[.cls 0 []]]⟩]).check
#guard !(tp .nil [⟨5, "bad", [("x", [.param 1])], [.int], none, [("x", [.param 1])], .var "x" [.int], none,
  [[.cls 0 []]]⟩]).check
#guard !(tp .nil [⟨5, "bad", [("x", [.cls 0 []])], [.param 1], none, [("x", [.cls 0 []])], .var "x" [.cls 0 []], none,
  [[.cls 0 []]]⟩]).check
#guard !(tp .nil [⟨5, "bad", [("x", [.param 1])], [.param 0], none, [("x", [.param 1])], .var "x" [.param 1], none,
  [[.cls 0 []]]⟩]).check
-- (The same body with the right result type.)
#guard (tp .nil [⟨5, "good", [("x", [.param 1])], [.param 1], none, [("x", [.param 1])], .var "x" [.param 1], none,
  [[.cls 0 []]]⟩]).check
-- A body passing its `U <: A` where a `B` is wanted: as a type argument
-- bounded by `B`, as an argument typed by one.
private def bget : Method :=
  ⟨1, "bget", [("x", [.param 0])], [.int], none, [("x", [.param 0])], .int 1, none, [[.cls 2 []]]⟩
#guard !(tp .nil [bget, ⟨1, "bad", [("x", [.param 0])], [.int], none, [("x", [.param 0])],
  .call .self "bget" [[.param 0]] [.var "x" [.param 0]], none, [[.cls 1 []]]⟩]).check
#guard !(tp .nil [bget, ⟨1, "bad", [("x", [.param 0])], [.int], none, [("x", [.param 0])],
  .call .self "bget" [[.cls 2 []]] [.var "x" [.param 0]], none, [[.cls 1 []]]⟩]).check
#guard (tp .nil [bget, ⟨1, "good", [("x", [.param 0])], [.int], none, [("x", [.param 0])],
  .call .self "bget" [[.param 0]] [.var "x" [.param 0]], none, [[.cls 2 []]]⟩]).check
-- An override with a narrower bound, with another number of parameters,
-- with none.
private def wide : Method :=
  ⟨1, "wide", [("x", [.param 0])], [.int], none, [("x", [.param 0])], .int 1, none, [[.cls 0 []]]⟩
#guard (tp .nil [wide, { wide with owner := 2 }]).check
#guard !(tp .nil [wide, { wide with owner := 2, tparams := [[.cls 1 []]] }]).check
#guard !(tp .nil [wide, { wide with owner := 2, tparams := [[.cls 0 []], [.cls 0 []]] }]).check
#guard !(tp .nil [wide, ⟨2, "wide", [("x", [.cls 0 []])], [.int], none, [("x", [.cls 0 []])], .int 1, none, []⟩]).check
-- A signature, a local, a block naming a parameter past the class's and
-- the method's own (`Box[T]#m[U]`: 0 and 1).
#guard !(tp .nil [⟨5, "bad", [("x", [.param 2])], [.cls 0 []], none, [("x", [.param 2])], .var "x" [.param 2], none,
  [[.cls 0 []]]⟩]).check
#guard !(tp .nil [⟨5, "bad", [], [.param 2, .nil], none, [], .nil, none, [[.cls 0 []]]⟩]).check
#guard !(tp .nil [⟨5, "bad", [], [.nil], none, [("t", [.cls 8 [[.param 2]]])], .nil, none, [[.cls 0 []]]⟩]).check
#guard !(tp .nil [⟨5, "bad", [], [.nil], some ⟨[[.param 2]], [.cls 0 []]⟩, [], .nil, none, [[.cls 0 []]]⟩]).check
#guard !(tp .nil [⟨5, "bad", [], [.nil], some ⟨[], [.param 2]⟩, [], .nil, none, [[.cls 0 []]]⟩]).check
#guard !(tp .nil [⟨5, "bad", [("x", [.param 1])], [.nil], none, [("x", [.param 1])], .nil, none, []⟩]).check
-- In a body: a lambda's parameter, result and local; a built-in call's
-- result and parameter; and in the bounds for the class's parameter.
#guard !(tp .nil [⟨5, "bad", [], [.nil], none, [], .seq (.lambda [("q", [.param 5])] [] [.nil] .nil) .nil, none, []⟩]).check
#guard !(tp .nil [⟨5, "bad", [], [.nil], none, [], .seq (.lambda [] [] [.param 5, .nil] .nil) .nil, none, []⟩]).check
#guard !(tp .nil [⟨5, "bad", [], [.nil], none, [], .seq (.lambda [] [("q", [.param 5, .nil])] [.nil] .nil) .nil, none, []⟩]).check
#guard !(tp .nil [⟨5, "bad", [], [.nil], none, [], .seq (.prim "mk" [] [] [.param 5]) .nil, none, []⟩]).check
#guard !(tp .nil [⟨5, "bad", [], [.nil], none, [], .seq (.prim "mk" [.nil] [[.param 5, .nil]] [.nil]) .nil, none, []⟩]).check
#guard !(tp .nil [⟨5, "bad2", [], [.nil], none, [], .nil, some [[.param 5]], []⟩]).check
-- A field's default: every type written in it, by its class's parameters.
private def withDefault (e : Expr) : Program :=
  let P := tp .nil
  { P with
    classes := P.classes.zipIdx.map fun (c, i) =>
      if i == 5 then { c with fields := c.fields ++ [⟨"dflt", [.nil], true, some 0⟩] } else c
    defaults := [e] }
#guard (withDefault (.seq (.prim "mk" [] [] [.param 0, .nil]) .nil)).check
#guard !(withDefault (.seq (.prim "mk" [] [] [.param 5, .nil]) .nil)).check
#guard (tp .nil [⟨5, "good2", [], [.nil], none, [],
  .seq (.lambda [("q", [.param 0])] [] [.nil] .nil) (.seq (.prim "mk" [] [] [.param 0, .nil]) .nil), none, []⟩]).check
#guard (tp .nil [⟨5, "good", [("x", [.param 1])], [.param 1, .nil], some ⟨[[.param 1]], [.param 1]⟩,
  [("x", [.param 1]), ("t", [.cls 8 [[.param 1]]])], .nil, none, [[.cls 0 []]]⟩]).check
-- A bound naming a parameter; `initialize`, `==` with parameters of
-- their own.
#guard !(tp .nil [⟨5, "bad", [("x", [.param 1])], [.int], none, [("x", [.param 1])], .int 1, none, [[.param 0]]⟩]).check
#guard !(tp .nil [⟨3, "initialize", [], [.nil], none, [], .nil, none, [[.cls 0 []]]⟩]).check
#guard !(tp .nil [⟨2, "==", [("o", [.nil, .bool, .cls 0 []])], [.bool], none, [("o", [.nil, .bool, .cls 0 []])],
  .tru, none, [[.cls 0 []]]⟩]).check
end OwnParams

/-! The shapes of the test of the class alone above, each with the
verdict it must get (the random run says only that none gets stuck): an
`SBox[Str]` held in an `SBox[Int] | Box[Str] | nil`. -/
section ClassTest
private def ubT : Ty := [.cls 22 [[.int]], .cls 5 [[.str]], .nil]
private def ubMeet : Ty := [.cls 22 [[.int]], .cls 22 [[.str]]]
-- (Read as a `Box[Str]` on the way: an assignment narrows a local to the
-- value's type, and the test must see the union's member.)
private def ubProg (use : Expr) : Program :=
  program (.seq (.assign "bs" (.new 22 [[.str]] [.str "s"]))
    (.seq (.ite (.prim "b" [] [] [.bool]) (.assign "ub" (.var "bs" [.cls 5 [[.str]]]))
      (.assign "ub" (.new 22 [[.int]] [.int 1]))) use))
-- `one` suits every `SBox`: accepted, and it runs.
#guard (ubProg (.ite (.isC (.var "ub" ubT) 22) (.assign "k" (.call (.var "ub" ubMeet) "one" [] [])) .nil)).check
#guard match run (ubProg (.ite (.isC (.var "ub" ubT) 22) (.assign "k" (.call (.var "ub" ubMeet) "one" [] [])) .nil))
    oracle 100 with
  | .ok (.int 1) _ => true | _ => false
-- (The union is what the test sees: its narrowing to `SBox[Int]` alone
-- by an assignment would make the read below right.)
#guard (program (.seq (.assign "ub" (.new 22 [[.int]] [.int 1])) (.ite (.isC (.var "ub" ubT) 22)
  (.assign "k" (.call (.var "ub" [.cls 22 [[.int]]]) "sget" [] [])) .nil))).check
-- `sget` gives an `Int | Str`: not where an `Int` is wanted.
#guard !(ubProg (.ite (.isC (.var "ub" ubT) 22) (.assign "k" (.call (.var "ub" ubMeet) "sget" [] [])) .nil)).check
#guard (ubProg (.ite (.isC (.var "ub" ubT) 22) (.assign "o" (.call (.var "ub" ubMeet) "sget" [] [])) .nil)).check
-- The read as an `SBox[Int]` alone (what the test of `SBox[Int]` would
-- have claimed): rejected, whichever method is called.
#guard !(ubProg (.ite (.isC (.var "ub" ubT) 22)
  (.assign "k" (.call (.var "ub" [.cls 22 [[.int]]]) "sget" [] [])) .nil)).check
#guard !(ubProg (.ite (.isC (.var "ub" ubT) 22)
  (.assign "k" (.call (.var "ub" [.cls 22 [[.int]]]) "one" [] [])) .nil)).check
-- The false side: a `Box[Str]` or `nil`, not `nil` alone.
#guard (ubProg (.ite (.isC (.var "ub" ubT) 22) .nil (.ite (.isNil (.var "ub" [.cls 5 [[.str]], .nil])) .nil
  (.assign "bs" (.var "ub" [.cls 5 [[.str]]]))))).check
#guard !(ubProg (.ite (.isC (.var "ub" ubT) 22) .nil (.assign "x" (.var "ub" [.nil])))).check
-- The superclass's test: both members pass, `nil` is left.
#guard (ubProg (.ite (.isC (.var "ub" ubT) 5)
  (.assign "o" (.call (.var "ub" [.cls 22 [[.int]], .cls 5 [[.str]]]) "get" [] []))
  (.assign "x" (.var "ub" [.nil])))).check
#guard !(ubProg (.ite (.isC (.var "ub" ubT) 5)
  (.assign "k" (.call (.var "ub" [.cls 22 [[.int]], .cls 5 [[.str]]]) "get" [] [])) .nil)).check
-- An unrelated class: the true side is dead.
#guard (ubProg (.ite (.isC (.var "ub" ubT) 1) .absurd .nil)).check
-- `Object`, a class that is none, a generic class from `Object`: no test.
#guard !(ubProg (.isC (.var "ub" ubT) 0)).check
#guard !(ubProg (.isC (.var "ub" ubT) 40)).check
#guard !(ubProg (.seq (.assign "bi" (.new 5 [[.int]] [.int 1])) (.seq (.assign "o" (.var "bi" [.cls 0 []]))
  (.isC (.var "o" [.cls 0 []]) 5)))).check
#guard (ubProg (.seq (.assign "y" (.new 2 [] [.nil, .str "w"])) (.seq (.assign "o" (.var "y" [.cls 0 []]))
  (.ite (.isC (.var "o" [.cls 0 []]) 1) (.assign "y" (.var "o" [.cls 1 []])) .nil)))).check
-- An array or an `A`, tested against `A`: the array is dropped (the true
-- side read as an `A`), and left on the false side.
#guard (ubProg (.seq (.assign "ua" (.prim "h" [] [] [.cls 20 [[.int, .str]], .cls 1 [], .nil]))
  (.ite (.isC (.var "ua" [.cls 20 [[.int, .str]], .cls 1 [], .nil]) 1)
    (.assign "y" (.var "ua" [.cls 1 []])) (.var "ua" [.cls 20 [[.int, .str]], .nil])))).check
#guard !(ubProg (.seq (.assign "ua" (.prim "h" [] [] [.cls 20 [[.int, .str]], .cls 1 [], .nil]))
  (.ite (.isC (.var "ua" [.cls 20 [[.int, .str]], .cls 1 [], .nil]) 1) .absurd .nil))).check
#guard !(ubProg (.seq (.assign "ua" (.prim "h" [] [] [.cls 20 [[.int, .str]], .cls 1 [], .nil]))
  (.ite (.isC (.var "ua" [.cls 20 [[.int, .str]], .cls 1 [], .nil]) 1) .nil
    (.assign "x" (.var "ua" [.nil]))))).check
-- A class without parameters below a covariant one (`IntOBox <
-- OBox[Int]`): itself.
#guard (ubProg (.seq (.assign "oi" (.prim "h" [] [] [.cls 8 [[.int]], .nil]))
  (.ite (.isC (.var "oi" [.cls 8 [[.int]], .nil]) 11)
    (.assign "x" (.call (.var "oi" [.cls 11 []]) "get" [] [])) .nil))).check

/-! `meetAtom` on a table of its own: `C[T, U]`; `D[T] < C[T, T]`;
`F[X, Y] < C[Y, X]`; `H[T, U] < C[T, Int]`; `I < C[Int, Str]`;
`K[T] < C[T?, T]`; `O[out T]`; `M[T] < O[T]`; `N < O[Int]`. -/
private def mt : ClassTable :=
  [⟨"Object", none, [], [], [], [], .cls⟩,
   ⟨"C", some 0, [], [.inv, .inv], [], [], .cls⟩,
   ⟨"D", some 1, [], [.inv], [[.param 0], [.param 0]], [], .cls⟩,
   ⟨"F", some 1, [], [.inv, .inv], [[.param 1], [.param 0]], [], .cls⟩,
   ⟨"H", some 1, [], [.inv, .inv], [[.param 0], [.int]], [], .cls⟩,
   ⟨"I", some 1, [], [], [[.int], [.str]], [], .cls⟩,
   ⟨"K", some 1, [], [.inv], [[.param 0, .nil], [.param 0]], [], .cls⟩,
   ⟨"O", some 0, [], [.co], [], [], .cls⟩,
   ⟨"M", some 7, [], [.inv], [[.param 0]], [], .cls⟩,
   ⟨"N", some 7, [], [], [[.int]], [], .cls⟩]
-- The first argument that is the parameter as it is; a permutation.
#guard meetAtom mt 2 (.cls 1 [[.int], [.str]]) == some [.cls 2 [[.int]]]
#guard meetAtom mt 3 (.cls 1 [[.int], [.str]]) == some [.cls 3 [[.str], [.int]]]
#guard meetAtom mt 6 (.cls 1 [[.int, .nil], [.str]]) == some [.cls 6 [[.str]]]
-- A parameter the class above does not get: no meet.
#guard meetAtom mt 4 (.cls 1 [[.int], [.int]]) == none
-- No parameters: the class itself, whatever the arguments above (also
-- below a covariant class).
#guard meetAtom mt 5 (.cls 1 [[.str], [.str]]) == some [.cls 5 []]
#guard meetAtom mt 9 (.cls 7 [[.cls 0 []]]) == some [.cls 9 []]
-- With parameters below a covariant class: no meet.
#guard meetAtom mt 8 (.cls 7 [[.int]]) == none
-- From `Object`: a class without parameters only. A class below the
-- tested one is kept; an unrelated one, a value class's, dropped; a
-- type parameter has none.
#guard meetAtom mt 5 (.cls 0 []) == some [.cls 5 []]
#guard meetAtom mt 2 (.cls 0 []) == none
#guard meetAtom mt 1 (.cls 2 [[.int]]) == some [.cls 2 [[.int]]]
#guard meetAtom mt 7 (.cls 2 [[.int]]) == some []
#guard meetAtom mt 2 .int == some []
#guard meetAtom mt 2 (.param 0) == none
end ClassTest

end QuarzCore.Fuzz
