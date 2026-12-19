/-
The differential test (design §5): a program the Rust checker accepted,
as `quarz check --tree` prints it, turned into a QCore program with the
types the Rust checker gave its reads as annotations, and checked by
the model. A program outside QCore's range is reported as such; one in
it that the model rejects is a disagreement to look at (the Rust checker
narrowing further than the rules allow, or the model being stricter).

What maps: user classes (subclasses of `Object`, their fields), the
top level and its methods (the file's main class is `Object` here), and
the methods' bodies: literals, locals and fields read and assigned,
`self`, calls (of a user method, a call; of a built-in one, or an
interpolation, a `prim` with the types the methods table declares),
`yield` and blocks, `if`, `while`, `return`, `raise`, `nil?`, `is_a?`,
`==`/`!=` against `nil`/`true`/`false`, `&&`, `||`, `!`, `Float` literals,
constants (not narrowed: a read of one is a value of its type, its
initializer checked as a method of the top level's class), `new` with
the fields' defaults and `initialize` (its `@x` parameters assigning
their fields first). A local's declared type is its first assignment's,
as the Rust checker's. Anything else puts the program out of range: so
do a node checked with different types (`varied_types`), a default with
locals, a `new` whose `initialize` (the Rust checker's choice among the
ancestors' overloads) is not the nearest one (`Program.lookup`), `super`
outside `initialize` or with a block, and required files. `super(args)`
in `initialize` is `superInit`, a bare `super` passing the parameters.
-/

import Lean.Data.Json
import QuarzCore.Program

namespace QuarzCore.Conformance

open Lean (Json)

abbrev M := Except String

def field (j : Json) (k : String) : M Json := j.getObjVal? k
def str (j : Json) : M String := j.getStr?
def nat (j : Json) : M Nat := j.getNat?
def arr (j : Json) : M (Array Json) := j.getArr?

/-- An enum variant in serde's external tagging: `"Nil"` or `{"Local":
"x"}`. -/
def variant (j : Json) : M (String × Json) :=
  match j with
  | .str s => pure (s, .null)
  | .obj kvs => match kvs.toList with
    | [(k, v)] => pure (k, v)
    | _ => throw "not a variant"
  | _ => throw "not a variant"

/-- What is known of the Rust program: its classes by Rust id. -/
structure Tables where
  /-- Rust class id ↦ (name, kind, file, superclass id, fields). -/
  classes : Array Json
  methods : Array Json
  defs : Array Json
  nodeTypes : Json
  varied : Array Json
  calls : Json
  constTargets : Json
  consts : Array Json
  /-- The QCore class of each user class (by Rust id), class 0 being
  `Object` (and the files' main classes). -/
  qclass : Nat → Option Nat
  objectId : Nat
  kernelId : Nat
  /-- A class type parameter's id ↦ (its class's Rust id, its position),
  from the classes' `type_params`. -/
  classParam : Nat → Option (Nat × Nat)
  /-- A narrowed parameter's id (`T & C`) ↦ its bounds. -/
  narrowed : Nat → Option (Array Json)
  /-- The id `Self` goes by. -/
  selfParam : Nat
  /-- The built-in exception classes (`Exception` and below it): classes
  of the model without fields, their methods built-in calls. -/
  excIds : List Nat := []
  /-- An op-assignment's target's current type, by node (`x += e`). -/
  opTargets : Json := Json.null
  /-- A block's declared result type (`do |x| -> T ... end`), by the node
  of the call it is given to. -/
  blockResults : Json := Json.null
  /-- The program's overloaded method names, each with its signatures
  (`Tables.sigKey`), in the order first met. -/
  overloads : List (String × List String) := []
  /-- The extensions (the prelude's and the program's), with their
  targets. -/
  extensions : Array Json := #[]
  /-- A module the program declares (by Rust id) ↦ its copies, one per
  class that includes it (design §16.4): their QCore classes, and whether
  that class has type parameters. -/
  modCopies : Nat → Option (List (Nat × Bool)) := fun _ => none
  /-- A program's class with modules of its own (by Rust id) ↦ the copy
  just above it: its superclass in the model. -/
  copyAbove : Nat → Option Nat := fun _ => none
  /-- The built-in classes the program's types name (design §18): opaque
  classes of the model (kind `builtin`), their methods built-in calls. -/
  builtins : List Nat := []
  /-- A program's class (without type parameters) ↦ its metaclass (design
  §19): the class of its class object, its class methods its. -/
  metaOf : Nat → Option Nat := fun _ => none
  /-- A program's method's model name ↦ the sets of its parameters (by
  index) that calls by keyword give, other than a first few: each a
  wrapper `name@k<i_j>` giving the others their defaults. -/
  kwMasks : List (String × List Nat) := []
  /-- The methods a `super` outside `initialize` reaches (by Rust id): each
  has an alias `name@of<id>` in its class, which nothing overrides. -/
  superTargets : List Nat := []
  /-- A call on a union receiver (by its node's id) ↦ the checker's table:
  each tested member's type and its method, in the order the run time
  tests them (format 9). -/
  unionCalls : Json := Json.null
  /-- A `rescue` clause's classes as the checker resolved them, by where
  the clause starts (format 10). -/
  rescueClasses : Json := Json.null
  /-- The calls on a union receiver that go by name at run time. -/
  unionConflicts : Array Json := #[]
  /-- The model's classes, once made (for a question put to the model's
  own rule while translating: `unionCall`). -/
  ct : ClassTable := []
  /-- The type parameters in scope beside the class's: the own ones of
  the generic method being translated (`Tables.inMethod`), each by its
  id with its place after the class's, `.param (n + j)` (design §27).
  Empty elsewhere: a method's parameter met out of its method is out of
  range. -/
  methodParams : List (Nat × Ty) := []
  /-- The number of type parameters of the model's class the method
  being translated is in (a function is copied into every class: its
  own parameters come after that class's, whichever it is). -/
  classN : Nat := 0
  /-- The `case … when` without `else` the checker took as covering their
  subject (`covering_cases`, format 12: `Output::covering_cases`). -/
  covering : Array Json := #[]
  /-- The files of the tree's units, the program's and those of the std
  modules it loads: a method of any other file is the prelude's. -/
  unitFiles : List Nat := []
  /-- The files of the program's own units (not a std module's). -/
  programFiles : List Nat := []

def Tables.cls (T : Tables) (id : Nat) : M Json := do
  match T.classes.find? fun c => (c.getObjValAs? Nat "id").toOption == some id with
  | some c => pure c
  | none => throw s!"class {id}"

def Tables.className (T : Tables) (id : Nat) : M String := do
  str (← field (← T.cls id) "name")

/-- The most parameters a procedure type of the model has here (its
classes `Proc0` to `Proc{procMax}`). -/
def procMax : Nat := 7

/-- The model's class of arrays (`Array[out T]`, a built-in generic class:
design §14), right after the procedures' classes. -/
def arrIdx : Nat := 3 + procMax

/-- The longest tuple type the model has a class for (`Tuple1` to
`Tuple{tupMax}`, right after `Array`: design §24). -/
def tupMax : Nat := 6

/-- A class tested by its elements: `Array` or a tuple type's. -/
def isElems (k : Nat) : Bool := arrIdx ≤ k && k ≤ arrIdx + tupMax

/-- `TupleN[out A1, .., out An]`, below `Array[A1 | .. | An]`. -/
def tupClassOf (n : Nat) : Class :=
  ⟨s!"Tuple{n}", some arrIdx, [], List.replicate n .co, [(List.range n).map .param], [], .builtin⟩

/-- `ProcN[in A1, .., in An, out R]` (design §13.7). -/
def procClassOf (n : Nat) : Class :=
  ⟨s!"Proc{n}", some 0, [], List.replicate n .contra ++ [.co], [], [], .proc⟩

/-- The classes tested by their elements (`Program.elems`). -/
def elemsIdx : List Nat := (List.range (tupMax + 1)).map (arrIdx + ·)

/-- The model's first classes, the same for every program: `Object`, the
top level's, the procedures', `Array` and the tuple types'. -/
def baseClasses : ClassTable :=
  ⟨"Object", none, [], [], [], [], .cls⟩ :: ⟨"<main>", some 0, [], [], [], [], .cls⟩ ::
    ((List.range (procMax + 1)).map procClassOf ++ [⟨"Array", some 0, [], [.co], [], [], .builtin⟩] ++
      (List.range tupMax).map (fun i => tupClassOf (i + 1)))

/-- `Array`'s Rust id and its parameter's. -/
def Tables.arrayInfo (T : Tables) : M (Nat × Nat) := do
  let some c := T.classes.find? fun c => (c.getObjValAs? String "name").toOption == some "Array"
    | throw "no Array"
  let [p] := (← arr (← field c "type_params")).toList | throw "Array's parameters"
  pure (← nat (← field c "id"), ← nat (← field p "id"))

/-- The classes named in the types a tree holds (`{"t": "class", ...}`). -/
partial def classRefs : Json → List Nat
  | .obj kvs =>
    let here := match kvs.get? "t", kvs.get? "id" with
      | some (.str "class"), some (.num n) => if n.exponent == 0 && n.mantissa ≥ 0 then [n.mantissa.toNat] else []
      | _, _ => []
    here ++ kvs.toList.flatMap fun (_, v) => classRefs v
  | .arr xs => xs.toList.flatMap classRefs
  | _ => []

/-- A class whose type parameters are the model's (`.param i`): a
program's class, not a built-in one. -/
def Tables.paramClassOk (T : Tables) (cid : Nat) : Bool :=
  (T.qclass cid).any (· ≥ 2) && !T.builtins.contains cid

/-- Whether a record of the tree names `Self` (the parameter of id
`sp`), at any depth. -/
partial def namesSelf (sp : Nat) : Json → Bool
  | .obj kvs =>
    ((kvs.get? "t") == some (.str "param") &&
      ((kvs.get? "id").bind fun i => (i.getNat?).toOption) == some sp) ||
    kvs.toList.any fun (_, v) => namesSelf sp v
  | .arr xs => xs.any (namesSelf sp)
  | _ => false

/-- A Rust type as atoms. A user class comes with its arguments; a class
type parameter is `.param i` (the position in its class: the body of
another class never names it, the checker having substituted); a
parameter a class test made (`T & C`) is the class it was narrowed to
(a larger type than the Rust checker's, so a weaker annotation: sound);
an extension's type parameters, a method's outside its own body
(`Tables.methodParams`), and `Self`, are out of range here: `Self` is
read only where `Tables.selfJson` wrote the class for it, in the
signature and the body's records of the method being written (design
§29), never in another method's signature a call site reads. -/
partial def Tables.tyIn (T : Tables) (env : List (Nat × Ty)) (j : Json) : M Ty := do
  match ← str (← field j "t") with
  | "nothing" => pure []
  -- `-> Void`: the body's value is discarded and the result is nil.
  | "void" => pure [.nil]
  | "union" => do
    let ms ← arr (← field j "members")
    ms.toList.flatMapM (T.tyIn env)
  | "class" =>
    let id ← nat (← field j "id")
    let args ← arr (← field j "args")
    match ← T.className id with
    | "Nil" => if args.isEmpty then pure [.nil] else throw "a generic type"
    | "Bool" => if args.isEmpty then pure [.bool] else throw "a generic type"
    | "Int" => if args.isEmpty then pure [.int] else throw "a generic type"
    | "String" => if args.isEmpty then pure [.str] else throw "a generic type"
    | "Float" => if args.isEmpty then pure [.float] else throw "a generic type"
    -- (`Shareable`, a marker the Rust checker holds the program to: any
    -- value here, as `Class`; calls on it are built-in ones, design §23.)
    | "Shareable" => if args.isEmpty then pure [.cls 0 []] else throw "a generic type"
    | _ => match T.qclass id with
      | some k => pure [.cls k (← args.toList.mapM (T.tyIn env))]
      | none => match T.modCopies id with
        -- A module the program declares: the union of its copies (its
        -- values are objects of the classes that include it) and of its
        -- own view, which no object is of: what holds of the type must
        -- hold of the module alone, as for the Rust checker.
        | some copies =>
          unless args.isEmpty do throw "a generic module"
          if copies.any (·.2) then throw s!"a module a generic class includes"
          pure (copies.map fun (k, _) => Atom.cls k [])
        | none => throw s!"type {← T.className id}"
  | "param" =>
    let id ← nat (← field j "id")
    if let some t := (env.find? (·.1 == id)).map (·.2) then return t
    if let some t := (T.methodParams.find? (·.1 == id)).map (·.2) then return t
    if id == T.selfParam then throw "a Self type"
    match T.classParam id with
    | some (cid, i) =>
      unless T.paramClassOk cid do throw "a type parameter of a class out of range"
      pure [.param i]
    | none => match T.narrowed id with
      | some bounds =>
        -- (`Self & C`: the `C` is not the class a copy below `C` reads
        -- `Self` as; out of range.)
        if bounds.any (namesSelf T.selfParam) then throw "a narrowed Self type"
        -- `T & C`: the `C`.
        let cs ← bounds.toList.filterM fun b => do pure ((← str (← field b "t")) != "param")
        match cs with
        | [c] => T.tyIn env c
        | _ => throw "a narrowed type parameter without a class"
      | none => throw "a method or extension type parameter"
  -- `Type[T]` (a class as a value of its type): no class objects here.
  | "type_of" => throw "a Type[T] type"
  -- A program's class's object: its metaclass's (design §19); `Class`,
  -- what `x.class` is, any value (calls on it are built-in ones).
  | "class_object" =>
    let id ← nat (← field j "id")
    unless (← arr (← field j "args")).isEmpty do throw "a class_object type with arguments"
    if id == T.objectId then return [.cls 0 []]
    match T.metaOf id with
    | some m => pure [.cls m []]
    | none => throw "a class_object type"
  -- A procedure type: `ProcN[params, result]` (design §13.7), the model's
  -- classes 2 to 2 + `procMax`.
  | "proc" =>
    unless (← field j "recv") == .null do throw "a procedure type with a receiver"
    -- Keyword-only parameters (docs/02 §1): not translated yet.
    if (j.getObjVal? "keywords").toOption.isSome then throw "a procedure type with keywords"
    -- A shareable one captures by value (docs/02 §9): not the model's.
    -- (A `shareable` one captures by value and assigns nothing: the
    -- model's procedure, which reads what it captures as declared, is no
    -- looser; the Shareable rules are the Rust checker's, design §23.)
    let ps ← (← arr (← field j "params")).toList.mapM (T.tyIn env)
    unless ps.length ≤ procMax do throw "a procedure type of many parameters"
    pure [.cls (2 + ps.length) (ps ++ [← T.tyIn env (← field j "ret")])]
  -- A tuple type `[A1, .., An]`: `TupleN[A1, .., An]` (design §24).
  | "tuple" =>
    let ms ← (← arr (← field j "members")).toList.mapM (T.tyIn env)
    unless 1 ≤ ms.length && ms.length ≤ tupMax do throw "a tuple type of this length"
    pure [.cls (arrIdx + ms.length) ms]
  | t => throw s!"a {t} type"

def Tables.ty (T : Tables) (j : Json) : M Ty := T.tyIn [] j

/-- A record of the tree with `r` written for `Self`. -/
partial def substSelf (sp : Nat) (r : Json) : Json → Json
  | .obj kvs =>
    if (kvs.get? "t") == some (.str "param") &&
        ((kvs.get? "id").bind fun i => (i.getNat?).toOption) == some sp then r
    else Json.mkObj (kvs.toList.map fun (k, v) => (k, substSelf sp r v))
  | .arr xs => .arr (xs.map (substSelf sp r))
  | j => j

/-- What `Self` is in a method or a field written in the model's class
`k` (design §29): the Rust type of the class `k` is the model's class
of, at its own parameters, when that class is the Rust class `owner` (a
program's class) or a class below it (a copy of a method naming `Self`,
`program`). `none` for a module's copy, a metaclass or a function's
copy, where `Self` stays out of range. -/
def Tables.selfJson (T : Tables) (owner k : Nat) : M (Option Json) := do
  unless k ≥ 2 && (T.qclass owner).any (· ≥ 2) do return none
  for c in T.classes do
    let cid ← nat (← field c "id")
    unless T.qclass cid == some k do continue
    unless cid == owner || (← (← arr (← field c "ancestors")).anyM fun a => do pure ((← nat (← field a "id")) == owner)) do
      continue
    let args ← (← arr (← field c "type_params")).mapM fun p => do
      pure (Json.mkObj [("t", "param"), ("id", ← field p "id")])
    return some (Json.mkObj [("t", "class"), ("id", cid), ("args", Json.arr args)])
  pure none

/-- A generic method's own type parameters (design §27): the tables with
them in scope, numbered after the `n` parameters of the model's class
it is in, and their bounds. In range:
no lower bound; no bound (`Object`) or one, closed, of atoms taking no
arguments (the model reads another as `Object` in the body, where the
Rust checker reads the bound). -/
def Tables.inMethod (T : Tables) (m : Json) (n : Nat) : M (Tables × List Ty) := do
  let tps := (← arr (← field m "type_params")).toList
  if tps.isEmpty then return (T, [])
  let bounds ← tps.mapM fun p => do
    unless (← field p "lower") == .null do throw "a lower bound of a method's type parameter"
    match (← arr (← field p "bounds")).toList with
    | [] => pure ([.cls 0 []] : Ty)
    | [b] =>
      -- (Read without the method's parameters in scope: one naming
      -- them is out of range.)
      let t ← try (T.ty b : M Ty) catch _ => throw "a bound of a method's type parameter out of range"
      unless t.closed && t.all (fun a => match a with | .cls _ (_ :: _) => false | _ => true) do
        throw "a bound of a method's type parameter naming a parameter or taking arguments"
      pure t
    | _ => throw "several bounds of a method's type parameter"
  let ids ← tps.mapM fun p => do nat (← field p "id")
  pure ({ T with methodParams := ids.zipIdx.map fun (id, j) => (id, [.param (n + j)]) }, bounds)

/-- A type of the Rust checker's that names a module the program declares,
at any depth. The Rust checker takes such a type as open (a class it does
not know may include the module), the model as the classes that include
it: a class test of such a value can be dead in the model where the Rust
checker checks its branch, so the test is out of range. -/
partial def Tables.namesModule (T : Tables) : Json → Bool
  | .obj kvs =>
    ((kvs.get? "t") == some (.str "class") &&
      (((kvs.get? "id").bind fun i => (i.getNat?).toOption).bind T.modCopies).isSome) ||
    kvs.toList.any fun (_, v) => T.namesModule v
  | .arr xs => xs.any T.namesModule
  | _ => false

/-- Whether a Rust type is a class's object's (`Class`, `Type[C]`, a
type parameter's), or a union with such a member. A class test of a
value of such a type is out of range: the Rust checker narrows the value
to the tested class and accepts its methods in the branch, which no
class's object reaches, where the model types the value its class's
object still and refuses them (quarz#1537). -/
def namesClassObject (j : Json) : Bool :=
  let one (m : Json) : Bool :=
    ["class_object", "type_of"].contains ((m.getObjValAs? String "t").toOption.getD "")
  one j || ((j.getObjValAs? String "t").toOption == some "union" &&
    ((j.getObjValAs? (Array Json) "members").toOption.getD #[]).any one)

/-- The node ids in a piece of the tree. -/
partial def nodeIds : Json → List Nat
  | .obj kvs =>
    (match (kvs.get? "id").bind fun i => (i.getNat?).toOption with
      | some i => [i]
      | none => []) ++ kvs.toList.flatMap fun (_, v) => nodeIds v
  | .arr xs => xs.toList.flatMap nodeIds
  | _ => []

/-- Whether a body names `Self`: in a node's type, a call's record, a
block's declared result or an op-assignment's target, of any of its
nodes. -/
def Tables.bodyNamesSelf (T : Tables) (d : Json) : Bool :=
  (nodeIds d).any fun i =>
    [T.nodeTypes, T.calls, T.blockResults, T.opTargets].any fun r =>
      ((r.getObjVal? (toString i)).toOption.map (namesSelf T.selfParam)) == some true

/-- The methods a record of the tree names, at any depth (`"method": id`):
a call's target, each entry of a union call's table. -/
partial def methodRefs : Json → List Nat
  | .obj kvs =>
    let here := match kvs.get? "method" with
      | some (.num n) => if n.exponent == 0 && n.mantissa ≥ 0 then [n.mantissa.toNat] else []
      | _ => []
    here ++ kvs.toList.flatMap fun (_, v) => methodRefs v
  | .arr xs => xs.toList.flatMap methodRefs
  | _ => []

/-- The calls of a tree, at any depth: each node of kind `Call` with its
id, receiver and positional arguments. -/
partial def callNodes : Json → List (Nat × Json × List Json)
  | .obj kvs =>
    let here := match kvs.get? "id", (kvs.get? "kind").bind (fun k => (k.getObjVal? "Call").toOption) with
      | some (.num n), some c =>
        let args := ((c.getObjValAs? (Array Json) "args").toOption.getD #[]).toList.map fun a =>
          (a.getObjVal? "Positional").toOption.getD .null
        [(n.mantissa.toNat, (c.getObjVal? "recv").toOption.getD .null, args)]
      | _, _ => []
    here ++ kvs.toList.flatMap fun (_, v) => callNodes v
  | .arr xs => xs.toList.flatMap callNodes
  | _ => []

/-- A body with a class test and, anywhere in it, an expression whose
Rust type names a program's module: out of range (`namesModule`). The
test's own receiver is looked at where it is translated; this is so that
the rule does not rest on how the Rust checker types a local a module's
value was assigned to. A class test is one the program writes (`is_a?`,
a pattern) or one the translator writes for it: a union call's chain (a
call with a table of differing methods) and `x == V`, `x != V` of a
variant. Both are told by more than what the translation makes a test
of: any call with a table of differing methods (a table of built-ins
has no chain), and a `==` or `!=` anywhere in the body's text with any
call one of whose operands' type names a variant or an enum. Not
counted: the test a `rescue` clause is translated to, whose operand is
the raised exception at the type `Exception`, never a module's. -/
def Tables.testBesideModule (T : Tables) (body : Json) : Bool :=
  let text := body.compress
  let variantLike (e : Json) : Bool :=
    match (e.getObjValAs? Nat "id").toOption.bind fun i => (T.nodeTypes.getObjVal? (toString i)).toOption with
    | some t => (classRefs t).any fun r => T.classes.any fun c =>
        (c.getObjValAs? Nat "id").toOption == some r &&
          ["Variant", "Enum"].contains ((c.getObjValAs? String "kind").toOption.getD "")
    | none => false
  let written := ["\"is_a?\"", "\"CaseIn\"", "\"Case\":", "\"MatchPattern\""].any fun k => (text.splitOn k).length > 1
  let made := (callNodes body).any fun (id, recvJ, args) =>
    (methodRefs ((T.unionCalls.getObjVal? (toString id)).toOption.getD .null)).eraseDups.length > 1 ||
      (((text.splitOn "\"==\"").length > 1 || (text.splitOn "\"!=\"").length > 1) &&
        (variantLike recvJ || args.any variantLike))
  (written || made) &&
    (nodeIds body).any fun i =>
      match T.nodeTypes.getObjVal? (toString i) with
      | .ok t => T.namesModule t
      | .error _ => false

/-- Whether a type names, at any depth, one the model does not have as
the Rust checker does: `Shareable` and a class object's type (the model's
`Object`), `Void` (the model's `Nil`), a `shareable` procedure type (the
model's procedure type), a type parameter. With `own`, for a receiver's type: a class's own
parameter, which is the model's too, is let through, and a module, which
the model has as the classes that include it, is not. -/
partial def Tables.conflated (T : Tables) (own : Bool) (j : Json) : M Bool := do
  match ← str (← field j "t") with
  | "class_object" | "type_of" | "void" | "var" => pure true
  | "param" =>
    let id ← nat (← field j "id")
    -- (As `tyIn` reads a parameter: `Self`, then a class's.)
    pure !(own && id != T.selfParam &&
      ((T.classParam id).map fun (cid, _) => T.paramClassOk cid) == some true)
  | "class" =>
    let id ← nat (← field j "id")
    if (← T.className id) == "Shareable" then return true
    -- (A receiver of a module's type: the model has the classes that
    -- include it, the Rust checker any class that might.)
    if own && (← str (← field (← T.cls id) "kind")) == "Module" then return true
    (← arr (← field j "args")).toList.anyM (T.conflated own)
  | "union" | "tuple" => (← arr (← field j "members")).toList.anyM (T.conflated own)
  | "proc" =>
    if (j.getObjVal? "shareable").toOption == some (.bool true) then return true
    if ← (← arr (← field j "params")).toList.anyM (T.conflated own) then return true
    T.conflated own (← field j "ret")
  | _ => pure false

/-- The targets of a run-time test the translator gives the model
(`is_a?`), an allow-list over the Rust type at every depth: only a kind
the model's test sees as the run time's does passes, and any other is out
of range, whatever the Rust checker made of it.
- A class without arguments (a value class, `Object`, a program's or a
  built-in class; not `Shareable`, the model's `Object`): tested by class
  by both.
- An array or a tuple of such types, of `Nothing`, of unions of them,
  nested: tested by their elements by both (`lake exe elements`).
- At the top only, a generic class with arguments that names nothing the
  model has otherwise (`conflated`), on a receiver whose type names none
  either: whether the arguments follow from the static type is the
  model's own rule (`verifiable`), and where they do the run time's test
  (of the class alone; of `Set`, `Hash` and `Range`, of the elements
  too) answers as the class's does.
A type parameter, `Void`, a procedure type, a class object's type and an
inference variable never pass.

The invariant this keeps, which every later stage that gives the model a
test must keep too: every input of the decision whether a test may be
made (`testable`) is the translation of one Rust annotation, or the
program is out of range. A target is one (the call's recorded type,
walked here). The receiver's type is one only where the model reads it
from an annotation, a local's or a field's: of any other expression the
model computes the type itself (a call's from the method it resolves),
so a test whose answer depends on the
receiver's type (a generic class's arguments) is taken on those
receivers only (`recv`).
Not covered: what a test narrows. The model narrows the type it has for
the tested local, its own, computed where the local was assigned. -/
partial def Tables.testTarget (T : Tables) (top : Bool) (j : Json)
    (recv : Except String Json := .error "a test of a generic class") : M Unit := do
  match ← str (← field j "t") with
  | "class" =>
    let id ← nat (← field j "id")
    let args := (← arr (← field j "args")).toList
    if (← T.className id) == "Shareable" then throw "a test of Shareable"
    -- (A program's module: the test would narrow to an including class's
    -- copy, which is below that class's superclass, where the Rust
    -- checker narrows to the module: quarz#1392.)
    if (T.modCopies id).isSome then throw "a test of a program's module"
    if args.isEmpty then return
    if T.qclass id == some arrIdx then
      args.forM (T.testTarget false)
    else if top then
      if ← args.anyM (T.conflated false) then
        throw "a test of a generic class of a type parameter, Shareable, Void or a class object"
      -- (`Set`, `Hash`, `Range`: the run time tests their elements too,
      -- which the model does not yet.)
      if ["Set", "Hash", "Range"].contains (← T.className id) then
        throw "a test of a Set, a Hash or a Range with arguments"
      -- (`verifiable` compares them with the receiver's type, which must
      -- be the Rust checker's too: the annotation of a local or a field,
      -- `recv`, which is the type the model has for it.)
      match recv with
      | .error e => throw e
      | .ok rj =>
        if ← T.conflated true rj then
          throw "a test of a generic class on a receiver of a type parameter, a module, Shareable, Void or a class object"
    else throw "a test of an array of elements not tested"
  | "tuple" => (← arr (← field j "members")).toList.forM (T.testTarget false)
  | "union" =>
    if top then throw "is_a? of a union"
    (← arr (← field j "members")).toList.forM (T.testTarget false)
  | "nothing" => if top then throw "a test of Nothing"
  | t => throw s!"a test of a {t} type"

/-- A built-in method's owner's parameters on a receiver of Rust type
`rj` (one class): the class's own (its arguments), or those of a module
it includes (`Enumerable[T]`, `Comparable[T]`), as its include gives
them; and `Self`, the receiver's type. `none` when the owner is neither. -/
partial def Tables.receiverEnv (T : Tables) (rj : Json) (owner : Nat) : M (Option (List (Nat × Ty))) := do
  -- (A tuple: an `Array` of its members' union, `Self` the tuple.)
  if (← str (← field rj "t")) == "tuple" then
    let (aid, _) ← T.arrayInfo
    let arrJ := Json.mkObj [("t", "class"), ("id", aid),
      ("args", Json.arr #[Json.mkObj [("t", "union"), ("members", ← field rj "members")]])]
    match ← T.receiverEnv arrJ owner with
    | some env => return some (env.filter (·.1 != T.selfParam) ++ [(T.selfParam, ← T.ty rj)])
    | none => return none
  -- (A class's object is an object: `Object`'s methods on it, `Self` the
  -- class's object's type, the model's metaclass's, quarz#1806.)
  if (← str (← field rj "t")) == "class_object" && owner == T.objectId then
    return some [(T.selfParam, ← T.ty rj)]
  unless (← str (← field rj "t")) == "class" do return none
  let cid ← nat (← field rj "id")
  let c ← T.cls cid
  let ps ← (← arr (← field c "type_params")).toList.mapM fun q => do nat (← field q "id")
  let args ← (← arr (← field rj "args")).toList.mapM T.ty
  let base : List (Nat × Ty) := ps.zip args
  let me : List (Nat × Ty) := [(T.selfParam, ← T.ty rj)]
  -- (A value of a module's type is an object: `Object`'s methods on it,
  -- which have no class parameter to read, `Self` the module's type,
  -- quarz#1804.)
  if owner == T.objectId && (← str (← field c "kind")) == "Module" then return some me
  -- (Up the superclass chain, each class's arguments through the one
  -- below: the first class or include of the owner, as the checker's
  -- linearization finds a class's own includes before its superclass's.)
  let mut c := c
  let mut cid := cid
  let mut base := base
  for _ in [0:T.classes.size] do
    if cid == owner then return some (base ++ me)
    for inc in (← arr (← field c "includes")) do
      if (← nat (← field inc "id")) == owner then
        let iargs ← (← arr (← field inc "args")).toList.mapM (T.tyIn base)
        let ips ← (← arr (← field (← T.cls owner) "type_params")).toList.mapM fun q => do nat (← field q "id")
        return some (ips.zip iargs ++ me)
    match ← field c "superclass" with
    | .null => return none
    | sj =>
      let sargs ← (← arr (← field sj "args")).toList.mapM (T.tyIn base)
      cid ← nat (← field sj "id")
      c ← T.cls cid
      let sps ← (← arr (← field c "type_params")).toList.mapM fun q => do nat (← field q "id")
      base := sps.zip sargs
  pure none

/-- A union of arrays and tuples as the `Array` of their elements' union
(each is one, `Array` being covariant): the receiver of an array's
method the Rust checker resolved once for them all. -/
def Tables.arrayView (T : Tables) (rj : Json) : M Json := do
  unless (← str (← field rj "t")) == "union" do return rj
  let (aid, _) ← T.arrayInfo
  let mut elems : Array Json := #[]
  for m in ← arr (← field rj "members") do
    match ← str (← field m "t") with
    | "tuple" => elems := elems ++ (← arr (← field m "members"))
    | "class" =>
      unless (← nat (← field m "id")) == aid do return rj
      elems := elems ++ (← arr (← field m "args"))
    | _ => return rj
  pure (Json.mkObj [("t", "class"), ("id", aid),
    ("args", Json.arr #[Json.mkObj [("t", "union"), ("members", Json.arr elems)]])])

/-- The names a module declares, its prelude extensions' included (always
active: `minmax` on `Enumerable`). -/
def Tables.moduleNames (T : Tables) (mid : Nat) : M (List String) := do
  let own ← (← arr (← field (← T.cls mid) "method_names")).toList.mapM fun x => str x
  let mut out := own
  for e in T.extensions do
    if (← nat (← field e "target")) == mid then
      out := out ++ (← (← arr (← field e "method_names")).toList.mapM fun x => str x)
  pure out

/-- Whether a program's method (`m'`, of a class that includes the module
`mid`, directly or through a superclass) has the signature the module
declares for its name, with the module's parameters and `Self` as the
class sees them: a module's body calls it by that signature. -/
def Tables.matchesModule (T : Tables) (mid : Nat) (m' : Json) : M Bool := do
  let n ← str (← field m' "name")
  let o ← nat (← field m' "owner")
  unless (← arr (← field (← T.cls o) "type_params")).isEmpty do return false
  let some m0 ← T.methods.findM? (fun m0 => do
      pure ((← nat (← field m0 "owner")) == mid && (← str (← field m0 "name")) == n)) | return false
  let some env ← T.receiverEnv (Json.mkObj [("t", "class"), ("id", o), ("args", Json.arr #[])]) mid
    | return false
  let same (a b : Json) : M Bool := do
    match ← str (← field a "t"), ← str (← field b "t") with
    | "proc", "proc" =>
      let pa ← arr (← field a "params")
      let pb ← arr (← field b "params")
      unless pa.size == pb.size do return false
      for (x, y) in pa.toList.zip pb.toList do
        unless (← T.tyIn env x) == (← T.tyIn [] y) do return false
      pure ((← T.tyIn env (← field a "ret")) == (← T.tyIn [] (← field b "ret")))
    | _, _ => pure ((← T.tyIn env a) == (← T.tyIn [] b))
  let p0 := (← arr (← field m0 "params")).toList
  let p1 := (← arr (← field m' "params")).toList
  unless p0.length == p1.length do return false
  for (x, y) in p0.zip p1 do
    unless (← field x "kind") == (← field y "kind") do return false
    unless ← same (← field x "type") (← field y "type") do return false
  match ← field m0 "block", ← field m' "block" with
  | .null, .null => pure ()
  | .null, _ | _, .null => return false
  | b0, b1 => unless ← same (← field b0 "type") (← field b1 "type") do return false
  same (← field m0 "ret") (← field m' "ret")

/-- The type parameters a declared type (`j`) binds against a type (`t`),
added to `env`: what a call's result type tells of the method's
instantiation. -/
partial def Tables.solve (T : Tables) (env : List (Nat × Ty)) (j : Json) (t : Ty) :
    M (List (Nat × Ty)) := do
  match ← str (← field j "t") with
  | "param" =>
    let id ← nat (← field j "id")
    if env.any (·.1 == id) then pure env else pure (env ++ [(id, t)])
  | "class" =>
    match t with
    | [.cls _ as] =>
      let args ← arr (← field j "args")
      if args.size == as.length then
        (args.toList.zip as).foldlM (fun env (a, u) => T.solve env a u) env
      else pure env
    | _ => pure env
  | _ => pure env

/-- A Rust class type as a QCore class with its arguments. -/
def Tables.tyClass (T : Tables) (j : Json) : M (Nat × List Ty) := do
  match ← T.ty j with
  | [.cls k as] => pure (k, as)
  | _ => throw "a class type"

/-- A built-in method's parameter or result: a type QCore has no atoms
for (a type parameter, a generic class) is any value here. -/
def Tables.tyOrTop (T : Tables) (j : Json) (env : List (Nat × Ty) := []) : M Ty :=
  match T.tyIn env j with
  | .ok t => pure t
  | .error _ => pure [.nil, .bool, .int, .str, .cls 0 []]

def Tables.nodeTy (T : Tables) (id : Nat) : M Ty := do
  if T.varied.contains (.num id) then throw s!"node {id} checked with different types"
  match T.nodeTypes.getObjVal? (toString id) with
  | .ok t => T.ty t
  | .error _ => throw s!"node {id} has no type"

def Tables.method (T : Tables) (id : Nat) : M Json := do
  match T.methods.find? fun m => (m.getObjValAs? Nat "id").toOption == some id with
  | some m => pure m
  | none => throw s!"method {id}"

/-- A method's signature: its parameters' kinds and types, and its
block's type (names aside). -/
def sigKey (m : Json) : M String := do
  let ps ← (← arr (← field m "params")).toList.mapM fun p => do
    -- (A keyword-only parameter's name is part of it: overloads may differ
    -- in it alone, and an override keeps it, docs/01 §3.)
    let nm ← if (← field p "kind") == .str "KeywordOnly" then do pure (":" ++ (← str (← field p "name"))) else pure ""
    pure ((← field p "kind").compress ++ nm ++ ":" ++ (← field p "type").compress)
  let b ← match ← field m "block" with
    | .null => pure "none"
    | b => pure (← field b "type").compress
  -- (The method's own type parameters by their places: an override's are
  -- its own, design §21.)
  let tps ← (← arr (← field m "type_params")).toList.mapM fun tp => do nat (← field tp "id")
  let key := ",".intercalate ps ++ "|" ++ b
  pure (tps.zipIdx.foldl (fun k (pid, i) =>
    k.replace s!"\"id\":{pid},\"t\":\"param\"" s!"\"mt\":{i},\"t\":\"param\"") key)

/-- The bounds of its own a conditional extension's method has for its
class's parameters (`extension Box[T <: Int]`: `Method.bounds`), or
`none` for any other method. In range: the extension's parameters are
its target class's, in order (what Quarz's syntax gives: an extension's
brackets declare one parameter for each of the class's; checked here);
the class's parameters are invariant (the model's condition) and
unbounded (the method's list stands in place of the class's: with none
to restate, the list is the extension's); each parameter has at most
one bound, closed, of atoms taking no arguments, as a class's (another
would be read as `Object` by the model), and no lower bound. -/
def Tables.extBounds (T : Tables) (m : Json) : M (Option (List Ty)) := do
  let .ok k := (← field m "extension").getNat? | return none
  let some e := T.extensions.find? fun x => (x.getObjValAs? Nat "id").toOption == some k
    | throw s!"extension {k}"
  let tps := (← arr (← field e "type_params")).toList
  if ← tps.allM (fun p => do pure ((← arr (← field p "bounds")).isEmpty && (← field p "lower") == .null)) then
    return none
  let ids ← tps.mapM fun p => do nat (← field p "id")
  let own ← (← arr (← field e "target_args")).toList.mapM fun a => do
    if (← str (← field a "t")) == "param" then pure (some (← nat (← field a "id"))) else pure none
  unless own == ids.map some do throw "a conditional extension for some arguments"
  let cps ← arr (← field (← T.cls (← nat (← field e "target"))) "type_params")
  unless ← cps.allM (fun p => do
      pure ((← arr (← field p "bounds")).isEmpty && (← str (← field p "variance")) == "Invariant")) do
    throw "a conditional extension of a class with a variant or bounded parameter"
  some <$> tps.mapM fun p => do
    unless (← field p "lower") == .null do throw "a conditional extension with a lower bound"
    match (← arr (← field p "bounds")).toList with
    | [] => pure [Atom.cls 0 []]
    | [b] =>
      let t ← T.ty b
      unless t.all (fun a => a.closed && decide (a.depth ≤ 1)) do
        throw "a conditional extension's bound with arguments"
      pure t
    | _ => throw "a conditional extension's parameter with several bounds"

/-- The model's name of a program's method: an overloaded one's name and
signature (`name#k`), as the runtime dispatches by signature (docs/05:
a subclass overriding one overload leaves the others to the
superclass's), so an override, of the same signature, has the same name.
The checker's choice among overloads is taken as given (the call's
method), the model checks the chosen signature. -/
def Tables.methodName (T : Tables) (m : Json) : M String := do
  let name ← str (← field m "name")
  -- An extension's method on a program's class (stage 6c, design §16.5):
  -- a name of its own, which nothing overrides nor hides, so a call the
  -- checker resolved to it runs it whatever the receiver's class (a
  -- static call), as Quarz's does.
  if let .num _ := ← field m "extension" then
    return s!"{name}@ext{← nat (← field m "extension")}"
  match T.overloads.find? (·.1 == name) with
  | none => pure name
  | some (_, keys) =>
    if (← str (← field m "synth")) != "None" then throw s!"an overloaded accessor {name}"
    let key ← sigKey m
    -- (A signature naming a type parameter may equal another once
    -- substituted.)
    if (key.splitOn "\"t\":\"param\"").length > 1 then
      throw s!"an overload of {name} of a generic signature"
    match keys.idxOf? key with
    | some i => pure s!"{name}#{i}"
    | none => throw s!"an overload of {name} not the program's"

/-- The model's name of a program's method (`methodName`); a top-level
`def`, a function (docs/01 §2), is a method of a name of its own,
`name@fn`, copied into each class right below `Object` (`program`), so a
call the checker resolved to it runs it from any class, statically, as Quarz's does (with the caller's `self`, which its
body cannot read: a function has none, and the checker refuses `self`, fields, `super` and implicit calls of an object's
methods in it; `method`, `call`). -/
def Tables.modelName (T : Tables) (m : Json) : M String := do
  let base ← T.methodName m
  if T.qclass (← nat (← field m "owner")) == some 1 then return s!"{base}@fn"
  pure base

/-- The `initialize` the model's `new` of Rust class `id` runs: the
nearest one, in the class or a superclass (`Program.lookup`), by Rust
method id. -/
partial def Tables.nearestInit (T : Tables) (id : Nat) : M (Option Nat) := do
  let own := T.methods.find? fun m =>
    (m.getObjValAs? Nat "owner").toOption == some id &&
    (m.getObjValAs? String "name").toOption == some "initialize" &&
    (m.getObjVal? "singleton").toOption != some (.bool true)
  match own with
  | some m => pure (m.getObjValAs? Nat "id").toOption
  | none => match ← field (← T.cls id) "superclass" with
    | .null => pure none
    | t => T.nearestInit (← nat (← field t "id"))

/-- A class's Rust id by its name. -/
def Tables.classId (T : Tables) (n : String) : M (Option Nat) := do
  match T.classes.find? fun c => (c.getObjValAs? String "name").toOption == some n with
  | some c => pure (some (← nat (← field c "id")))
  | none => pure none

/-- Whether `new` of class `id` runs a built-in exception's `initialize`. -/
def Tables.excInit (T : Tables) (id : Nat) : M Bool := do
  match ← T.nearestInit id with
  | none => pure false
  | some mid =>
    let m ← T.method mid
    pure (T.excIds.contains (← nat (← field m "owner")))

/-- Whether an exception of class `id` made by the run time (`raise K`,
`raise K, m`, which run neither `initialize` nor the fields' defaults) is
what the model takes it for: no class from `id` up to the built-in ones
declares a field or an `initialize`. -/
partial def Tables.excPlain (T : Tables) (id : Nat) : M Bool := do
  if T.excIds.contains id then return true
  let c ← T.cls id
  unless (← arr (← field c "fields")).isEmpty do return false
  if T.methods.any (fun m => (m.getObjValAs? Nat "owner").toOption == some id &&
      (m.getObjValAs? String "name").toOption == some "initialize") then return false
  match ← field c "superclass" with
  | .null => pure false
  | sj => T.excPlain (← nat (← field sj "id"))

/-- The locals assigned so far, with their declared types. -/
abbrev Locals := List (String × Ty)

def addLocal (ls : Locals) (x : String) (t : Ty) : Locals :=
  -- The first assignment declares it (docs/02 §6).
  if ls.any (·.1 == x) then ls else ls ++ [(x, t)]

/-- Where a body is converted: whether it is top-level code (the top
level, or a method of its class), and for an `initialize`, its
parameters and its class's superclass (`super`). -/
structure Where where
  top : Bool
  init : Option (List (String × Ty) × Nat) := none
  /-- The Rust id of the method's class (for its fields). -/
  rcls : Option Nat := none
  /-- In a `rescue` clause: the local holding the exception (a bare
  `raise` raises it again), and the flag a `retry` sets. -/
  exc : Option String := none
  retryFlag : Option String := none
  /-- In a lambda: the locals of the code around it (the method's, the
  enclosing lambdas' and blocks'), which it captures. -/
  captured : Locals := []
  /-- In a method with a named block parameter: it, a procedure (its
  `yield` calls it). -/
  blkProc : Option (String × Ty) := none
  /-- In a `rescue` clause: its variable, a local of its own (quarz#126),
  by the model's name for it. -/
  renames : List (String × String) := []
  /-- The names of the scopes around the current one (the method's
  locals around a block, a lambda, a `case/in` arm or a `rescue` clause):
  a declaration (`y: T = e`, `y := e`) of one of them hides it. -/
  outer : List String := []
  /-- Whether the statements being converted are a scope's own (not an
  `if`'s or a `while`'s inside it). -/
  scopeTop : Bool := false
  /-- Whether the current scope is a block's, a lambda's, an arm's or a
  `rescue` clause's (not the method's). -/
  inner : Bool := false
  /-- In a `while`'s body, not in a block or a lambda in it, nor in a
  `begin` with an `ensure` or a `retry` (design §17): `break` and `next`
  are the model's there. -/
  loopOk : Bool := false
  /-- In statement position in that body (through statements and `if`
  branches only): where the model's checker looks for the `break`s. -/
  stmtPos : Bool := false
  /-- In a block's body (not a lambda's), outside a loop: `next` leaves the
  block with its value (design §17.7). -/
  blockNext : Bool := false
  /-- In a class method (design §19): `self` is the class's object, `new`
  makes the receiver's class's. -/
  classSide : Bool := false
  /-- The names the lambdas of the whole body being converted assign
  (`Expr.procAssigned` of its conversion, which a second conversion is
  given: empty in the first). -/
  lamAssigned : List String := []
  /-- The Rust type of `self`, for a built-in call on the implicit
  receiver, which the tree has no node for to give a type to: in an
  instance method of a program's class, the class the method is written
  in at its own parameters (`Tables.selfJson`); in a program's module's
  method, the module's type at its own parameters; at a unit's top
  level, its main class's object (quarz#1804: the two as the tree types
  an explicit `self` there); in a class method of a program's class
  without parameters, the class's object (quarz#1806, the same).
  `none` elsewhere: a built-in class's method (an extension's), a
  constant's value. -/
  selfTy : Option Json := none

/-- Converting a body, with the locals so far. -/
abbrev CM := ReaderT Where (StateT Locals M)

/-- Whether code being converted is a top-level `def`'s (its class is a
file's top-level one). -/
def Tables.inFunction (T : Tables) : CM Bool := do
  pure ((← read).rcls.any fun c => T.qclass c == some 1)

/-- The model's name of a local: a `rescue` clause's variable is its own. -/
def localName (x : String) : CM String := do
  pure (((← read).renames.find? (·.1 == x)).map (·.2) |>.getD x)

/-- A block's body, given the result type it declares (`block_results`)
for the call `id`, as a `def`'s return type: the body at most `T`, the
block giving `T`; `-> Void` discards the value. -/
def Tables.declaredResult (T : Tables) (id : Nat) (bd : Expr) : M Expr := do
  match T.blockResults.getObjVal? (toString id) with
  | .error _ => pure bd
  | .ok tj =>
    if (tj.getObjValAs? String "t").toOption == some "void" then return .seq bd .nil
    let t ← T.ty tj
    pure (.prim "blockResult" [bd] [t] t)

/-- A scope's body (a block's, a lambda's, a `case/in` arm's, a `rescue`
clause's): the names around it are outer, its statements its own. -/
def inScope {α} (k : CM α) : CM α := do
  let names := (← get).map (·.1) ++ (← read).renames.map (·.1)
  withReader (fun w => { w with outer := names ++ w.outer, scopeTop := true, inner := true }) k

/-- A block's or a lambda's body: its parameters hide a `rescue`
clause's variable of their names. -/
def hidingParams {α} (ps : List String) (k : CM α) : CM α :=
  withReader (fun w => { w with loopOk := false, blockNext := false, renames := w.renames.filter fun (x, _) => !ps.contains x })
    (inScope k)

def positional (a : Json) : M Json := do
  match ← variant a with
  | ("Positional", e) => pure e
  | (k, _) => throw s!"a {k} argument"

/-- A `super`'s arguments, `super(...)`'s (a forwarding argument alone,
`Arg::Forward`) as a bare `super`'s (`null`): the method's own. -/
def superArgs (a : Json) : Json :=
  match a with
  | .arr #[o] => if (o.getObjVal? "Forward").toOption.isSome then .null else a
  | _ => a

/-- Whether an expression has a `return` (in a block of it too). -/
partial def hasRet : Expr → Bool
  | .ret _ => true
  | .assign _ e | .setField _ e | .raise e | .brk e | .nxt e | .isNil e | .isA e _ | .isC e _ | .eqNil e | .neNil e | .eqTrue e
  | .eqFalse e | .not e => hasRet e
  | .new _ _ as | .superInit _ as | .yield as | .prim _ as _ _ => as.any hasRet
  | .call r _ _ as => hasRet r || as.any hasRet
  | .callBlk r _ _ as _ b => hasRet r || as.any hasRet || hasRet b
  | .seq a b | .while a b | .and a b | .or a b => hasRet a || hasRet b
  | .ite c t e => hasRet c || hasRet t || hasRet e
  | .rescue b _ h e => hasRet b || hasRet h || hasRet e
  | .lambda _ _ _ b => hasRet b
  | .callProc f as => hasRet f || as.any hasRet
  | .ensure b e => hasRet b || hasRet e
  | _ => false

/-- Whether an expression makes a lambda (a kept block is one). -/
partial def hasLam : Expr → Bool
  | .lambda .. => true
  | .assign _ e | .setField _ e | .ret e | .raise e | .brk e | .nxt e | .isNil e | .isA e _ | .isC e _ | .eqNil e | .neNil e
  | .eqTrue e | .eqFalse e | .not e => hasLam e
  | .new _ _ as | .superInit _ as | .yield as | .prim _ as _ _ => as.any hasLam
  | .call r _ _ as => hasLam r || as.any hasLam
  | .callBlk r _ _ as _ b => hasLam r || as.any hasLam || hasLam b
  | .seq a b | .while a b | .and a b | .or a b => hasLam a || hasLam b
  | .ite c t e => hasLam c || hasLam t || hasLam e
  | .rescue b _ h e => hasLam b || hasLam h || hasLam e
  | .callProc f as => hasLam f || as.any hasLam
  | .ensure b e => hasLam b || hasLam e
  | _ => false

/-- `e` with the locals `m` names renamed (a lambda that takes one of the
names for its own keeps it in its body). -/
partial def renameLocals (m : List (String × String)) : Expr → Expr
  | .var x t => .var ((m.lookup x).getD x) t
  | .assign x e => .assign ((m.lookup x).getD x) (renameLocals m e)
  | .lambda ps own ret b =>
    let mine := (ps ++ own).map (·.1)
    .lambda ps own ret (renameLocals (m.filter fun (x, _) => !mine.contains x) b)
  | .callBlk r f ts as ps b => .callBlk (renameLocals m r) f ts (as.map (renameLocals m))
      (ps.map fun x => (m.lookup x).getD x) (renameLocals m b)
  | .rescue b x h e => .rescue (renameLocals m b) ((m.lookup x).getD x) (renameLocals m h) (renameLocals m e)
  | .setField f e => .setField f (renameLocals m e)
  | .ret e => .ret (renameLocals m e)
  | .raise e => .raise (renameLocals m e)
  | .brk e => .brk (renameLocals m e)
  | .nxt e => .nxt (renameLocals m e)
  | .isNil e => .isNil (renameLocals m e)
  | .isA e a => .isA (renameLocals m e) a
  | .isC e d => .isC (renameLocals m e) d
  | .eqNil e => .eqNil (renameLocals m e)
  | .neNil e => .neNil (renameLocals m e)
  | .eqTrue e => .eqTrue (renameLocals m e)
  | .eqFalse e => .eqFalse (renameLocals m e)
  | .not e => .not (renameLocals m e)
  | .new k ts as => .new k ts (as.map (renameLocals m))
  | .superInit d as => .superInit d (as.map (renameLocals m))
  | .yield as => .yield (as.map (renameLocals m))
  | .prim n as ps t => .prim n (as.map (renameLocals m)) ps t
  | .call r f ts as => .call (renameLocals m r) f ts (as.map (renameLocals m))
  | .callProc f as => .callProc (renameLocals m f) (as.map (renameLocals m))
  | .seq a b => .seq (renameLocals m a) (renameLocals m b)
  | .while a b => .while (renameLocals m a) (renameLocals m b)
  | .and a b => .and (renameLocals m a) (renameLocals m b)
  | .or a b => .or (renameLocals m a) (renameLocals m b)
  | .ensure a b => .ensure (renameLocals m a) (renameLocals m b)
  | .ite c t e => .ite (renameLocals m c) (renameLocals m t) (renameLocals m e)
  | e => e

/-- Whether an expression calls a method of the name `n`. -/
partial def callsName (n : String) : Expr → Bool
  | .call r f _ as => f == n || callsName n r || as.any (callsName n)
  | .callBlk r f _ as _ b => f == n || callsName n r || as.any (callsName n) || callsName n b
  | .assign _ e | .setField _ e | .ret e | .raise e | .brk e | .nxt e | .isNil e | .isA e _ | .isC e _ | .eqNil e
  | .neNil e | .eqTrue e | .eqFalse e | .not e => callsName n e
  | .new _ _ as | .superInit _ as | .yield as | .prim _ as _ _ => as.any (callsName n)
  | .callProc f as => callsName n f || as.any (callsName n)
  | .lambda _ _ _ b => callsName n b
  | .seq a b | .while a b | .and a b | .or a b | .ensure a b => callsName n a || callsName n b
  | .ite c t e => callsName n c || callsName n t || callsName n e
  | .rescue b _ h e => callsName n b || callsName n h || callsName n e
  | _ => false

/-- What `&:name` on a value of `t` calls (design §22): the method the name
finds on its class (its ancestors in order), a built-in one (a built-in
call, its declared result through the receiver's view) or the program's
(called by its model name, dispatched by it as Quarz's). -/
inductive SymTarget where
  | builtin (name : String) (ret : Ty)
  | program (name : String)

def Tables.symTarget (T : Tables) (t : Ty) (mn : String) : M SymTarget := do
  let vname : Option String := match t with
    | [.int] => some "Int" | [.str] => some "String" | [.float] => some "Float"
    | [.bool] => some "Bool" | _ => none
  let cj ← match vname, t with
    | some vn, _ => do
      let some cj := T.classes.find? fun c => (c.getObjValAs? String "name").toOption == some vn
        | throw s!"no {vn}"
      pure cj
    | none, [.cls q []] => do
      let some cj ← T.classes.toList.findM? (fun c => do pure (T.qclass (← nat (← field c "id")) == some q))
        | throw "&:name on a class out of range"
      pure cj
    | _, _ => throw "&:name on a type not a class without arguments"
  let cid ← nat (← field cj "id")
  if T.overloads.any (·.1 == mn) then throw s!"&:{mn} of an overloaded name"
  let mut found : Option Json := none
  for a in (← arr (← field (← T.cls cid) "ancestors")).toList do
    let aid ← nat (← field a "id")
    if let some mj := T.methods.find? (fun mj => (mj.getObjValAs? Nat "owner").toOption == some aid &&
        (mj.getObjValAs? String "name").toOption == some mn &&
        (mj.getObjVal? "singleton").toOption != some (.bool true) &&
        (mj.getObjVal? "extension").toOption.getD .null == .null) then
      found := some mj
      break
  let some mj := found | throw s!"&:{mn}'s method not found"
  unless (← arr (← field mj "params")).isEmpty && (← field mj "block") == .null &&
      (← arr (← field mj "type_params")).isEmpty do throw s!"&:{mn} of a method taking arguments"
  -- (An extension of the name could be the one Quarz finds.)
  if ← T.methods.anyM (fun mj' => do pure ((mj'.getObjValAs? String "name").toOption == some mn &&
      (mj'.getObjVal? "extension").toOption.getD .null != .null)) then
    throw s!"&:{mn} with an extension's method of the name"
  let o ← nat (← field mj "owner")
  if (T.qclass o).all (· < 2) || T.builtins.contains o || T.excIds.contains o ||
      (← field mj "native") == .bool true then
    -- (A built-in call does not dispatch: a program's method of the name
    -- in a class below, which its objects would run, or a module's, out of
    -- range, as on the call path.)
    if (← str (← field (← T.cls o) "kind")) == "Module" then throw s!"&:{mn} of a module's method"
    if ← T.methods.anyM (fun mj' => do
        if (mj'.getObjValAs? String "name").toOption != some mn then return false
        let o' ← nat (← field mj' "owner")
        let below ← (← arr (← field (← T.cls o') "ancestors")).anyM fun a => do pure ((← nat (← field a "id")) == cid)
        pure ((T.qclass o').any (· ≥ 2) && below)) then
      throw s!"&:{mn}, a built-in method a program's class defines"
    let rjson := Json.mkObj [("t", "class"), ("id", cid), ("args", Json.arr #[])]
    let some renv ← T.receiverEnv rjson o | throw s!"&:{mn}: the receiver's view unknown"
    return .builtin mn (← T.tyOrTop (← field mj "ret") renv)
  unless (T.qclass o).any (· ≥ 2) && (T.modCopies o).isNone && (← str (← field mj "synth")) == "None" do
    throw s!"&:{mn} of a method out of range"
  pure (.program (← T.modelName mj))

/-- The calls a tree has that pass keyword arguments: their nodes' ids,
their positional arguments' count and their keywords. -/
partial def kwCalls : Json → List (Nat × Nat × List String)
  | .obj kvs =>
    let here : List (Nat × Nat × List String) := match kvs.get? "id", kvs.get? "kind" with
      | some (.num n), some (.obj k) => match k.get? "Call" with
        | some (.obj c) => match c.get? "args" with
          | some (.arr as) =>
            let kws := as.toList.filterMap fun a => match a.getObjVal? "Keyword" with
              | .ok kv => (kv.getObjValAs? String "name").toOption
              | .error _ => none
            let npos := (as.toList.filter fun a => (a.getObjVal? "Positional").toOption.isSome).length
            if kws.isEmpty then [] else [(n.mantissa.toNat, npos, kws)]
          | _ => []
        | _ => []
      | _, _ => []
    here ++ kvs.toList.flatMap fun (_, v) => kwCalls v
  | .arr xs => xs.toList.flatMap kwCalls
  | _ => []

/-- Which of a method's parameters a call gives: its positional arguments
the first ones, its keyword ones by name; none if the keywords are not in
the parameters' order (the call would evaluate them in another). -/
def givenParams (pjs : List Json) (npos : Nat) (kws : List String) : M (Option (List Nat)) := do
  let names ← pjs.mapM fun p => do str (← field p "name")
  let mut out := List.range npos
  for k in kws do
    let some i := names.idxOf? k | throw s!"a keyword argument {k} of no parameter"
    if out.any (· ≥ i) then return none
    out := out ++ [i]
  pure (some out)

/-- Each lambda's own names (its parameters and its own locals) made its
own (`x@λk`): a block's parameter of the method met after a lambda that
has one of its name is another local for the Rust checker, and the
model's lambda takes no local of its method for its own. -/
partial def ownLambdaNames : Expr → StateM Nat Expr
  | .lambda ps own ret b => do
    let k ← get
    set (k + 1)
    let m := (ps ++ own).map fun (x, _) => (x, s!"{x}@λ{k}")
    let b ← ownLambdaNames (renameLocals m b)
    let r := fun (xs : List (String × Ty)) => xs.map fun (x, t) => ((m.lookup x).getD x, t)
    return .lambda (r ps) (r own) ret b
  | .assign x e => return .assign x (← ownLambdaNames e)
  | .callBlk r f ts as ps b => return .callBlk (← ownLambdaNames r) f ts (← as.mapM ownLambdaNames) ps (← ownLambdaNames b)
  | .rescue b x h e => return .rescue (← ownLambdaNames b) x (← ownLambdaNames h) (← ownLambdaNames e)
  | .setField f e => return .setField f (← ownLambdaNames e)
  | .ret e => return .ret (← ownLambdaNames e)
  | .raise e => return .raise (← ownLambdaNames e)
  | .brk e => return .brk (← ownLambdaNames e)
  | .nxt e => return .nxt (← ownLambdaNames e)
  | .isNil e => return .isNil (← ownLambdaNames e)
  | .isA e a => return .isA (← ownLambdaNames e) a
  | .isC e d => return .isC (← ownLambdaNames e) d
  | .eqNil e => return .eqNil (← ownLambdaNames e)
  | .neNil e => return .neNil (← ownLambdaNames e)
  | .eqTrue e => return .eqTrue (← ownLambdaNames e)
  | .eqFalse e => return .eqFalse (← ownLambdaNames e)
  | .not e => return .not (← ownLambdaNames e)
  | .new k ts as => return .new k ts (← as.mapM ownLambdaNames)
  | .superInit d as => return .superInit d (← as.mapM ownLambdaNames)
  | .yield as => return .yield (← as.mapM ownLambdaNames)
  | .prim n as ps t => return .prim n (← as.mapM ownLambdaNames) ps t
  | .call r f ts as => return .call (← ownLambdaNames r) f ts (← as.mapM ownLambdaNames)
  | .callProc f as => return .callProc (← ownLambdaNames f) (← as.mapM ownLambdaNames)
  | .seq a b => return .seq (← ownLambdaNames a) (← ownLambdaNames b)
  | .while a b => return .while (← ownLambdaNames a) (← ownLambdaNames b)
  | .and a b => return .and (← ownLambdaNames a) (← ownLambdaNames b)
  | .or a b => return .or (← ownLambdaNames a) (← ownLambdaNames b)
  | .ensure a b => return .ensure (← ownLambdaNames a) (← ownLambdaNames b)
  | .ite c t e => return .ite (← ownLambdaNames c) (← ownLambdaNames t) (← ownLambdaNames e)
  | e => return e

/-- Whether an expression tests or loops (what may narrow a path). -/
partial def narrows : Expr → Bool
  | .ite .. | .while .. | .isNil _ | .isA .. | .isC .. | .eqNil _ | .neNil _ | .eqTrue _ | .eqFalse _
  | .and .. | .or .. | .not _ => true
  | .assign _ e | .setField _ e | .ret e | .raise e | .brk e | .nxt e => narrows e
  | .new _ _ as | .superInit _ as | .yield as | .prim _ as _ _ => as.any narrows
  | .call r _ _ as => narrows r || as.any narrows
  | .callBlk r _ _ as _ b => narrows r || as.any narrows || narrows b
  | .seq a b => narrows a || narrows b
  | .rescue .. | .ensure .. => true
  | .lambda _ _ _ b => narrows b
  | .callProc f as => narrows f || as.any narrows
  | _ => false

/-! ### Locals the model and the Rust checker see differently -/

/-- What the walk of a method's body (`daWalk`) knows: the locals
assigned on every path so far (none: control does not get here). -/
abbrev LM := M

structure DA where
  out : Option (List String)
  tt : Option (List String)
  ff : Option (List String)

def DA.plain (s : Option (List String)) : DA := ⟨s, s, s⟩

def daJoin : Option (List String) → Option (List String) → Option (List String)
  | none, b => b
  | a, none => a
  | some a, some b => some (a.filter (b.contains ·))

/-- Out of range: a read of a local not assigned on every path before it
(the Rust checker reads it as `T?`, the model's environment has no entry
for it). The walk knows no narrowing, so it walks the branches a test
makes dead too: stricter than the model there. -/
partial def daWalk (inBlk : List String) (s : Option (List String)) (e : Expr) : LM DA := do
  let some S := s | return DA.plain none
  let seqArgs (S : List String) (as : List Expr) : LM (Option (List String)) :=
    as.foldlM (fun acc a => do match acc with
      | none => pure none
      | some S => pure (← daWalk inBlk (some S) a).out) (some S)
  match e with
  | .var x _ =>
    unless S.contains x do throw s!"a read of {x}, not assigned on every path before it"
    pure (.plain s)
  | .assign x v =>
    let r ← daWalk inBlk s v
    pure (.plain (r.out.map (fun S => if S.contains x then S else x :: S)))
  | .setField _ v | .isNil v | .isA v _ | .isC v _ | .eqNil v | .neNil v | .eqTrue v | .eqFalse v =>
    pure (.plain (← daWalk inBlk s v).out)
  | .ret v | .raise v | .brk v | .nxt v => let _ ← daWalk inBlk s v; pure (.plain none)
  -- A lambda: its body where it may run (the locals assigned here, its
  -- parameters); making it assigns nothing.
  | .lambda ps _ _ b =>
    let _ ← daWalk inBlk (some (S ++ ps.map (·.1))) b
    pure (.plain s)
  | .callProc f as =>
    match (← daWalk inBlk s f).out with
    | none => pure (.plain none)
    | some S => pure (.plain (← seqArgs S as))
  | .rescue b x h els =>
    let rb ← daWalk inBlk s b
    let re ← daWalk inBlk rb.out els
    -- The handler: what held before the body, and the exception.
    let rh ← daWalk inBlk (some (x :: S)) h
    pure (.plain (daJoin re.out rh.out))
  | .ensure b e =>
    let rb ← daWalk inBlk s b
    let re ← daWalk inBlk (some S) e
    let ea := e.assigned
    pure (.plain (match rb.out, re.out with
      | some Sb, some Se => some (Sb.filter fun x => !ea.contains x || Se.contains x)
      | _, _ => none))
  | .absurd => pure (.plain none)
  | .new _ _ as | .superInit _ as | .yield as | .prim _ as _ _ => pure (.plain (← seqArgs S as))
  | .call r _ _ as =>
    match (← daWalk inBlk s r).out with
    | none => pure (.plain none)
    | some S => pure (.plain (← seqArgs S as))
  | .callBlk r _ _ as ps b =>
    let some S ← (do match (← daWalk inBlk s r).out with
        | none => pure none
        | some S => seqArgs S as) | pure (.plain none)
    let _ ← daWalk inBlk (some (S ++ ps)) b
    pure (.plain (some S))
  | .seq a b =>
    let ra ← daWalk inBlk s a
    daWalk inBlk ra.out b
  | .ite c t f =>
    let rc ← daWalk inBlk s c
    let rt ← daWalk inBlk rc.tt t
    let rf ← daWalk inBlk rc.ff f
    pure (.plain (daJoin rt.out rf.out))
  | .while c b =>
    let rc ← daWalk inBlk s c
    let _ ← daWalk inBlk rc.tt b
    pure (.plain rc.ff)
  | .and a b =>
    let ra ← daWalk inBlk s a
    let rb ← daWalk inBlk ra.tt b
    pure ⟨daJoin ra.ff rb.out, rb.tt, daJoin ra.ff rb.ff⟩
  | .or a b =>
    let ra ← daWalk inBlk s a
    let rb ← daWalk inBlk ra.ff b
    pure ⟨daJoin ra.tt rb.out, daJoin ra.tt rb.tt, rb.ff⟩
  | .not a =>
    let ra ← daWalk inBlk s a
    pure ⟨ra.out, ra.ff, ra.tt⟩
  | _ => pure (.plain s)

/-- The names of a method by where the Rust checker declares them, in
source order: the method's (`method`: its parameters and the names it
assigns first), the blocks' own (assigned first in a block), and block
parameters; `cur` the names the enclosing blocks declare. -/
structure Scopes where
  method : List String
  blockLocals : List String := []
  params : List String := []
  cur : List String := []
  /-- The names lambdas declare (their own): another lambda may use them
  again, the method or a block not. -/
  lambdaLocals : List String := []
  /-- In a lambda made in a block run in place (a yielding method's, a
  built-in's): the parameters and own locals of the blocks around it.
  Quarz makes them anew at each run of the block, and a lambda keeps the
  ones of the run that made it; the model's are locals of the method,
  one cell each, which every run assigns (quarz#1494). A lambda that
  reads or assigns one is out of range. -/
  perRun : List String := []
  /-- In a lambda: the names in scope where it is made (the method's, the
  blocks', the lambdas' around it), which its body reads and assigns as
  the same locals. A parameter of a block in the lambda named like one
  is another local for the Rust checker, hiding it, and the same one
  for the model (quarz#1496): out of range, as outside a lambda. -/
  around : List String := []

/-- Out of range: a name that is two locals for the Rust checker and one
for the model, which declares a name once per method (docs/02 §6: a
local first assigned in a block is the block's own; a block parameter
is the block's and hides an outer name). Dead code counts: the model
declares a name where it is first written. -/
partial def scopeWalk (inBlock : Bool) (e : Expr) : StateT Scopes M Unit := do
  let walk := scopeWalk inBlock
  match e with
  | .var x _ =>
    if (← get).perRun.contains x then throw s!"{x}: a block's own local or parameter read in a lambda made in the block"
  | .assign x v =>
    walk v
    let st ← get
    if st.perRun.contains x then throw s!"{x}: a block's own local or parameter read in a lambda made in the block"
    if st.method.contains x || st.cur.contains x then return
    if st.blockLocals.contains x || st.params.contains x || st.lambdaLocals.contains x then
      throw s!"{x}: two locals for the Rust checker (a block's own, and another)"
    if inBlock then set { st with blockLocals := st.blockLocals ++ [x], cur := st.cur ++ [x] }
    else set { st with method := st.method ++ [x] }
  | .callBlk r _ _ as ps b =>
    walk r; for a in as do walk a
    let st ← get
    for p in ps do
      if st.method.contains p || st.cur.contains p || st.blockLocals.contains p
          || st.around.contains p then
        throw s!"{p}: a block parameter named like another local"
    set { st with params := st.params ++ ps, cur := st.cur ++ ps }
    scopeWalk true b
    modify fun st' => { st' with cur := st.cur }
  | .setField _ v | .isNil v | .isA v _ | .isC v _ | .eqNil v | .neNil v | .eqTrue v | .eqFalse v | .ret v
  | .raise v | .brk v | .nxt v | .not v => walk v
  | .new _ _ as | .superInit _ as | .yield as | .prim _ as _ _ => for a in as do walk a
  | .call r _ _ as => walk r; for a in as do walk a
  | .seq a b | .while a b | .and a b | .or a b => walk a; walk b
  | .ite c t f => walk c; walk t; walk f
  | .lambda ps own _ b =>
    -- Its body, a scope of its own as a method's (from its parameters); its
    -- names, a local of the method (or a block) of the same name is
    -- another (out of range, as a block's own); another lambda may use them.
    let st ← get
    let mine := (ps ++ own).map (·.1)
    for x in mine do
      if st.method.contains x || st.cur.contains x || st.blockLocals.contains x || st.params.contains x then
        throw s!"{x}: a lambda's own local named like another"
    -- (A block's own local or parameter out of scope here, the block
    -- closed, is another local for the Rust checker: out of range if the
    -- body assigns it.)
    let closed := (st.blockLocals ++ st.params).filter fun x => !st.cur.contains x && !st.method.contains x
    let ((), inner) ← (scopeWalk false b).run
      { method := ps.map (·.1), blockLocals := closed, lambdaLocals := st.lambdaLocals,
        perRun := (st.perRun ++ st.cur).filter fun x => !ps.any (·.1 == x), around := st.around ++ st.method ++ st.cur }
    set { st with lambdaLocals := (st.lambdaLocals ++ mine ++ inner.lambdaLocals).eraseDups }
  | .callProc f as => walk f; for a in as do walk a
  | .rescue b x h els =>
    walk b
    -- (A clause's variable is a local of its own, named apart.)
    walk (.assign x .nil); walk h; walk els
  | .ensure b e => walk b; walk e
  | _ => pure ()

def localsInRange (params : List String) (body : Expr) : M Unit := do
  let _ ← daWalk [] (some params) body
  let _ ← (scopeWalk false body).run { method := params }

/-- What a `case/in` or a match on an open type raises when nothing
matches: a `NoMatchingPatternError` (made by the run time: opaque). -/
def noMatchE (T : Tables) : M Expr := do
  let some cid ← T.classId "NoMatchingPatternError" | throw "no NoMatchingPatternError"
  let some q := T.qclass cid | throw "NoMatchingPatternError out of range"
  pure (.raise (.prim "new" [] [] [.cls q []]))

/-! ### Patterns (docs/01 §11) as tests -/

/-- A pattern compiled against a subject, matching and binding in the
order the compiled program does (a binding is made when it is reached,
and kept if a later part fails): `test`, which makes the bindings
before its last class or value test (none: it matches every value),
then `post`, the bindings after it, made once it matched; the names it
binds with their declared types; the temporaries it assigns; and what a
capture of it gets (Rust's narrowed type). -/
structure PatC where
  test : Option Expr
  post : Expr
  names : List (String × Ty)
  tmps : List (String × Ty)
  yes : Ty

/-- An expression's assignments renamed (a pattern's test and
assignments: the bindings made before a later part's test are in it). -/
def renameAssigns (r : String → String) : Expr → Expr
  | .assign x e => .assign (r x) (renameAssigns r e)
  | .seq a b => .seq (renameAssigns r a) (renameAssigns r b)
  | .and a b => .and (renameAssigns r a) (renameAssigns r b)
  | .or a b => .or (renameAssigns r a) (renameAssigns r b)
  | .not a => .not (renameAssigns r a)
  | .ite c t e => .ite (renameAssigns r c) (renameAssigns r t) (renameAssigns r e)
  | e => e

/-- The names a pattern binds, renamed (`m`), in its assignments too. -/
def PatC.rename (c : PatC) (m : List (String × String)) : PatC :=
  let r (x : String) : String := ((m.find? (·.1 == x)).map (·.2)).getD x
  let names := c.names.map fun (x, t) => (r x, t)
  { c with test := c.test.map (renameAssigns r), post := renameAssigns r c.post, names := names }

/-- `x` then `y`, as one match: `x`'s bindings after its test come before
`y`'s test. -/
def PatC.conj (x y : Option Expr × Expr) : Option Expr × Expr :=
  match y.1 with
  | none => (x.1, .seq x.2 y.2)
  | some t2 =>
    let t2 := Expr.seq x.2 t2
    (some (match x.1 with | some t1 => .and t1 t2 | none => t2), y.2)

/-- A test (none: always true) as an expression. -/
def PatC.testOr (t : Option Expr) : Expr := t.getD .tru

/-- Whether a method is one a program's extension gives an opaque
built-in class (quarz#1810): by its file, a unit's that is not a std
module's. -/
def Tables.programExtOnBuiltin (T : Tables) (m : Json) : M Bool := do
  pure ((← field m "extension") != .null && T.builtins.contains (← nat (← field m "owner")) &&
    (m.getObjValAs? Nat "file").toOption.any T.programFiles.contains)

/-- Rust's subclass relation, by class ids. -/
def rsub (T : Tables) (c d : Nat) : M Bool := do
  let mut x := c
  for _ in [0:T.classes.size + 1] do
    if x == d then return true
    match ← field (← T.cls x) "superclass" with
    | .null => return false
    | sj => x ← nat (← field sj "id")
  pure false

/-- Whether a built-in call of the method `m`, named `name`, on a value
of the class `rcid` (`none`: a receiver whose class is not known, any
class) may not dispatch as Quarz does (quarz#1803): a program's class
related to the class (above it or below) defines a method of the name,
or a program's module does (a class below may include it). Not `m`
itself, nor a method of a class at or above `m`'s own, which `m` stands
in front of (`Object`'s are a class of the model's). With `own`, not
the prelude's method of a built-in class either (`String#==` for
`Object#==`: it has the declaration of the one it overrides, and a
built-in call is typed by its declaration alone; a std module's
method, written in Quarz, counts as the program's do); a prelude module's
method asks without it, as it did. -/
def Tables.definedByRelated (T : Tables) (m : Json) (name : String) (rcid : Option Nat)
    (own : Bool := false) : M Bool := do
  let mid ← nat (← field m "id")
  let mo ← nat (← field m "owner")
  T.methods.anyM fun m' => do
    unless (← str (← field m' "name")) == name do return false
    let o ← nat (← field m' "owner")
    if (T.modCopies o).isSome then return true
    if (T.qclass o).isNone || (← nat (← field m' "id")) == mid || (← rsub T mo o) then return false
    if own && !((m'.getObjValAs? Nat "file").toOption.any T.unitFiles.contains) then return false
    match rcid with
    | some r => pure ((← rsub T o r) || (← rsub T r o))
    | none => pure true

/-- The classes a built-in call's receiver may be a value of, for
`definedByRelated`: each class of the receiver node's type (`nil` runs
no program's method); `none` for a receiver of a module's type or of
another type (a type parameter's, a class's object), and for an
implicit one where `self`'s
class is not known (`selfTy`: a module's method, where it is of the
module's type, and a class method). At a unit's top level `self` is
its main class's object, which no class is below. -/
def Tables.receiverClasses (T : Tables) (recvJ : Json) (selfTy : Option Json) : M (List (Option Nat)) := do
  -- (A module's type: the classes that include it are not below it by
  -- the superclass chain; any class.)
  let classOf (tj : Json) : Option Nat :=
    if (tj.getObjValAs? String "t").toOption == some "class" then
      (tj.getObjValAs? Nat "id").toOption.bind fun i =>
        match T.classes.find? (fun c => (c.getObjValAs? Nat "id").toOption == some i) with
        | some c => if (c.getObjValAs? String "kind").toOption == some "Module" then none else some i
        | none => none
    else none
  match (recvJ.getObjVal? "id").toOption with
  -- (`self`'s type, where it is known: a module's in a module's method.)
  | none => pure [selfTy.bind classOf]
  | some rid => do
    match T.nodeTypes.getObjVal? (toString (← nat rid)) with
    | .ok tj =>
      if (tj.getObjValAs? String "t").toOption == some "union" then
        pure (((tj.getObjValAs? (Array Json) "members").toOption.getD #[]).toList.filterMap fun mj =>
          if (mj.getObjValAs? String "t").toOption == some "nil" then none else some (classOf mj))
      else pure [classOf tj]
    | .error _ => pure [none]

/-- A built-in call of `m` is out of range where a program's method of
the name may run instead on its receiver (`definedByRelated`, for each
class of `receiverClasses`). -/
def Tables.dispatchesAsBuiltin (T : Tables) (m : Json) (name : String) (recvJ : Json) (selfTy : Option Json) :
    M Unit := do
  -- (A `Kernel` function is not a method of the receiver: a class's
  -- method of its name does not run in its place, docs/01 §2.)
  if (← nat (← field m "owner")) == T.kernelId then return
  for rc in ← T.receiverClasses recvJ selfTy do
    if ← T.definedByRelated m name rc (own := true) then
      throw (if recvJ == .null then s!"a built-in {name} on self a program's class defines"
        else s!"a built-in {name} a program's class defines")

/-- The implicit receiver's view of the owner of the built-in method `m`
(quarz#1796): the one an explicit `self` gets (`receiverEnv`), of the
type `sj` that `self` has in the method (`Where.selfTy`). Only for a
signature that reads the view (a type parameter, `Self`): any other
call is as it was, without one. -/
def Tables.implicitView (T : Tables) (selfTy : Option Json) (m : Json) :
    M (Option (List (Nat × Ty))) := do
  let some sj := selfTy | return none
  let sig := Json.arr #[← field m "params", ← field m "ret", ← field m "block"]
  if (sig.compress.splitOn "\"t\":\"param\"").length ≤ 1 then return none
  T.receiverEnv sj (← nat (← field m "owner"))

/-- Whether `d` is in `c`'s linearization (a superclass, or a module it
includes, by Rust ids). -/
def Tables.inChain (T : Tables) (c d : Nat) : M Bool := do
  (← arr (← field (← T.cls c) "ancestors")).anyM fun a => do pure ((← nat (← field a "id")) == d)

/-- The variants of an enum (by Rust ids). -/
def variantsOf (T : Tables) (cid : Nat) : M (List Json) :=
  T.classes.toList.filterM fun d => do
    match ← field d "superclass" with
    | .null => pure false
    | s => pure ((← nat (← field s "id")) == cid && (← str (← field d "kind")) == "Variant")

def patMembers (st : Json) : M (List Json) := do
  match ← str (← field st "t") with
  | "union" => pure (← arr (← field st "members")).toList
  | _ => pure [st]

/-- A class by its name, as a pattern names it. -/
def classNamed (T : Tables) (full : String) : M Json := do
  let cands ← T.classes.toList.filterM fun c => do
    let n ← str (← field c "name")
    pure (n == full || n.endsWith ("::" ++ full))
  let [c] := cands | throw s!"pattern class {full}"
  pure c

def classAtom (T : Tables) (cid : Nat) : M Atom := do
  -- (As `testTarget` refuses it.)
  if (T.modCopies cid).isSome then throw "a test of a program's module"
  match ← T.ty (Json.mkObj [("t", "class"), ("id", cid), ("args", Json.arr #[])]) with
  | [a] => pure a
  | _ => throw s!"pattern class {cid}"

/-- A class a test names (its Rust id and atom). -/
def patClassOf (T : Tables) (c : Json) : M (Nat × Atom) := do
  let cid ← nat (← field c "id")
  unless (← arr (← field c "type_params")).isEmpty do throw "a pattern of a generic class"
  if (← str (← field c "kind")) == "Enum" then throw "a pattern of an enum"
  -- (`Shareable`: the model's `Object`, which every value is; Rust's test
  -- sees the class.)
  if (← str (← field c "name")) == "Shareable" then throw "a pattern of Shareable"
  pure (cid, ← classAtom T cid)

/-- A pattern's class, by its name. -/
def patClass (T : Tables) (names : Json) : M (Nat × Atom) := do
  let ns ← (← arr (← field names "names")).toList.mapM str
  patClassOf T (← classNamed T ("::".intercalate ns))

/-- What a match by the classes `targets` narrows `st` to (Rust's
`split_by_type`, enums as their variants): a member below a target
stays, a target below a member comes in. -/
def splitYes (T : Tables) (st : Json) (targets : List (Nat × Option Atom)) : M Ty := do
  let ms ← patMembers st
  let expanded ← ms.flatMapM fun m => do
    if (← str (← field m "t")) != "class" then return [m]
    let c ← T.cls (← nat (← field m "id"))
    if (← str (← field c "kind")) != "Enum" then return [m]
    (← variantsOf T (← nat (← field c "id"))).mapM fun d => do
      pure (Json.mkObj [("t", "class"), ("id", ← nat (← field d "id")), ("args", Json.arr #[])])
  let mut out : Ty := []
  for m in expanded do
    match ← str (← field m "t") with
    | "class" =>
      let mid ← nat (← field m "id")
      if ← targets.anyM fun (pid, _) => rsub T mid pid then out := out ++ (← T.ty m)
      else
        for (pid, a) in targets do
          if ← rsub T pid mid then
            -- Rust adds the class only when it is below the member with its
            -- arguments (`IntBox` for `Box[Int]`, not `Box[String]`): out of
            -- range rather than followed through the chain's arguments.
            unless (← arr (← field m "args")).isEmpty do throw "a capture on a generic member"
            let some a := a | throw s!"type {← str (← field (← T.cls pid) "name")}"
            out := out ++ [a]
    | t => throw s!"a pattern on a {t} subject"
  pure out.eraseDups

/-- A built-in class's Rust id, by name. -/
def builtinId (T : Tables) (n : String) : M (Option Nat) := do
  match ← T.classes.toList.findM? fun c => do pure ((← str (← field c "name")) == n) with
  | some c => pure (some (← nat (← field c "id")))
  | none => pure none

/-- Whether a field's pattern matches every value of the field's declared
type (Rust's `field_pattern_irrefutable`). -/
partial def irrefutable (T : Tables) (p : Json) (fty : Json) : M Bool := do
  let (k, v) ← variant (← field p "kind")
  match k with
  | "Bind" => pure true
  | "Capture" => match (← arr v).toList with
    | [inner, _] => irrefutable T inner fty
    | _ => pure false
  | "Const" =>
    if (← str (← field fty "t")) != "class" then return false
    let (pid, _) ← patClass T v
    rsub T (← nat (← field fty "id")) pid
  | _ => pure false

mutual

/-- Pattern `p` against the subject `rd` (read at a type) of Rust type
`st` (`stTy` in the model); `base` names its temporaries. `trusted`: the
value is known to be of the pattern's class (a field pattern Rust counts
as irrefutable), so a class test tests nothing. -/
partial def compilePat (T : Tables) (base : String) (rd : Ty → Expr) (st : Json) (stTy : Ty)
    (p : Json) (trusted : Bool := false) : M PatC := do
  let (k, v) ← variant (← field p "kind")
  match k with
  | "Bind" =>
    let x ← str v
    if x == "_" then pure ⟨none, .nil, [], [], stTy⟩
    else pure ⟨none, .assign x (rd stTy), [(x, stTy)], [], stTy⟩
  | "Capture" =>
    let [inner, x] := (← arr v).toList | throw "a capture"
    let x ← str x
    let c ← compilePat T base rd st stTy inner trusted
    let (test, post) := PatC.conj (c.test, c.post) (none, .assign x (rd c.yes))
    pure ⟨test, post, c.names ++ [(x, c.yes)], c.tmps, c.yes⟩
  | "Alt" =>
    let cs ← (List.range (← arr v).size).zip (← arr v).toList |>.mapM fun (i, q) =>
      compilePat T s!"{base}|{i}" rd st stTy q
    unless cs.all (·.names.isEmpty) do throw "a binding in an alternative"
    let yes := (cs.flatMap (·.yes)).eraseDups
    -- (An alternative binds nothing: its `post` assigns temporaries only.)
    if cs.any (·.test.isNone) then return ⟨none, .nil, [], cs.flatMap (·.tmps), yes⟩
    match cs.filterMap (·.test) with
    | t :: ts => pure ⟨some (ts.foldl .or t), .nil, [], cs.flatMap (·.tmps), yes⟩
    | [] => throw "an empty alternative"
  | "Value" =>
    let r := rd stTy
    let some intId ← builtinId T "Int" | throw "no Int"
    let some floatId ← builtinId T "Float" | throw "no Float"
    let num : M PatC := do
      -- Rust's `numeric_widen`: another numeric class's equal number
      -- matches too (docs/02 §6); the model's test of equality is opaque.
      let some integerId ← builtinId T "Integer" | throw "no Integer"
      let yes ← splitYes T st [(intId, some .int), (integerId, none), (floatId, some .float)]
      pure ⟨some (.and (.or (.isA r .int) (.isA r .float)) (.prim "===" [] [] [.bool])), .nil, [], [], yes⟩
    match ← variant (← field v "kind") with
    -- (A literal pattern compares structurally, no `==` of the subject's:
    -- the tests that narrow whatever the subject's type.)
    | ("Nil", _) =>
      let some nilId ← builtinId T "Nil" | throw "no Nil"
      pure ⟨some (.isNil r), .nil, [], [], ← splitYes T st [(nilId, some .nil)]⟩
    | ("True", _) =>
      let some bid ← builtinId T "Bool" | throw "no Bool"
      pure ⟨some (.and (.isA r .bool) (.eqTrue (rd [.bool]))), .nil, [], [],
        ← splitYes T st [(bid, some .bool)]⟩
    | ("False", _) =>
      let some bid ← builtinId T "Bool" | throw "no Bool"
      pure ⟨some (.and (.isA r .bool) (.eqFalse (rd [.bool]))), .nil, [], [],
        ← splitYes T st [(bid, some .bool)]⟩
    | ("Int", _) => num
    | ("Float", _) => num
    | ("Str", parts) =>
      unless (← (← arr parts).toList.allM fun q => do pure ((← variant q).1 == "Lit")) do
        throw "an interpolated string pattern"
      let some sid ← builtinId T "String" | throw "no String"
      pure ⟨some (.and (.isA r .str) (.prim "===" [] [] [.bool])), .nil, [], [],
        ← splitYes T st [(sid, some .str)]⟩
    | (k, _) => throw s!"a {k} value pattern"
  | "Const" =>
    let (pid, a) ← patClass T v
    let yes ← splitYes T st [(pid, some a)]
    -- A dead arm: Rust declares the pattern's class (`dead_arm_type`).
    let yes := if yes.isEmpty then [a] else yes
    if trusted then pure ⟨none, .nil, [], [], yes⟩
    else pure ⟨some (.isA (rd stTy) a), .nil, [], [], yes⟩
  | "ConstArray" =>
    let [path, ap] := (← arr v).toList | throw "a ConstArray"
    unless (← arr (← field ap "post")).isEmpty && (← field ap "rest") == .null do
      throw "a rest in a field pattern"
    let pats := (← arr (← field ap "pre")).toList
    fieldsPat T base rd st stTy path trusted fun fields => do
      unless fields.length == pats.length do throw "a field pattern of another arity"
      pure (fields.zip pats |>.map fun (f, q) => (f, q, false))
  | "ConstHash" =>
    let [path, hp] := (← arr v).toList | throw "a ConstHash"
    unless (← field hp "rest") == .null do throw "a rest in a field pattern"
    let pairs := (← arr (← field hp "pairs")).toList
    fieldsPat T base rd st stTy path trusted fun fields => pairs.mapM fun pr => do
      let key ← str (← field pr "key")
      let some f ← fields.findM? fun f => do pure ((← str (← field f "name")) == key)
        | throw s!"no field {key}"
      let q ← match ← field pr "pattern" with
        | .null => pure (Json.mkObj [("kind", Json.mkObj [("Bind", key)])])
        | q => pure q
      pure (f, q, true)
  | k => throw s!"a {k} pattern"

/-- `C(...)`: a class test, then each field (in the pattern's order, as
the compiled program reads them) read into a temporary of its declared
type and matched; a named field's pattern Rust counts as irrefutable
tests no class. -/
partial def fieldsPat (T : Tables) (base : String) (rd : Ty → Expr) (st : Json) (stTy : Ty)
    (path : Json) (trusted : Bool) (pick : List Json → M (List (Json × Json × Bool))) : M PatC := do
  let (pid, a) ← patClass T path
  let cj ← T.cls pid
  let kind ← str (← field cj "kind")
  unless kind == "Data" || kind == "Variant" do throw "a field pattern on a class"
  let fields := (← arr (← field cj "fields")).toList
  -- The compiled program reads the fields themselves: a method of the
  -- class (or above) named like one, other than its reader, is out of
  -- range (the model reads through the method).
  for f in fields do
    let fname ← str (← field f "name")
    if ← T.methods.anyM fun m => do
        if (← str (← field m "name")) != fname || (← field m "singleton") == .bool true then return false
        if !(← rsub T pid (← nat (← field m "owner"))) then return false
        pure ((← str (← field m "synth")) != s!"FieldGet(\"{fname}\")") then
      throw s!"a field pattern on a class defining {fname}"
  let yes ← splitYes T st [(pid, some a)]
  let mut acc : Option Expr × Expr := (if trusted then none else some (.isA (rd stTy) a), .nil)
  let mut names : List (String × Ty) := []
  let mut tmps : List (String × Ty) := []
  let mut i := 0
  for (f, q, byType) in ← pick fields do
    let fname ← str (← field f "name")
    let ftyJ ← field f "type"
    let fty ← T.ty ftyJ
    let tmp := s!"{base}.{i}"
    i := i + 1
    let irr ← if byType then irrefutable T q ftyJ else pure false
    let c ← compilePat T tmp (fun t => .var tmp t) ftyJ fty q irr
    if T.overloads.any (·.1 == fname) then throw s!"a field pattern reading an overloaded {fname}"
    acc := PatC.conj acc (none, .assign tmp (.call (rd [a]) fname [] []))
    acc := PatC.conj acc (c.test, c.post)
    names := names ++ c.names
    tmps := tmps ++ [(tmp, fty)] ++ c.tmps
  pure ⟨acc.1, acc.2, names, tmps, if yes.isEmpty then [a] else yes⟩

end


/-- The kind of each node of a piece of the tree, by its id. -/
partial def nodeKinds : Json → List (Nat × String)
  | .obj kvs =>
    (match (kvs.get? "id").bind (·.getNat?.toOption), kvs.get? "kind" with
      | some i, some (.obj ks) => (ks.toList.head?.map fun (k, _) => (i, k)).toList
      | some i, some (.str k) => [(i, k)]
      | _, _ => []) ++
    -- (A compound assignment's reader's and operator's call nodes, format
    -- 15, quarz#1517: the compound assignment's.)
    ((["reader_id", "op_id"].filterMap fun f => (kvs.get? f).bind (·.getNat?.toOption)).map
      (·, "OpAssign")) ++
    kvs.toList.flatMap fun (_, v) => nodeKinds v
  | .arr xs => xs.toList.flatMap nodeKinds
  | _ => []

/-- The classes whose `<=>` are natives only (std's declarations: every
`def <=>` of the class is a `native def`), which raise on a value of
another class instead of reading it as one of theirs. `Date` and
`Decimal` are not: their `<=>` are written in Quarz. -/
def nativeCompared : List String :=
  ["Int", "Float", "Integer", "String", "Symbol", "Duration", "Bytes", "Time"]

/-- A call that reaches the run time's test of a range (`range_covers`:
`lo <=> v`, then `v <=> hi`) with a value its declaration types `Object`
(quarz#1413): `Range#include?` and `Range#===`, and `Enumerable#include?`,
`Enumerable#member?`, `Object#===` on a receiver that may be a range at
run time. A `<=>` written in Quarz (a program's, `Date`'s, `Decimal`'s)
then runs on, or with, a value of another class than its parameter's:
the model, to which a built-in call is opaque, would agree with a
program that fails. In range only where no such `<=>` can be reached:
- the argument's type is the range's element type;
- or the element's class and the argument's are native-compared (a
  union of such for the argument): a native `<=>` raises on another
  class, and the test answers false;
- or the receiver is a range literal with a lower bound of a
  native-compared class: `lo <=> v` is a native's, and raises before
  `v <=> hi` is tried;
- or, for the three inherited methods, the receiver's type is a class
  other than `Object` and `Range` (not a module's type, a union or a
  type parameter): no range is a value of it. -/
def Tables.rangeReach (T : Tables) (m recvJ : Json) (args : List Json) : M (Option String) := do
  let name ← str (← field m "name")
  let cls (id : Option Nat) : Option Json := T.classes.find? fun c => (c.getObjValAs? Nat "id").toOption == id
  let cname (c : Option Json) : Option String := c.bind fun c => (c.getObjValAs? String "name").toOption
  let owner := cname (cls (m.getObjValAs? Nat "owner").toOption)
  if owner == some "Test::Assertions" && ["assert_includes", "refute_includes"].contains name then
    return some s!"a call of {name}, which tests a range with any value (quarz#1413)"
  let own := owner == some "Range" && ["include?", "==="].contains name
  let inherited := (owner == some "Enumerable" && ["include?", "member?"].contains name) ||
    (owner == some "Object" && name == "===")
  unless own || inherited do return none
  let nodeT (e : Json) : Json := ((e.getObjValAs? Nat "id").toOption.bind fun id =>
    (T.nodeTypes.getObjVal? (toString id)).toOption).getD .null
  let tcls (t : Json) : Option Json :=
    if (t.getObjValAs? String "t").toOption == some "class" then cls (t.getObjValAs? Nat "id").toOption else none
  let native (t : Json) : Bool := (cname (tcls t)).any nativeCompared.contains
  let nativeArg (t : Json) : Bool := native t ||
    ((t.getObjValAs? String "t").toOption == some "union" &&
      ((t.getObjValAs? (Array Json) "members").toOption.getD #[]).all native &&
      !((t.getObjValAs? (Array Json) "members").toOption.getD #[]).isEmpty)
  let why := some s!"a call of {name} that may test a range with a value of another class than its bounds' (quarz#1413)"
  let rt := nodeT recvJ
  match cname (tcls rt) with
  | some "Range" =>
    let lit := match recvJ.getObjVal? "kind" with
      | .ok k => match k.getObjVal? "Range" with
        | .ok r => match r.getObjVal? "lo" with
          | .ok .null | .error _ => false
          | .ok lo => native (nodeT lo)
        | .error _ => false
      | .error _ => false
    if lit then return none
    let [elem] := ((rt.getObjValAs? (Array Json) "args").toOption.getD #[]).toList | return why
    let [a] := args | return why
    let argT := nodeT a
    if argT != .null && (argT.compress == elem.compress || (native elem && nativeArg argT)) then return none
    return why
  | some n =>
    let kind := (tcls rt).bind fun c => (c.getObjValAs? String "kind").toOption
    if inherited && n != "Object" && kind != some "Module" then return none
    return why
  | none => return why

/-- Whether a type names a `shareable` procedure type, at any depth. -/
partial def namesShareableProc : Json → Bool
  | .obj kvs => kvs.get? "shareable" == some (.bool true) || kvs.toList.any fun (_, v) => namesShareableProc v
  | .arr xs => xs.any namesShareableProc
  | _ => false

/-- Every expression of the program: the sections of the tree that hold
syntax (the units' bodies, the definitions, the constants' initializers,
the fields' defaults). A pass over the program's expressions walks this,
never a list of sections of its own: a guard that walked two of the four
missed a call in a constant's initializer. -/
def programExprs (j : Json) : Json :=
  Json.arr (#["units", "definitions", "consts", "field_defaults"].map fun k =>
    (j.getObjVal? k).toOption.getD Json.null)

/-- How many syntax nodes a JSON value holds (an object with an `id`, a
`kind` and a `span`). The whole tree must hold as many as
`programExprs`: a section with syntax that it does not name is a
program the passes would read in part. -/
partial def syntaxNodes : Json → Nat
  | .obj kvs =>
    (if (kvs.get? "id").isSome && (kvs.get? "kind").isSome && (kvs.get? "span").isSome then 1 else 0) +
      kvs.toList.foldl (fun n (_, v) => n + syntaxNodes v) 0
  | .arr xs => xs.foldl (fun n v => n + syntaxNodes v) 0
  | _ => 0

/-- A built-in call's parameters, filled by the positional arguments in
order and the keyword ones by name (each typed by its parameter: the
built-in call takes them in source order), the rest with defaults. -/
def fillParams (args : List Json) (kws : List (String × Json)) (ps : List Json) (tyOf : Json → M Ty) :
    M (List Ty) := do
  let pos ← ps.filterM fun p => do pure ((← str (← field p "kind")) == "Positional")
  unless args.length ≤ pos.length do throw "more arguments than positional parameters"
  -- (`**opts` takes the keywords no parameter names: out of range.)
  if ← (pure !kws.isEmpty) <&&> ps.anyM (fun p => do pure ((← str (← field p "kind")) == "KeywordRest")) then
    throw "a keyword argument to a method with **"
  let given := pos.take args.length
  let mut used := given
  let mut tys ← given.mapM tyOf
  for (k, _) in kws do
    let some p ← ps.findM? (fun p => do pure ((← str (← field p "name")) == k && !used.contains p))
      | throw s!"a keyword argument {k} of no parameter"
    used := used ++ [p]
    tys := tys ++ [← tyOf p]
  for p in ps do
    unless used.contains p || (← field p "default") == .bool true do throw "a built-in call leaving a parameter"
  pure tys

/-- `Tables.rangeReach` over every call of the program (`programExprs`),
by the method the checker resolved it to; a call in a union call's
table by each of its entries. -/
def Tables.rangeReaches (T : Tables) (j : Json) : M (Option String) := do
  for (id, recvJ, args) in callNodes (programExprs j) do
    let mids := methodRefs ((T.calls.getObjVal? (toString id)).toOption.getD .null) ++
      methodRefs ((T.unionCalls.getObjVal? (toString id)).toOption.getD .null)
    for mid in mids.eraseDups do
      if let some why ← T.rangeReach (← T.method mid) recvJ args then return some why
  pure none

/-- A program with tasks is out of range: the model has no tasks, and
none of the rules for what may cross to one (`Shareable`, a `shareable`
procedure's captures, an object under construction: docs/03 §5), so its
agreement would be about each task's body run alone. Told from the
standard library's declarations, not from names. The task classes are
the prelude's classes with a type parameter bounded by `Shareable` (what
tasks pass each other: `Task`, `Channel`, `Atom`, `Task::Local`). A
program has tasks when
- an expression's type names a task class;
- a call's target, or an entry of a union call's table (a block checked
  once for each member records only the last check's target at the
  call), is a method of a task class (`Task.timeout`, whose block runs
  in a child task and is not `shareable`; `Task.sleep` too, which
  starts nothing: more than needed), has a `shareable` procedure in a
  parameter's or its block's type and no body in the tree (`Task.spawn`, `Task.blocking`, a scope's `spawn`, `Signal.trap`), or
  gives a value of a task class;
- but `Kernel`'s `at_exit`, whose block runs after the main code and
  outside every task: a lambda given to a built-in, in a program that
  has no task otherwise. -/
def Tables.tasks (T : Tables) (calls : Json) (unitFiles : List Nat) : M (Option String) := do
  let some shareable := T.classes.find? fun c => (c.getObjValAs? String "name").toOption == some "Shareable"
    | return none
  let sid ← nat (← field shareable "id")
  let mut crossing : List (Nat × String) := []
  for c in T.classes do
    let id ← nat (← field c "id")
    -- (The prelude's, by its file: not by the classes the tree's types
    -- name, which a call inside an extension of `Task` need not.)
    if !((c.getObjValAs? Nat "file").toOption.any unitFiles.contains) then
      for p in ← arr (← field c "type_params") do
        if (← arr (← field p "bounds")).any fun b =>
            (b.getObjValAs? String "t").toOption == some "class" && (b.getObjValAs? Nat "id").toOption == some sid then
          crossing := crossing ++ [(id, ← str (← field c "name"))]
  let named := classRefs T.nodeTypes
  if let some (_, n) := crossing.find? fun c => named.contains c.1 then
    return some s!"a program with tasks: a value of {n}"
  for mid in (methodRefs calls ++ methodRefs T.unionCalls).eraseDups do
    let mj ← T.method mid
    let name ← str (← field mj "name")
    let owner := (mj.getObjValAs? Nat "owner").toOption
    let ownerName := (T.classes.find? fun c => (c.getObjValAs? Nat "id").toOption == owner).bind
      fun c => (c.getObjValAs? String "name").toOption
    if let some (_, n) := crossing.find? fun c => some c.1 == owner then
      return some s!"a program with tasks: a call of {n}'s {name}"
    if name == "at_exit" && ownerName == some "Kernel" then continue
    -- (A method whose body is in the tree, a program's own or a required
    -- file's, with such a parameter starts no task but through a
    -- built-in one, which that body calls.)
    let own := (← field mj "native") != .bool true &&
      ((mj.getObjValAs? Nat "file").toOption.any unitFiles.contains)
    if !own && (namesShareableProc (← field mj "params") || namesShareableProc (← field mj "block")) then
      return some s!"a program with tasks: a call of {name}, which takes a shareable block"
    let gives := classRefs (← field mj "ret")
    if let some (_, n) := crossing.find? fun c => gives.contains c.1 then
      return some s!"a program with tasks: a call of {name}, which gives a {n}"
  pure none

/-- Whether built-in methods are declared alike: the same parameters
(names, kinds, defaults and types), result, block and no type parameters
of their own, of types that name no type parameter (`to_s` of `Int`
and of `String`). A call on a union receiver whose members' built-in
methods differ is typed by one of the declarations: right when they say
the same. -/
def Tables.sameDeclaration (T : Tables) (mids : List Nat) : M Bool := do
  let sigs ← mids.eraseDups.mapM fun mid => do
    let mj ← T.method mid
    let ps ← (← arr (← field mj "params")).toList.mapM fun p => do
      pure s!"{(← field p "name").compress} {(← field p "kind").compress} {(← field p "default").compress} {(← field p "type").compress}"
    pure s!"{ps} -> {(← field mj "ret").compress} {(← field mj "block").compress} {(← field mj "type_params").compress}"
  pure (sigs.eraseDups.length == 1 && sigs.all (fun x => (x.splitOn "\"param\"").length == 1))

/-- A call on a union receiver whose members answer with different
methods (quarz#1344, design §25): what the run time does with the
checker's table (`emit_call_by`), a chain of tests of the receiver's
class, in the table's order, each calling its member's method on the
receiver as the member's type, and a `TypeError` when none passes.
The model then checks each test (`testable`: that a value passing the
class test is of the member's type) and each call.
- The test is of the class alone, as the table's is (`rt_type`): an
  entry of an array's or a tuple's type, which the model's test would
  also test by its elements, is out of range.
- An entry's method is called as the run time calls it: an extension's
  by its own name (`name@ext<k>`, static), a class's own by its name on
  the member's class, where it must be the one the lookup finds (no
  nearer method of the name), or the entry is out of range.
- Out of range: a type parameter's entry (the checker keys it by its
  method's owner class without arguments), a built-in method, a
  block, keyword arguments, defaults, arguments that are not plain
  (each branch has its copy). -/
def unionCall (T : Tables) (id : Nat) (name : String) (recvJ : Json) (recv : Option Expr)
    (as : List Expr) (tbl : List Json) : CM Expr := do
  let some r := recv | throw s!"a call of {name} on self as a union"
  let rty ← T.nodeTy (← nat (← field recvJ "id"))
  -- (A type parameter among the members: the checker keys its entry by
  -- its method's owner class, which a non-generic class's entry cannot
  -- be told from.)
  if rty.any (·.isParam) then throw s!"a call of {name} on a union with a type parameter"
  -- (A value of a program's module's type: the chain's tests are class
  -- tests, out of range beside one as a written test is.)
  if let .ok rt := T.nodeTypes.getObjVal? (toString (← nat (← field recvJ "id"))) then
    if T.namesModule rt then throw s!"a call of {name} on a union naming a program's module"
    -- (A type parameter inside a member, `Box[T] | Cat` in a generic
    -- class: the model's test of `Box[T]` is not decided by the class.)
    if (rt.compress.splitOn "\"param\"").length > 1 then
      throw s!"a call of {name} on a union with a type parameter"
    -- (A member naming, at any depth, a type the model has as another:
    -- `Class` and `Shareable` are its `Object`, `Void` its `Nil`, a
    -- shareable procedure its procedure (`conflated`). The chain's tests
    -- are judged by the model on its own types: of a `Q[Class] |
    -- P[String]`, `Q` covariant, the entry is the model's `Q[Object]`,
    -- which every `Q` is, so the test of it would be one the class
    -- decides, where a `Q[String]` is no `Q[Class]`. As a written test
    -- of such a type is (`testTarget`): out of range.)
    -- (After the type parameters, which `conflated` holds of too.)
    if ← T.conflated false rt then
      throw s!"a call of {name} on a union naming Shareable, Void, a class object or a shareable procedure"
  -- (Two members of one class, `Box[Int] | Box[String]`: the table has
  -- one entry for the class, typed as the first member, where the run
  -- time's test is of the class for both.)
  let classes := rty.filterMap fun b => match b with
    | .cls k _ => some k
    | _ => none
  unless classes.eraseDups.length == classes.length do
    throw s!"a call of {name} on a union with two members of one class"
  let plain : Expr → Bool := fun x => match x with
    | .var .. | .self | .nil | .tru | .fls | .int _ | .str _ | .flt _ => true
    | _ => false
  unless as.all plain do throw s!"a call of {name} on a union with arguments that are not plain"
  let (pre, rd) : Option Expr × (Ty → Expr) ← match r with
    | .var x _ => pure (none, fun t => Expr.var x t)
    | _ => do
      let tmp := s!"@u{id}"
      modify (addLocal · tmp rty)
      pure (some (Expr.assign tmp r), fun t => Expr.var tmp t)
  let some eid ← T.classId "TypeError" | throw "no TypeError"
  let some eq := T.qclass eid | throw "TypeError out of range"
  let mut chain : Expr := .raise (.prim "new" [] [] [.cls eq []])
  -- (Each test reads the receiver at what is left of its type: the model
  -- judges a test against the type its read is given, and checks that
  -- type against its own narrowing, so a wrong one is refused, not
  -- believed. What is left is written here as the receiver's type
  -- without the earlier entries' own types; where the model's narrowing
  -- leaves less, the test is only judged more strictly.)
  let atoms ← tbl.mapM fun e => do
    -- (An entry's type is a member's; checked as the receiver's is, so
    -- that the guard does not rest on that.)
    if ← T.conflated false (← field e "type") then
      throw s!"a call of {name} on a union naming Shareable, Void, a class object or a shareable procedure"
    match ← T.ty (← field e "type") with
    | [a] => pure a
    | _ => throw s!"a call of {name} on a union: an entry of several classes"
  -- (The chain ends in the run time's `TypeError`, which the model
  -- accepts anywhere: so that every member has its entry is checked
  -- here, or a table missing one would agree. A member no entry is
  -- typed as is the checker's table not covering the receiver, to the
  -- translator's reading: a disagreement to look at, not out of range.)
  -- (An array or a tuple among the members or the entries: the checker's
  -- record keys one entry for the class `Array`, typed as the first such
  -- member, and the run time tests it by that class; to match a member
  -- to the entry of its run-time class is a later stage, quarz#1398.
  -- Before the coverage check, which would read the other tuples as
  -- members without an entry.)
  let elems : Atom → Bool := fun a => match a with
    | .cls k _ => isElems k
    | _ => false
  if rty.any elems || atoms.any elems then
    throw s!"a call of {name} on a union: an array or a tuple among the members"
  let rest := rty.filter fun b => !atoms.contains b
  unless rest.isEmpty do
    throw s!"disagree: the table of {name} has no entry for a member of its receiver's type"
  for (e, i) in tbl.zipIdx.reverse do
    let left := rty.filter fun b => !(atoms.take i).contains b
    let tj ← field e "type"
    let mj ← T.method (← nat (← field e "method"))
    unless (← str (← field tj "t")) == "class" do throw s!"a call of {name} on a union: an entry that is not a class"
    let cid ← nat (← field tj "id")
    let cj ← T.cls cid
    if (← arr (← field tj "args")).size != (← arr (← field cj "type_params")).size then
      throw s!"a call of {name} on a union: a type parameter's entry"
    let a ← match ← T.ty tj with
      | [a] => pure a
      | _ => throw s!"a call of {name} on a union: an entry of several classes"
    match a with
    | .cls k _ => if isElems k then throw s!"a call of {name} on a union: an array's or a tuple's entry"
    | _ => throw s!"a call of {name} on a union: an entry that is not a class"
    let owner ← nat (← field mj "owner")
    if (← str (← field (← T.cls owner) "kind")) == "Module" then
      throw s!"a call of {name} on a union: a module's method"
    if (← field mj "native") == .bool true || !(T.qclass owner).any (· ≥ 2) || T.builtins.contains owner ||
        T.excIds.contains owner || (← str (← field mj "synth")) != "None" then
      throw s!"a call of {name} on a union: a built-in or generated method"
    unless (← arr (← field mj "type_params")).isEmpty do throw s!"a call of a generic method {name}"
    if (← field mj "singleton") == .bool true then throw s!"a call of {name} on a union: a class method"
    unless (← field mj "block") == .null do throw s!"a call of {name} on a union: a method with a block"
    let ps := (← arr (← field mj "params")).toList
    unless ps.length == as.length do throw s!"a call of {name} on a union leaving or naming parameters"
    for p in ps do
      unless (← str (← field p "kind")) == "Positional" do
        throw s!"a call of {name} on a union: a parameter not positional"
    -- (A class's own method: the run time's call dispatches on the
    -- value's class, as the model's call by name does; that the lookup
    -- from the member's class finds this method is checked here.)
    -- (A conditional extension's method, valid only under a bound on the
    -- class's arguments: a method with bounds of its own, which the
    -- model's call checks on the member's type. (An extension's brackets
    -- declare parameters, one for each of the class's; another form of
    -- target would not be the model's.)
    if let .ok k := (← field mj "extension").getNat? then
      let some ej := T.extensions.find? fun x => (x.getObjValAs? Nat "id").toOption == some k
        | throw s!"extension {k}"
      for ta in ← arr (← field ej "target_args") do
        unless (← str (← field ta "t")) == "param" do
          throw s!"a call of {name} on a union: an extension's method for some arguments"
    if (← field mj "extension") == .null then
      let mut found := false
      for an in (← arr (← field cj "ancestors")).toList do
        let aid ← nat (← field an "id")
        if aid == owner then
          found := true
          break
        let names ← (← arr (← field (← T.cls aid) "method_names")).toList.mapM fun x => str x
        if names.contains name then break
      unless found do throw s!"a call of {name} on a union: an entry's method is not the one its class finds"
    -- (A test the class does not decide, `is_a?(Q[Int])` of a
    -- `Q[Int] | P[String]` with `Q[T] < P[T]`: the model refuses it
    -- whatever the entries' methods are, where the Rust rule (quarz#1344
    -- as amended on 2026-12-04) accepts the table when the method a
    -- value gets suits every instance of its class. The model's verdict
    -- on such a table would not be about that rule, so it is out of
    -- range, and stays so: why the test of the class alone is not
    -- written here is in the README, with the union call. The question is put to the model's own rule,
    -- with the type the test's read is given: for a chain the model
    -- reaches, what it would refuse at that test and nothing else. (A
    -- chain in dead code, which the model does not check, is put out of
    -- range too.)
    unless testable T.ct elemsIdx left a do
      throw s!"a call of {name} on a union: a test the class does not decide"
    chain := .ite (.isA (rd left) a) (.call (rd [a]) (← T.modelName mj) [] as) chain
  pure (match pre with
    | some p => .seq p chain
    | none => chain)

-- (The translation's functions are one mutual block, at the compiler's
-- default limit since quarz#1812.)
set_option maxHeartbeats 400000 in
mutual

partial def expr (T : Tables) (e : Json) : CM Expr := do
  let id ← nat (← field e "id")
  let (k, v) ← variant (← field e "kind")
  -- (Statement position goes on through the branches of an `if` and of a
  -- `case … when`, and `(a; b)`, only.)
  let sp := (← read).stmtPos
  withReader (fun w => { w with stmtPos := sp && ["If", "Case", "Seq", "Break", "Next"].contains k }) do
  match k with
  | "Nil" => pure .nil
  | "True" => pure .tru
  | "False" => pure .fls
  | "SelfRef" =>
    -- (A function has no `self`, which the checker refuses; the model's
    -- would be the caller's.)
    if (← T.inFunction) then throw "self in a function"
    pure .self
  -- (Which extensions a `using` makes active is the checker's, taken as
  -- given in the calls it resolved: the statement itself does nothing.)
  | "Using" => pure .nil
  -- A literal of a built-in class (design §18): a built-in call making
  -- the value, of the type the checker gave it, its parts of theirs.
  | "Symbol" | "Range" | "Hash" | "Regexp" =>
    let tj ← field T.nodeTypes (toString id)
    unless (← str (← field tj "t")) == "class" && T.builtins.contains (← nat (← field tj "id")) do
      throw s!"a {k} expression"
    if T.varied.contains (.num id) then throw s!"node {id} checked with different types"
    let parts : List Json ← match k with
      | "Range" => pure ([← field v "lo", ← field v "hi"].filter (· != .null))
      | "Hash" => (← arr v).toList.flatMapM fun e => do
          match ← variant e with
          | ("Pair", pr) => pure [← field pr "key", ← field pr "value"]
          | (pk, _) => throw s!"a {pk} in a hash literal"
      | "Regexp" => do
          for pt in (← arr (← field v "parts")) do
            unless (← variant pt).1 == "Lit" do throw "an interpolated regexp"
          pure []
      | _ => pure []
    let args ← parts.mapM (expr T)
    let lt ← T.ty tj
    -- (Each part of the literal's type's arguments: a range's bounds `T`,
    -- a hash's keys `K` and values `V`.)
    let tys : List Ty ← match k, lt with
      | "Range", [.cls _ [t]] => pure (parts.map fun _ => t)
      | "Hash", [.cls _ [kt, vt]] => pure ((List.range parts.length).map fun i => if i % 2 == 0 then kt else vt)
      | "Range", _ | "Hash", _ => throw s!"a {k} expression's type"
      | _, _ => pure []
    pure (.prim k.toLower args tys lt)
  | "Float" => pure (.flt v.compress)
  -- A constant: not narrowed (docs/02 §6), a value of its own type. The
  -- type the Rust checker gave the read must be that one.
  | "Const" =>
    let target ← match T.constTargets.getObjVal? (toString id) with
      | .ok t => pure t
      | .error _ => throw "a constant read not resolved"
    -- A variant without data: its value (a new one each time: the model's
    -- equality of variants is their class's).
    if (← str (← field target "t")) == "variant" then
      let some q := T.qclass (← nat (← field target "id")) | throw "a variant out of range"
      return .new q [] []
    -- A program's class as a value: an object of its metaclass (design §19;
    -- no state, so a new one each time: class values are not compared).
    if (← str (← field target "t")) == "class" then
      if let some m := T.metaOf (← nat (← field target "id")) then return .new m [] []
    unless (← str (← field target "t")) == "const" do throw "a class as a value"
    let cid ← nat (← field target "id")
    let some k := T.consts.find? fun k => (k.getObjValAs? Nat "id").toOption == some cid
      | throw "a constant of another file"
    let declared ← field k "type"
    unless (← field T.nodeTypes (toString id)) == declared do
      throw s!"disagree: constant read {id} not of the constant's type"
    pure (.prim "const" [] [] (← T.ty declared))
  | "Int" =>
    let n ← match (← field v "value") with
      | .num n => pure n.mantissa
      | _ => throw "a big integer"
    -- An integer literal where a `Float` is expected is one (docs/02 §5).
    if (← T.nodeTy id) == [.float] then pure (.flt s!"{n}.0") else pure (.int n)
  | "Str" =>
    let parts ← arr v
    let interps ← parts.toList.filterMapM fun p => do
      match ← variant p with
      | ("Interp", x) => pure (some x)
      | _ => pure none
    if interps.isEmpty then pure (.str "") else
    -- An interpolation: `to_s` of each piece, a built-in here.
    let args ← interps.mapM (expr T)
    let tys ← interps.mapM fun x => do T.nodeTy (← nat (← field x "id"))
    pure (.prim "interpolate" args tys [.str])
  | "Local" => pure (.var (← localName (← str v)) (← T.nodeTy id))
  | "IVar" =>
    -- A field a built-in exception class declares (`@message`): not one
    -- of the model's.
    if let some rc := (← read).rcls then
      let f ← str v
      let mut c := rc
      for _ in [0:T.classes.size] do
        if T.excIds.contains c then throw "a field of a built-in exception class"
        let cj ← T.cls c
        if ← (← arr (← field cj "fields")).anyM (fun fj => do pure ((← str (← field fj "name")) == f)) then break
        match ← field cj "superclass" with
        | .null => break
        | sj => c ← nat (← field sj "id")
    pure (.field (← str v) (← T.nodeTy id))
  | "Assign" =>
    let value ← expr T (← field v "value")
    let vt ← T.nodeTy (← nat (← field (← field v "value") "id"))
    match ← variant (← field v "target") with
    | ("Local", l) =>
      let x ← localName (← str (← field l "name"))
      modify (addLocal · x vt)
      pure (.assign x value)
    | ("IVar", f) => pure (.setField (← str f) value)
    | (t, _) => throw s!"assigning a {t}"
  -- `x op= e` (a local, or a field of `self`): `x = x op e`, the read of
  -- `x` at the type the checker gave its current value. `||=`, `&&=` with
  -- the model's `||`, `&&`; another operator the method the checker
  -- resolved, a built-in one a built-in call.
  -- `y: T = e`, `y := e` (docs/01 §10), not hiding an outer `y` (`body`
  -- converts the ones that do, at a scope's top): a local of its
  -- declared type.
  | "TypedDecl" =>
    let y ← str (← field v "name")
    if (← read).inner || (← read).outer.contains y then
      throw "a declaration of a block's, an arm's or a clause's own inside an if, a loop or a guard"
    let value ← expr T (← field v "value")
    let y ← localName y
    modify (addLocal · y (← T.nodeTy id))
    pure (.assign y value)
  | "OpAssign" =>
    let (tk, tv) ← variant (← field v "target")
    -- The target: a local, or a field of `self`, read at the type the
    -- checker gave its current value (`op_targets`), assigned as the
    -- model's `setField` checks.
    let cur ← match T.opTargets.getObjVal? (toString id) with
      | .ok t => T.ty t
      | .error _ => throw "an op-assign's target not typed"
    if T.varied.contains (.num id) then throw s!"node {id} checked with different types"
    let (rd, wr) ← match tk with
      | "Local" =>
        let x ← localName (← str (← field tv "name"))
        unless (← get).any (·.1 == x) do throw "an op-assign to a local not yet assigned"
        pure (Expr.var x cur, Expr.assign x)
      | "IVar" =>
        let f ← str tv
        if (← read).rcls.isNone then throw "an op-assign to a field outside a class"
        pure (Expr.field f cur, Expr.setField f)
      | _ => throw s!"an op-assign to a {tk}"
    let d := cur
    let value ← expr T (← field v "value")
    let op ← str (← field v "op")
    -- (A class may define `||`, `&&`: a call, which the model's are not.)
    if op == "OrOr" || op == "AndAnd" then
      if ← T.methods.anyM (fun m => do
          let n ← str (← field m "name")
          pure ((n == "||" || n == "&&") && (← field m "native") != .bool true)) then
        throw "an op-assign with a program's || or &&"
    match op with
    | "OrOr" => pure (wr (.or rd value))
    | "AndAnd" => pure (wr (.and rd value))
    | _ =>
      -- The operator is a call of its own, on the node's `op_id` (format
      -- 15, quarz#1517): its records are under that id, not the node's.
      let opId ← match v.getObjVal? "op_id" with
        | .ok n => nat n
        | .error _ => throw "a tree without the op-assign's operator node"
      let target ← match T.calls.getObjVal? (toString opId) with
        | .ok t => pure t
        | .error _ => throw "an op-assign not resolved"
      unless (← str (← field target "t")) == "method" do throw "an op-assign not to a method"
      -- (On a union receiver, by a table or by name: out of range.)
      if T.unionConflicts.contains (.num opId) then throw "an op-assign on a union receiver, by name"
      if let .ok (.arr tbl) := T.unionCalls.getObjVal? (toString opId) then
        let mids ← tbl.toList.mapM fun e => do nat (← field e "method")
        if mids.eraseDups.length > 1 then throw "an op-assign on a union receiver"
      let m ← T.method (← nat (← field target "method"))
      let name ← str (← field m "name")
      -- (As at a call, quarz#1810.)
      if ← T.programExtOnBuiltin m then
        throw s!"a program's extension's method {name} on a built-in class"
      -- (The record under `op_id` is this operator's: a method of its
      -- name. The model's typing of a built-in does not read the name.)
      let opName := match op with
        | "Plus" => "+" | "Minus" => "-" | "Star" => "*" | "StarStar" => "**"
        | "Slash" => "/" | "Percent" => "%" | "Shl" => "<<" | "Shr" => ">>"
        | "Amp" => "&" | "Pipe" => "|" | "Caret" => "^" | _ => ""
      unless name == opName do throw "an op-assign whose operator is another method"
      let mname ← T.modelName m
      if (← field m "native") == .bool true then
        if (← nat (← field m "owner")) == (← T.arrayInfo).1 then throw "an op-assign of an array"
        unless (← arr (← field m "type_params")).isEmpty do throw "an op-assign of a generic method"
        let [p] := (← arr (← field m "params")).toList | throw "an op-assign's parameters"
        unless (← str (← field p "kind")) == "Positional" do throw "an op-assign's parameters"
        pure (wr (.prim name [rd, value] [d, ← T.tyOrTop (← field p "type")] (← T.tyOrTop (← field m "ret"))))
      else pure (wr (.call rd mname [] [value]))
  | "And" | "Or" =>
    -- (A class may define `||`, `&&`: a call taking the right operand as
    -- a block, which the model's are not. Wherever the program defines
    -- one, as for a compound assignment: the operands' types need not
    -- tell whose is called.)
    if ← T.methods.anyM (fun m => do
        let n ← str (← field m "name")
        pure ((n == "||" || n == "&&") && (← field m "native") != .bool true)) then
      throw "a && or || in a program that defines one"
    match k, v with
    | "And", .arr #[a, b] => pure (.and (← expr T a) (← expr T b))
    | "Or", .arr #[a, b] => pure (.or (← expr T a) (← expr T b))
    | _, _ => throw k
  | "Not" =>
    -- A class may define `!` (a call, which the model's `!` is not).
    if (← T.nodeTy (← nat (← field v "id"))).any (fun a => match a with | .cls .. => true | _ => false) then
      throw "a ! of an object"
    pure (.not (← expr T v))
  | "Break" | "Next" =>
    -- Bare, in a `while`'s body (design §17); a `break` where the model's
    -- checker sees it (statement position).
    let w ← read
    -- (`next` out of a block, with its value, design §17.7; not right in a
    -- loop's body, where a `next` is the loop's.)
    if k == "Next" && !w.loopOk && w.blockNext then
      return .nxt (← match v with
        | .null => pure .nil
        | x => withReader (fun w => { w with stmtPos := false }) (expr T x))
    unless w.loopOk do throw s!"a {k} outside a while's body"
    if k == "Break" then
      unless w.stmtPos do throw "a Break in an expression"
      -- (`break v`: the loop's value, design §17.)
      match v with
      | .null => pure (.brk .nil)
      | x => pure (.brk (← withReader (fun w => { w with stmtPos := false }) (expr T x)))
    else
      unless v == .null do throw "a Next with a value"
      pure (.nxt .nil)
  | "If" =>
    let c ← withReader (fun w => { w with stmtPos := false }) (expr T (← field v "cond"))
    let t ← body T (← arr (← field v "then"))
    let e ← match ← field v "els" with
      | .null => pure .nil
      | els => body T (← arr els)
    pure (.ite c t e)
  | "While" =>
    if (← field v "do_while") == .bool true then throw "a do-while loop"
    let c ← withReader (fun w => { w with loopOk := false }) (expr T (← field v "cond"))
    let c := if (← field v "negate") == .bool true then .not c else c
    pure (.while c (← withReader (fun w => { w with loopOk := true, stmtPos := true })
      (body T (← arr (← field v "body")))))
  | "Return" => match v with
    | .null => pure (.ret .nil)
    | x => pure (.ret (← expr T x))
  | "Seq" => body T (← arr v)
  -- An array literal: a built-in call making one (design §14), its
  -- elements of the element type the checker gave it.
  | "Array" =>
    let es ← (← arr v).toList.mapM fun a => do expr T (← positional a)
    match ← T.nodeTy id with
    | [.cls k [e]] =>
      if k == arrIdx then pure (.prim "array" es (es.map fun _ => e) [.cls k [e]])
      else if k == arrIdx + 1 && es.length == 1 then pure (.prim "array" es [e] [.cls k [e]])
      else throw "an array literal's type"
    -- (A tuple: each element of its member's type.)
    | [.cls k ms] =>
      unless isElems k && k == arrIdx + ms.length && es.length == ms.length do throw "an array literal's type"
      pure (.prim "array" es ms [.cls k ms])
    | _ => throw "an array literal's type"
  | "Yield" =>
    let as ← (← arr v).toList.mapM fun a => do expr T (← positional a)
    match (← read).blkProc with
    | some (b, t) => pure (.callProc (.var b t) as)
    | none => pure (.yield as)
  | "Call" => call T id v
  | "Super" =>
    -- `super` in `initialize`, into the superclass's.
    unless (← field v "block") == .null do throw "a block given to super"
    let some (params, d) := (← read).init | do
      -- Outside `initialize`: the method the checker resolved it to,
      -- through its alias (a static call, as Quarz's `super`).
      if (← read).classSide then throw "super in a class method"
      let .ok tj := T.calls.getObjVal? (toString id) | throw "a super not resolved"
      unless (tj.getObjValAs? String "t").toOption == some "super" do throw "a super not to a method"
      let tid ← nat (← field tj "method")
      let m ← T.method tid
      -- (A generic one's: out of range.)
      if !(← arr (← field m "type_params")).isEmpty then throw "super to a generic method"
      let o ← nat (← field m "owner")
      unless (T.qclass o).any (· ≥ 2) && !T.builtins.contains o && !T.excIds.contains o &&
          (T.modCopies o).isNone && (← field m "native") != .bool true && (← str (← field m "synth")) == "None" &&
          (← field m "singleton") != .bool true && (← field m "extension") == .null do
        throw "super to a method out of range"
      let args ← match superArgs (← field v "args") with
        -- `super(...)` (and a bare `super`) passes the method's own
        -- parameters.
        | .null => do
          let w ← read
          let some _ := w.rcls | throw "a bare super outside a method"
          -- (In a lambda, the locals start with its own parameters; a bare
          -- `super` forwards the method's block too.)
          unless w.captured.isEmpty do throw "a bare super in a lambda"
          if w.blkProc.isSome || (← field m "block") != .null then throw "a bare super forwarding a block"
          let ps := (← get).take (← arr (← field m "params")).size
          pure (ps.map fun (x, t) => Expr.var x t)
        | a => (← arr a).toList.mapM fun a => do expr T (← positional a)
      unless args.length == (← arr (← field m "params")).size do throw "a super leaving a parameter"
      return .call .self s!"{← T.modelName m}@of{tid}" [] args
    if let some rc := (← read).rcls then
      if let some sj := ((← T.cls rc).getObjVal? "superclass").toOption then
        if sj != .null then
          if ← T.excInit (← nat (← field sj "id")) then
            throw "super into a built-in exception's initialize"
    let args ← match superArgs (← field v "args") with
      -- `super(...)` (and a bare `super`) passes the method's arguments.
      | .null => pure (params.map fun (x, t) => Expr.var x t)
      | a => (← arr a).toList.mapM fun a => do expr T (← positional a)
    -- (Leaving the superclass's `initialize`'s parameters with defaults:
    -- out of range.)
    if let some rc := (← read).rcls then
      if let some sj := ((← T.cls rc).getObjVal? "superclass").toOption then
        if sj != .null then
          if let some si ← T.nearestInit (← nat (← field sj "id")) then
            if args.length < (← arr (← field (← T.method si) "params")).size then
              throw "a super leaving a parameter with a default"
    return .superInit d args
  | "CaseIn" => caseIn T id v
  | "Case" => caseWhen T id v
  | "Begin" => beginE T id v false
  -- A lambda (design §13.8, §13.10): its body with its own locals (its
  -- parameters, and the names first assigned in it); it may assign the
  -- locals around it.
  | "Lambda" =>
    let pj ← field T.nodeTypes (toString id)
    unless (← str (← field pj "t")) == "proc" do throw "a lambda not of a procedure type"
    unless (← field pj "recv") == .null do throw "a lambda with a receiver"
    let pts ← (← arr (← field pj "params")).toList.mapM fun t => (T.ty t : M Ty)
    let rj ← field pj "ret"
    let void := (← str (← field rj "t")) == "void"
    let ret ← T.ty rj
    let names ← (← arr (← field (← field v "params") "list")).toList.mapM fun p => do
      unless (← str (← field p "kind")) == "Positional" do throw "a lambda parameter not positional"
      unless (← field p "default") == .null do throw "a lambda parameter with a default"
      str (← field p "name")
    unless names.length == pts.length do throw "a lambda's parameters"
    lambdaOf T names pts ret void (← arr (← field v "body"))
  | "Retry" =>
    let some f := (← read).retryFlag | throw "a retry outside a rescue clause"
    pure (.assign f .tru)
  | "MatchPattern" => matchPattern T id v
  | k => throw s!"a {k} expression"

partial def body (T : Tables) (es : Array Json) : CM Expr := do
  let top := (← read).scopeTop
  -- A statement (not the body's value): a `begin` whose `rescue` retries
  -- is in range there (a loop, its value unused). (Within it, nested
  -- bodies are not the scope's own.)
  let stmt (x : Json) (last : Bool) : CM Expr := withReader (fun w => { w with scopeTop := false }) do
    match ← variant (← field x "kind") with
    -- (A `begin`'s bodies are not in statement position: the model's
    -- checker does not look for `break`s in them.)
    | ("Begin", v) => if last then expr T x else
      withReader (fun w => { w with stmtPos := false }) (beginE T (← nat (← field x "id")) v true)
    | _ => expr T x
  match es.toList with
  | [] => pure .nil
  | e :: rest =>
    -- A declaration (`y: T = e`, `y := e`) at the top of a scope within
    -- the method (hiding an outer `y` or not, it is the scope's own): a new
    -- local for the rest of the scope (its value read before, so
    -- `y := y + 1` reads the outer one).
    if top then
      if let .ok ("TypedDecl", v) := variant (← field e "kind") then
        let y ← str (← field v "name")
        if (← read).inner || (← read).outer.contains y then
          let id ← nat (← field e "id")
          let value ← withReader (fun w => { w with scopeTop := false, stmtPos := false }) (expr T (← field v "value"))
          let fresh := s!"{y}#d{id}"
          modify (addLocal · fresh (← T.nodeTy id))
          let decl := Expr.assign fresh value
          if rest.isEmpty then return .seq decl (.var fresh (← T.nodeTy id))
          let more ← withReader (fun w => { w with renames := (y, fresh) :: w.renames })
            (body T rest.toArray)
          return .seq decl more
    let n := rest.length
    let first ← stmt e (n == 0)
    -- (After a statement, the rest at the scope's top again.)
    if top then
      if rest.isEmpty then return first
      return .seq first (← body T rest.toArray)
    (rest.zipIdx).foldlM (fun acc (x, i) => do pure (.seq acc (← stmt x (i + 1 == n)))) first

/-- Whether a body (in a `rescue` clause) has `retry` only where it ends
the clause: its last statement, or the last of an `if`'s branches there. -/
partial def retryTail (es : List Json) : M Bool := do
  let mentions (j : Json) : Bool := (j.compress.splitOn "\"Retry\"").length > 1
  match es.reverse with
  | [] => pure true
  | last :: before =>
    if before.any mentions then return false
    match ← variant (← field last "kind") with
    | ("Retry", _) => pure true
    | ("If", v) =>
      let t ← retryTail (← arr (← field v "then")).toList
      let e ← match ← field v "els" with
        | .null => pure true
        | els => retryTail (← arr els).toList
      pure (t && e && !mentions (← field v "cond"))
    | _ => pure !(mentions last)

/-- `begin body rescue C => e; h ... else els ensure ens end` (docs/01
§12). Each clause a class test of the exception (held in a local no
program can spell), the last raising it again; the body's value, without
`else`, held in a local too. A `retry` (in a statement, at the end of a
clause) makes it a loop: a flag the clause sets, the body run again
while it is set; `ensure` outside the loop. -/
partial def beginE (T : Tables) (id : Nat) (v : Json) (stmt : Bool) : CM Expr := do
  let w ← read
  if w.init.isSome then throw "a begin in initialize"
  if w.rcls.isNone && !w.top then throw "a begin in a default"
  -- (No `break` or `next` out of a body an `ensure` follows, nor out of a
  -- `begin` that retries, a loop of its own: design §17.)
  if (w.loopOk || w.blockNext) && ((← field v "ensure") != .null || (v.compress.splitOn "\"Retry\"").length > 1) then
    return ← withReader (fun w => { w with loopOk := false, blockNext := false }) (beginE T id v stmt)
  let rescues := (← arr (← field v "rescues")).toList
  let bodyJ := (← arr (← field v "body"))
  let bd ← body T bodyJ
  -- (The rest in source order, as the Rust checker declares locals:
  -- the clauses, then `else`, then `ensure`.)
  let elseBody : CM (Option Expr) := do
    match ← field v "else_body" with
    | .null => pure none
    | e => pure (some (← body T (← arr e)))
  let some eid ← T.classId "Exception" | throw "no Exception"
  let some excQ := T.qclass eid | throw "Exception out of range"
  let excTy : Ty := [.cls excQ []]
  let retries : Bool := rescues.any fun r => match (r.getObjVal? "body").toOption with
    | some b => decide ((b.compress.splitOn "\"Retry\"").length > 1)
    | none => false
  if retries && !stmt then throw "a begin that retries used as a value"
  let core ← if rescues.isEmpty then do
      unless (← field v "else_body") == .null do throw "else without rescue"
      pure bd
    else do
      let tmp := s!"rescue#{id}"
      modify (addLocal · tmp excTy)
      let flag := s!"retry#{id}"
      if retries then modify (addLocal · flag [.bool])
      let clauseAtoms (r : Json) : CM Ty := do
        match (← arr (← field r "classes")).toList with
          | [] =>
            let some sid ← T.classId "StandardError" | throw "no StandardError"
            let some q := T.qclass sid | throw "StandardError out of range"
            pure [Atom.cls q []]
          | cs => do
            for c in cs do
              let (k, n) ← variant (← field c "kind")
              unless k == "Named" do throw s!"a {k} rescue class"
              unless (← arr (← field n "args")).isEmpty do throw "a generic rescue class"
            -- The classes the checker resolved, which the run time tests
            -- (`rescue_classes`, by where the clause starts): a name may
            -- be a type alias, or a class of an enclosing module, which
            -- the syntax does not tell from the class of that name.
            let start ← nat (← field (← field r "span") "start")
            let ids ← match T.rescueClasses.getObjVal? (toString start) with
              | .ok (.arr ids) => ids.toList.mapM fun j => (nat j : CM Nat)
              | _ => throw "a rescue clause whose classes the tree does not give"
            unless ids.length == cs.length do throw "a rescue clause whose classes the tree does not give"
            ids.mapM fun cid => do
              let some q := T.qclass cid | throw "a rescue class out of range"
              pure (Atom.cls q [])
      -- A clause's variable: a local of the clause (quarz#126), fresh,
      -- shadowing one outside, unseen after it.
      let clauses ← rescues.zipIdx.mapM fun (r, ci) => do
        let atoms ← clauseAtoms r
        let stmts := (← arr (← field r "body")).toList
        if retries then
          unless ← retryTail stmts do throw "a retry not at the end of its clause"
          if stmts.any (fun j => (j.compress.splitOn "\"Begin\"").length > 1) then
            throw "a begin in a clause that retries"
        let var ← match ← field r "var" with
          | .null => pure none
          | x => do
            let x ← str x
            let xr := s!"{x}#r{id}.{ci}"
            modify (addLocal · xr atoms)
            pure (some (x, xr))
        let rf := if retries then some flag else none
        let hb ← withReader (fun w => { w with exc := some tmp, retryFlag := rf, renames := var.toList ++ w.renames })
          (inScope (body T (← arr (← field r "body"))))
        let hb := match var with
          | none => hb
          | some (_, xr) => Expr.seq (.assign xr (.var tmp atoms)) hb
        pure (atoms, hb)
      let handler := clauses.foldr (fun (atoms, hb) rest =>
        match atoms.map (fun a => Expr.isA (.var tmp excTy) a) with
        | t :: ts => Expr.ite (ts.foldl .or t) hb rest
        | [] => rest) (.raise (.var tmp excTy))
      let node ← match ← elseBody with
        | some e => pure (Expr.rescue bd tmp handler e)
        | none =>
          let tv := s!"begin#{id}"
          let bty ← match bodyJ.back? with
            | some last => T.nodeTy (← nat (← field last "id"))
            | none => pure [.nil]
          modify (addLocal · tv bty)
          pure (Expr.rescue (.assign tv bd) tmp handler (.var tv bty))
      if retries then
        pure (Expr.seq (.assign flag .tru) (.while (.var flag [.bool]) (.seq (.assign flag .fls) node)))
      else pure node
  match ← field v "ensure" with
  | .null => pure core
  | e => pure (.ensure core (← body T (← arr e)))

/-- Where a `case` or a match reads its subject: a path the model narrows
(a local, an immutable field of `self`), or a local it is held in
(evaluated once, as Rust does). -/
partial def subject (T : Tables) (tmp : String) (subjJ : Json) (stTy : Ty) :
    CM (Expr × (Ty → Expr) × Option String) := do
  -- Whether a field of the method's class (or one above) is `var`: the
  -- model narrows only immutable ones.
  let fieldVar (f : String) : CM Bool := do
    let some rc := (← read).rcls | pure true
    let mut c := rc
    for _ in [0:T.classes.size] do
      let cj ← T.cls c
      for fj in (← arr (← field cj "fields")) do
        if (← str (← field fj "name")) == f then return (← field fj "var") == .bool true
      match ← field cj "superclass" with
      | .null => return true
      | sj => c ← nat (← field sj "id")
    pure true
  let tmpRoute : CM (Expr × (Ty → Expr) × Option String) := do
    let e ← expr T subjJ
    modify (addLocal · tmp stTy)
    pure (Expr.assign tmp e, fun t => Expr.var tmp t, none)
  match ← variant (← field subjJ "kind") with
  | ("Local", x) => do let x ← localName (← str x); pure (Expr.nil, fun t => Expr.var x t, some x)
  | ("IVar", f) => do
    let f ← str f
    -- (`@f`: a field, which only `initialize` may assign.)
    if ← fieldVar f then tmpRoute else pure (Expr.nil, fun t => Expr.field f t, some s!"@{f}")
  | _ => tmpRoute

/-- Declare what a compiled pattern assigns: its temporaries, and the
names it binds unless declared before (`before`). -/
partial def declarePat (before : Locals) (c : PatC) : CM Unit := do
  for (x, t) in c.tmps do modify (addLocal · x t)
  for (x, t) in c.names do
    unless before.any (·.1 == x) do modify (addLocal · x t)

/-- `case subject in arms else els` (docs/01 §11) as tests (`compilePat`):
an arm's pattern a test on the subject and assignments, its guard after
them; without `else`, a closed type (variants, `data`, `nil`, `Bool`, or
more than one member) must be covered (`absurd`, docs/02 §6), an open
one raises `NoMatchingPatternError`. -/
partial def caseIn (T : Tables) (id : Nat) (v : Json) : CM Expr := do
  let subjJ ← field v "subject"
  let st ← field T.nodeTypes (toString (← nat (← field subjJ "id")))
  if T.namesModule st then throw "a test of a value of a program's module's type"
  if namesClassObject st then throw "a test of a value typed a class's object"
  let stTy ← T.ty st
  let before ← get
  -- A name no program can spell.
  let (pre, rd, subjLocal) ← subject T s!"case#{id}" subjJ stTy
  let armsJ := (← arr (← field v "arms")).toList
  -- An arm's names are its own (docs/01 §11): fresh, shadowing an outer
  -- local, gone after the arm; its guard and body a scope.
  let arms ← (List.range armsJ.length).zip armsJ |>.mapM fun (i, arm) => do
    let c ← compilePat T s!"case#{id}#{i}" rd st stTy (← field arm "pattern")
    let m := c.names.map fun (x, _) => (x, s!"{x}#p{id}.{i}")
    let c := c.rename m
    for (x, t) in c.names do modify (addLocal · x t)
    withReader (fun w => { w with renames := m ++ w.renames }) (inScope do
      let guard ← match ← field arm "guard" with
        | .null => pure none
        | g =>
          let e ← withReader (fun w => { w with scopeTop := false }) (expr T (← field g "cond"))
          pure (some (if (← field g "negate") == .bool true then Expr.not e else e))
      let bd ← body T (← arr (← field arm "body"))
      pure (c, guard, bd))
  -- The subject is read again by each test (the path the model narrows),
  -- where the program reads it once: out of range when a pattern or a
  -- guard may assign it.
  if let some x := subjLocal then
    if arms.any (fun (_, g, _) => (g.map (·.assigned.contains x)).getD false) then
      throw "a case whose guard assigns its subject"
    -- (Or runs a lambda that does: any lambda of the body that assigns
    -- the subject, whether or not a guard can reach it, which is wider
    -- than the guards' own calls and needs no reading of what they call.)
    if (← read).lamAssigned.contains x && arms.any (fun (_, g, _) => g.isSome) then
      throw "a case whose guard may assign its subject"
    if x.startsWith "@" && (← read).init.isSome && arms.any (fun (_, g, _) => g.isSome) then
      throw "a case on a field with a guard in initialize"
  for (c, _, _) in arms do declarePat before c
  let els ← match ← field v "els" with
    | .null => pure none
    | e => pure (some (← body T (← arr e)))
  -- Closed as the Rust checker has it (`is_closed_type` for each member,
  -- or more than one member once enums are expanded).
  let members ← patMembers st
  let closedOne (m : Json) : M (Bool × Nat) := do
    match ← str (← field m "t") with
    | "class" =>
      let c ← T.cls (← nat (← field m "id"))
      let kind ← str (← field c "kind")
      let name ← str (← field c "name")
      let n ← if kind == "Enum" then do pure (← variantsOf T (← nat (← field c "id"))).length
        else pure 1
      pure (kind == "Data" || kind == "Variant" || kind == "Enum" || name == "Nil" || name == "Bool", n)
    | _ => pure (false, 1)
  let infos : List (Bool × Nat) ← members.mapM fun m => (closedOne m : CM (Bool × Nat))
  let closed := infos.all (fun i => i.1) || (infos.map (fun i => i.2)).sum > 1
  let nm ← noMatchE T
  let last := match els with
    | some e => e
    | none => if closed then .absurd else nm
  let chain := arms.foldr (fun (c, guard, bd) rest =>
    match guard with
    | some g => Expr.ite (PatC.testOr (PatC.conj (c.test, c.post) (some g, .nil)).1) bd rest
    | none => match c.test with
      | some t => .ite t (.seq c.post bd) rest
      | none => .seq c.post bd) last
  return .seq pre chain

/-- `case subject when items … else els` (docs/01 §11; the rule as
`check_case_when` and `Interp::case_eq` have it): `item === subject` by
the item's class at run time. In range, two kinds of item, both
constant (nothing an item does can assign the subject, quarz#1447):
- a class written as a constant: the class test (`.isA`), which the
  model narrows by on both sides, as the Rust checker does (a class held
  in a value is out of range: it may be a subclass, quarz#1446);
- a literal `nil`, `true`, `false`, number or string: a `Bool` the model
  knows nothing of (`.prim "==="`: either answer on every run), so it
  narrows nothing, as the Rust checker narrows nothing there, and no
  equality is modelled. Out of range when a class the subject may be has
  a `==` or a `===` of the program's above or below it: a margin for
  effects (a program's method run by the comparison would print or
  raise, which such a test does not), not needed by what
  `Interp::case_eq` does for a literal today (`values_equal` with the
  literal first runs no method of the program).
Without `else` the `case` gives `nil` when nothing matches; where the
Rust checker found the class items to cover the subject (its record,
the tree's `covering_cases`, whatever the `case`'s type shows),
`.absurd`, which the model accepts only where its own narrowing leaves
nothing. (A cover left out of the record ends in `nil`: a branch the
run time never takes.) -/
partial def caseWhen (T : Tables) (id : Nat) (v : Json) : CM Expr := do
  let subjJ ← field v "subject"
  if subjJ == .null then throw "a case without a subject"
  let sid ← nat (← field subjJ "id")
  if T.varied.contains (.num sid) || T.varied.contains (.num id) then throw s!"node {id} checked with different types"
  let st ← field T.nodeTypes (toString sid)
  if T.namesModule st then throw "a test of a value of a program's module's type"
  if namesClassObject st then throw "a test of a value typed a class's object"
  let stTy ← T.ty st
  let (pre, rd, _) ← withReader (fun w => { w with stmtPos := false }) (subject T s!"case#{id}" subjJ stTy)
  -- The classes the subject may be, for a literal item.
  let literalOk : CM Unit := do
    for m in ← patMembers st do
      unless (← str (← field m "t")) == "class" do throw "a literal when item on a subject not of classes"
      let mid ← nat (← field m "id")
      for mj in T.methods do
        let n ← str (← field mj "name")
        if (n == "==" || n == "===") && (← field mj "native") != .bool true then
          let o ← nat (← field mj "owner")
          if o == mid || (← T.inChain mid o) || (← T.inChain o mid) then
            throw "a literal when item on a subject whose class may define == or ==="
  let item (c : Json) : CM Expr := do
    let (ak, e) ← variant c
    unless ak == "Positional" do throw "a when item not positional"
    let eid ← nat (← field e "id")
    match ← variant (← field e "kind") with
    | ("Const", _) =>
      let target ← match T.constTargets.getObjVal? (toString eid) with
        | .ok t => pure t
        | .error _ => throw "a when item naming a constant not resolved"
      unless (← str (← field target "t")) == "class" do throw "a when item naming a constant that is not a class"
      let cid ← nat (← field target "id")
      let ty ← field T.nodeTypes (toString eid)
      unless (← str (← field ty "t")) == "class_object" && (← nat (← field ty "id")) == cid do
        throw "a when item naming a constant that is not a class"
      let (_, a) ← patClassOf T (← T.cls cid)
      pure (.isA (rd stTy) a)
    | (k, parts) =>
      unless ["Nil", "True", "False", "Int", "Float", "Str"].contains k do throw s!"a when item {k}"
      if k == "Str" then
        unless (← (← arr parts).toList.allM fun q => do pure ((← variant q).1 == "Lit")) do
          throw "an interpolated string as a when item"
      literalOk
      pure (.prim "===" [] [] [.bool])
  let arms ← (← arr (← field v "whens")).toList.mapM fun w => do
    let tests ← (← arr (← field w "conds")).toList.mapM item
    let t :: ts := tests | throw "a when without items"
    -- (An arm is no scope, as an `if`'s branch.)
    let bd ← body T (← arr (← field w "body"))
    pure (ts.foldl Expr.or t, bd)
  let last ← match ← field v "els" with
    | .null =>
      -- Nothing matches: `nil`; or nothing is left, where the checker
      -- found the class items to cover the subject (its record, not a
      -- reading of the `case`'s type). The model accepts the `absurd`
      -- only where its own narrowing leaves nothing.
      pure (if T.covering.contains (.num id) then Expr.absurd else Expr.nil)
    | e => body T (← arr e)
  return .seq pre (arms.foldr (fun (t, bd) rest => .ite t bd rest) last)

/-- `value => pattern` (raises when it does not match) and `value in
pattern` (a `Bool`, the bindings made where it is true). -/
partial def matchPattern (T : Tables) (id : Nat) (v : Json) : CM Expr := do
  let valJ ← field v "value"
  let st ← field T.nodeTypes (toString (← nat (← field valJ "id")))
  if T.namesModule st then throw "a test of a value of a program's module's type"
  if namesClassObject st then throw "a test of a value typed a class's object"
  let stTy ← T.ty st
  let before ← get
  let (pre, rd, subjLocal) ← subject T s!"match#{id}" valJ stTy
  let c ← compilePat T s!"match#{id}#0" rd st stTy (← field v "pattern")
  -- It binds into the enclosing scope once it matched whole (docs/01
  -- §11): into temporaries while it tests, then the names (a name a
  -- `rescue` clause or an arm has is theirs).
  let tmpOf (x : String) : String := s!"{x}#m{id}"
  let real ← c.names.mapM fun (x, t) => do pure (x, ← localName x, t)
  let c := c.rename (c.names.map fun (x, _) => (x, tmpOf x))
  -- (`v in p` rebinding a local: its false side keeps the local as it
  -- was, which the model's `&&` cannot say.)
  if (← field v "raises") != .bool true && real.any (fun (_, r, _) => before.any (·.1 == r)) then
    throw "an in rebinding a local"
  let c := { c with
    post := real.foldl (fun acc (x, r, t) => Expr.seq acc (.assign r (.var (tmpOf x) t))) c.post,
    tmps := c.tmps ++ c.names,
    names := real.map fun (_, r, t) => (r, t) }
  if let some x := subjLocal then
    if c.names.any (·.1 == x) then throw "a match whose pattern assigns its subject"
  declarePat before c
  if (← field v "raises") == .bool true then
    let nm ← noMatchE T
    return .seq pre (match c.test with
      | some t => .ite t (.seq c.post .nil) nm
      | none => .seq c.post .nil)
  else
    -- (`in`'s value: its bindings after the test made where it is true,
    -- as an `&&`.)
    return .seq pre (match c.test with
      | some t => .and t (.seq c.post .tru)
      | none => .seq c.post .tru)

partial def call (T : Tables) (id : Nat) (c : Json) : CM Expr := do
  let name ← str (← field c "name")
  -- (`Kernel.name(args)`: the built-in function, which takes no
  -- receiver, as a call of it on the implicit one; so a built-in class's
  -- or module's class method, `File.open(path)`, `Math.hypot(a, b)`:
  -- design §18.)
  let implicitRecv := (← field c "recv") == .null
  let recvJ ← do
    let r ← field c "recv"
    if r == .null then pure r else
    match T.calls.getObjVal? (toString id) with
    | .ok t =>
      if (t.getObjValAs? String "t").toOption != some "method" then pure r else
      let m ← T.method (← nat (← field t "method"))
      let o ← nat (← field m "owner")
      let builtinSide := (← field m "singleton") == .bool true &&
        (((T.qclass o).isNone && (T.modCopies o).isNone) || T.builtins.contains o) && !T.excIds.contains o
      let rk := (← variant (← field r "kind")).1
      if (o == T.kernelId && rk == "Const") || (builtinSide && (rk == "Const" || rk == "TypeApp")) then
        pure .null
      else pure r
    | .error _ => pure r
  -- (`x&.m`: nil when `x` is, not the model's call.)
  if (c.getObjVal? "safe_nav").toOption == some (.bool true) then throw "a safe navigation call"
  -- `x.m!` that the checker resolved to `m` (docs/01 §10): `x = x.m`.
  if name.endsWith "!" then
    if let .ok t := T.calls.getObjVal? (toString id) then
      if (t.getObjValAs? String "t").toOption == some "method" then
        let m ← T.method (← nat (← field t "method"))
        let base := String.ofList (name.toList.dropLast)
        if (← str (← field m "name")) == base then
          if recvJ == .null then throw "a bang sugar without a receiver"
          let (k, x) ← variant (← field recvJ "kind")
          unless k == "Local" do throw "a bang sugar on a receiver not a local"
          let x ← localName (← str x)
          return .assign x (← call T id (c.setObjVal! "name" (Json.str base)))
  -- (`&p`: a procedure given as the block.)
  let mut args : List Json := []
  let mut bpass : Option Json := none
  let mut kws0 : List (String × Json) := []
  for a in (← arr (← field c "args")) do
    match ← variant a with
    | ("BlockPass", e) => bpass := some e
    | ("Keyword", kv) => kws0 := kws0 ++ [(← str (← field kv "name"), ← field kv "value")]
    | _ =>
      -- (A positional argument after a keyword one: evaluated in source
      -- order, which the built-in call's argument list would not keep.)
      unless kws0.isEmpty do throw "a positional argument after a keyword one"
      args := args ++ [← positional a]
  let blk ← field c "block"
  let kws := kws0
  let fillParams := fillParams args kws
  let kwArgs : CM (List Expr) := kws.mapM fun (_, e) => expr T e
  -- (The receiver of `new`, a class, is not an expression here.)
  let isNew := match T.calls.getObjVal? (toString id) with
    | .ok t => (t.getObjValAs? String "t").toOption == some "constructor"
    | .error _ => false
  let recv : Option Expr ← match recvJ with
    | .null => pure none
    | r => if isNew then pure none else pure (some (← expr T r))
  let target ← match T.calls.getObjVal? (toString id) with
    | .ok t => pure t
    | .error _ =>
      -- A call the checker did not resolve because its receiver has no
      -- value there (typed `Nothing`: a point it found dead): a point
      -- the model must find dead too, or the program disagrees (a branch
      -- the Rust checker narrowed to nothing that a value reaches).
      if let .ok rid := recvJ.getObjValAs? Nat "id" then
        if let .ok rtj := T.nodeTypes.getObjVal? (toString rid) then
          if (rtj.getObjValAs? String "t").toOption == some "nothing" then
            return .absurd
      throw s!"call {name} not resolved"
  -- `&p` reaches a program's method only (below).
  if bpass.isSome then
    if (← str (← field target "t")) != "method" || ["nil?", "==", "!=", "is_a?"].contains name then
      throw "a block pass to a built-in"
  let lit (a : Json) : M String := do pure (← variant (← field a "kind")).1
  -- A data-less variant as a value (compared below).
  let isVariant (a : Json) : M Bool := do
    unless (← lit a) == "Const" do return false
    match T.constTargets.getObjVal? (toString (← nat (← field a "id"))) with
    | .ok t => pure ((← str (← field t "t")) == "variant")
    | .error _ => pure false
  -- `x == V` (`V == x`, `!=`) with a variant without data: as Rust
  -- narrows it (`equality_facts`), `x.is_a?(V)`, the variant having one
  -- value. A program's own `==` or `!=` keeps it out of range.
  if (name == "==" || name == "!=") && recvJ != .null then
    if let [a] := args then
      let other ← if ← isVariant a then pure (some (recvJ, a))
        else if ← isVariant recvJ then pure (some (a, recvJ)) else pure none
      if let some (x, vj) := other then
        if ← T.methods.anyM (fun m => do
            let n ← str (← field m "name")
            pure ((n == "==" || n == "!=") && (← field m "native") != .bool true)) then
          throw "a comparison with a variant value and a user-defined =="
        let target ← match T.constTargets.getObjVal? (toString (← nat (← field vj "id"))) with
          | .ok t => pure t
          | .error _ => throw "a constant read not resolved"
        let some q := T.qclass (← nat (← field target "id")) | throw "a variant out of range"
        -- (Only where the value can be the variant for the model: its
        -- type has the variant, its enum or `Object`. Elsewhere the test
        -- is false for the model, which would leave the branch dead and
        -- unchecked, where the Rust checker, which only warns that the
        -- two are never equal, checks it.)
        let parent ← match ← field (← T.cls (← nat (← field target "id"))) "superclass" with
          | .null => pure none
          | t => do pure (T.qclass (← nat (← field t "id")))
        let xt ← T.nodeTy (← nat (← field x "id"))
        unless xt.any (fun a => match a with
            | .cls k _ => k == q || k == 0 || some k == parent
            | _ => false) do
          throw "a comparison with a variant the value cannot be"
        let test := Expr.isA (← expr T x) (.cls q [])
        return if name == "==" then test else .not test
  -- (`==`/`!=` against `nil`, `true`, `false` of a built-in class's value:
  -- the Rust checker narrows, as a final class's; the model's atom of it
  -- is not final.)
  if (name == "==" || name == "!=") && args.length == 1 then
    if let some rid := (recvJ.getObjVal? "id").toOption.bind (·.getNat?.toOption) then
      if let .ok rtj := T.nodeTypes.getObjVal? (toString rid) then
        let tops := match rtj.getObjValAs? String "t" with
          | .ok "union" => (rtj.getObjValAs? (Array Json) "members").toOption.getD #[]
          | _ => #[rtj]
        if tops.any (fun m => ((m.getObjValAs? Nat "id").toOption.map T.builtins.contains) == some true) then
          if ["Nil", "True", "False"].contains (← lit args[0]!) then throw s!"a {name} of a built-in class's value"
  -- The tests: forms of their own (design §1.3).
  match name, recv, args, blk with
  | "nil?", some r, [], .null => return .isNil r
  | "==", some r, [a], .null =>
    match ← lit a with
    | "Nil" => return .eqNil r
    | "True" => return .eqTrue r
    | "False" => return .eqFalse r
    | _ => pure ()
  | "!=", some r, [a], .null =>
    -- The model's `!=` is `!(==)`; a program's own `!=` (a `data` type may
    -- define one) is out of range.
    -- (The call resolves to `Object#!=` on an `X?`: look for any.)
    if ← T.methods.anyM (fun m => do
        pure ((← str (← field m "name")) == "!=" && (← field m "native") != .bool true)) then
      throw "a user-defined !="
    match ← lit a with
    | "Nil" => return .neNil r
    | "True" => return .not (.eqTrue r)
    | "False" => return .not (.eqFalse r)
    | _ => pure ()
  | _, _, _, _ => pure ()
  -- (Keyword arguments: to a built-in method or a built-in class's `new`.)
  unless kws.isEmpty do
    let tt ← str (← field target "t")
    let ok ← if tt == "method" then pure true
      else if tt == "constructor" then do pure (T.builtins.contains (← nat (← field target "class")))
      else pure false
    unless ok do throw "a Keyword argument"
  match ← str (← field target "t") with
  | "is_a" =>
    let some r := recv | throw "is_a? without a receiver"
    let tj ← field target "type"
    if let .ok rid := recvJ.getObjValAs? Nat "id" then
      if let .ok rt := T.nodeTypes.getObjVal? (toString rid) then
        if T.namesModule rt then throw "a test of a value of a program's module's type"
    -- (Only a target the model's test sees as the run time's does:
    -- `Tables.testTarget`. An array's or a tuple's elements are tested by
    -- both (docs/02 §7; `Atom.elemChecked` in the model); another class's
    -- arguments must follow from the static type, the model's
    -- `verifiable`.)
    -- (The receiver's Rust type, where the model's type of the receiver
    -- is that annotation's: a local or a field, checked with one type.)
    let rty : Except String Json ← do
      match (← variant (← field recvJ "kind")).1, recvJ.getObjValAs? Nat "id" with
      | "Local", .ok rid | "IVar", .ok rid =>
        if T.varied.contains (.num rid) then pure (.error s!"node {rid} checked with different types")
        else match T.nodeTypes.getObjVal? (toString rid) with
          | .ok t => pure (.ok t)
          | .error _ => pure (.error s!"node {rid} has no type")
      | _, _ => pure (.error "a test of a generic class on a receiver that is not a local or a field")
    T.testTarget true tj rty
    -- (After the target's own reasons: quarz#1537, `namesClassObject`.)
    if let .ok rid := recvJ.getObjValAs? Nat "id" then
      if let .ok rt := T.nodeTypes.getObjVal? (toString rid) then
        if namesClassObject rt then throw "a test of a value typed a class's object"
    match ← T.ty tj with
    | [a] => return .isA r a
    | _ => throw "is_a? of a union"
  -- `raise` (docs/01 §12): an exception, a class (made without a
  -- message, or with the second argument), a string (a `RuntimeError`);
  -- bare in a `rescue` clause, the exception being handled.
  | "raise" =>
    let excAtom (cid : Nat) : M Atom := do
      match T.qclass cid with
      | some q => pure (.cls q [])
      | none => throw s!"raise of {← T.className cid}"
    let made (cid : Nat) (as : List Expr) : CM Expr := do
      -- The run time makes it with its fields `nil`, no `initialize` run.
      unless ← T.excPlain cid do throw "raise of an exception class with fields or initialize"
      pure (.prim "new" as (as.map fun _ => [.nil, .bool, .int, .str, .cls 0 []]) [← excAtom cid])
    match args with
    | [] =>
      let some x := (← read).exc | throw "a bare raise outside rescue"
      let some eid ← T.classId "Exception" | throw "no Exception"
      return .raise (.var x [← excAtom eid])
    | [a] =>
      let aty ← field T.nodeTypes (toString (← nat (← field a "id")))
      match ← str (← field aty "t") with
      | "class_object" =>
        unless (← variant (← field a "kind")).1 == "Const" do throw "raise of a class value"
        let target ← match T.constTargets.getObjVal? (toString (← nat (← field a "id"))) with
          | .ok t => pure t
          | .error _ => throw "a constant read not resolved"
        unless (← str (← field target "t")) == "class" do throw "raise of a class value"
        return .raise (← made (← nat (← field target "id")) [])
      | _ =>
        match ← T.ty aty with
        | [.str] =>
          let some rid ← T.classId "RuntimeError" | throw "no RuntimeError"
          return .raise (← made rid [← expr T a])
        | _ => return .raise (← expr T a)
    | [k, msg] =>
      unless (← variant (← field k "kind")).1 == "Const" do throw "raise of a class value"
      let target ← match T.constTargets.getObjVal? (toString (← nat (← field k "id"))) with
        | .ok t => pure t
        | .error _ => throw "a constant read not resolved"
      unless (← str (← field target "t")) == "class" do throw "raise of a class value"
      return .raise (← made (← nat (← field target "id")) [← expr T msg])
    | _ => throw "raise with more arguments"
  -- `f.call(args)` (`f.(args)`, `f[args]`): a procedure run.
  | "proc_call" =>
    unless blk == .null do throw "a block given to a procedure"
    let some r := recv | throw "a procedure call without a receiver"
    return .callProc r (← args.mapM (expr T))
  | "constructor" =>
    -- `C.new(args)`: the fields' defaults, then `initialize`.
    unless blk == .null do throw "a block given to new"
    let k ← nat (← field target "class")
    -- (`new` in a class method, on its receiver: the receiver's class's,
    -- through its metaclass's `new@meta`, design §19.)
    let onSelf ← if recvJ == .null then pure true else do pure ((← variant (← field recvJ "kind")).1 == "SelfRef")
    if (← read).classSide && onSelf then
      return .call .self "new@meta" [] (← args.mapM (expr T))
    let some q := T.qclass k | throw s!"new of {← T.className k}"
    -- A built-in class's (design §18): a built-in call making the value,
    -- its arguments of its `initialize`'s declared types.
    if T.builtins.contains k then
      if T.varied.contains (.num id) then throw s!"node {id} checked with different types"
      let (q', targs) ← T.tyClass (← field T.nodeTypes (toString id))
      unless q' == q do throw "a new of another class than its type"
      let ips ← (← arr (← field (← T.cls k) "type_params")).toList.mapM fun p => do nat (← field p "id")
      let params ← match ← field target "init" with
        | .null => if args.isEmpty && kws.isEmpty then pure [] else throw "a built-in new with arguments and no initialize"
        | ij => do
          let mi ← T.method (← nat ij)
          unless (← nat (← field mi "owner")) == k do throw "a built-in new taking an initialize further up"
          let ps := (← arr (← field mi "params")).toList
          fillParams ps fun p => do T.tyIn (ips.zip targs) (← field p "type")
      return .prim "new" ((← args.mapM (expr T)) ++ (← kwArgs)) params [.cls q targs]
    -- An exception made: what the built-in `initialize` gives, opaque.
    if ← T.excInit k then
      unless ← T.excPlain k do throw "new of an exception class with fields"
      return .prim "new" (← args.mapM (expr T)) (← args.mapM fun _ => pure [.nil, .bool, .int, .str, .cls 0 []])
        [.cls q []]
    -- The Rust checker picks among the ancestors' overloads: in range
    -- only where it picks the one the model's `new` runs.
    let init := match ← field target "init" with
      | .null => none
      | j => j.getNat?.toOption
    unless init == (← T.nearestInit k) do throw "a new taking an initialize further up"
    -- The type arguments the checker gave the object (one type across
    -- the passes, as `nodeTy` asks).
    if T.varied.contains (.num id) then throw s!"node {id} checked with different types"
    let (q', targs) ← T.tyClass (← field T.nodeTypes (toString id))
    unless q' == q do throw "a new of another class than its type"
    -- (`initialize`'s parameters it leaves: their defaults, literals (which
    -- read nothing and do nothing), after the arguments as Quarz's are.)
    let mut extra : List Expr := []
    if let some ii := init then
      let mi ← T.method ii
      let pjs := (← arr (← field mi "params")).toList
      if args.length < pjs.length then
        let some dj := T.defs.find? fun d => (d.getObjValAs? Nat "method").toOption == some ii
          | throw "an initialize's definition"
        -- (A `data` type's generated `initialize` has no definition: its
        -- defaults are the fields', which `accessor` leaves out of range
        -- by the same reason.)
        if (← field dj "def") == .null then
          if (← str (← field mi "synth")) == "DataInit" then throw "a data field with a default"
          throw "a new leaving a parameter of an initialize without a definition"
        let dps := (← arr (← field (← field (← field dj "def") "params") "list")).toList
        for dp in dps.drop args.length do
          let dv ← field dp "default"
          let (dk, dvv) ← variant (← field dv "kind")
          unless ["Int", "Float", "Str", "Nil", "True", "False", "Symbol"].contains dk do
            throw "a new leaving a parameter whose default is not a literal"
          -- (An interpolation is not a literal: it reads the callee's names.)
          if dk == "Str" then
            for pt in (← arr dvv) do
              unless (← variant pt).1 == "Lit" do throw "a new leaving a parameter whose default interpolates"
          extra := extra ++ [← expr T dv]
    return .new q targs ((← args.mapM (expr T)) ++ extra)
  | "method" =>
    callMethod T id name implicitRecv recvJ recv args bpass kws blk target
  | t => throw s!"a {t} call"

/-- A call the checker resolved to a method (`call`, its `"method"`
target): a function of its own, the translation of a call being more
than the compiler takes in one. -/
partial def callMethod (T : Tables) (id : Nat) (name : String) (implicitRecv : Bool) (recvJ : Json)
    (recv : Option Expr) (args : List Json) (bpass : Option Json) (kws : List (String × Json)) (blk : Json)
    (target : Json) : CM Expr := do
  let fillParams := fillParams args kws
  let kwArgs : CM (List Expr) := kws.mapM fun (_, e) => expr T e
  let m ← T.method (← nat (← field target "method"))
  -- A call on a union receiver: by name at run time (out of range), or
  -- by the checker's table when its members' methods differ.
  if T.unionConflicts.contains (.num id) then throw s!"a call of {name} on a union that goes by name"
  if let .ok (.arr tbl) := T.unionCalls.getObjVal? (toString id) then
    let mids ← tbl.toList.mapM fun e => do nat (← field e "method")
    -- (Built-in methods only: a built-in call, typed by its
    -- declaration as on any receiver, below.)
    let builtin (mid : Nat) : CM Bool := do
      let mj ← T.method mid
      let o ← nat (← field mj "owner")
      pure ((← field mj "native") == .bool true || !(T.qclass o).any (· ≥ 2) || T.builtins.contains o ||
        T.excIds.contains o)
    if mids.eraseDups.length > 1 && !(← mids.allM builtin) then
      if blk != .null || bpass.isSome || !kws.isEmpty then
        throw s!"a call of {name} on a union with a block or keyword arguments"
      return ← unionCall T id name recvJ recv (← args.mapM (expr T)) tbl.toList
    -- (Built-in methods that differ, `x * 2` of an `Int | String`: the
    -- run time picks by the value's class; one built-in call typed by
    -- the recorded method's declaration would have the other members'
    -- results, and the code after them, as nothing. Unless the
    -- declarations say the same, parameters and result, of types that
    -- name no type parameter: `to_s` of an `Int | String`.)
    if mids.eraseDups.length > 1 then
      unless ← T.sameDeclaration mids do
        throw s!"a call of {name} on a union whose members' built-in methods differ"
  -- (`x.class`, `Object`'s built-in: typed `Class`, any value, or the
  -- value's class's own object (`Type[Self]`, quarz#427), which no
  -- built-in call gives in the model. In range only where the call's
  -- own type is `Class` itself: anything else, a union of class objects
  -- too, is out of range. And for a receiver of a program's class, or a
  -- union with one, whatever the call's type: the verdict is then the
  -- same under either typing.)
  if name == "class" && (← field m "native") == .bool true && (← nat (← field m "owner")) == T.objectId then
    let typeOf (nid : Option Nat) : Option Json :=
      nid.bind fun i => (T.nodeTypes.getObjVal? (toString i)).toOption
    let programClass (tj : Json) : Bool :=
      (tj.getObjValAs? String "t").toOption == some "class" &&
        ((tj.getObjValAs? Nat "id").toOption.bind T.metaOf).isSome
    let ofProgram := match typeOf ((recvJ.getObjVal? "id").toOption.bind (·.getNat?.toOption)) with
      | some tj => programClass tj ||
          ((tj.getObjValAs? String "t").toOption == some "union" &&
            ((tj.getObjValAs? (Array Json) "members").toOption.getD #[]).any programClass)
      -- (No receiver, or one without a type: `self`'s.)
      | none => true
    if ofProgram then throw "the class of a program's class's value"
    let plain := match typeOf (some id) with
      | some tj => (tj.getObjValAs? String "t").toOption == some "class_object" &&
          (tj.getObjValAs? Nat "id").toOption == some T.objectId
      | none => false
    unless plain do throw "the class of a value, not typed Class"
  -- (On a class's object: its class methods (its metaclass's) or a
  -- built-in one; an included module's, out of range, design §19.)
  let classMeth := (← field m "singleton") == .bool true && (T.metaOf (← nat (← field m "owner"))).isSome
  -- (In a class method, an implicit call: its class's class method (a
  -- `-> Self` one of its own class), a function or a built-in one.)
  if recvJ == .null && (← read).classSide then
    let o ← nat (← field m "owner")
    unless classMeth || (← field m "native") == .bool true || T.qclass o == some 1 || o == T.kernelId do
      throw s!"{name} in a class method, not a class method"
    if classMeth then
      let rj ← field m "ret"
      if (rj.getObjValAs? String "t").toOption == some "param" &&
          (rj.getObjValAs? Nat "id").toOption == some T.selfParam && (← read).rcls != some o then
        throw s!"{name}, a class method returning Self, of another class"
  if let some rid := (recvJ.getObjVal? "id").toOption.bind (·.getNat?.toOption) then
    if let .ok rtj := T.nodeTypes.getObjVal? (toString rid) then
      if (rtj.getObjValAs? String "t").toOption == some "union" then
        if ((rtj.getObjValAs? (Array Json) "members").toOption.getD #[]).any fun mj =>
            (mj.getObjValAs? String "t").toOption == some "class_object" then
          throw s!"{name} on a union of class objects"
      if (rtj.getObjValAs? String "t").toOption == some "class_object" then
        let classSide := (← field m "singleton") == .bool true &&
          (T.metaOf (← nat (← field m "owner"))).isSome
        unless classSide || (← field m "native") == .bool true do
          throw s!"{name} on a class's object, not a class method"
        -- (`-> Self`: the model's result is the method's class's instance,
        -- the Rust checker's the receiver's.)
        if classSide then
          let rj ← field m "ret"
          if (rj.getObjValAs? String "t").toOption == some "param" &&
              (rj.getObjValAs? Nat "id").toOption == some T.selfParam &&
              (rtj.getObjValAs? Nat "id").toOption != some (← nat (← field m "owner")) then
            throw s!"{name}, a class method returning Self, on a subclass"
  -- (In a function, a method of `self` is the file's top-level
  -- object's, `Object`'s: the model's would run on the caller's.)
  if implicitRecv && (← T.inFunction) then
    let o ← nat (← field m "owner")
    unless T.qclass o == some 1 || o == T.kernelId do throw s!"{name}, a method of self, in a function"
  let native := (← field m "native") == .bool true
  -- On an array: `Array`'s methods and those of the modules it includes
  -- (`Enumerable[T]`), native or written in Quarz, are built-in calls
  -- typed by their declarations (the prelude's bodies are the Rust
  -- checker's to check, not the model's); `Object`'s are out of range.
  let onArray (rt : Ty) : Bool := rt.any fun a => match a with | .cls k _ => isElems k | _ => false
  -- (An extension's method: one on a program's class is that class's
  -- method of its own name (`modelName`); a prelude extension's, out of
  -- range. On a union, Rust may choose per member: out of range.)
  if (← field m "extension") != .null then
    let o ← nat (← field m "owner")
    if (T.qclass o).all (· < 2) || (T.qclass o) == some arrIdx || T.excIds.contains o then
      throw s!"an extension's method {name}"
    -- (A program's extension's method on an opaque built-in class,
    -- quarz#1810: a built-in call would stand for it, and the method
    -- the model has of its body would never be called. The prelude's
    -- and a std module's are as the class's own.)
    if ← T.programExtOnBuiltin m then
      throw s!"a program's extension's method {name} on a built-in class"
    if let some rj := (recvJ.getObjVal? "id").toOption then
      if (← T.nodeTy (← nat rj)).length > 1 then throw s!"an extension's method {name} on a union"
  -- The receiver's view of the method's owner (its parameters, `Self`).
  let recvEnv : Option (List (Nat × Ty)) ← match (recvJ.getObjVal? "id").toOption with
    -- (The implicit receiver, `self`: the view an explicit `self` gets,
    -- of the type `self` has in the method, quarz#1796. In a block or
    -- a lambda too: `self` is the method's there, a block with a
    -- receiver of its own being out of range.)
    -- Only for a signature that reads the view (a type parameter, `Self`):
    -- any other call is as it was.
    | none => T.implicitView (← read).selfTy m
    | some rid => do
      match T.nodeTypes.getObjVal? (toString (← nat rid)) with
      | .ok rj => T.receiverEnv (← T.arrayView rj) (← nat (← field m "owner"))
      | .error _ => pure none
  let arrayEnv : Option (List (Nat × Ty)) ← match (recvJ.getObjVal? "id").toOption with
    | none => pure none
    | some rj => do
      let rt ← T.nodeTy (← nat rj)
      if !onArray rt then pure none else
      unless rt.all (fun a => match a with | .cls k _ => isElems k | _ => false) do
        throw "an array method on a union"
      match recvEnv with
      | some env =>
        -- (Array's own methods, or its includes': not `Object`'s.)
        let owner ← nat (← field m "owner")
        let (aid, _) ← T.arrayInfo
        let incs ← (← arr (← field (← T.cls aid) "includes")).toList.mapM fun i => do nat (← field i "id")
        unless owner == aid || incs.contains owner do throw s!"an array's method {name} of another class"
        pure (some env)
      | none => throw s!"an array's method {name} of another class"
  let synth ← str (← field m "synth")
  let as ← args.mapM (expr T)
  -- An accessor `attr_*` makes is a method of the model (`accessor`).
  let owner ← nat (← field m "owner")
  let accessor := (synth.startsWith "FieldGet(" || synth.startsWith "FieldSet(") &&
    (T.qclass owner).any (· ≥ 2) && !T.excIds.contains owner && !T.builtins.contains owner
  -- A method of a module the prelude declares (`Comparable`,
  -- `Enumerable`), which a program's class includes: a built-in call, its
  -- module's parameters and `Self` through the receiver's class.
  let ownerJ ← T.cls owner
  let preludeModule := (← str (← field ownerJ "kind")) == "Module" && (T.qclass owner).isNone &&
    (T.modCopies owner).isNone
  let classSide := (← field m "singleton") == .bool true
  let preludeModule := preludeModule && owner != T.kernelId && !classSide
  if preludeModule && recvEnv.isNone then
    throw s!"a method {name} of a module, its receiver's view unknown"
  -- (A built-in call does not dispatch: a program's method of the name,
  -- which a subclass's object would run instead, puts it out of range.)
  if preludeModule then
    let rcid ← match (recvJ.getObjVal? "id").toOption with
      | none => throw s!"a module's method {name} on self"
      | some rid => do
        let rj ← field T.nodeTypes (toString (← nat rid))
        unless (← str (← field rj "t")) == "class" do throw s!"a module's method {name} on a union"
        nat (← field rj "id")
    -- A program's class related to the receiver's (above it: the
    -- module may hide its method, or an abstract stub may hide it;
    -- below: a subclass's object would run its own) defining the name,
    -- or overloading a name the module declares (its body may call it):
    -- the built-in call does not dispatch as Quarz does.
    let modNames ← T.moduleNames owner
    let related ← T.methods.toList.filterM fun m' => do
      let o ← nat (← field m' "owner")
      if (T.qclass o).isNone then return false
      pure ((← rsub T o rcid) || (← rsub T rcid o))
    if ← T.definedByRelated m name (some rcid) then throw s!"a module's method {name} a program's class defines"
    for m' in related do
      let n' ← str (← field m' "name")
      if modNames.contains n' then
        let ok ← try T.matchesModule owner m' catch _ => pure false
        unless ok do throw s!"a module's method {name}: a program's {n'} of another signature than its module's"
  -- (A built-in class's method on its values: the receiver's view of the
  -- class's parameters, design §18.)
  let builtinOwner := T.builtins.contains owner
  if builtinOwner && recvEnv.isNone && !classSide then throw s!"a method {name} of a built-in class, its receiver's view unknown"
  if (native || synth != "None" || T.excIds.contains owner || arrayEnv.isSome || preludeModule || builtinOwner ||
      (classSide && (T.qclass owner).isNone && (T.modCopies owner).isNone) || owner == T.kernelId) &&
      !accessor then
    -- A built-in method: its declared types. On the implicit receiver,
    -- it takes `self` (it may read its fields), but a `Kernel`
    -- function.
    -- (With the implicit receiver's view, quarz#1796: a built-in call
    -- does not dispatch, so a program's class related to `self`'s
    -- defining the name, which a subclass's object would run instead,
    -- puts it out of range, by the test a prelude module's method has
    -- above.)
    -- And on any receiver (quarz#1803): each class of its type; a
    -- receiver of another type (a type parameter's, a class's object),
    -- or an implicit one where `self`'s class is not known (a module's
    -- method, a class method), any class.
    T.dispatchesAsBuiltin m name recvJ (← read).selfTy
    -- (`Self` in its signature, on an implicit receiver whose type is
    -- not known (a constant's value, an extension of a built-in
    -- class): out of range, quarz#1804. Narrower than needed
    -- where the result is used as an `Object`: typed without a view,
    -- `Self` any value, such a call agreed.)
    if implicitRecv && recvEnv.isNone && (← nat (← field m "owner")) != T.kernelId &&
        namesSelf T.selfParam (Json.arr #[← field m "params", ← field m "ret", ← field m "block"]) then
      throw s!"a built-in {name} giving Self on self, whose type is not known"
    -- A block given to it (design §14): scoped as a block here, made a
    -- loop running it any number of times by `unblock`.
    let withBlock (env : List (Nat × Ty)) (e : Expr) : CM Expr := do
      if blk == .null && bpass.isNone then return e
      let .prim _ pargs pparams pret := e | throw "a built-in call"
      -- (One returning `Nothing` is dead to the model, its block too,
      -- which Rust runs.)
      if pret.isEmpty then throw s!"a block given to built-in {name} returning Nothing"
      let sigJ ← field m "block"
      let ty ← match sigJ with
        | .null => throw s!"a block given to built-in {name} that takes none"
        | sig => field sig "type"
      -- (One it keeps, `at_exit`'s: run later, not a loop: a procedure
      -- given to it, design §23. `trap`'s is a program with tasks.)
      let kept := match sigJ.getObjVal? "name" with
        | .ok .null | .ok (.str "&") | .error _ => false
        | _ => true
      unless (← str (← field ty "t")) == "proc" do throw "a block type"
      -- (A block with a receiver of its own, `Self.() -> R`: `self` is not
      -- the enclosing one.)
      unless (← field ty "recv") == .null do throw s!"a block of built-in {name} with a receiver"
      let tys ← (← arr (← field ty "params")).toList.mapM fun t => (T.tyIn env t : M Ty)
      unless tys.all Ty.closed do throw s!"a block of built-in {name} of an open type"
      let rj ← field ty "ret"
      let sret ← T.tyIn env rj
      unless sret.closed do throw s!"a block of built-in {name} of an open type"
      -- A block pass: the block it stands for (design §22). `&:name`, the
      -- block `{ |x| x.name }` (the method the name finds on the block
      -- parameter's class, called on it by name, as Quarz's); `&f`, a
      -- local holding a procedure of the block's parameters, the block
      -- `{ |a..| f.call(a..) }`.
      if let some pe := bpass then
        let ps := (List.range tys.length).map fun i => s!"&{id}.{i}"
        for (x, t) in ps.zip tys do modify (addLocal · x t)
        let bd ← match ← variant (← field pe "kind") with
          | ("Symbol", sv) => do
            let [t] := tys | throw s!"&:name to built-in {name}, a block of other parameters"
            match ← T.symTarget t (← str sv) with
            | .builtin mn ret =>
              let bd := Expr.prim mn [.var (ps.headD "") t] [t] ret
              let bd := if (← str (← field rj "t")) == "void" then Expr.seq bd .nil else bd
              return .callBlk (.prim ("#builtin " ++ name) pargs pparams pret) name [] [.prim "#sig" [] tys sret] ps bd
            | .program n => pure (Expr.call (.var (ps.headD "") t) n [] [])
          | ("Local", _) => do
            let f ← expr T pe
            let pt ← T.nodeTy (← nat (← field pe "id"))
            let [.cls k as] := pt | throw "&f of a type not a procedure's"
            unless 2 ≤ k && k ≤ 2 + procMax && as.length == tys.length + 1 do throw "&f of another arity"
            -- (The procedure read once, before the call, as Quarz's: the
            -- arguments plain, so the order does not matter.)
            let plain : Expr → Bool := fun x => match x with
              | .var .. | .self | .nil | .tru | .fls | .int _ | .str _ | .flt _ => true
              | _ => false
            unless pargs.all plain do throw "&f after arguments not plain"
            let tmp := s!"&{id}"
            modify (addLocal · tmp pt)
            let bd := Expr.callProc (.var tmp pt) ((ps.zip tys).map fun (x, t) => .var x t)
            let bd := if (← str (← field rj "t")) == "void" then Expr.seq bd .nil else bd
            return .seq (.assign tmp f)
              (.callBlk (.prim ("#builtin " ++ name) pargs pparams pret) name [] [.prim "#sig" [] tys sret] ps bd)
          | (k, _) => throw s!"a block pass of a {k}"
        let bd := if (← str (← field rj "t")) == "void" then Expr.seq bd .nil else bd
        return .callBlk (.prim ("#builtin " ++ name) pargs pparams pret) name [] [.prim "#sig" [] tys sret] ps bd
      let pjs := (← arr (← field (← field blk "params") "list")).toList
      let ps ← pjs.mapM fun p => do
        unless (← str (← field p "kind")) == "Positional" do throw "a block parameter not positional"
        str (← field p "name")
      -- (Fewer than it gives: the rest dropped, `3.times { ... }`.)
      unless ps.length ≤ tys.length do throw s!"a block of built-in {name}'s parameters"
      if kept then
        unless ps.length == tys.length do throw s!"a block kept by built-in {name} of fewer parameters"
        -- (An annotated parameter is declared by its annotation, which
        -- the tree keeps unresolved: out of range, as below.)
        for pj in pjs do
          unless (pj.getObjVal? "ty").toOption.getD .null == .null do throw "an annotated block parameter"
        let void := (← str (← field rj "t")) == "void"
        let lam ← lambdaOf T ps tys sret void (← arr (← field blk "body")) (some id)
        unless tys.length ≤ procMax do throw s!"a block kept by built-in {name} of too many parameters"
        let pt : Ty := [.cls (2 + tys.length) (tys ++ [sret])]
        return .prim name (pargs ++ [lam]) (pparams ++ [pt]) pret
      -- (An annotated parameter is declared by its annotation, which the
      -- tree keeps unresolved: out of range.)
      for ((x, t), pj) in (ps.zip tys).zip pjs do
        unless (pj.getObjVal? "ty").toOption.getD .null == .null do
          throw "an annotated block parameter"
        if (← get).any (fun (y, u) => y == x && u != t) then
          throw s!"block parameter {x} of two types"
        modify (addLocal · x t)
      let bd ← T.declaredResult id (← hidingParams ps (withReader (fun w => { w with blockNext := true })
        (body T (← arr (← field blk "body")))))
      if hasRet bd then throw "a return in a block"
      let bd := if (← str (← field rj "t")) == "void" then Expr.seq bd .nil else bd
      return .callBlk (.prim ("#builtin " ++ name) pargs pparams pret) name [] [.prim "#sig" [] tys sret] ps bd
    -- A rest parameter (`*args`) takes as many arguments as are given,
    -- each of its element type.
    -- Otherwise the positional parameters the call fills; those it
    -- leaves, and keyword ones, must have defaults.
    let ps := (← arr (← field m "params")).toList
    -- An array's method: its declared types, the receiver's element type
    -- for `Array`'s parameter, the method's own from the call's result
    -- type (the checker's instantiation).
    if let some env0 := arrayEnv then
      let some r := recv | throw "an array method without a receiver"
      let rt ← T.nodeTy (← nat (← field recvJ "id"))
      let env ← T.solve env0 (← field m "ret") (← T.nodeTy id)
      -- (A lower bound, `U >: T`, widens what the checker chose: a
      -- result it narrowed below the bound disagrees.)
      let mut env := env
      for tp in (← arr (← field m "type_params")) do
        let tid ← nat (← field tp "id")
        let some u := (env.find? (·.1 == tid)).map (·.2) | throw "a method type parameter not in the result"
        unless (← arr (← field tp "bounds")).isEmpty do throw "a bounded method type parameter"
        match ← field tp "lower" with
        | .null => pure ()
        | lj =>
          let lo ← T.tyIn env lj
          env := env.map fun (i, t) => if i == tid then (i, t ++ lo.filter (!t.contains ·)) else (i, t)
      if ← ps.anyM (fun p => do pure ((← str (← field p "kind")) == "Rest" || (← str (← field p "kind")) == "KeywordRest")) then
        throw "an array method's parameters"
      let params ← fillParams ps fun p => do T.tyIn env (← field p "type")
      -- (A tuple's element by a literal index: that member of the
      -- receiver's type, the translator's own rule (docs/02 §6), not
      -- the Rust checker's answer.)
      let ret ← match rt, args with
        | [.cls k ms], [ij] => do
          match ← variant (← field ij "kind") with
          | ("Int", n) =>
            match (n.getObjValAs? Nat "value").toOption.bind (ms[·]?) with
            | some mt => if k > arrIdx && name == "[]" then pure mt else T.tyIn env (← field m "ret")
            | none => T.tyIn env (← field m "ret")
          | _ => T.tyIn env (← field m "ret")
        | _, _ => T.tyIn env (← field m "ret")
      return ← withBlock env (.prim name (r :: as ++ (← kwArgs)) (rt :: params) ret)
    -- (A generic one's type parameters: what the call's result type
    -- says, where it says it; a lower bound widens it.)
    let tps ← arr (← field m "type_params")
    -- (A class method's class parameters too: what its result type
    -- says, the checker's instantiation.)
    let retJ ← field m "ret"
    let env0 ← if classSide then (match T.nodeTy id with
        | .ok rt => T.solve [] retJ rt
        | .error _ => pure []) else pure (recvEnv.getD [])
    let env ← if tps.isEmpty then pure env0 else do
      let env ← match T.nodeTy id with
        | .ok rt => T.solve env0 (← field m "ret") rt
        | .error _ => pure env0
      let mut env := env
      for tp in tps do
        let tid ← nat (← field tp "id")
        if env.any (·.1 == tid) then
          match ← field tp "lower" with
          | .null => pure ()
          | lj =>
            let lo ← T.tyOrTop lj env
            env := env.map fun (i, t) => if i == tid then (i, t ++ lo.filter (!t.contains ·)) else (i, t)
      pure env
    let params ← if ← ps.anyM (fun p => do pure ((← str (← field p "kind")) == "Rest")) then
        unless kws.isEmpty do throw "a keyword argument with a rest parameter"
        -- (The rest last, after positional parameters each given: the
        -- arguments past them are the rest's.)
        let fixed := ps.dropLast
        let some p := ps.getLast? | throw "a rest parameter with others"
        unless (← str (← field p "kind")) == "Rest" &&
            (← fixed.allM fun q => do pure ((← str (← field q "kind")) == "Positional")) &&
            fixed.length ≤ as.length do
          throw "a rest parameter with others"
        -- (Its declared type, `Array[E]`: each argument an `E`.)
        let t ← match ← T.tyOrTop (← field p "type") env with
          | [.cls k [e]] => pure (if k == arrIdx then e else [.cls k [e]])
          | t => pure t
        pure ((← fixed.mapM fun q => do T.tyOrTop (← field q "type") env) ++ (as.drop fixed.length).map fun _ => t)
      else fillParams ps fun p => do T.tyOrTop (← field p "type") env
    let ret ← T.tyOrTop (← field m "ret") env
    let (rs, rps) ← match recv with
      | some r => do
        let rt ← T.nodeTy (← nat (← field recvJ "id"))
        pure ([r], [rt])
      | none =>
        if (← nat (← field m "owner")) == T.kernelId || classSide then pure ([], [])
        else pure ([.self], [[.cls 0 []]])
    return ← withBlock env (.prim name (rs ++ as ++ (← kwArgs)) (rps ++ params) ret)
  -- (A program's method: by its model name, an overload's its own; on
  -- a union, the members' overloads may differ.)
  let rawName := name
  let name ← T.modelName m
  -- (A call leaving parameters with defaults: the callee's class's
  -- wrapper for the ones it gives, which gives the others their
  -- defaults; keyword arguments in their parameters' order.)
  let pjs := (← arr (← field m "params")).toList
  -- (On a union, each member's method binds the keywords by its own
  -- parameters' names.)
  unless kws.isEmpty do
    if let some rj := (recvJ.getObjVal? "id").toOption then
      if (← T.nodeTy (← nat rj)).length > 1 then throw s!"keyword arguments to {rawName} on a union receiver"
  let some given ← givenParams pjs as.length (kws.map (·.1))
    | throw "keyword arguments out of their parameters' order"
  for (p, i) in pjs.zipIdx do
    unless given.contains i || (← field p "default") == .bool true do
      throw s!"a call of {rawName} leaving a parameter without a default"
  let name := if given.length == pjs.length then name
    else if given == List.range given.length then s!"{name}@d{given.length}"
    else name ++ "@k" ++ "_".intercalate (given.map toString)
  -- A generic method of the program's (design §27, quarz#1388): the
  -- types the checker gave its own parameters at this call
  -- (`type_args`, explicit or inferred), one for each, in the method's
  -- order. Its definition says what is in range; here: a call giving
  -- every parameter, on one class's value (or `self`, a function).
  let mtps := (← arr (← field m "type_params")).toList
  let generic := !mtps.isEmpty
  let targs ← if !generic then pure [] else do
    unless given.length == pjs.length && name == (← T.modelName m) do
      throw s!"a call of a generic method {rawName} by a wrapper"
    if let some rj := (recvJ.getObjVal? "id").toOption then
      unless (← T.nodeTy (← nat rj)).length == 1 do throw s!"a call of a generic method {rawName} on a union"
    let tas := ((T.calls.getObjVal? (toString id)).toOption.bind fun c =>
      (c.getObjValAs? (Array Json) "type_args").toOption).getD #[]
    unless tas.size == mtps.length do throw s!"a call of a generic method {rawName} without its type arguments"
    mtps.mapM fun p => do
      let pid ← nat (← field p "id")
      let some ta ← tas.toList.findM? (fun a => do pure ((← nat (← field a "param")) == pid))
        | throw s!"a call of a generic method {rawName} without a type argument"
      (T.ty (← field ta "type") : M Ty)
  let as := as ++ (← kwArgs)
  if name != rawName then
    if let some rj := (recvJ.getObjVal? "id").toOption then
      if (← T.nodeTy (← nat rj)).length > 1 then throw s!"an overload of {rawName} on a union receiver"
  -- (A function called in `initialize` or a field's default: the
  -- model's call is a use of the object, Quarz's is not, docs/01 §3.)
  if T.qclass (← nat (← field m "owner")) == some 1 then
    let w ← read
    if w.init.isSome || (w.rcls.isNone && !w.top) then throw s!"a function {rawName} called in initialize or a field's default"
  let r := recv.getD .self
  -- A named block parameter: the method takes a procedure (its last
  -- parameter), the block given made a lambda.
  -- (Of a union, the classes' methods may differ in whether they keep
  -- the block: out of range when a method of the name keeps it.)
  if blk != .null || bpass.isSome then
    if let some rj := (recvJ.getObjVal? "id").toOption then
      let classes := (← T.nodeTy (← nat rj)).filter fun a => match a with | .cls .. => true | _ => false
      let keeps ← T.methods.anyM fun m' => do
        if (← str (← field m' "name")) != rawName then return false
        match ← field m' "block" with
        | .null => pure false
        | b => pure (match ← field b "name" with | .null | .str "&" => false | _ => true)
      if classes.length > 1 && keeps then throw "a block given to a union receiver"
  let named ← match ← field m "block" with
    | .null => pure false
    | sig => do match ← field sig "name" with
      | .null | .str "&" => pure false
      | _ => pure true
  if generic && (bpass.isSome || named) then throw s!"a block pass or a kept block of a generic method {rawName}"
  if let some e := bpass then
    unless blk == .null do throw "a block and a block pass"
    let pe ← expr T e
    -- Quarz reads `&p` where it is written, among the arguments; the
    -- translation reads it after them (a kept block's procedure is the
    -- last argument; an anonymous block's is read once before the call).
    -- So the receiver, the arguments and the procedure are plain reads:
    -- nothing among them has an effect, and the order does not matter.
    let plain : Expr → Bool := fun x => match x with
      | .var .. | .self | .nil | .tru | .fls | .int _ | .str _ | .flt _ => true
      | _ => false
    unless plain r && as.all plain do throw "a block pass after a call"
    unless (match pe with | .var .. => true | _ => false) do throw "a block pass of an expression"
    if named then return .call r name [] (as ++ [pe])
    -- Into an anonymous block: a block calling it.
    let sig ← field m "block"
    let ty ← field sig "type"
    unless (← str (← field ty "t")) == "proc" do throw "a block type"
    let tys ← (← arr (← field ty "params")).toList.mapM fun t => (T.ty t : M Ty)
    unless tys.all Ty.closed do throw "a block pass to a generic method"
    let void := (← str (← field (← field ty "ret") "t")) == "void"
    let pt ← T.nodeTy (← nat (← field e "id"))
    let tmp := s!"&{id}"
    let ps := (List.range tys.length).map fun i => s!"&{id}.{i}"
    modify (addLocal · tmp pt)
    for (x, t) in ps.zip tys do modify (addLocal · x t)
    let run := Expr.callProc (.var tmp pt) ((ps.zip tys).map fun (x, t) => .var x t)
    return .seq (.assign tmp pe) (.callBlk r name [] as ps (if void then .seq run .nil else run))
  match blk with
  | .null => return .call r name targs as
  | b =>
    if named then
      let ps ← (← arr (← field (← field b "params") "list")).toList.mapM fun p => do
        unless (← str (← field p "kind")) == "Positional" do throw "a block parameter not positional"
        str (← field p "name")
      let ty ← field (← field m "block") "type"
      let tys ← (← arr (← field ty "params")).toList.mapM fun t => (T.ty t : M Ty)
      unless tys.all Ty.closed do throw "a kept block of a generic method"
      unless ps.length == tys.length do throw "a block's parameters"
      let rj ← field ty "ret"
      unless (← T.ty rj).closed do throw "a kept block of a generic method"
      let lam ← lambdaOf T ps tys (← T.ty rj) ((← str (← field rj "t")) == "void") (← arr (← field b "body"))
        (some id)
      return .call r name [] (as ++ [lam])
    let ps ← (← arr (← field (← field b "params") "list")).toList.mapM fun p => do
      unless (← str (← field p "kind")) == "Positional" do throw "a block parameter not positional"
      str (← field p "name")
    -- The block's parameters, as the method's block declares them.
    let sig ← match ← field m "block" with
      | .null => throw "a block given to a method that takes none"
      | s => pure s
    match ← str (← field (← field sig "type") "t") with
    | "proc" =>
      -- Types naming the method's class's parameters, as the receiver
      -- sees them: its own arguments when it is of that class (another
      -- class's view, through the chain, is out of range here); the
      -- method's own, the call's type arguments after them.
      let ownerId ← nat (← field m "owner")
      let owner := T.qclass ownerId
      let sigTys (Tm : Tables) : M (List Ty) := do
        (← arr (← field (← field sig "type") "params")).toList.mapM fun t => (Tm.ty t : M Ty)
      let tys ← match recvJ.getObjVal? "id" |>.toOption with
        | none =>
          if generic && owner == some 1 then
            -- (A function: the copy in the class this code is in, whose
            -- parameters stand for themselves.)
            let n := T.classN
            let tys ← sigTys (← (T.inMethod m n : M _)).1
            pure (tys.map (Ty.subst ((List.range n).map (fun i => [Atom.param i]) ++ targs)))
          else
            let tys ← sigTys T
            unless tys.all Ty.closed do throw "a block of a generic method on self"
            pure tys
        | some rj =>
          let rt ← T.nodeTy (← nat rj)
          match rt with
          | [.cls k as] =>
            let tys ← sigTys (← (if generic then T.inMethod m as.length else pure (T, []) : M _)).1
            if tys.all Ty.closed then pure tys else
              unless owner == some k do throw "a block of a generic method through a subclass"
              pure (tys.map (Ty.subst (as ++ targs)))
          | _ =>
            let tys ← sigTys T
            unless tys.all Ty.closed do throw "a block of a generic method on a union"
            pure tys
      -- A parameter named like a local of another type (another
      -- block's parameter: one local for the model).
      -- (Quarz drops what a block with fewer parameters does not take;
      -- the model's block takes them all.)
      unless ps.length == tys.length do throw "a block's parameters"
      for (x, t) in ps.zip tys do
        if (← get).any (fun (y, u) => y == x && u != t) then
          throw s!"block parameter {x} of two types"
        modify (addLocal · x t)
    | _ => throw "a block type"
    let bd ← T.declaredResult id (← hidingParams ps (withReader (fun w => { w with blockNext := true })
      (body T (← arr (← field b "body")))))
    -- A `return` from a block is not in v1.
    if hasRet bd then throw "a return in a block"
    -- `-> Void`: its value discarded, nil.
    let void := match (← field sig "type").getObjVal? "ret" with
      | .ok rj => (rj.getObjValAs? String "t").toOption == some "void"
      | .error _ => false
    return .callBlk r name targs as ps (if void then .seq bd .nil else bd)


/-- A lambda of parameters `names` of types `pts`, giving `ret` (`void`:
`-> Void`), of body `bodyJ` (a block given to a method that may keep it
too: design §13.10). -/
partial def lambdaOf (T : Tables) (names : List String) (pts : List Ty) (ret : Ty) (void : Bool)
    (bodyJ : Array Json) (call : Option Nat := none) : CM Expr := do
  let w ← read
  if w.init.isSome then throw "a lambda in initialize"
  if w.rcls.isNone && !w.top then throw "a lambda in a default"
  let outer ← get
  let around := (outer ++ w.captured).filter fun (x, _) => !names.contains x
  -- Its parameters, then the locals around it (it may assign them: C1),
  -- then its own (first assigned in it).
  set ((names.zip pts ++ around : Locals))
  let bd ← withReader (fun w => { w with exc := none, retryFlag := none, captured := around })
    (hidingParams names (body T bodyJ))
  let bd ← match call with
    | some id => T.declaredResult id bd
    | none => pure bd
  let mine ← get
  set outer
  let own := mine.drop (names.length + around.length)
  let mine := names.zip pts ++ own
  if hasRet bd then throw "a return in a lambda"
  -- Its body reads the method's locals and `self`'s fields as declared
  -- (R2a): a read the Rust checker narrows further is out of range.
  let narrower (decl t : Ty) : Bool := !(decl.all fun a => t.contains a)
  let fieldDecl (f : String) : CM (Option Ty) := do
    let some rc := (← read).rcls | pure none
    let mut c := rc
    for _ in [0:T.classes.size] do
      let cj ← T.cls c
      for fj in (← arr (← field cj "fields")) do
        if (← str (← field fj "name")) == f then return some (← T.ty (← field fj "type"))
      match ← field cj "superclass" with
      | .null => return none
      | sj => c ← nat (← field sj "id")
    pure none
  let rec reads : Expr → List (Bool × String × Ty)
    | .var x t => [(true, x, t)]
    | .field f t => [(false, f, t)]
    | .assign _ e | .setField _ e | .ret e | .raise e | .brk e | .nxt e | .isNil e | .isA e _ | .isC e _ | .eqNil e | .neNil e
    | .eqTrue e | .eqFalse e | .not e => reads e
    | .new _ _ as | .superInit _ as | .yield as | .prim _ as _ _ => as.flatMap reads
    | .call r _ _ as | .callProc r as => reads r ++ as.flatMap reads
    | .callBlk r _ _ as _ b => reads r ++ as.flatMap reads ++ reads b
    | .seq a b | .while a b | .and a b | .or a b | .ensure a b => reads a ++ reads b
    | .ite c t e => reads c ++ reads t ++ reads e
    | .rescue b _ h e => reads b ++ reads h ++ reads e
    | .lambda _ _ _ b => reads b
    | _ => []
  -- (A test in the body narrows there: the model does too; a local as a
  -- condition, its truthiness tested.)
  let cond : Expr → List String := fun e => match e with
    | .var x _ => [x]
    | _ => []
  let rec tested : Expr → List String
    | .isNil (.var x _) | .isA (.var x _) _ | .isC (.var x _) _ | .eqNil (.var x _) | .neNil (.var x _)
    | .eqTrue (.var x _) | .eqFalse (.var x _) => [x]
    | .assign _ e | .setField _ e | .ret e | .raise e | .brk e | .nxt e | .isNil e | .isA e _ | .isC e _ | .eqNil e | .neNil e
    | .eqTrue e | .eqFalse e => tested e
    | .new _ _ as | .superInit _ as | .yield as | .prim _ as _ _ => as.flatMap tested
    | .call r _ _ as | .callProc r as => tested r ++ as.flatMap tested
    | .callBlk r _ _ as _ b => tested r ++ as.flatMap tested ++ tested b
    | .seq a b | .ensure a b => tested a ++ tested b
    | .while c b | .and c b | .or c b => cond c ++ tested c ++ tested b
    | .ite c t e => cond c ++ tested c ++ tested t ++ tested e
    | .not c => cond c ++ tested c
    | .rescue b _ h e => tested b ++ tested h ++ tested e
    | .lambda _ _ _ b => tested b
    | _ => []
  let tested := tested bd
  for (isLocal, x, t) in reads bd do
    if isLocal then
      if let some (_, d) := around.find? (·.1 == x) then
        if !mine.any (·.1 == x) && !tested.contains x && narrower d t then
          throw s!"a lambda reading {x} narrower than declared"
    else
      if let some d ← fieldDecl x then
        if narrower d t then throw s!"a lambda reading @{x} narrower than declared"
  -- `-> Void`: its value discarded, nil.
  let bd := if void then Expr.seq bd .nil else bd
  pure (.lambda (names.zip pts) own ret bd)

end

/-- The method an `attr_reader` or `attr_writer` makes, of QCore class
`owner`. -/
def accessor (T : Tables) (owner : Nat) (m : Json) : M (Option Method) := do
  let synth ← str (← field m "synth")
  let name ← str (← field m "name")
  let fieldOf (pre : String) : String := String.ofList ((synth.toList.drop pre.length).dropLast.dropLast)
  -- (`Self` in a field's type: the class itself, which no class of the
  -- program extends, `program`.)
  -- (Other generated methods, `with` and `to_h`, are built-in calls.)
  unless synth.startsWith "Field" || synth == "DataInit" do return none
  let m ← if !namesSelf T.selfParam m then pure m else do
    -- (As its field's type, `program`: only where no class extends the
    -- class. The checker derives an accessor from its field, so this
    -- is met in a forged tree alone.)
    let o ← nat (← field m "owner")
    if ← T.classes.anyM (fun c => do
        pure ((← nat (← field c "id")) != o &&
          (← (← arr (← field c "ancestors")).anyM fun a => do pure ((← nat (← field a "id")) == o)))) then
      throw "a field typed with Self in a class with subclasses"
    match ← T.selfJson o owner with
    | some r => pure (substSelf T.selfParam r m)
    | none => pure m
  let ret ← T.ty (← field m "ret")
  if synth.startsWith "FieldGet(\"" then
    pure (some ⟨owner, name, [], ret, none, [], .field (fieldOf "FieldGet(\"") ret, none, []⟩)
  else if synth.startsWith "FieldSet(\"" then
    let [p] := (← arr (← field m "params")).toList | throw "a writer's parameters"
    let t ← T.ty (← field p "type")
    pure (some ⟨owner, name, [("v", t)], ret, none, [("v", t)],
      .setField (fieldOf "FieldSet(\"") (.var "v" t), none, []⟩)
  else if synth == "DataInit" then
    -- A `data` type's `initialize`: each field from the parameter of its
    -- name, in order.
    let ps ← (← arr (← field m "params")).toList.mapM fun p => do
      if (← field p "default") == .bool true then throw "a data field with a default"
      pure (← str (← field p "name"), ← T.ty (← field p "type"))
    let bd := ps.foldr (fun (x, t) acc => .seq (.setField x (.var x t)) acc) .nil
    pure (some ⟨owner, name, ps, [.nil], none, ps, bd, none, []⟩)
  else pure none

/-- A Rust method as a QCore one. -/
def method (T : Tables) (owner : Nat) (m : Json) (d : Json) : M Method := do
  if T.testBesideModule d then throw "a class test beside a value of a program's module's type"
  -- (A class method: its class's metaclass's, design §19.)
  let classSide := (← field m "singleton") == .bool true
  if classSide && ((T.metaOf (← nat (← field m "owner"))).isNone || (← field m "extension") != .null) then
    throw "a class method"
  -- A generic method (design §27, quarz#1388): its body translated once,
  -- its own type parameters the model's, after its class's. What is
  -- allowed is listed here; the rest is out of range.
  let generic := !(← arr (← field m "type_params")).isEmpty
  -- (The model's class's parameters, from the model's classes: a
  -- function is copied into each class below `Object`.)
  let nk ← match T.ct[owner]? with
    | some c => pure c.params.length
    | none => if generic then throw "a generic method before the model's classes" else pure 0
  let T := { T with classN := nk }
  -- (`Self`: the class this copy is written in, design §29. A class
  -- method's is its class's instance, below.)
  -- (`Self` in a bound, quarz#1761: not in this stage's range.)
  if namesSelf T.selfParam (← field m "type_params") then
    throw "Self in a bound of a method's type parameter"
  let selfJ ← if classSide then pure none else T.selfJson (← nat (← field m "owner")) owner
  -- (`self` in a program's module's method: of the module's type at its
  -- own parameters, as the tree types an explicit `self` there, in
  -- each copy, quarz#1804.)
  -- (`self` in a class method of a program's class without parameters:
  -- the class's object, as the tree types an explicit `self` there,
  -- quarz#1806.)
  let classSelf : Option Json ← do
    let o ← nat (← field m "owner")
    -- (Not in a `static def self.`, where the tree types `self` as the
    -- class's definition, `Meta::ClassDef`.)
    if classSide && (d.getObjVal? "is_static").toOption != some (.bool true) &&
        (T.metaOf o).isSome && (← arr (← field (← T.cls o) "type_params")).isEmpty then
      pure (some (Json.mkObj [("t", "class_object"), ("id", o), ("args", Json.arr #[])]))
    else pure none
  let moduleSelf : Option Json ← do
    let o ← nat (← field m "owner")
    if classSide || (T.modCopies o).isNone then pure none else
      let args ← (← arr (← field (← T.cls o) "type_params")).mapM fun p => do
        pure (Json.mkObj [("t", "param"), ("id", ← field p "id")])
      pure (some (Json.mkObj [("t", "class"), ("id", o), ("args", Json.arr args)]))
  let (T, m) ← match selfJ with
    | none => pure (T, m)
    | some r =>
      -- Written for `Self` in what is this method's alone: its
      -- signature, and the records of its body's nodes. A signature a
      -- call site reads (another method's, a built-in's) is not.
      let sp := T.selfParam
      let ids := (nodeIds d).map toString
      let sub (rec : Json) : Json := ids.foldl (fun acc i =>
        match acc.getObjVal? i with
        | .ok v => if namesSelf sp v then acc.setObjVal! i (substSelf sp r v) else acc
        | .error _ => acc) rec
      pure ({ T with nodeTypes := sub T.nodeTypes, calls := sub T.calls,
                     blockResults := sub T.blockResults, opTargets := sub T.opTargets },
        substSelf sp r m)
  let (T, tparams) ← T.inMethod m nk
  if generic then
    let mo ← nat (← field m "owner")
    if classSide then throw "a generic class method"
    if (← field m "extension") != .null then throw "a generic method of an extension"
    if (T.modCopies mo).isSome then throw "a generic method of a module"
    if ["initialize", "=="].contains (← str (← field m "name")) then throw "a generic initialize or =="
    if ← (← arr (← field m "params")).anyM (fun p => do pure ((← field p "default") == .bool true)) then
      throw "a generic method with a default"
    if T.overloads.any (·.1 == (← str (← field m "name"))) then throw "a generic overload"
    if T.superTargets.contains (← nat (← field m "id")) then throw "super to a generic method"
    match ← field m "block" with
    | .null => pure ()
    | b => match ← field b "name" with
      | .null | .str "&" => pure ()
      | _ => throw "a kept block of a generic method"
    -- (The model asks an override the same number of own parameters;
    -- the Rust checker then compares the signatures as they are.)
    -- (Two methods of one name meet where a class has both in its
    -- ancestors: a superclass's and a subclass's, or a superclass's and
    -- an included module's, quarz#1445.)
    for m' in T.methods do
      if (← str (← field m' "name")) == (← str (← field m "name")) && (← field m' "singleton") != .bool true then
        let o' ← nat (← field m' "owner")
        if o' != mo && (← arr (← field m' "type_params")).size != tparams.length then
          let meet ← T.classes.anyM fun c => do
            let cid ← nat (← field c "id")
            pure ((cid == mo || (← T.inChain cid mo)) && (cid == o' || (← T.inChain cid o')))
          if meet then throw "an override with another number of type parameters"
  if (← field m "extension") != .null then
    let o ← nat (← field m "owner")
    if (T.qclass o).all (· < 2) || (T.qclass o) == some arrIdx || T.excIds.contains o then
      throw "an extension's method"
    -- (`super` in it calls the method it hides: out of range.)
    let c := d.compress
    if d != .null && ((c.splitOn "\"kind\":{\"Super\"").length > 1 || (c.splitOn "\"kind\":\"Super\"").length > 1) then
      throw "super in an extension"
    if (← str (← field m "name")) == "initialize" then throw "an initialize in an extension"
  -- The Rust variance check skips private methods (docs/02 §3), the
  -- model's checks every one: a private method of a class with a variant
  -- parameter is out of range.
  if (← field m "visibility") == .str "Private" then
    let tps ← arr (← field (← T.cls (← nat (← field m "owner"))) "type_params")
    if ← tps.anyM (fun p => do pure ((← str (← field p "variance")) != "Invariant")) then
      throw "a private method of a variant class"
  let name ← T.modelName m
  let params ← (← arr (← field m "params")).toList.mapM fun p => do
    -- (A keyword-only one: in its place, calls by keyword given it there.)
    unless ["Positional", "KeywordOnly"].contains (← str (← field p "kind")) do throw "a parameter not positional"
    if (← field p "default") == .bool true then
      if (← field m "block") != .null then throw "a parameter with a default in a method with a block"
    pure (← str (← field p "name"), ← T.ty (← field p "type"))
  -- A method a `static` statement generated (docs/14 §5): its body is a
  -- block of the `static def` that made it, not in the tree.
  if (← field m "generated") == .bool true then throw "a generated method"
  -- (`-> Self` of a class method: an instance of the class, design §19.)
  let rj ← field m "ret"
  let isSelf := classSide && (rj.getObjValAs? String "t").toOption == some "param" &&
    (rj.getObjValAs? Nat "id").toOption == some T.selfParam
  let q := T.qclass (← nat (← field m "owner"))
  let ret ← if isSelf then (match q with
      | some q => pure [Atom.cls q []]
      | none => throw "a Self of a class out of range")
    else T.ty rj
  if (← field m "block_optional") == .bool true then throw "an optional block"
  let (block, bproc) ← match ← field m "block" with
    | .null => pure (none, none)
    | b => do
      let t ← field b "type"
      unless (← str (← field t "t")) == "proc" do throw "a block type"
      match ← field b "name" with
      | .null | .str "&" =>
        -- (As a named one's, which `tyIn` refuses: a block that runs
        -- with another `self` than the one it is written under.)
        unless (← field t "recv") == .null do throw "a block parameter with a receiver"
        let ps ← (← arr (← field t "params")).toList.mapM T.ty
        pure (some ⟨ps, ← T.ty (← field t "ret")⟩, none)
      | .str n =>
        -- A named block, which the method may keep: its last parameter,
        -- a procedure (design §13.10).
        if name == "initialize" then throw "a named block parameter of initialize"
        pure (none, some (n, ← T.ty t))
      | _ => throw "a block parameter's name"
  let params := params ++ bproc.toList
  -- (In `initialize`, the superclass, for `super`: the model's, a copy of
  -- the class's nearest module where it has one, through which the
  -- superclass's `initialize` is found.)
  let init ← if name != "initialize" then pure none else do
    let sup ← match T.copyAbove (← nat (← field m "owner")) with
      | some k => pure k
      | none => match ← field (← T.cls (← nat (← field m "owner"))) "superclass" with
        | .null => pure 0
        | t => pure (← T.tyClass t).1
    pure (some (params, sup))
  let w : Where := ⟨T.qclass (← nat (← field m "owner")) == some 1, init, some (← nat (← field m "owner")), none, none, [], bproc, [], [], true, false, false, false, false, classSide, [],
    -- (A program's class only: an extension's method of a built-in class
    -- keeps no view, as before.)
    if T.builtins.contains (← nat (← field m "owner")) then none else selfJ <|> moduleSelf <|> classSelf⟩
  -- (An abstract method, `d` null: what the run time does when a call
  -- reaches it, raise a `NotImplementedError`.)
  let (bd, ls) ← if d == .null then do
      let some cid ← T.classId "NotImplementedError" | throw "no NotImplementedError"
      let some q := T.qclass cid | throw "NotImplementedError out of range"
      pure (Expr.raise (.prim "new" [] [] [.cls q []]), params)
    else do
      let r ← ((body T (← arr (← field d "body"))).run w).run params
      -- (Again, knowing what its lambdas assign: `caseIn`.)
      unless r.1.procAssigned.isEmpty do
        let _ ← ((body T (← arr (← field d "body"))).run { w with lamAssigned := r.1.procAssigned }).run params
      pure r
  -- (`-> Void`: the body's value discarded, nil returned, docs/01 §9.)
  let void := ((← field m "ret").getObjValAs? String "t").toOption == some "void"
  let bd := if void then Expr.seq bd .nil else bd
  -- (`yield` runs the block given, whatever the parameter holds later.)
  if let some (n, _) := bproc then
    if (bd.assigned ++ bd.procAssigned).contains n then throw "a named block parameter assigned"
  -- The model narrows without the bounds (a test of a `T <: Shape` value
  -- keeps `T` where the Rust checker may not): a method of a class with a
  -- bounded parameter that tests or loops is out of range.
  let tps ← arr (← field (← T.cls (← nat (← field m "owner"))) "type_params")
  if narrows bd then
    if ← tps.anyM (fun p => do pure !(← arr (← field p "bounds")).isEmpty) then
      throw "a test in a class with a bounded parameter"
    -- (As a method's own bounded parameter.)
    if ← (← arr (← field m "type_params")).anyM (fun p => do pure !(← arr (← field p "bounds")).isEmpty) then
      throw "a test in a method with a bounded type parameter"
  -- (Likewise a conditional extension's method, with bounds of its own.)
  let mb ← T.extBounds m
  if mb.isSome then
    if narrows bd then throw "a test in a conditional extension"
    -- (Its wrappers for defaults would call it from a method without
    -- the bounds.)
    if ← (← arr (← field m "params")).anyM (fun p => do pure ((← field p "default") == .bool true)) then
      throw "a default in a conditional extension"
  -- `def initialize(@x: T)`: the field assigned from the parameter first.
  let ivars ← (← arr (← field m "params")).toList.filterMapM fun p => do
    if (← field p "assigns_ivar") == .bool true then
      pure (some (← str (← field p "name"), ← T.ty (← field p "type")))
    else pure none
  let bd := ivars.foldr (fun (x, t) b => .seq (.setField x (.var x t)) b) bd
  pure ⟨owner, name, params, ret, block, ls, bd, mb, tparams⟩

/-- A method's wrappers for the calls that leave its parameters with
defaults: `name@d<k>` takes the first `k`, gives each other its default
(evaluated in the method's class, the earlier parameters set), then
calls the method; an override's, its own defaults (docs/01 §3). -/
def defaultWrappers (T : Tables) (owner : Nat) (m : Json) (d : Json) : M (List Method) := do
  let pjs := (← arr (← field m "params")).toList
  let some k := pjs.findIdx? (fun p => (p.getObjVal? "default").toOption == some (.bool true)) | return []

  -- (An abstract one's defaults are not in the tree: out of range.)
  if d == .null then throw "an abstract method with a default"
  -- (`initialize`'s: at `new`, literals only.)
  if (← str (← field m "name")) == "initialize" then return []
  let name ← T.modelName m
  let ps ← pjs.mapM fun p => do pure (← str (← field p "name"), ← T.ty (← field p "type"))
  let ret ← T.ty (← field m "ret")
  let dps := (← arr (← field (← field d "params") "list")).toList
  let rcls ← nat (← field m "owner")
  -- (As `method`: a default is evaluated in the method's class.)
  let selfJ ← if (← field m "singleton") == .bool true || T.builtins.contains rcls then pure none
    else T.selfJson rcls owner
  let w : Where := ⟨T.qclass rcls == some 1, none, some rcls, none, none, [], none, [], [], false, false, false, false,
    false, (← field m "singleton") == .bool true, [], selfJ⟩
  -- (A prefix of the parameters given, `name@d<j>`; a set, by keyword,
  -- `name@k<i_..>`.)
  let sets : List (String × List Nat) :=
    (List.range (pjs.length - k)).map (fun i => (s!"@d{k + i}", List.range (k + i))) ++
    ((T.kwMasks.filter (·.1 == name)).map fun (_, g) => ("@k" ++ "_".intercalate (g.map toString), g))
  -- (A set this method has no defaults for: another method of the name's.)
  let sets ← sets.filterM fun (_, given) => do
    (pjs.zipIdx).allM fun (p, i) => do pure (given.contains i || (← field p "default") == .bool true)
  sets.mapM fun (suffix, given) => do
    let mut body : Expr := .call .self name [] (ps.map fun (x, t) => .var x t)
    for ((x, t), dj, i) in ((ps.zip dps).zipIdx.map (fun ((pt, dj), i) => (pt, dj, i))).reverse do
      if given.contains i then continue
      let dv ← field dj "default"
      if dv == .null then throw "a default missing"
      let (e, ls) ← ((expr T dv).run w).run ps
      unless ls.length == ps.length do throw "a default with locals of its own"
      -- (A lambda made by a default closes over the method's parameters,
      -- the callee's cells; here it would close over this wrapper's,
      -- which the method's body does not share.)
      if hasLam e then throw "a lambda in a default"
      body := .seq (.assign x e) body
      let _ := t
    -- (As `method`: a test in a class with a bounded parameter.)
    if narrows body then
      if ← (← arr (← field (← T.cls rcls) "type_params")).anyM (fun p => do pure !(← arr (← field p "bounds")).isEmpty) then
        throw "a test in a default in a class with a bounded parameter"
    -- (Its locals: its parameters first.)
    let mine := given.filterMap (ps[·]?)
    pure ⟨owner, name ++ suffix, mine, ret, none, mine ++ ps.filter (!mine.contains ·), body, none, []⟩

/-- A block given to a built-in method (`callBlk` of a `#builtin` call,
scoped as a block: design §14), made a loop: the call first (its result
held), then the block's body run any number of times, its parameters
any values of their types, its value at most the block's result type.
New locals (the results held) go to the method, or to the lambda the
call is in. -/
partial def unblockExpr : Expr → StateM (Nat × List (String × Ty)) Expr
  | .callBlk r m ts as ps b => do
    match r, as with
    | .prim n pargs pparams pret, [.prim "#sig" [] tys sret] =>
      if n.startsWith "#builtin " then
        let pargs ← pargs.mapM unblockExpr
        let b ← unblockExpr b
        let (i, ls) ← get
        let tmp := s!"&b{i}"
        set (i + 1, ls ++ [(tmp, pret)])
        let run := (ps.zip tys).foldr (fun (x, t) acc => Expr.seq (.assign x (.prim "arg" [] [] t)) acc)
          (Expr.prim "result" [b] [sret] [.nil])
        return .seq (.assign tmp (.prim m pargs pparams pret))
          (.seq (.while (.prim "again" [] [] [.bool]) run) (.var tmp pret))
      else pure ()
    | _, _ => pure ()
    return .callBlk (← unblockExpr r) m ts (← as.mapM unblockExpr) ps (← unblockExpr b)
  | .lambda ps own ret b => do
    let (i, ls) ← get
    set (i, ([] : List (String × Ty)))
    let b ← unblockExpr b
    let (i', inner) ← get
    set (i', ls)
    return .lambda ps (own ++ inner) ret b
  | .assign x e => return .assign x (← unblockExpr e)
  | .setField f e => return .setField f (← unblockExpr e)
  | .new c ts as => return .new c ts (← as.mapM unblockExpr)
  | .superInit d as => return .superInit d (← as.mapM unblockExpr)
  | .call r m ts as => return .call (← unblockExpr r) m ts (← as.mapM unblockExpr)
  | .yield as => return .yield (← as.mapM unblockExpr)
  | .prim n as ps t => return .prim n (← as.mapM unblockExpr) ps t
  | .seq a b => return .seq (← unblockExpr a) (← unblockExpr b)
  | .ite c t e => return .ite (← unblockExpr c) (← unblockExpr t) (← unblockExpr e)
  | .while c b => return .while (← unblockExpr c) (← unblockExpr b)
  | .ret e => return .ret (← unblockExpr e)
  | .brk e => return .brk (← unblockExpr e)
  | .nxt e => return .nxt (← unblockExpr e)
  | .raise e => return .raise (← unblockExpr e)
  | .rescue b x h e => return .rescue (← unblockExpr b) x (← unblockExpr h) (← unblockExpr e)
  | .ensure b e => return .ensure (← unblockExpr b) (← unblockExpr e)
  | .callProc f as => return .callProc (← unblockExpr f) (← as.mapM unblockExpr)
  | .isNil e => return .isNil (← unblockExpr e)
  | .isA e a => return .isA (← unblockExpr e) a
  | .isC e d => return .isC (← unblockExpr e) d
  | .eqNil e => return .eqNil (← unblockExpr e)
  | .neNil e => return .neNil (← unblockExpr e)
  | .eqTrue e => return .eqTrue (← unblockExpr e)
  | .eqFalse e => return .eqFalse (← unblockExpr e)
  | .and a b => return .and (← unblockExpr a) (← unblockExpr b)
  | .or a b => return .or (← unblockExpr a) (← unblockExpr b)
  | .not a => return .not (← unblockExpr a)
  | e => return e

/-- A method with its blocks given to built-in methods made loops. -/
def methodUnblock (mt : Method) : Method :=
  let (b, (_, ls)) := (unblockExpr mt.body).run (0, [])
  let (b, _) := (ownLambdaNames b).run 0
  { mt with body := b, locals := mt.locals ++ ls }

/-- The QCore program of a tree. -/
def program (j : Json) : M Program := do
  let classes ← arr (← field j "classes")
  -- (A standard library module the program loads is as the prelude: its
  -- classes built-in, its bodies the Rust checker's, design §18. Which
  -- unit is one is the tree's `std` field, the loader's flag (#1815): a
  -- program's file may be named like one, `<std:conf>.qz`, #1818.)
  let units ← (← arr (← field j "units")).filterM fun u => do
    match u.getObjValAs? Bool "std" with
    | .ok std => pure !std
    | .error _ =>
      let name := (u.getObjValAs? String "name").toOption.getD "?"
      throw s!"unit {name}: no Boolean \"std\" field (a tree older than quarz#1815)"
  let files ← units.toList.mapM fun u => do nat (← field u "file")
  let mainClasses ← units.toList.mapM fun u => do nat (← field u "main_class")
  let some objectJ := classes.find? fun c => (c.getObjValAs? String "name").toOption == some "Object"
    | throw "no Object"
  let objectId ← nat (← field objectJ "id")
  let some kernelJ := classes.find? fun c => (c.getObjValAs? String "name").toOption == some "Kernel"
    | throw "no Kernel"
  let kernelId ← nat (← field kernelJ "id")
  -- The user classes (listed a superclass first just below).
  let user ← classes.toList.filterM fun c => do
    let kind ← str (← field c "kind")
    pure (files.contains (← nat (← field c "file")) &&
      (kind == "Class" || kind == "Data" || kind == "Enum" || kind == "Variant") &&
      !mainClasses.contains (← nat (← field c "id")))
  -- (A superclass first, whatever the order of the declarations: by the
  -- number of ancestors, then as declared.)
  let user := ((← user.mapM fun c => do pure ((← arr (← field c "ancestors")).size, c)).zipIdx.toArray.qsort
    fun ((d, _), i) ((e, _), j) => d < e || (d == e && i < j)).toList.map (·.1.2)
  -- The built-in exception classes: `Exception` and the classes below it
  -- outside the program's files, a superclass first: by depth below
  -- `Exception`, then in Rust id order. (Not by id alone: a class
  -- declared in the prelude before `Exception`, `Meta::CompileTimeError`
  -- in `Meta`, has a smaller id than its superclass, #959.)
  let some excJ := classes.find? fun c => (c.getObjValAs? String "name").toOption == some "Exception"
    | throw "no Exception"
  let excRoot ← nat (← field excJ "id")
  -- (How many superclass steps from `c` to `Exception`, if it is below.)
  let depth (c : Json) : M (Option Nat) := do
    let mut x ← nat (← field c "id")
    for n in [0:classes.size + 1] do
      if x == excRoot then return some n
      match ← field (← match classes.find? fun d => (d.getObjValAs? Nat "id").toOption == some x with
          | some d => pure d | none => throw "class") "superclass" with
      | .null => return none
      | sj => x ← nat (← field sj "id")
    pure none
  let excsD ← classes.toList.filterMapM fun c => do
    if files.contains (← nat (← field c "file")) then return none
    pure ((← depth c).map (·, c))
  -- (`mergeSort` is stable: the Rust id order within a depth.)
  let excs := (excsD.mergeSort fun a b => a.1 ≤ b.1).map (·.2)
  let excIds ← excs.mapM fun c => do nat (← field c "id")
  -- The built-in classes the program's types name (design §18): right
  -- below `Object`, outside the program's files, not a value class, `Array`
  -- or an exception (those the model has otherwise).
  let refs := (classRefs j).eraseDups
  let builtJs ← classes.toList.filterM fun c => do
    let id ← nat (← field c "id")
    if !refs.contains id || files.contains (← nat (← field c "file")) then return false
    unless ["Class", "Data"].contains (← str (← field c "kind")) do return false
    -- (`Proc` and `Type` relate to the model's procedures' classes and to
    -- every class: not opaque.)
    if ["Object", "Nil", "Bool", "Int", "String", "Float", "Array", "Proc", "Type"].contains (← str (← field c "name")) then
      return false
    if excIds.contains id || mainClasses.contains id then return false
    match ← field c "superclass" with
    | .null => pure true
    | sj => pure ((← nat (← field sj "id")) == (← nat (← field objectJ "id")))
  let builtIds ← builtJs.mapM fun c => do nat (← field c "id")
  -- The modules the program declares, and each class's own (those its
  -- linearization puts between it and its superclass), nearest first: a
  -- class's copy of each goes between it and its superclass (design
  -- §16.4), in the order the checker's `ancestors` gives, taken as given.
  let progModIds ← (← classes.toList.filterM fun c => do
      pure (files.contains (← nat (← field c "file")) && (← str (← field c "kind")) == "Module")).mapM
    fun c => do nat (← field c "id")
  let classById (id : Nat) : M Json := match classes.find? fun c => (c.getObjValAs? Nat "id").toOption == some id with
    | some c => pure c
    | none => throw s!"no class {id}"
  let ownMods ← user.mapM fun c => do
    let cid ← nat (← field c "id")
    let mut out : List Nat := []
    for a in (← arr (← field c "ancestors")).toList.drop 1 do
      let aid ← nat (← field a "id")
      unless (← str (← field (← classById aid) "kind")) == "Module" do break
      if progModIds.contains aid then
        unless (← arr (← field a "args")).isEmpty do throw "a generic module"
        out := out ++ [aid]
    unless out.isEmpty do
      let kind ← str (← field c "kind")
      unless kind == "Class" || kind == "Data" do throw "a module included by an enum"
    -- (A prelude module's methods are built-in calls, which do not
    -- dispatch: with a program's module anywhere in the same chain, its
    -- own or a superclass's, out of range.)
    let chain ← (← arr (← field c "ancestors")).toList.mapM fun a => do nat (← field a "id")
    if chain.any progModIds.contains then
      -- (A program's module's method overriding one of a prelude class or
      -- module in the chain, `Object` included: a call the
      -- checker resolved there is a built-in call, which does not
      -- dispatch to it.)
      let mut progNames : List String := []
      let mut otherNames : List String := []
      for aid in chain do
        let names ← (← arr (← field (← classById aid) "method_names")).toList.mapM fun x => str x
        if progModIds.contains aid then progNames := progNames ++ names
        else if !files.contains (← nat (← field (← classById aid) "file")) then otherNames := otherNames ++ names
      if progNames.any otherNames.contains then throw "a program's module overriding a prelude's method"
      for aid in chain do
        let aj ← classById aid
        if (← str (← field aj "kind")) == "Module" && !progModIds.contains aid &&
            !(← arr (← field aj "method_names")).isEmpty then
          throw "a program's module and a prelude's"
    pure (cid, out)
  -- Each program's module's own view (quarz#1387's audit): the Rust
  -- checker checks a module's method once, with `self` the module, which
  -- has the module's methods, its included modules' and `Object`'s. A copy
  -- in an includer is below the includer's superclass and sees more. So
  -- the module is its own includer too: a class `M@self` below `Object`
  -- with the copies of the modules it includes above it, never
  -- instantiated, whose methods are checked as the Rust checker's are,
  -- and which is one of the classes the type `M` stands for.
  let modOwn ← progModIds.mapM fun mid => do
    let mut out : List Nat := [mid]
    for a in (← arr (← field (← classById mid) "ancestors")).toList.drop 1 do
      let aid ← nat (← field a "id")
      unless (← str (← field (← classById aid) "kind")) == "Module" do break
      if progModIds.contains aid then
        unless (← arr (← field a "args")).isEmpty do throw "a generic module"
        out := out ++ [aid]
    pure (mid, out)
  -- An extension's include (docs/01 §6) is part of the class's conformance
  -- everywhere: the module's copy goes where the checker's `ancestors`
  -- has it, as an own include's does. In range: an extension without type
  -- parameters, declared at a file's top level (the tree's `module`,
  -- format 11: one in a module's body is active under `using` only, and
  -- its module is not in the order of dispatch, while the run time's
  -- `is_a?` sees it everywhere, quarz#1455), of a program's class,
  -- including a program's module without arguments, which the class's
  -- `ancestors` (the order of dispatch) then lists. (Its own methods
  -- beside the include: below.)
  for e in ← arr (← field j "extensions") do
    if files.contains (← nat (← field e "file")) && !(← arr (← field e "includes")).isEmpty then
      unless (← arr (← field e "type_params")).isEmpty do throw "an include in an extension with type parameters"
      unless (← field e "module") == .null do throw "an include in a scoped extension"
      let tid ← nat (← field e "target")
      let some tj := user.find? fun c => (c.getObjValAs? Nat "id").toOption == some tid
        | throw "an include in an extension of a class not the program's"
      let anc ← (← arr (← field tj "ancestors")).toList.mapM fun a => do nat (← field a "id")
      for i in ← arr (← field e "includes") do
        let mid ← nat (← field i "id")
        unless progModIds.contains mid && (← arr (← field i "args")).isEmpty do
          throw "an extension's include of a module with arguments or not the program's"
        unless anc.contains mid do throw "an extension's include not in its class's ancestors"
        -- (A module the included one includes, which the class has in
        -- front of it by an include of its own: the copy of the including
        -- module would be above the copy of the one it includes, and its
        -- body's calls of that one's methods unchecked in the copy.)
        for a in (← arr (← field (← classById mid) "ancestors")).toList.drop 1 do
          let aid ← nat (← field a "id")
          if progModIds.contains aid && (anc.idxOf aid) < (anc.idxOf mid) then
            throw "an extension's module behind a module it includes"
  -- The user classes, each after its copies (a superclass comes first).
  let seq : List (Nat × Option Nat) := excIds.map (·, none) ++ builtIds.map (·, none) ++
    (ownMods.flatMap fun (cid, ms) => ms.reverse.map (·, some cid) ++ [(cid, none)]) ++
    modOwn.flatMap fun (mid, ms) => ms.reverse.map (·, some mid)
  -- `Object` is 0, the files' main classes (the top level and its
  -- methods) 1, the user classes from 2.
  let arrayId ← match classes.find? fun c => (c.getObjValAs? String "name").toOption == some "Array" with
    | some c => nat (← field c "id")
    | none => throw "no Array"
  let qclass : Nat → Option Nat := fun id =>
    if id == objectId then some 0
    else if mainClasses.contains id then some 1
    else if id == arrayId then some arrIdx
    else (seq.idxOf? (id, none)).map (· + 4 + procMax + tupMax)
  let copyOf (mid cid : Nat) : Option Nat := (seq.idxOf? (mid, some cid)).map (· + 4 + procMax + tupMax)
  let generic ← user.filterMapM fun c => do
    if (← arr (← field c "type_params")).isEmpty then pure none else pure (some (← nat (← field c "id")))
  -- The metaclasses (design §19), after all the other classes: one for each
  -- program's class without type parameters, below its superclass's.
  let metaJs ← user.filterM fun c => do
    pure ((← str (← field c "kind")) == "Class" && (← arr (← field c "type_params")).isEmpty)
  let metaIds ← metaJs.mapM fun c => do nat (← field c "id")
  let metaBase := 4 + procMax + tupMax + seq.length
  let metaOf : Nat → Option Nat := fun id => (metaIds.idxOf? id).map (· + metaBase)
  let modCopies : Nat → Option (List (Nat × Bool)) := fun mid =>
    if progModIds.contains mid then
      some ((ownMods ++ modOwn).filterMap fun (cid, ms) =>
        if ms.contains mid then (copyOf mid cid).map (·, generic.contains cid) else none)
    else none
  let fdefs ← arr (← field j "field_defaults")
  -- The classes' type parameters by id, and the narrowed ones.
  let classParams ← classes.toList.flatMapM fun c => do
    let cid ← nat (← field c "id")
    (← arr (← field c "type_params")).toList.zipIdx.mapM fun (p, i) => do
      pure (← nat (← field p "id"), (cid, i))
  -- An extension's type parameters, when they are its target class's own
  -- (`extension Box[T]`, in order; the class's unbounded and invariant):
  -- that class's.
  let extParams ← (← arr (← field j "extensions")).toList.flatMapM fun e => do
    let cid ← nat (← field e "target")
    let some cj := classes.find? fun c => (c.getObjValAs? Nat "id").toOption == some cid | pure []
    let tps := (← arr (← field e "type_params")).toList
    let ids ← tps.mapM fun p => do nat (← field p "id")
    let args := (← arr (← field e "target_args")).toList
    let own ← args.mapM fun a => do
      if (← str (← field a "t")) == "param" then pure (some (← nat (← field a "id"))) else pure none
    -- (Bounded, `extension Box[T <: Int]`: its methods have the bounds
    -- for their own, `Tables.extBounds`.)
    let unbounded ← tps.allM fun p => do
      pure ((← arr (← field p "bounds")).size ≤ 1 && (← field p "lower") == .null)
    -- (The Rust checker does not check an extension's methods for
    -- variance, the model's would: a variant class's are not mapped.)
    let classUnbounded ← (← arr (← field cj "type_params")).allM fun p => do
      pure ((← arr (← field p "bounds")).isEmpty && (← str (← field p "variance")) == "Invariant")
    if own == ids.map some && unbounded && classUnbounded then
      pure (ids.zipIdx.map fun (id, i) => (id, (cid, i)))
    else pure []
  let classParams := classParams ++ extParams
  let narrowedList ← (← arr (← field j "narrowed_params")).toList.mapM fun p => do
    pure (← nat (← field p "id"), ← arr (← field p "bounds"))
  let selfParam ← nat (← field j "self_param")
  let T : Tables := ⟨classes, ← arr (← field j "methods"), ← arr (← field j "definitions"),
    ← field j "node_types", ← arr (← field j "varied_types"), ← field j "calls",
    (← field j "const_targets"), (← arr (← field j "consts")), qclass, objectId, kernelId,
    fun id => (classParams.find? (·.1 == id)).map (·.2),
    fun id => (narrowedList.find? (·.1 == id)).map (·.2), selfParam, excIds,
    (j.getObjVal? "op_targets").toOption.getD Json.null,
    (j.getObjVal? "block_results").toOption.getD Json.null, [], ← arr (← field j "extensions"), modCopies,
    (fun cid => (ownMods.find? (·.1 == cid)).bind fun (_, ms) => ms.head?.bind (copyOf · cid)),
    builtIds, metaOf, [], [], Json.null, Json.null, #[], [], [], 0, #[], [], files⟩
  let covering ← match j.getObjVal? "covering_cases" with
    | .ok c => arr c
    | .error _ => throw "a tree without the covering cases"
  let T := { T with
    covering := covering,
    unionCalls := (j.getObjVal? "union_calls").toOption.getD Json.null,
    rescueClasses := (j.getObjVal? "rescue_classes").toOption.getD Json.null,
    unionConflicts := ((j.getObjValAs? (Array Json) "union_conflicts").toOption.getD #[]) }
  -- `union_groups` (a node's classes whose `union_calls` entry stands for
  -- the class's natives of the name, the arguments choosing among them
  -- at run time): such an entry is not a call of the method it names.
  -- Absent when no call has one; anything there is out of range.
  match j.getObjVal? "union_groups" with
  | .error _ | .ok .null => pure ()
  | .ok (.obj gs) => unless gs.isEmpty do throw "a union call with a native group"
  | .ok _ => throw "a union call with a native group"
  let unitFiles := ((j.getObjValAs? (Array Json) "units").toOption.getD #[]).toList.filterMap
    fun u => (u.getObjValAs? Nat "file").toOption
  let T := { T with unitFiles := unitFiles }
  unless syntaxNodes j == syntaxNodes (programExprs j) do
    throw "syntax in a section of the tree the translator does not read"
  if let some why ← T.tasks T.calls unitFiles then throw why
  if let some why ← T.rangeReaches j then throw why
  -- (As in a method's body and a file's top level, below: the same rule
  -- for the two other places that hold expressions.)
  for k in ((j.getObjValAs? (Array Json) "consts").toOption.getD #[]) ++
      ((j.getObjValAs? (Array Json) "field_defaults").toOption.getD #[]) do
    if T.testBesideModule k then throw "a class test beside a value of a program's module's type"
  -- (A table of differing methods, or a call by name, anywhere but at a
  -- call or a compound assignment, which the translation handles: a
  -- block checked for each member, `&:name`, an interpolation. Out of
  -- range, whatever the translation of that node would make of it.)
  let tabled : List Nat ← do
    let mut out : List Nat := T.unionConflicts.toList.filterMap (·.getNat?.toOption)
    if let .obj kvs := T.unionCalls then
      for (k, v) in kvs.toList do
        let ms := ((v.getArr?.toOption.getD #[]).toList.filterMap fun e => (e.getObjValAs? Nat "method").toOption)
        if ms.eraseDups.length > 1 then out := out ++ k.toNat?.toList
    pure out
  unless tabled.isEmpty do
    let kinds := nodeKinds (programExprs j)
    for i in tabled do
      match kinds.lookup i with
      | some "OpAssign" => pure ()
      | some "Call" =>
        unless ((T.calls.getObjVal? (toString i)).toOption.bind fun c => (c.getObjValAs? String "t").toOption) ==
            some "method" do
          throw "a union receiver's table at a call that is not a method's"
        -- (A comparison with `nil` keeps its own translation, written
        -- before the call's target is looked at: the model's test of
        -- `nil`, or, where a member's class defines `==`, a call by name
        -- narrowing nothing. Its table can only hold the classes' own
        -- `==`, which a call by name dispatches to as the table does: an
        -- extension's `==` is out of range, named like a prelude's.)
      | k => throw s!"a union receiver's table at a {k.getD "node not found"}"
  -- The program's overloaded names (but `initialize`, which `new` and
  -- `super` take the nearest of).
  let mine ← (← arr (← field j "methods")).toList.filterM fun m => do
    pure (files.contains (← nat (← field m "file")))
  -- An extension's method implementing an abstract method of its target's
  -- chain, or of a class's below it, is dispatched to by its name at run
  -- time (`World::ext_impls`), not called statically: out of range. (A
  -- prelude ancestor's methods are not all in the tree: a name one has.)
  for m in mine do
    if (← field m "extension") == .null then continue
    let n ← str (← field m "name")
    let target ← nat (← field m "owner")
    -- (And one named like a method, abstract or not, of a module its own
    -- extension includes, or of a module that one includes: the run time
    -- takes it as the class's witness for the module's, so a call
    -- through the module runs it, where the model would run the
    -- module's.)
    let eid ← nat (← field m "extension")
    for e in ← arr (← field j "extensions") do
      unless (← nat (← field e "id")) == eid do continue
      for i in ← arr (← field e "includes") do
        let some ij := classes.find? fun x => (x.getObjValAs? Nat "id").toOption == (i.getObjValAs? Nat "id").toOption
          | throw "an extension's include of a type not a class"
        for a in ← arr (← field ij "ancestors") do
          let some aj := classes.find? fun x => (x.getObjValAs? Nat "id").toOption == (a.getObjValAs? Nat "id").toOption
            | continue
          if (← (← arr (← field aj "method_names")).toList.anyM fun x => do pure ((← str x) == n)) then
            throw s!"an extension's method {n} beside its include of a module with one"
    for c in user do
      let chain ← (← arr (← field c "ancestors")).toList.mapM fun a => do nat (← field a "id")
      unless chain.contains target do continue
      for aid in chain do
        let some aj := classes.find? fun x => (x.getObjValAs? Nat "id").toOption == some aid | continue
        if files.contains (← nat (← field aj "file")) then
          if ← mine.anyM (fun m' => do
              pure ((← nat (← field m' "owner")) == aid && (← str (← field m' "name")) == n &&
                (← field m' "abstract") == .bool true)) then
            throw s!"an extension's method {n} implementing an abstract one"
        else if (← (← arr (← field aj "method_names")).toList.anyM fun x => do pure ((← str x) == n)) then
          throw s!"an extension's method {n} named like a prelude's"
    -- (One on an opaque built-in class with a parameter default,
    -- quarz#1806: the default's method, which the model would have on
    -- the opaque class, calls the method by its name, as no call of a
    -- built-in class's method is written, quarz#1810.)
    if T.builtins.contains target && (← (← arr (← field m "params")).toList.anyM fun q => do
        pure ((← field q "default") == .bool true)) then
      throw s!"a program's extension's method {n} on a built-in class, with a default"
    -- (And one on a class that is not the program's, named like a method
    -- of that class's chain, quarz#1810: where no call names it (an
    -- interpolation's `to_s`, a container's `inspect`), the run time
    -- may run it in the place of the built-in one the model has.)
    if let some tj := classes.find? fun x => (x.getObjValAs? Nat "id").toOption == some target then
      unless files.contains (← nat (← field tj "file")) do
        for a in ← arr (← field tj "ancestors") do
          let some aj := classes.find? fun x => (x.getObjValAs? Nat "id").toOption == (a.getObjValAs? Nat "id").toOption
            | continue
          if (← (← arr (← field aj "method_names")).toList.anyM fun x => do pure ((← str x) == n)) then
            throw s!"an extension's method {n} named like a prelude's"
  let mut overloads : List (String × List String) := []
  for m in mine do
    let n ← str (← field m "name")
    if n == "initialize" then continue
    let key ← sigKey m
    overloads := match overloads.find? (·.1 == n) with
      | some (_, ks) => if ks.contains key then overloads
          else overloads.map fun (n', ks') => if n' == n then (n', ks' ++ [key]) else (n', ks')
      | none => overloads ++ [(n, [key])]
  let T := { T with overloads := overloads.filter fun (_, ks) => ks.length > 1 }
  -- The parameter sets calls by keyword give the program's methods, by
  -- model name (each class's method of the name has its wrapper).
  let mut kwMasks : List (String × List Nat) := []
  for (cid, npos, kws) in kwCalls (programExprs j) do
    let .ok tj := T.calls.getObjVal? (toString cid) | continue
    unless (tj.getObjValAs? String "t").toOption == some "method" do continue
    let m ← T.method (← nat (← field tj "method"))
    unless files.contains (← nat (← field m "file")) do continue
    if (← field m "native") == .bool true || (← str (← field m "synth")) != "None" then continue
    let pjs := (← arr (← field m "params")).toList
    let some given ← givenParams pjs npos kws | continue
    if given == List.range given.length then continue
    let mn ← T.modelName m
    unless kwMasks.contains (mn, given) do kwMasks := kwMasks ++ [(mn, given)]
  let T := { T with kwMasks := kwMasks }
  -- The methods a `super` outside `initialize` reaches.
  let mut superTargets : List Nat := []
  if let .obj kvs := T.calls then
    for (_, tj) in kvs.toList do
      if (tj.getObjValAs? String "t").toOption == some "super" then
        if let .ok tid := tj.getObjValAs? Nat "method" then
          let m ← T.method tid
          if (← str (← field m "name")) != "initialize" && !superTargets.contains tid then
            superTargets := superTargets ++ [tid]
  let T := { T with superTargets := superTargets }
  -- (The runtime dispatches without the block's type: overloads of one
  -- class differing in their block only are out of range.)
  for a in mine do
    for b in mine do
      let n ← str (← field a "name")
      if n == "initialize" || n != (← str (← field b "name")) then continue
      let ka ← sigKey a
      let kb ← sigKey b
      if ka != kb && (← nat (← field a "owner")) == (← nat (← field b "owner")) &&
          (ka.splitOn "|").head? == (kb.splitOn "|").head? then
        throw s!"overloads of {n} differing in their block only"
  let excClasses ← excs.mapM fun c => do
    let sup ← match ← field c "superclass" with
      | .null => pure 0
      | t => pure (← T.tyClass t).1
    pure (⟨← str (← field c "name"), some sup, [], [], [], [], .cls⟩ : Class)
  -- The built-in classes: opaque, their declared variances (their bounds,
  -- which the Rust checker checks, dropped: more permissive).
  let builtClasses ← builtJs.mapM fun c => do
    let vs ← (← arr (← field c "type_params")).toList.mapM fun p => do
      match ← str (← field p "variance") with
      | "Covariant" => pure Variance.co
      | "Contravariant" => pure Variance.contra
      | "Invariant" => pure Variance.inv
      | v => throw s!"a {v} type parameter"
    pure (⟨← str (← field c "name"), some 0, [], vs, [], [], .builtin⟩ : Class)
  for c in user do
    if let .ok sj := c.getObjVal? "superclass" then
      if let .ok sid := sj.getObjValAs? Nat "id" then
        if builtIds.contains sid then throw "a class below a built-in class"
  let qclasses ← user.mapM fun c => do
    -- A module the program declares is not the model's (stage 6a-2); one of
    -- the prelude's, its methods are built-in calls.
    for inc in (← arr (← field c "includes")) do
      let mid ← nat (← field inc "id")
      -- (A program's module: its copy, in the chain.)
      if progModIds.contains mid then continue
      -- (The module's methods come before the superclass's: a program
      -- superclass's method of one's name, which a call resolved to the
      -- superclass would run in the model, is out of range.)
      let modNames ← T.moduleNames mid
      let cid ← nat (← field c "id")
      for m in (← arr (← field j "methods")).toList do
        let o ← nat (← field m "owner")
        if o != cid && files.contains (← nat (← field m "file")) && (← rsub T cid o) &&
            modNames.contains (← str (← field m "name")) then
          throw "an include hiding a superclass's method"
    let sup ← match ← field c "superclass" with
      | .null => pure (0, [])
      | t => T.tyClass t
    -- The model's range: a superclass's arguments take no arguments
    -- themselves (`Box[T]`, `Box[Int?]`, not `Box[Box[T]]`).
    unless sup.2.all (fun t => t.all fun a => a.isParam || decide (a.depth ≤ 1)) do
      throw "a superclass argument with arguments"
    let cid ← nat (← field c "id")
    -- The type parameters: their variances and bounds (one bound, closed,
    -- of atoms taking no arguments: `T <: Shape`; `T <: Comparable[T]`
    -- and `T <: A & B` are out of range).
    let pbs ← (← arr (← field c "type_params")).toList.mapM fun p => do
      let bound ← match (← arr (← field p "bounds")).toList with
        | [] => pure [Atom.cls 0 []]
        | [b] =>
          let t ← T.ty b
          unless t.all (fun a => a.closed && decide (a.depth ≤ 1)) do throw "a bound with arguments"
          pure t
        | _ => throw "a type parameter with several bounds"
      let v ← match ← str (← field p "variance") with
        | "Covariant" => pure Variance.co
        | "Contravariant" => pure Variance.contra
        | "Invariant" => pure Variance.inv
        | v => throw s!"a {v} type parameter"
      pure (v, bound)
    let params := pbs.map (·.1)
    -- A field typed with `Self` (design §29): the class itself where no
    -- class of the program extends it (a `data` type, a variant, a class
    -- without subclasses). In a class with subclasses the field's type
    -- is another in each, which the model's one type a field cannot say:
    -- out of range.
    let selfFields := (← arr (← field c "fields")).any (namesSelf T.selfParam)
    if selfFields then
      if ← classes.anyM (fun c' => do
          match ← field c' "superclass" with
          | .null => pure false
          | sj => pure ((← nat (← field sj "id")) == cid)) then
        throw "a field typed with Self in a class with subclasses"
    let selfJ := Json.mkObj [("t", "class"), ("id", cid), ("args", Json.arr
      (← (← arr (← field c "type_params")).mapM fun p => do pure (Json.mkObj [("t", "param"), ("id", ← field p "id")])))]
    let fields ← (← arr (← field c "fields")).toList.mapM fun f => do
      let f := if selfFields then substSelf T.selfParam selfJ f else f
      let name ← str (← field f "name")
      -- Its default, by its place in `field_defaults`.
      let d := fdefs.toList.findIdx? fun e =>
        (e.getObjValAs? Nat "class").toOption == some cid &&
        (e.getObjValAs? String "field").toOption == some name
      pure (⟨name, ← T.ty (← field f "type"), (← field f "var") == .bool true, d⟩ : Field)
    -- A `data` type (docs/01 §4): final; its generated methods below.
    let kind ← match ← str (← field c "kind") with
      | "Data" =>
        pure ClassKind.data
      | "Enum" =>
        unless params.isEmpty do throw "a generic enum"
        pure ClassKind.enumC
      | "Variant" =>
        unless params.isEmpty do throw "a generic enum"
        pure ClassKind.variant
      | _ => pure ClassKind.cls
    -- Its own modules' copies between it and its superclass: each with the
    -- class's parameters, no fields, the next one (or the superclass) above.
    let ms := ((ownMods.find? (·.1 == cid)).map (·.2)).getD []
    let selfArgs : List Ty := (List.range params.length).map fun i => [.param i]
    let mut above := (sup.1, sup.2)
    let mut copies : List Class := []
    for mid in ms.reverse do
      let some k := copyOf mid cid | throw "a module's copy"
      copies := copies ++ [⟨← str (← field (← classById mid) "name"), some above.1, [], params, above.2,
        pbs.map (·.2), .cls⟩]
      above := (k, selfArgs)
    pure (copies ++ [⟨← str (← field c "name"), some above.1, fields, params, above.2, pbs.map (·.2), kind⟩])
  -- (The modules' own views, after the user classes, as `seq` has them.)
  let selfViews ← modOwn.mapM fun (mid, ms) => do
    let mut above : Nat := 0
    let mut copies : List Class := []
    for m in ms.reverse do
      let some k := copyOf m mid | throw "a module's own view"
      copies := copies ++ [⟨← str (← field (← classById m) "name"), some above, [], [], [], [], .cls⟩]
      above := k
    pure copies
  let qclasses := qclasses.flatten ++ selfViews.flatten
  -- (Each metaclass below its nearest ancestor's; a class without one in
  -- between, generic, with class methods of its own: out of range.)
  let metaSuper (c : Json) : M (Option Nat) := do
    for a in (← arr (← field c "ancestors")).toList.drop 1 do
      let aid ← nat (← field a "id")
      if (metaOf aid).isSome then return some aid
      if ← (← arr (← field j "methods")).anyM (fun m => do
          pure ((m.getObjValAs? Nat "owner").toOption == some aid && (m.getObjVal? "singleton").toOption == some (.bool true))) then
        if (← str (← field (← classById aid) "kind")) == "Class" && files.contains (← nat (← field (← classById aid) "file")) then
          throw "a class without a metaclass, with class methods, between metaclasses"
    pure none
  let metaClasses ← metaJs.mapM fun c => do
    let sup := match ← metaSuper c with
      | some sid => (metaOf sid).getD 0
      | none => 0
    pure (⟨(← str (← field c "name")) ++ ".class", some sup, [], [], [], [], .cls⟩ : Class)
  let allClasses : ClassTable := baseClasses ++ excClasses ++ builtClasses ++ qclasses ++ metaClasses
  let T := { T with ct := allClasses }
  -- The classes right below `Object` whose objects may be a method's
  -- `self`: each holds a copy of every function (`modelName`), which a
  -- call reaches from any class (the model's `Object` holds the value
  -- classes' values, without methods).
  let roots := (List.range allClasses.length).filter fun i => match allClasses[i]? with
    | some c => i ≥ 1 && c.super == some 0 && !(match c.kind with | .proc | .builtin => true | _ => false)
    | none => false
  let methods ← T.defs.toList.flatMapM fun d => do
    let m ← T.method (← nat (← field d "method"))
    -- (A standard library module's: not the model's.)
    unless files.contains (← nat (← field m "file")) do return []
    -- (No definition: an abstract method.)
    let def_ ← field d "def"
    if def_ == .null then
      if (← field m "native") == .bool true || (← str (← field m "synth")) != "None" then return []
    let owner ← nat (← field m "owner")
    -- A program's module's method: one for each copy (no fields to read).
    if let some copies := modCopies owner then
      if ((def_.compress.splitOn "\"IVar\"").length > 1) then throw "a field in a module"
      -- (A class test in a module's method: `self`, or a local holding
      -- it, is the module's own view there, which is of no class, so the
      -- branch would be dead in the one check that has the Rust
      -- checker's `self` and live only in the copies.)
      if ["\"is_a?\"", "\"CaseIn\"", "\"Case\":", "\"MatchPattern\""].any fun k => (def_.compress.splitOn k).length > 1 then
        throw "a class test in a module's method"
      -- (`new` and `super` reach a module's `initialize` otherwise than the
      -- model's chain of copies would.)
      if (← str (← field m "name")) == "initialize" then throw "an initialize in a module"
      return ← copies.flatMapM fun (k, _) => do pure ((← method T k m def_) :: (← defaultWrappers T k m def_))
    let withDefaults (k : Nat) : M (List Method) := do
      let mt ← method T k m def_
      -- (One a `super` reaches: also by its alias, design §20.)
      let mid ← nat (← field m "id")
      let alias := if T.superTargets.contains mid then [{ mt with name := s!"{mt.name}@of{mid}" }] else []
      pure (mt :: alias ++ (← defaultWrappers T k m def_))
    if (← field m "singleton") == .bool true then
      match metaOf owner with
      | some k => return ← withDefaults k
      | none => throw "a class method"
    match qclass owner with
    | some 1 => roots.flatMapM withDefaults
    | some k =>
      let own ← withDefaults k
      -- A method naming `Self` (design §29), in a class with classes
      -- below. It is in range only when every dispatch of it is seen to
      -- reach a method written with `Self` the receiver's class: each
      -- class below either has it from here, and gets a copy with `Self`
      -- read as that class, or has in front of it one method of the name
      -- that the checker's record (`overrides`, the override table's
      -- rows) says takes its place; and no `super` reaches it. Anything
      -- else is out of range. The model's override check then compares
      -- the copies (`Program.overrides_selfCopy`).
      -- (`Self` written as a value, `Self.new`: the object's class at run
      -- time, whatever type the tree records for the node.)
      let selfValue := (def_.compress.splitOn "\"names\":[\"Self\"]").length > 1
      unless namesSelf T.selfParam m || T.bodyNamesSelf def_ || selfValue do return own
      let below ← T.classes.toList.filterM fun c => do
        let cid ← nat (← field c "id")
        pure (cid != owner && (← (← arr (← field c "ancestors")).anyM fun a => do pure ((← nat (← field a "id")) == owner)))
      if below.isEmpty then return own
      let name ← str (← field m "name")
      let mid ← nat (← field m "id")
      let sub := "in a class with subclasses"
      if selfValue then throw s!"Self as a value {sub}"
      if ["initialize", "=="].contains name then throw s!"{name} naming Self {sub}"
      unless (← arr (← field m "type_params")).isEmpty do throw s!"a generic method naming Self {sub}"
      if ← (← arr (← field m "params")).anyM (fun p => do pure ((← field p "default") == .bool true)) then
        throw s!"a method naming Self with a default, {sub}"
      -- (The model's override rule asks for equal block signatures.)
      if namesSelf T.selfParam (← field m "block") then throw s!"a block naming Self {sub}"
      if T.overloads.any (·.1 == name) then throw s!"an overload naming Self {sub}"
      if T.superTargets.contains mid then throw s!"super to a method naming Self {sub}"
      let dc := def_.compress
      if def_ != .null && ((dc.splitOn "\"kind\":{\"Super\"").length > 1 || (dc.splitOn "\"kind\":\"Super\"").length > 1) then
        throw s!"super in a method naming Self {sub}"
      if ← T.methods.anyM (fun m' => do
          pure ((← str (← field m' "name")) == name && (← field m' "extension") != .null)) then
        throw s!"an extension's method named like one naming Self {sub}"
      let generic (i : Nat) : Bool := match T.ct[i]? with
        | some c => !c.params.isEmpty
        | none => true
      if generic k then throw "a method naming Self inherited from or by a generic class"
      -- The methods the checker's override table puts in this one's
      -- place, through any number of rows.
      let rows ← match j.getObjValAs? (Array Json) "overrides" with
        | .ok rs => pure rs
        | .error _ => throw "a tree without the override pairs"
      let mut takers : List Nat := [mid]
      for _ in [0:rows.size + 1] do
        for r in rows do
          if (← field r "class") == .null && (← field r "extension") == .null &&
              takers.contains (← nat (← field r "overridden")) then
            let by_ ← nat (← field r "by")
            unless takers.contains by_ do takers := takers ++ [by_]
      let mut out := own
      for c in below do
        let cid ← nat (← field c "id")
        let some kd := qclass cid | throw "a method naming Self inherited by a class out of range"
        -- The class's ancestors in front of the declaring class (itself
        -- first): the first that has a method of the name must have just
        -- one, a taker.
        let anc ← (← arr (← field c "ancestors")).toList.mapM fun a => do nat (← field a "id")
        let mut taken := false
        for a in anc.takeWhile (· != owner) do
          let ms ← T.methods.toList.filterM fun m' => do
            pure ((← nat (← field m' "owner")) == a && (← str (← field m' "name")) == name &&
              (← field m' "singleton") != .bool true)
          match ms with
          | [] => pure ()
          | [m'] =>
            if takers.contains (← nat (← field m' "id")) then taken := true
            else throw s!"a method named like one naming Self, not its override, {sub}"
          | _ => throw s!"a method named like one naming Self, not its override, {sub}"
          if taken then break
        if taken then continue
        if generic kd then throw "a method naming Self inherited from or by a generic class"
        out := out ++ [← method T kd m def_]
      pure out
    | none => throw "a method of a class out of range"
  -- Each constant's initializer, checked as a method of the top level's
  -- class giving the constant's type.
  let consts ← (← arr (← field j "consts")).toList.filterMapM fun k => do
    -- (A standard library class's or module's: not the model's.)
    if let .ok oid := k.getObjValAs? Nat "owner" then
      unless files.contains (← nat (← field (← classById oid) "file")) do return none
    -- A class's constant is checked with that class as `self`: not here.
    unless (← field k "owner") == .null do throw "a class constant"
    let ty ← match ← field k "type" with
      | .null => throw "a constant of no type"
      | t => T.ty t
    match ← field k "value" with
    | .null => throw "a constant with no initializer"
    | v =>
      let (bd, ls) ← ((expr T v).run ⟨true, none, none, none, none, [], none, [], [], false, false, false, false, false, false, [], none⟩).run []
      pure (some (⟨1, "const " ++ (← str (← field k "name")), [], ty, none, ls, bd, none, []⟩ : Method))
  -- The program's files' top-level statements, those of a required file
  -- first (in the order the checker gives: dependencies first), each
  -- file's locals its own (renamed apart: `x@f<i>` but the last file's).
  let mut mainBody : Expr := .nil
  let mut mainLocals : Locals := []
  let mut first := true
  for (u, i) in units.toList.zipIdx do
    if T.testBesideModule (← field u "body") then
      throw "a class test beside a value of a program's module's type"
    -- (`self` at a unit's top level: its main class's object, as the
    -- tree types an explicit `self` there, quarz#1804.)
    let mainJ := Json.mkObj [("t", "class"), ("id", ← field u "main_class"), ("args", Json.arr #[])]
    let (b, ls) ← ((body T (← arr (← field u "body"))).run ⟨true, none, none, none, none, [], none, [], [], true, false, false, false, false, false, [], some mainJ⟩).run []
    unless b.procAssigned.isEmpty do
      let _ ← ((body T (← arr (← field u "body"))).run ⟨true, none, none, none, none, [], none, [], [], true, false, false, false, false, false, b.procAssigned, some mainJ⟩).run []
    let last := i + 1 == units.size
    -- (A `return` at a required file's top level ends that file only.)
    if !last && hasRet b then throw "a return at a required file's top level"
    let ren := if last then [] else ls.map fun (x, _) => (x, s!"{x}@f{i}")
    let b := renameLocals ren b
    let ls := ls.map fun (x, t) => ((ren.lookup x).getD x, t)
    mainBody := if first then b else .seq mainBody b
    mainLocals := mainLocals ++ ls
    first := false
  let all : Ty := [.nil, .bool, .int, .str, .cls 0 []]
  -- A default that tests or loops, with a bounded parameter anywhere (it
  -- is checked in each inheriting class): out of range, as in `method`.
  let bounded ← user.anyM fun c => do
    (← arr (← field c "type_params")).anyM fun p => do pure !(← arr (← field p "bounds")).isEmpty
  let defaults ← fdefs.toList.mapM fun e => do
    let (x, ls) ← ((expr T (← field e "value")).run ⟨false, none, none, none, none, [], none, [], [], false, false, false, false, false, false, [], none⟩).run []
    unless ls.isEmpty do throw "a field default with locals"
    if bounded && narrows x then throw "a test in a default with a bounded parameter"
    pure x
  -- The user classes' accessors.
  let accessors ← (← arr (← field j "methods")).toList.filterMapM fun m => do
    let o ← nat (← field m "owner")
    match qclass o with
    | some q =>
      if q ≥ 2 && !excIds.contains o && !builtIds.contains o then do
        -- (An accessor keeps its plain name, the methods of an overloaded
        -- name their overload's: an accessor that overrides or
        -- implements one of them would not be found by its calls.)
        let synth ← str (← field m "synth")
        if synth.startsWith "FieldGet(" || synth.startsWith "FieldSet(" then
          let name ← str (← field m "name")
          if T.overloads.any (·.1 == name) then throw s!"an overloaded accessor {name}"
        accessor T q m
      else pure none
    | none => pure none
  -- The metaclasses' `new@meta` (`new` on a class method's receiver makes
  -- the receiver's class's), where the program calls it (design §19). A subclass's `new@meta` overrides
  -- its superclass's: of the same parameters (the Rust checker requires its
  -- `initialize` to take the same arguments), else out of range.
  let uses (n : String) := (methods ++ consts).any fun mt => callsName n mt.body
  let mut metaMethods : List Method := []
  let mut newSigs : List (Nat × List Ty) := []
  if uses "new@meta" then
    for c in metaJs do
      let cid ← nat (← field c "id")
      let some mk := metaOf cid | throw "a metaclass"
      let some q := qclass cid | throw "a class out of range"
      let tys ← match ← T.nearestInit cid with
        | none => pure []
        | some ii => do
          let mi ← T.method ii
          -- (Its parameters as the class sees them: an inherited one's of the
          -- superclass's arguments.)
          let rj := Json.mkObj [("t", "class"), ("id", cid), ("args", Json.arr #[])]
          let some env ← T.receiverEnv rj (← nat (← field mi "owner")) | throw "new@meta: an initialize's view"
          (← arr (← field mi "params")).toList.mapM fun p => do
            unless (← str (← field p "kind")) == "Positional" && (← field p "default") != .bool true do
              throw "new@meta: an initialize's parameter not plain"
            T.tyIn env (← field p "type")
      if let some sid ← metaSuper c then
        if let some (_, stys) := newSigs.find? (·.1 == sid) then
          unless stys == tys do throw "new@meta: a subclass's initialize of other parameters"
      newSigs := newSigs ++ [(cid, tys)]
      let ps := tys.zipIdx.map fun (t, i) => (s!"a{i}", t)
      metaMethods := metaMethods ++ [⟨mk, "new@meta", ps, [.cls q []], none, ps,
        .new q [] (ps.map fun (x, t) => .var x t), none, []⟩]
  let mainM : Method := ⟨1, "<main>", [], all, none, mainLocals, mainBody, none, []⟩
  -- The witness record (`witnesses`: for each class and each abstract
  -- method of a program's module it conforms to, the method the run
  -- time runs for it, or none): the model's own lookup of the abstract
  -- method's name from the class must find that method. Nothing is
  -- changed for it: where the lookup finds an abstract method's stub
  -- first (the declaration in front of an implementation farther up,
  -- quarz#1456), or anything else, the program is out of range. Which
  -- method runs is thus read, never decided here.
  let rows ← match j.getObjValAs? (Array Json) "witnesses" with
    | .ok rows => pure rows.toList
    | .error _ => throw "a tree without the witness record"
  let modelsOf (cid : Nat) : List Nat := match modCopies cid with
    | some ks => ks.map (·.1)
    | none => (qclass cid).toList
  let own := methods ++ accessors ++ metaMethods
  let asks (ms : List Method) (c : Nat) (n : String) : Option Method :=
    Program.lookup ⟨allClasses, ms, mainM, [], []⟩ c n
  -- (The stubs: each abstract method of a program's module, in each
  -- copy of the module, by its model name. The abstract methods: those
  -- and the classes' own.)
  let mut stubs : List (Nat × String) := []
  let mut abstracts : List (Nat × String) := []
  for m in T.methods do
    if (← field m "abstract") == .bool true && (← field m "singleton") != .bool true then
      let o ← nat (← field m "owner")
      -- (Only a class or module the model has: the prelude's have no
      -- model name to ask for.)
      if (modelsOf o).isEmpty then continue
      let n ← T.modelName m
      abstracts := abstracts ++ (modelsOf o).map fun k => (k, n)
      if let some ks := modCopies o then
        stubs := stubs ++ ks.map fun (k, _) => (k, n)
  -- (A name without what the model adds to it: an overload's number,
  -- an extension's.)
  let base (n : String) : String := (n.takeWhile fun ch => ch != '#' && ch != '@').toString
  let mut rowed : List (Nat × String) := []
  for row in rows do
    let rm ← T.method (← nat (← field row "requirement"))
    let n ← T.modelName rm
    let w ← field row "witness"
    if w == .null then
      -- (No witness: the stub answers, which is right for an abstract
      -- class without an implementation. The checker prints no such
      -- row for a class that has a method of the requirement's
      -- signature; a tree that has one would leave the stub to answer
      -- where a method runs. Any method with a body of the name in the
      -- class's chain, of any overload: nothing but the row and the
      -- model's program is asked, so an abstract class whose only
      -- method of the name is another overload, which has such a row
      -- rightly, is out of range too.)
      if let some c := qclass (← nat (← field row "class")) then
        if own.any (fun m => base m.name == base n && !abstracts.contains (m.owner, m.name) &&
            (asks [m] c m.name).isSome) then
          throw s!"a class without a witness of {base n} that has a method {base n}"
        rowed := (c, n) :: rowed
      continue
    let wm ← T.method (← nat w)
    let lost := s!"a witness of {← str (← field rm "name")} the model's lookup does not find"
    let some c := qclass (← nat (← field row "class")) | throw lost
    rowed := (c, n) :: rowed
    -- (A witness is a method with a body, of the requirement's model
    -- name: an overload of another signature, or an accessor of an
    -- overloaded name, is not what a call of the requirement finds.)
    if (← field wm "abstract") == .bool true then throw lost
    unless (← T.modelName wm) == n do throw lost
    match asks own c n with
    | none => throw lost
    | some f =>
      if (modelsOf (← nat (← field wm "owner"))).contains f.owner then continue
      if stubs.contains (f.owner, n) then
        throw s!"an abstract method {← str (← field rm "name")} in front of the method that runs"
      throw lost
  -- (The record is whole: a class with a stub of a name in its chain
  -- has a row for it, with a witness or none. A tree without one would
  -- leave the stub to answer.)
  let stubMs := own.filter fun m => stubs.contains (m.owner, m.name)
  for cj in T.classes do
    let cid ← nat (← field cj "id")
    if (modCopies cid).isSome then continue
    let some c := qclass cid | continue
    for n in (stubs.map (·.2)).eraseDups do
      if (asks stubMs c n).isSome && !rowed.contains (c, n) then
        throw s!"a class without a row of the witness record for {base n}"
  let P : Program := ⟨allClasses, own ++ consts, mainM, defaults, elemsIdx⟩
  for m in P.main :: P.methods do localsInRange (m.params.map (·.1)) m.body
  -- The overrides the run time dispatches by (`overrides`: the
  -- checker's override table and the overrides a class's includes make,
  -- as (by, overridden)): the model has an override where the method in
  -- front has the other's model name, so each pair of the program's
  -- methods must be of one signature. A pair of two (a method of other
  -- parameters that takes the other's calls) is two overloads in the
  -- model, which calls them apart: out of range. Whether a method takes
  -- another's calls is read, never decided here.
  let overrideRows ← match j.getObjValAs? (Array Json) "overrides" with
    | .ok rows => pure rows.toList
    | .error _ => throw "a tree without the overrides"
  for row in overrideRows do
    let bi ← nat (← field row "by")
    let oi ← nat (← field row "overridden")
    let some a ← mine.findM? (fun m => do pure ((← nat (← field m "id")) == bi)) | continue
    let some b ← mine.findM? (fun m => do pure ((← nat (← field m "id")) == oi)) | continue
    let n ← str (← field a "name")
    -- (`initialize`: no call dispatches on it. An extension's method is
    -- called statically, under a name of its own.)
    if n == "initialize" then continue
    if (← field a "extension") != .null || (← field b "extension") != .null then continue
    unless (← sigKey a) == (← sigKey b) do
      throw s!"overloads of {n}: an override of other parameters"
  let mainU := methodUnblock P.main
  let methodsU := P.methods.map methodUnblock
  -- (A default has no locals: one holding a built-in call's result is out
  -- of range.)
  let defaultsU ← P.defaults.mapM fun d => do
    let (d', (_, ls)) := (unblockExpr d).run (0, [])
    unless ls.isEmpty do throw "a block given to a built-in in a field default"
    pure d'
  let P : Program := ⟨P.classes, methodsU, mainU, defaultsU, P.elems⟩
  -- Two methods of one name in a class, or in a class and its ancestor
  -- with other parameters or block, are overloads (one signature twice in
  -- a class is a Rust error): the Rust checker picks the one that fits,
  -- `Program.lookup` the nearest. Out of range. (Not `initialize`, which
  -- no call dispatches on: `super` takes the nearest above in both, and
  -- a `new` taking another than the model's is out of range there.)
  for a in own do
    for b in own do
      -- (An overload's own name differs: two methods of one model name
      -- are an override, of one signature.)
      if a.name == b.name && a.name != "initialize" && a.owner != b.owner &&
          P.classes.subclass a.owner b.owner &&
          (a.params.map (·.2) != b.params.map (·.2) || a.block != b.block) then
        throw s!"overloads of {a.name}"
    if (own.filter fun m => m.owner == a.owner && m.name == a.name).length > 1 then
      throw s!"overloads of {a.name}"
  pure P

end QuarzCore.Conformance
