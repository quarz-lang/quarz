# Formal models

`quarz-core/` is a Lean 4 model of the core of the checker: narrowing
(docs/02 §6), the rules compiled code trusts. Its point is that a rule is
changed in Lean first, where a hole shows up as a proof that does not go
through, before it is changed in `check.rs`.

## QCore

A small language with Quarz's core and nothing else (`QuarzCore/`):

- `Types`: atoms (`Nil`, `Bool`, `Int`, `Str`, `Float`, a class with its
  type arguments, a type parameter of the enclosing class; the value
  classes final, and a `data` type or an enum's variant without type
  arguments whose `==` is the built-in one, as nothing subclasses it; a
  class never: a subclass may define `==`), unions as
  lists of atoms, the class table (each class with its parameters'
  variances and bounds and the arguments it gives its superclass), `≤`
  (a class is below another when its chain gives that class arguments
  below the other's as the parameters' variances say: `out` as they
  are, `in` the other way, an invariant one both ways; a parameter is
  below what its bound is below, with the bounds of the class whose
  types are compared, none for values' types), substitution of a class's
  parameters, the variance check of where a type names a parameter
  (docs/02 §3). `≤` recurses into the arguments with fuel, as much as
  the two atoms are deep, which is enough (LeLemmas.lean) because a
  superclass's arguments take no arguments themselves (below).
- `Syntax`: literals, locals and fields, `self`, `new` with the type
  arguments the checker inferred (the fields' defaults, then
  `initialize`), calls (with an anonymous block, live
  during the call: `yield`), built-in calls
  (`prim`: opaque, typed by their declarations; one may raise, as the
  oracle says; one returning `Nothing`, `exit`, ends the path), `if`,
  `while` (with `break`, giving the loop its value, and `next` in its
  body: design §17),
  `return`,
  `raise e` (an exception: a value of the class named `Exception`, or any
  value in a program without it), `rescue body x handler els` (an
  exception the body raises in `x`, then the handler; otherwise `els`),
  `ensure body ens` (`ens` after the body however it ends, its result
  kept unless `ens` raises or returns), `lambda ps own ret body` (a
  procedure closed over the frame's locals by reference: design §13.8
  and §13.10, its parameters and `own` fresh at each call, reading the
  frame's locals as declared, since it may run when they hold other
  values, and assigning them at their declared types) and
  `callProc f args`, `absurd` (where no value gets: what a `case/in` on a closed
  type reaches when no arm matches), the tests (`nil?`, `is_a?`, `==`/`!=` against `nil`, `true`,
  `false`, as forms, not calls; `is_a?` of a class, its arguments not
  seen, or of an array or tuple type, decided on the elements: below), `&&`, `||` (`a || b` of `a`'s truthy
  part and `b`'s type, `a && b` of `a`'s falsy part and `b`'s), `!`. An
  assignment's value tested narrows its local too (`if (x = e)`). A read of a local or of
  an immutable field carries the type the checker gave it there.
- `Typing`: `check`, the rules as a function; `Typed`, the same rules as
  a syntax-directed relation, which the metatheory is about; `Check`:
  `check_typed`, the function accepts what the relation derives.
- `Semantics`: a definitional interpreter with fuel (Amin and Rompf,
  POPL 2017). It is stuck where a type error would be, when a read's
  value is not of its annotated type, and when a field is read before it
  is set, so that narrowing and definite assignment being sound are part
  of "a checked program never gets stuck". Built-in calls answer from an
  oracle, assumed to give values of their result types. An object
  carries the type arguments it was made with (ghost: no program
  observes them), a frame the arguments `self`'s class gives the
  method's owner, and a read's annotation, which may name the class's
  parameters, is checked with those substituted: the theorem holds up to
  type arguments (a value read as a `Box[Int]` was made as one).
- `Program`: a whole program checked (the class table and the methods
  well formed: no class below a `data` type or a variant, an enum's
  subclasses its variants (without parameters), superclass arguments as
  many as the parameters, in a
  positive position and within the superclass's bounds, no more bounds
  than parameters, `new`'s type arguments within the bounds, overrides take at least and give at most what they
  override, as the subclass sees the overridden signature; the variance
  check of each method's signature but `initialize`'s, and of each
  class's fields; the fields' defaults and each `initialize` checked).
  The proof needs the method check (a call through a covariant view, a
  `Box[Object]` holding a `Box[Int]`, runs the method with the object's
  own arguments: its parameters must take what the view gives, its
  result and block give what the view says) and the superclass one (the
  chain keeps arguments' order); the fields' check it does not need (a
  field is read and written only by its object's methods, which see the
  exact arguments), the Rust checker has it.

`initialize` (docs/01 §3): a field must be assigned there when it has no
default and its type does not admit `nil` (`var` or not). In
`initialize`, the narrowing environment's field entries are the fields
set so far (those with a default, those that admit `nil`, and those
assigned on every path there; a loop's body and a block count for
nothing after them); a field is read, `self` used (so a call on it) and
`return` taken only where the rules say it is set (every field, for
`self` and `return`); a block in it assigns no immutable field. A
default runs before `initialize`, reading only the fields before it that
hold a value, and checked as a block of `initialize` is, but that it
never uses `self`. `super(args)` in `initialize` (not in a block of
it: the Rust checker rejects one there too) runs the superclass's
`initialize` on the object: the class's own
fields to assign must be set before it, and the inherited ones are set
after it (docs/01 §3), so the superclass's `initialize`, which may call
a method the subclass overrides once its own fields are set, finds the
subclass's set. After `super`, every field is at its declared type: a
narrowing of a field before `super` does not survive it (the Rust checker
keeps the class's own, which the model's invariants cannot yet tell from
the inherited ones: stricter than the Rust checker, not unsound). An
`initialize` that does not set every field by its end, by `super` or
itself, is rejected. No call reaches `initialize` but `new` and `super`
(the Rust checker enforces this too). A `while` un-narrows what its body
assigns before the test and the body, a field included: in `initialize`,
a field set before the loop and assigned again in its body counts as
unset after the loop, so `@x = 1; while c; @x = nil; ...; end` is
rejected where the Rust checker accepts it (it widens the field to its
declared type): stricter than the Rust checker, not unsound. A `next`
holds at least what a pass starts with; after the loop holds what the
test's false side and the `break`s hold (their join, which the checker
finds through the body's statements and `if` branches and checks at
each `break`); the loop's value is `nil` where the test is false and a
`break`'s value; `while true` without a `break` has no value
(`Nothing`).
A `break` or `next` out of a block, a lambda or a body an `ensure`
follows is rejected.
The model
accepts more than the Rust checker where soundness does not need the
Rust rule: an immutable field that admits `nil` and that `initialize`
does not assign holds `nil` (docs/01 §3 requires the assignment); a
type naming a generic class with arguments outside its bounds
(`h: Holder[Int]`) is accepted in annotations and signatures, the bounds
being checked where an object is made (`new`) and in superclass
arguments; a call on a value of a parameter whose bound is a union of
classes finds each class's method (the Rust checker reports the method
undefined), and one whose bound is `Nothing` is vacuous (no value).

Not in v1 (design in `/tmp`, kept by the maintainers): array, hash, find, range and pin patterns, generic
`enum`s, `rescue`/`ensure` in `initialize` and in defaults
(fields being set: design §12) and `retry` but at the end of a clause
of a `begin` used as a statement, `super`
outside `initialize` (Ruby's `super` in other methods), in a block of
it, or with a block, Shareable and tasks, extensions and overloads. Of
generics: lower bounds `U >: T` of a method's type parameters (the
parameters themselves are in the model, below, and the translator
writes a program's; it instantiates a built-in call's), the built-in
generic classes but `Array` (`Hash`, `Range`, `Set`), and `is_a?(C[args])` where the static type does
not fix the arguments but for `Object` arguments of covariant
parameters (docs/02 §7: the Rust checker rejects the rest too, as it
does `is_a?(C)` of a generic class without arguments).

The test of the class alone (`Expr.isC e d`, design §28): the test the
run time makes for an entry of a union call's table (quarz#1344), true
when the value is an object of class `d` or of one below. No program
writes it and the checker has nothing to allow in it (`d` a class of
the program, not `Object`): what it tells of a value is what the class
tells. Where it is true, each atom of the tested type becomes its meet
with the class (`meetAtom`): itself if its class is below `d`; if `d`
is below its class `c`, `d` with the arguments that make it that `c`
(`Q[String]` for a `P[String]`, `class Q[T] < P[T]`: each parameter of
`d` read off the first argument of `c` that `d` passes it to as it is,
`c`'s parameters being invariant, so that a `d` that is a `c[args]` has
those arguments up to `≤` both ways; a `d` without parameters is
itself, whatever `c`'s are); nothing if the classes are
unrelated or the atom is a value class's (one inheritance chain: a
value's class is below two classes only if one is below the other).
The form is refused where the meet is not found so: a type parameter
among the atoms, a variant parameter of `c` under a `d` with
parameters, a parameter of `d` that `c` does not get as it is (`class D[T, U] < C[T]`, `class X[T] <
Box[T?]`). Where it is false, the atoms whose class is not below `d`
are left. So of a `Q[Int] | P[String]` tested against `Q`, the value is
a `Q[Int] | Q[String]`: a call there is checked for both, which a
method that suits every instance passes and one tied to the argument
(`-> T`, a bound of a conditional extension, a parameter `x: T`) does
not, unless the program uses the result as either. (Nothing is dropped
for arguments that do not fit, `S < P[String]` against a `P[Int]`: the
atom becomes `S`, which is sound, there being no such value, and only
less exact.)

The model's range for generics (a choice of the model, not a language
rule): a superclass's arguments take no arguments themselves
(`class IntBox < Box[Int]`, `class Pair[A, B] < Box[A]`,
`class X[T] < Box[T?]`, not `class X < Box[Box[Int]]`), which bounds the
types `≤` compares (with such arguments, expansive inheritance and
variance make subtyping undecidable: Kennedy and Pierce, 2007; the
Rust checker refuses only expansive inheritance, as docs/02 §3 says,
so this range is stricter than the language); a
parameter's bound is one type, closed, whose atoms take no arguments
(`T <: Shape`, `T <: Int | String`; not `T <: Comparable[T]` nor
`T <: A & B`). The conformance translator puts other programs out of
range. Where values flow (arguments, results, assignments, reads'
annotations), the checker compares with the bounds of the method's
class, and a call on a parameter's value finds the bound's method; a
narrowing (`is_a?`, `nil?`, truthiness, `==`) and a loop's environment
compare without them, so a test of a `T <: Shape` value against `Shape`
keeps `T` on its false side where the Rust checker may drop it:
stricter, not unsound; likewise for the true side of such a test (the
model narrows `x : T?` to `Shape`, where the Rust checker keeps `T`),
for truthiness of a bounded parameter (`T <: Shape` is never falsy, the
model keeps `T` on the false side), for a loop's environment, and for
`is_a?(C[args])` checks, whose arguments compared through bounds the
model rejects as not checkable (`x : OBox[T]?`, `x.is_a?(OBox[Shape])`).
So that these do not show as disagreements, the conformance translator
puts out of range a method of a class with a bounded parameter that
tests or loops, and a field default that tests or loops in a program
with a bounded parameter.
A method may have bounds of its own for its class's parameters
(`Method.bounds`): a conditional extension's method, `extension Box[T <:
Int]`, which the translator gives its extension's bounds
(`Tables.extBounds`, `corpus/conditional_extension.qz`). In the
translator's range: the extension's parameters are its class's own, in
order; the class's parameters are invariant (the model's condition;
the Rust checker does not check an extension's methods for variance)
and unbounded (the method's list stands in place of the class's, see
below: with nothing to restate the list is the extension's); each
parameter has at most one bound, closed, of atoms taking no arguments
(`T <: Comparable[T]` would be read as `Object` by the model: out of
range), and no lower bound; the method has no parameter with a default
(its wrapper would call it without the bounds) and its body neither
tests nor loops (as a method of a class with a bounded parameter, and
by the same check, which does not see the loop a block given to a
built-in becomes). A body's built-in operation on a value of its
parameter (`@v + 1`) is taken from the checker as everywhere, so the
body's use of the bound that the model checks is where the value
flows (`def me -> Int = @v`) and a call of the bound's own method
(`forged/conditional_extension_bound_dropped.qz`: the tree without the
bounds is refused). An
`include` in an extension is out of range as before. That a conditional
extension's method is the only one of its name is not the translator's
word: it names it `name@ext<k>` from the extension's id, and the
model's `wfBounds` checks the result. Quarz has no extension for
given arguments (`extension Box[Int]` is a syntax error: the brackets
declare parameters) and no `alias`
in an extension nor of an extension's method, so there is no other
way to such a method than its name. Its body is checked with those bounds in place of the
class's (`Ctx.bounds`), and a call of it checks them on the receiver's
type: the arguments that type gives the method's class are within the
method's bounds, for every class the receiver may be
(`Program.boundsOkAt`, in `Program.resolve`). What makes the body's
assumption hold when it runs (`Program.wfBounds`, part of `check`): the
class's parameters are invariant, so the arguments the call checked
are the object's own; the method is not `initialize` nor `==`, which
run without a call's check; and it is the only method of its name in
the program, so the method the call found for the receiver's type is
the one the object's class runs and no override stands between, and
every entry into the body is a call that checked the bounds (the model
runs a method only by a call, by name). `run_sound`'s statement is as
it was; `check` has the one conjunct more, which asks nothing of a
method without bounds, and for a program without such methods each of
the three places is what it was before (`Ctx.bounds_of_none`,
`Program.resolve_of_no_bounds`, `Program.wfBounds_of_none`). The
method's list stands in place of the class's, not beside it: a
parameter it gives no bound, or a list shorter than the parameters,
has `Object` for the body, so a translator restates the class's bounds
in it. As for a class's bounds, one that is not closed or whose atoms
take arguments is read as `Object`, by the body and by the call alike
(never more assumed than checked); keeping such a method out of range
is the translator's. Not in the
model: bounds naming a parameter, a variant class's method with
bounds (for a covariant parameter the object's argument is below the
checked one, so it may be added, not proved here; for a
contravariant one it is above, so never), an exact
argument (`extension Box[Animal]`, which is a lower and an upper
bound). (The narrowing rules above compare without
bounds, a method's own included.)

A method may also have type parameters of its own (`Method.tparams`,
design §27, quarz#1388: `def id[U](x: U) -> U`), numbered after its
class's (`.param (n + j)` in a class of `n` parameters), each with one
bound, closed (`Object` for none; one of atoms taking arguments is
checked at the call and read as `Object` in the body, which refuses
more: unlike a class's bound, which `new` too reads as `Object`), in a
list of their own: they need
neither the invariance nor the unique name asked of `Method.bounds`.
A call gives their types (`Expr.call`'s and `callBlk`'s `targs`, none
for a method without such parameters): as many as the method has, each
within its bound (`Program.lookupAtT`), and the signature is read with
them after the receiver's arguments. The body is checked once, the
parameters abstract and assumed within their bounds (`Ctx.bounds`), so
`def id[U](x: U) -> U = 1` is refused whatever its calls; a call of
itself at another type each time (`deep[OBox[U]]` in the fuzz) needs
nothing more. At run time the frame's arguments are the receiver's
followed by the call's (`send`). An override has as many type
parameters as the method it overrides, each bound at least as wide
(`Program.wfTparams`): the Rust checker asks the same of the bounds
when the numbers agree, and with another number compares the
signatures as they are, which the model refuses (the translator puts
that out of range). `initialize` and `==` have none, nor has the
top level. A method names only the parameters in scope, its class's
and its own, in its signature, its locals, its bounds and every type
written in its body (`Program.wfScope`, `Expr.tys`: one past them
would be read as `Object`, so a number out of scope in what the
translator writes is a refusal, not another program; a wrong number
within the scope is not seen by it). A field's default is read the same way, by its
class's parameters (`Program.wfScopeDefaults`). For a program without such methods each changed definition
is the former one (`Program.lookupAtT_nil`, `Ctx.bounds_of_none`,
`Ctx.bounds_of_some`, `Program.wfTparams_of_nil`,
`Ctx.nparams_of_nil`, and for `wfMethod` `Program.lookupAtWith_nil`
with `Program.ownArgs_nil`; `overrides` by its `if`: one lemma for
each, no single statement about `check`). A type argument is not asked to be a well-formed type, as
`new`'s nested arguments are not (no value has such a type), and a
call whose receiver or arguments never end is not checked further, its
type arguments included. Not in the model: a
lower bound, several bounds, a bound naming a parameter, a default or
an inferred type argument (the translator writes the ones the Rust
checker inferred).
A union bound is compared atom by atom (a `T` is below `X | Y` when the
whole bound is below `X`, or below `Y`), as the Rust checker does. The variance
check applies to every method of the model, where the Rust checker
skips private methods and the accessors `attr_reader`/`attr_writer`
make (whose signatures pass it anyway): the translator puts a private
method of a class with a variant parameter out of range. Narrowing
removes atoms as written (`Ty.remove`, `Ty.keep`, and the class test's
`a != b`), so where the Rust checker compares two spellings of one type
(`Box[Int | Nil]`, `Box[Nil | Int]`) by subtyping, the model may keep an
atom it could drop: stricter, not unsound.

The top level's class has no type parameters (`Program.check`; the Rust
top level's has none). A field default is checked in each class inheriting
the field, and run with the object's class's arguments; one whose type
names a parameter of the declaring class is thus rejected in a subclass
that fixes it (`class IntBox < Box[Int]` with a default of type `T` in
`Box`), where the Rust checker checks it once, in the declaring class:
stricter, not unsound.

`Self` is not a type of the model. The checker's rule for it (docs/02:
`Self` occurs only covariantly in an overridable method's signature,
`World::self_occurs_contravariantly`, which is `World::variance_walk`
with `Self` as one more `out` entry) is stated beside the model, in
SelfLemmas.lean: a signature is written with `.param n` for `Self`
after its class's `n` parameters, and `Method.selfCovariant` is the
model's variance check (`Ty.posOk`) with that entry covariant and the
others free, on the parameters (negative) and the result (positive);
it holds only of a method that takes no block and has no type
parameters of its own.
`Program.overrides_readSelf` proves that such a signature, read with
`Self := A`, overrides (`Program.overrides`) the same signature read
with `Self := B` whenever `A ≤ B`; `Program.overrides_selfCopy` is its
use, for `o'` the class that declares the method: the copy in a class
`o` below `o'` (`Self` the class `o`, `o'`'s parameters through the
arguments `o` gives it) overrides the copy in `o'` as `o` sees it,
which is the comparison `Program.wfMethod` makes between the two. (The
copy in a class between them is compared as well: that pair is
`overrides_readSelf` again where neither class gives the other
arguments, and is otherwise left to `Program.check`. That
`Program.lookup` finds the copies is the translator's doing.)
That is the override conjunct only: a copy's other checks (its body
with `Self` narrower, `methodPosOk`, `wfScope`) are `Program.check`'s
on the program the translator writes. Not covered: a method that takes
a block (the model's override rule asks for equal block signatures), a
method with type parameters of its own, `Self` in a bound (quarz#1761),
a field typed with `Self`, and `Self` through a superclass's or a
module's arguments. `Program.check` reads none of these definitions:
they decide no verdict.

The translator writes `Self` by copies (design §29), reading only the
tree's resolved types, where `Self` is the parameter `self_param`, the
checker's override pairs (`overrides`), and the model's own class table.
`Self` is not something the translator's type reader knows: the class
is written for it only in what belongs to the method being written (its
own signature, and the records of its body's nodes: a node's type, a
call's record, a block's result, an op-assignment's target) and in a
field's type. It is never read as the caller's class in a signature a
call site reads: a program's method's `Self` there is out of range
(`a Self type`), and a built-in's is the receiver's type where the
translator has the receiver's view (`o.dup`, as before), out of range
otherwise (`tap`, `then`, a block naming `Self`). The implicit receiver
of a built-in call in an instance method of a program's class has the
view an explicit `self` gets (quarz#1796), of the class the method is
written in at its own parameters (the tree has no node for it to type):
`def copy -> A = dup` reads as `self.dup` does, in a block, a lambda, a
`rescue` clause, a `case/in` arm and a parameter's default too
(`corpus/self_implicit_builtin.qz`; an extension's method of a
program's class and a default's wrapper are such methods; a lambda in a
default, and a default of a method naming `Self` in a class with
classes below, stay out of range). The view is computed only for a
signature that reads it (a type parameter, `Self`); any other call is
as it was. Where the method's class does not give `self`'s type, the
tree does (quarz#1804): at a unit's top level `self` is its main
class's object. A value of a module's type has `Object`'s methods, with
`Self` the module's type (`Tables.receiverEnv`), so `dup` on a value of
a module's type is in range (`corpus/self_builtin_top_level_module.qz`).
In a module's method, since every method body reads `self` as the
opaque `Self` (quarz#1837), `dup` with or without the receiver written
gives that `Self`, which the model has no type for in a body: out of
range (`targets/self_builtin_in_module_method.qz`, quarz#1854).
In a class method of a program's class without parameters, `self` is
the class's object, again as the tree types it, and a class's object
has `Object`'s methods with `Self` its type, the model's metaclass's
(quarz#1806: `corpus/self_builtin_class_method.qz`, with and without
the receiver written, and `A.dup`). Not in a `static def self.`, where
the tree types `self` as the class's definition
(`targets/self_builtin_static_class_method.qz`), nor in a class
method's parameter default on the implicit receiver. The checker
refuses a class's own class method that would take `Object#dup`'s
place; an extension's is accepted, and puts the program out of range
as a method named like a prelude's. Where nothing gives `self`'s type
(a constant's value, an extension of a built-in class), a built-in
whose signature names `Self` on the implicit receiver is out of range
(`targets/self_builtin_constant.qz`, `self_builtin_extension.qz`):
narrower than needed where the result is used as an `Object` (typed
without a view, `Self` any value, `extension Date; def cp -> Object =
dup` agreed).

A built-in call does not dispatch (quarz#1803): the model's call of a
native or generated method is that method's, whatever the receiver's
class at run time. So a built-in call is out of range where a
program's method of the name may run in its place
(`Tables.definedByRelated`, the test a prelude module's method has had):
a program's class related to the receiver's class, above it or below,
defines a method of the name, or a program's module does (a class
below may include it). Not the built-in method itself, nor a method of
a class at or above its own, nor the prelude's method of a built-in
class (`String#==` for `Object#==`: it has the declaration of the one
it overrides, and a built-in call is typed by its declaration alone).
A method of a std module the program loads counts as the program's
do: with `require "decimal"`, `o == p` on two `Object`s is out of
range by `Decimal#==`, though the program declares no class (narrower
than needed; the reason's words "a program's class" are loose there).
The receiver's class is each class of the receiver node's type;
`self`'s class in an instance method of a program's class; the unit's
main class at its top level, which no class is below (quarz#1804: a
built-in on the implicit receiver there is in range beside a class
that defines the name, `corpus/top_level_builtin_beside_override.qz`);
and any class where it is not known (a module's type, whose including
classes are not below it; a type parameter's value; a class's object;
`self` in a module's method or a class method). A `Kernel` function is not a method of the
receiver (docs/01 §2) and is not tested. Targets:
`native_overridden_explicit_self.qz`, `_receiver`, `_union`,
`_implicit`, `_type_parameter`, `_exception`, `_module_type`, which
all agreed before,
and `implicit_native_overridden_body.qz` with its six siblings
(`_block`, `_lambda`, `_rescue`, `_arm`, `_default`, `_module`). The test is of
the called name on the call's own receiver only. A built-in that
itself runs a program's method is not caught by it, of another name
(`!=` and `===` running an overridden `==`, an exception's `to_s`
running an overridden `message`) or of the same name on another value
(an array's `inspect`, `==`, `hash` running its elements', a `data`
type's running its fields'), nor are the other call-backs of "What a
built-in may run of the program's" below (interpolation, `puts`,
keys' `hash`). Those agree, as before (quarz#1811).

A call of a program's extension's method on a built-in class is out
of range (quarz#1810): the model has an opaque class for a built-in
class, its methods built-in calls typed by their declarations. The
translator makes a method of the extension's body on that class, but
wrote its call as a built-in call, which never runs it. So a call
resolving to one is out of range (`targets/extension_builtin_new_name.qz`,
`extension_generic_builtin_kernel.qz`), at a compound assignment too
(`extension_builtin_op_assign.qz`, which disagreed before); and so is
the program, wherever the method is named like one of the class's
chain (the tree's `ancestors`), since the run time may then run it
where no call names it, an interpolation's `to_s`
(`extension_builtin_native_name.qz`, `extension_builtin_interpolated.qz`).
A program that only declares such a method, of a new name, agrees:
its body is checked and nothing runs it; with a parameter default it
is out of range, called or not (quarz#1806: the default's method calls
it by its name; `targets/extension_builtin_default.qz`). The prelude's and a std module's extensions
are as the class's own methods; which unit is a std module's is by the
tree's `std` field, as in the checker: the loader's flag, trusted as the
rest of the tree is (quarz#1815; a program's file may be named
`<std:...>`, quarz#1818). The first four targets agreed
before.

- In a class no class of the program extends (a `data` type, a variant,
  any class without subclasses), `Self` is the class at its own
  parameters, in its methods, its fields and their accessors (an
  accessor naming `Self` in a class with classes below is out of
  range, as its field is: `forged/self_accessor_with_subclasses.qz`).
  For a
  class with `out`/`in` parameters the model's variance check then
  reads through it, as the checker's does since quarz#1779. The
  program being whole, the model takes "no subclass" from its own class
  table, so it accepts what the checker refuses for any class a cog
  may extend: `forged/self_parameter_no_subclass.qz` (`Self` as a
  parameter's type) and `forged/self_setter_no_subclass.qz` (a setter of
  a `Self`-typed field) agree. The same reading holds for a class
  whose subclasses all have a method in the declaring one's place: its
  own copy is entered by its own objects alone, so a forged
  `-> Cell[Self]` there agrees too.
- In a class with classes below, a method that names `Self` (in its
  signature, in a record of its body's nodes, or written as a value:
  `Self.new`) is in range only when every dispatch of it is seen to
  reach a method written with `Self` the receiver's class. Each class
  below must either have it from the declaring class, and then gets a
  copy with `Self` read as that class; or have, in front of the
  declaring class among its ancestors, a method of the name (the first
  ancestor that has one must have exactly one), which the checker's
  override table (`overrides`, through any number of rows) says takes
  its place. And nothing may enter the body
  otherwise: no `super` reaches it, it has no overload and no
  extension's method of its name. Anything else is out of range. The
  model's override check (`Program.overrides`, in `wfMethod`) compares
  the copies, which `Program.overrides_selfCopy` says pass it where the
  rule holds, and each copy's body is checked again. Where `Self` stands other than covariantly the copies do not
  pass: `forged/self_result_unmarked.qz`, `self_result_in.qz` and
  `self_result_procedure.qz` (quarz#1767 (i), (ii)) disagree.
- Out of range in a class with classes below, each with a target or a
  forged tree: `Self` written as a value (`self_new_under_super.qz`,
  `self_new_in_initialize.qz`: the run-time class, whatever type the
  tree records; the second agreed before this stage too, the model
  giving 1 where the run gives 2); a method `super` reaches
  (`self_result_under_super.qz`) or that calls `super`; an overload
  (`self_overload_below.qz`, `forged/self_result_unmarked_overload.qz`,
  `forged/self_parameter.qz`, where the translator's older guard on
  overloads answers first); a copy from or into a generic class
  (`self_generic_superclass.qz`); a block naming `Self`
  (`self_block_with_subclasses.qz`: the override rule asks for equal
  block signatures); `initialize`, `==`, a generic method, a method
  with a default; a class out of range below.
- Out of range everywhere: `Self` narrowed by a class test
  (`self_narrowed.qz`: a narrowed parameter is written as the class it
  was narrowed to, which is not `Self` in a copy below it); `Self` in a
  type parameter's bound
  (quarz#1761, the next target: `self_bound_data.qz`,
  `self_bound_1761.qz`); a block given to a method whose block names
  `Self` (`self_block_given.qz`: the call site would read the method's
  signature); `Self` in a module's method, a class method (but
  `-> Self`, as before), a function, a field default, a constant, a
  default's wrapper.
- A field typed with `Self` in a class with subclasses is out of range
  (decided 2026-12-13, quarz#1388: its type is another in each
  subclass, which the model's one type a field cannot say). So
  quarz#1767 (iii) and quarz#1780, whose programs the checker refuses
  now, are outside the model: `targets/self_setter_1767.qz`,
  `self_reader_1780.qz`, and the accepted form
  `self_field_with_subclasses.qz`.
- quarz#1777 is checked on a covariant `data` type:
  `forged/self_data_result_variance.qz` and
  `self_data_field_variance.qz` disagree at the variance check. Its
  variant's half (`targets/self_variant_variance_1777.qz`, refused by
  the checker) has no model-side test: a generic enum is out of the
  model's range (a variant has no parameters in `Program.wfClasses`),
  and is a later stage (decided 2026-12-13).
- What is trusted: that a body the checker typed once, with `Self`
  abstract, may be written once per class. The model checks each copy,
  so a copy that is not what the checker meant is a disagreement or out
  of range; that every way into a body is one of those ruled out above
  is the translator's reading of the language, tested by the targets.

## What an agreement means

`conformance.sh` answers `agrees`, `disagrees` or `out of range` for a
program the Rust checker accepts (a target may also expect `refused`).
This section gathers what `agrees` claims and what it rests on. It adds
nothing: each point is described, with its reasons, under Status, and
the words in quotes below are where.

**The claim.** `agrees` on a program says: the Rust checker accepts it,
the translator read it into a program of the model without leaving its
range, and the model's `check` accepts that program. By `run_sound`
(proved, standard axioms only) the model's program never gets stuck:
each read of a local or an immutable field gives a value of its
annotation, the Rust checker's type, and each call finds a method (it
may be an abstract method's stub, which raises). So the program at
hand, as the translator read it, is safe.

**What it does not claim.**

- Nothing about a program the Rust checker refuses (it gives no tree),
  so nothing about whether the checker refuses enough where its rule is
  a modular obligation: a generic method's body for every argument, a
  module's body for every class that may include it, code that cannot
  run, that a concrete class implements its abstract methods,
  visibility. A program breaking one of these goes wrong only when
  extended ("What the conformance test shows, and what it cannot").
- Nothing about values. In the model a built-in call answers any
  value of its declared type (the oracle's choice), so no value a
  program computes through one is claimed. `conformance --run`
  evaluates the translated program with built-in calls answering
  nothing, and `conformance.sh` uses it only to compare which method
  runs in `chain/` and `order/`.
- Nothing about a program `out of range`: the translator found a
  construct, or a fact of the checker's, that the model does not have
  as the run time has it, and printed the reason. `targets/` pins
  programs for many of the reasons (a file's first line is the answer
  expected).
- `disagrees` is a bug of the Rust checker, a program the translator
  should have put out of range, or a limit of the model. No program on
  main disagrees outside `known/` (which has quarz#1616's, a limit of
  the model); one kind is known and in no
  corpus, fixture or example ("Known disagreements that are the
  model's limits": a class test of a type parameter's value).

**The translator's invariants.** For a run-time test: each input of the
decision whether the test may be made is the translation of one
annotation of the Rust checker's, or the program is out of range. For
every translation: one that replaces a call the checker resolved by a
primitive of the model, or that decides something from a type, is right
at the model's type of the operand, not only at the checker's. The
mappings that are wider than the checker's types (`Class` and
`Shareable` as `Object`, `Void` as `Nil`, `T & C` as `C`) are harmless
in an annotation and out of range where a run could show them, in a
test or a union call ("The mappings that lose something"). The line for
a range cut (quarz#333): if a program breaking a rule can be written so
that it goes wrong when run — which method runs, what a run-time test
tests, what a built-in returns — the model sees what the checker saw
or the program is out of range.

**What is trusted, not proved.** An agreement rests on each of these.

1. *The translator.* That `Conformance.lean` reads the tree as the run
   time runs the program, for the constructs it takes. Tested, not
   proved: the corpus must agree, and each program of `targets/` and
   each tree changed by hand in `forged/` must get the answer its
   first lines expect.
2. *What the translator takes from the checker as given*, the model
   checking only what follows from it: which method a call resolves
   to, an extension's under `using` and the choice among overloads
   included; a built-in method's type parameters, solved from the
   call's result type; the types of the nodes the model has no rule
   for; the built-in classes' declarations ("What the translator takes
   from the Rust checker as given"); the classes a `rescue` clause
   tests (`rescue_classes`, format 10: "A clause's classes are the
   ones the checker resolved"); the shareable and capture rules
   ("Without tasks").
3. *Built-ins.* That each native gives a value of its declared result
   type and each built-in taking a block calls it with values of the
   block's declared parameter types (the run time checks the first
   under `QUARZ_VERIFY`); that the list of the program's methods a
   built-in may run (`==`, `hash`, `to_s`, `each`, `<=>`, …) is the
   interpreter's, from which it was read ("What a built-in may run of
   the program's"); and, where the model has no type for a built-in's
   parameter, that the Rust checker checked the argument.
4. *Arrays and tuples.* That an array literal has the Rust checker's
   type and an index gives the declared element type (on a tuple with
   a literal index that member: the translator's own rule); that one
   test stands for the run time's two, which holds when the checker's
   `is_subtype` and `may_be_of_class` are right; and that the type an
   array is known by stands for what it holds (`lake exe elements`
   backs the last, answer by answer).
5. *The order of the ancestors and a union call's table* (`ancestors`,
   `union_calls`). `tests/tree.rs` compares `ancestors` with the run
   time's order for each shape of includes; `conformance.sh` evaluates
   each `# run:` expression of the programs in `order/` and `chain/`
   with `quarz` and with the model and compares what is printed, which
   tells the method that ran; a forged table (entries exchanged,
   reversed, one dropped) does not agree: it disagrees or is out of
   range. Checked there, trusted elsewhere to be the same computation.
6. *Native comparison.* The classes compared natively are the standard
   library's and their ranges answer any value (`conformance.sh`
   compares the list with std's and runs `ranges/`).
7. *The cover of a `case`* (`covering_cases`, format 12: the checker's
   record of its own verdict, `Output::covering_cases`). Read only to
   end the chain in `absurd`, which the model accepts only where its
   own narrowing leaves nothing: a record that claims a cover the
   model does not find is refused. Nothing is trusted beyond the tree
   being the checker's.
8. *The override pairs* (`overrides`, format 13:
   `World::dispatch_pairs_over`, over the override table and the
   include pairs the lowering ships). Trusted: the rows are all the
   pairs the run time dispatches as overrides among the program's
   methods, an abstract method's dispatch apart. One-sided: a row can
   only take a program out of range (an override of other parameters);
   a tree without the field is out of range, but one with rows taken
   out loses the check and nothing in the translator notices.
9. *The witness record* (`witnesses`, format 14:
   `World::witness_record`, which the lowering ships). Trusted: the
   record is what the run time dispatches a module's abstract method's
   calls by. Each row is checked against the model's lookup and
   changes nothing in the model; and the record must be whole: a class
   with a stub of the name in its chain and no row, or a tree without
   the field, is out of range.

`tree.rs` derives none of the records 7 to 9: it prints what the
checker's own function or record gives, filtered to the program's
files.

**Cut wider than needed.** Programs out of range because the rule is
by a type, a name or the whole program and not by what the program
does with it (those of the last two items agreed before their rule);
each could be brought back in:

- the override pairs' check (`overloads of N: an override of other
  parameters`) is by program, not by call;
- a class test of a value typed a class's object where the branch does
  not use the narrowed value, of a `Type[C]` of a program's class, of a
  local declared `Object` that was assigned a class's object
  (quarz#1537);
- an abstract class without a witness that has another overload of the
  name (`targets/witness_none_beside_overload.qz`).

And `x.class`: once `class` is typed `Type[Self]` (quarz#427) every
`x.class` not typed `Class` leaves the range, where today it agrees; a
generated method per class giving its class's object would bring those
in.

## Status

- `run_sound` (Soundness.lean) is proved: a program `Program.check`
  accepts, run with any fuel and any oracle giving values of the types
  asked for, never gets stuck. In particular each read of a local or an
  immutable field gives a value of its annotation, which `check` accepts
  only when it is at least what the rules narrow the path to: with the
  Rust checker's types as annotations (`conformance.sh`), the types
  compiled code relies on hold, type arguments included (an object's
  ghost arguments are its `new`'s, so a read annotated `Box[Int]` gives
  an object made as a `Box[Int]`, or as one below it as `Box`'s
  variance says). No field is read before it is set: an
  object's immutable fields only after its defaults, `initialize` or
  `super` assigned them. (`eval`
  checks reads, not writes: an ill-typed write would show at its read.)
  `#print axioms` shows only Lean's standard ones (`Axioms.lean`).
- The proof is by induction on the fuel over the interpreter's functions
  (`Good`: SoundDefs.lean, EvalCases.lean, StepCases.lean,
  ConstructCases.lean for `new`, which gives an object with every field
  set: `ConstructPost`; `init_run` in EvalCases.lean runs an
  `initialize` for `new` and for `super`, on an object whose fields are
  set but those its class has to assign, and gives its frame `InitSelf`;
  the lemmas about frames, fields and `initialize` these share are in
  FrameLemmas.lean), with the invariants of Invariants.lean:
  the store typed (the fields set), a frame's locals where the ghost
  location types say, its block chain as it was checked (`ChainAt`: for
  each block, what held at its call minus what it assigns: after the
  call, that holds, as the body may have stopped anywhere, an exception
  the method rescued), the narrowing environment
  holding, and writes confined to what the expression may assign (`Ext`:
  objects keep the fields set, so a value of a made object keeps its
  type, `Store.typeOf` giving none to an object not made; and an object's
  immutable fields change only in its own defaults and `initialize`).
- `check_typed` (Check.lean): what `check` accepts, `Typed` derives.
- `lake exe fuzz [N]` makes N random programs over a fixed class table
  with generic classes (`Box[T]`, `IntBox < Box[Int]`, `Pair[S, T]`,
  `OBox[out T]` with `each`, `Cell[T]` with a `var` field and `set`,
  `Sink[in T]`, `IntOBox < OBox[Int]`, `AHold[T <: A]` calling `A#get`
  through its bound, `Box#inc` with a bound of its own (`T <: Int`),
  called on a `Box[Int]`, an `IntBox` and (refused) a `Box[String]`, `data` types `DPt` and `DEq` (the latter with its
  own `==`), an enum `Sh` with variants `Ci` and `Pt`, a built-in `Arr[out T]`
  and `Tup2[out A, out B]` below `Arr[A | B]`, `SBox[T] < Box[T]` with
  `sget -> T` and `one -> Int`; one program in
  four with a generated `initialize` assigning a field and calling
  `super` in some order, one in four opening with uses of the boxes:
  boxes of either argument assigned to the box locals, what they give
  assigned to an `Int` local, tests of them; one in eight a variance
  scenario: boxes, cells and sinks seen through a wider argument, called,
  written and given blocks through it, read back at the narrow one, and
  holders made with an argument within the bound or not, `== nil`
  tests of data values, and `case/in` on an enum covering one variant or
  both; one in eight a test of the class alone: an `SBox[Str]` read as
  a `Box[Str]` into an `SBox[Int] | Box[Str] | nil`, tested against
  `SBox`, then called or read as the meet, as `SBox[Int]` alone, or on
  the false side (each shape's verdict is also pinned by a `#guard` in
  Fuzz.lean)),
  runs those `check` accepts,
  and fails on one that gets stuck: a quick check of rule changes before
  their proofs are redone. With `≤` made to ignore the type arguments it
  finds a stuck program (a `Box[Str]` read as a `Box[Int]`) within
  20000, and so it does with invariant parameters compared as covariant
  ones (a `Str` set through a `Cell[Object]` that is a `Cell[Int]`) and
  with `new`'s arguments not checked against the bounds (an `AHold[E]`,
  `E` no `A`, whose `ag` calls `get` on an `E`), and with a `data` type
  taken as final though it defines `==` (a `DEq` read as `nil` after
  `de == nil`), and with an enum expanded to one of its variants only (a
  `case/in` missing `Pt` reaching `absurd`), and with a test decided on
  the elements bringing no target into its true side (an array of
  `Int`s, made at `Arr[Int | Str]`, read as an `A` after a test against
  `Arr[Int | Float]`: the fuzz's arrays are known by an empty one's
  type, one element type's, a pair's or the one asked for, at random),
  and with the test of the class alone dropping an atom of a class
  above the tested one instead of taking its meet (the `SBox[Str]`
  held as a `Box[Str]`, read as an `SBox[Int]` after the test of
  `SBox`).
- `./conformance.sh` turns what `quarz check --tree` prints (docs/05 §1)
  into QCore and checks it with the model, for `corpus/` (in range by
  design) and every fixture and example (mostly out of range for now).
  `known/` holds the programs the model is known to disagree on, each
  naming its issue: the run lists them without failing, and says when one
  stops disagreeing (one now, quarz#1616's `init_nothing_paths.qz`, a
  limit of the model: it ends an `initialize` path only at `raise`,
  where the checker ends one at any expression of type `Nothing`; the
  earlier ones: quarz#1437's, `v.call`
  on a union of a procedure and a class with a `call` method, is
  refused since its fix, `targets/proc_or_call_1437.qz`;
  quarz#1344's two, a call on a union
  receiver, are in `targets/`, their table's test out of range as said
  below; quarz#1380's is in `targets/`, refused since quarz#1418:
  a range's bound is typed without `nil`). When the
  Rust checker is fixed to refuse a known program, the run says "no
  longer disagrees (the checker refuses it): move it" and does not
  fail; the pull request that fixes the checker (or the next one in
  `formal/`) moves the file to `targets/` with `# expect: refused` as
  its first line, above the header naming the issue, so that the
  refusal is then tested: a target expecting `refused` fails the run
  if `quarz check --tree` gives a tree again. A refusal is the
  checker's own error: exit status 1 with an `error:` line on its
  standard error; any other failure of the command (a crash, a missing
  binary) fails the run, in `targets/` and in `known/`. A target expecting an out-of-range reason that the
  checker comes to refuse fails the run until its first line says
  `refused`. A call the Rust checker left unresolved because its
  receiver is typed `Nothing` (a point it found dead) is `absurd`: the
  model must find the point dead too, so a branch the Rust checker
  narrowed to nothing that the model's rules let a value into disagrees.
  The program's generic classes are in range when each parameter has at
  most one bound, closed and of atoms taking no arguments, and their
  superclass's arguments take no arguments; methods
  a `static` statement generated (docs/14 §5: their bodies are not in
  the tree) and `Type[T]` types are out of range; a `data` type is in
  range (with type parameters too: `==` against one does not narrow,
  and a pattern of one is out of range), so is an `enum` without type
  parameters (its variants, a
  variant without data written as its value); patterns become tests and
  assignments in the translator, the model having none: `C` an
  `is_a?(C)`, `C(p, ...)` and `C(k: p, ...)` (a `data` type's or a
  variant's fields) that test, then each field read into a temporary
  and matched (a field pattern matching every value of the field's type
  tests nothing, as the Rust checker's coverage has it), `p | q` an
  `||` (without bindings), `nil`, `true`, `false` the tests of them, a
  number `(is_a?(Int) || is_a?(Float)) &&` an opaque equality (another
  numeric class's equal number matches too, docs/02 §6), a string
  `is_a?(String) &&` one, `x` and `p => x` assignments, made where the
  compiled program makes them (a binding before a field test that fails
  stays made); a guard follows the pattern's test and assignments. The
  tests read the subject again where the program reads it once: a
  `case` or match whose pattern or guard may assign its subject is out
  of range: one whose guard assigns it, and a `case/in` with a guard on
  a local that any lambda (or kept block) of the method assigns, since a
  guard's call may run one. That is wider than what the guards can
  reach, on the safe side: the translator does not read what a call
  runs (`targets/case_guard_lambda_assigns_subject.qz`). `case/in` is its arms' tests in
  order, `v => p` raises where `p`'s test fails, `v in p` is its test,
  and `x == V` (`!=`) with a variant `V` without data an `is_a?(V)` (out
  of range if the program defines `==` or `!=`). Without `else`, a closed subject (variants,
  `data`, `nil`, `Bool`, as the Rust checker's `is_closed_type`, or
  more than one member once enums are expanded) ends in `absurd`, so the
  checker requires the arms to cover it (an enum is expanded to its
  variants on a test's false side), an open one in `raise`; a capture
  is declared with the type the match narrows the subject to (an enum
  as its variants, on both sides of a test), a `var` field subject is
  read once into a local. An arm's names are its own (docs/01 §11):
  fresh locals of the arm, shadowing an outer one, its guard and body a
  scope; `v in p` and `v => p` bind into the enclosing scope only once
  the whole pattern matched (into temporaries while it tests; a `v in p`
  rebinding an existing local is out of range, as the model's `&&`
  cannot keep the local as it was on the false side).
  `case … when` (`caseWhen`; the rule as the Rust checker and the run
  time have it, `check_case_when` and `Interp::case_eq`: `item ===
  subject` by the item's class at run time) is a chain of tests on the
  subject too, an arm no scope. Two kinds of item are in range, both
  constant. A class written as a constant is the class test, which
  the model narrows by on both sides as the Rust checker does: the
  subject in the arm, and what the arms after it and the `else` have
  left. A literal (`nil`, `true`, `false`, a number, a string without
  interpolation) is a `Bool` the model knows nothing of, as a built-in
  call's result (`.prim "==="`): it may answer either way on every
  run, so every arm and the fall-through are checked whatever a real
  comparison would say, it narrows nothing, as the Rust checker
  narrows nothing on a value item, and no equality is modelled
  (`forged/case_when_literal_narrows.qz`: an arm checked as narrowed
  after a literal's test is refused). Without `else` the `case` gives
  `nil` when nothing matches; where the Rust checker found the class
  items to cover the subject (its record of its own verdict, the
  tree's `covering_cases`, format 12: `Output::covering_cases`), the
  chain ends in `absurd`, which the model accepts only where its own
  narrowing leaves nothing: the cover is derived again, not taken
  (`forged/case_when_else_dropped.qz`: a tree that says a `case`
  covers which does not is refused). A cover the `case`'s type does
  not show (the arms' own type holds `nil`, as arms ending in `puts`
  do) is a cover all the same, and a local every arm assigns is
  assigned on every path (`corpus/case_when_cover_not_in_type.qz`). Out of range, each with a
  program in `targets/case_when_*.qz`: a class held in a value (it
  may be a subclass; the Rust checker removed the whole class from
  what is left until quarz#1446's fix, and now refuses
  `targets/case_when_class_value_1446.qz`) or in a constant that is not the
  class's own name; any item that is not a class constant or a
  literal (so no item assigns the subject, quarz#1447): a range, a
  regexp, a procedure, a symbol, an enum variant without fields (a
  value; one with fields is a class, in range), an object; a
  generic class; a literal item where the subject may be of a
  program's class with a `==` or a `===` defined above or below it,
  or is not of classes (a type parameter, a tuple, a procedure). That
  last rule is a margin for effects, not a matter of types: a
  program's method run by the comparison would print or raise, and
  the model's test does nothing. `Interp::case_eq` runs none for a
  literal today (`values_equal` with the literal first;
  `targets/case_when_user_eq.qz` prints nothing from its `==`), so
  the rule costs range only; the classes are read from the tree's
  methods. A `case` without a subject is out of range too. A local declaration
  (`y: T = e`, `y := e`, docs/01 §10) at the top of a block's, a
  lambda's, an arm's or a `rescue` clause's body is a fresh local for
  the rest of it, as is one at the method's top hiding nothing but in an
  enclosing scope; inside an `if`, a loop or a guard of such a scope it
  is out of range; elsewhere it declares the method's local with its
  declared type. Later arms see the subject
  narrowed by the earlier ones' false sides, and arms after an `in x`
  are not checked, where the Rust checker checks each arm with the whole
  subject type: more lenient, not unsound. A `data` type without
  type parameters is in range (its generated `initialize` assigns each
  field in order; `to_h`, and `with` without keyword arguments, are
  built-in calls); the model's `!=` is `!(==)`, so a program defining
  its own `!=` is out of range where it tests `!= nil`; an integer
  literal the Rust checker types as a `Float` is one; a read of a type
  parameter narrowed by a
  class test (`T & C`) is annotated `C`, a larger type than the Rust
  checker's, so a weaker claim.
  `begin`/`rescue`/`else`/`ensure` (docs/01 §12) becomes `rescue` and
  `ensure`: the exception held in a local no program can spell, each
  clause a class test of it (a clause without a class `StandardError`),
  its variable (a local of the clause, fresh, shadowing one outside:
  quarz#126) assigned, the last raising it again (as a bare `raise` in
  a clause does); without `else`, the body's value held in a local too.
  A clause's classes are the ones the checker resolved (the tree's
  `rescue_classes`, format 10, by where the clause starts), which the
  run time tests: a name there may be a type alias of an enclosing
  module, which the syntax does not tell from the class of that name
  (`corpus/rescue_alias.qz`).
  The built-in exception classes are classes of the model without
  fields, their methods built-in calls, an exception made (`E.new(m)`,
  `raise E, m`, `raise "m"`) an opaque built-in call of its class. A
  `retry`, at the end of a clause of a `begin` used as a statement, makes
  it a loop: a flag the clause sets, the body run again while it is set
  (`while`'s rule, what the body and the clauses assign un-narrowed at
  its start, is the rule for a body a `rescue` retries), `ensure`
  outside the loop.
  `Array[out T]` is the model's class of kind `builtin` (design §14):
  right below `Object`, without fields, no method, nothing below it and
  no `new` of it. Its values are opaque (`Value.builtin`, their class
  and arguments ghost in the store): a built-in call whose declared
  result is one such class makes one, any other built-in result comes
  from the oracle. An array literal is a built-in call (its elements of
  the element type the checker gave it), and an array's methods are
  built-in calls typed by their declarations, `Array`'s parameter the
  receiver's element type and the method's own parameters what the
  call's result type says (the checker's instantiation). The model does
  not keep elements: an element read gives a value of the declared
  type, which the theorem assumes of built-in calls (so the variance of
  `Array` is the declaration's, not checked against element reads).
  A tuple type `[A1, .., An]` is the class `TupleN[out A1, .., out An]`
  (kind `builtin`, up to six members), below `Array[A1 | .. | An]`.
  Tests the run time decides on the elements (docs/02 §7; design §24):
  a built-in value is known to the model by one type. A built-in call
  whose result type admits a value of a built-in class may make one
  (whether it does, and of which type, is the oracle's: `Oracle.fresh`),
  known by a type below the result type and otherwise any (`OracleTyOK`:
  the theorem holds for every such choice).
  (`Ctx.builtinOk`, the checker's condition on a built-in declaration's
  result of a built-in class, stays in `check`, though no proof reads
  it any more: `OracleTyOK` gives what it gave, and removing it would
  make `check` accept more for no claim's benefit.)
  A test against a class tested by its elements (`Program.elems`, which
  the translator sets to `Array` and the tuples' classes) answers by `≤`
  on that type; `check` allows it
  whatever the static type when the target's arguments are types the
  run time can test (`elemChecked`: value classes, classes without
  arguments, arrays and tuples of these), and narrows as any class
  test: where it is true, the members below the target, and the target
  itself where a member's class is related to it and the member is not
  below it (an `Array[Int | String]` tested against
  `Array[Int | Symbol]` is that one on the true side and stays on the
  false side: quarz#1372, #1369, #1359). A read's annotation, the Rust
  checker's type, must be at least the model's (not equal: a larger
  type on the true side agrees).
  What is trusted here, not proved:
  - an array literal's type is the Rust checker's: a built-in call of
    its declared type (each element checked against its member's or the
    element type); an index is a built-in call giving the declared
    element type, and on a tuple with a literal index that member of the
    receiver's type (the translator's own rule, not the checker's
    answer);
  - that one test stands for the run time's two: where the Rust checker
    finds the static type decides a test, the compiled test looks at
    the class alone (a tuple's: its length), and the model's compares
    the whole type there too. The two agree when the checker's "decides"
    (`is_subtype`, `may_be_of_class`) is right, which the model does
    not check apart from the narrowing that follows;
  - that the type an array is known by stands for what it holds: the
    run time's test "every element is an `X`" is `≤ Array[X]` and "`n`
    elements, the `i`th an `Xi`" is `≤ [X1, .., Xn]` when that type is
    the tuple of the elements' own types (up to the longest tuple type
    there is; a longer array the `Array` of their union, an empty one
    `Array[Nothing]`). The model keeps no elements, so this is an
    argument about the run time, not a theorem; it relies on the
    target's arguments being types the run time tests (`elemChecked`,
    which `check` enforces) and holds through nesting. `lake exe
    elements` backs it, on the classes every translated program starts
    with: `elements qz` prints a program testing 26 values (none to
    seven elements, each kind of element, nested, empty; every other
    array made at `Array[Object]`, an empty one also at `Array[String]`:
    types the run time does not see)
    against 24 array and tuple types (three with `Nothing`), which `conformance.sh` runs with
    `quarz` and compares, answer by answer, with what `≤` says
    (`elements expect`).
  A stage that models element reads replaces this representation by
  arrays holding their elements: nothing should build on the single
  type.
  What an `is_a?` may name is an allow-list of the translator's
  (`Tables.testTarget`), walked over the Rust type at every depth, the
  top included: only a kind the model's test sees as the run time's
  does passes. These are a class without arguments (a value class,
  `Object`, a program's or a built-in class), an array or a tuple of
  such types, of `Nothing` and of unions of them, nested, and, at the
  top only, a generic class with arguments (not `Set`, `Hash` or
  `Range`, whose elements the run time tests too and the model does
  not yet), on a receiver that is a local or a field: the model's own
  rule (`verifiable`) says whether the arguments follow from the
  static type, and the model's type of a local or a field is the Rust
  checker's annotation, where its type of another expression is its
  own. A receiver of
  a module's type is out of range there too (the model has the classes
  that include it, the Rust checker any class that might). So is a
  test, by `is_a?`, `case` or a pattern, of a value whose type is a
  class's object's (`Class`, `Type[C]`, a type parameter's), or a
  union with one (`a test of a value typed a class's object`,
  `targets/class_object_tested.qz`): of a value typed `Class` the Rust
  checker narrows it to the tested class and accepts that class's
  methods in the branch, which no class's object reaches, and the
  model keeps the value's type and refuses them (quarz#1537). The rule
  is by the tested value's type alone, so it also takes out programs
  that agreed rightly: a test whose branch does not use the value, a
  test of a `Type[C]` of a program's class, of a local declared
  `Object` that was assigned a class's object. The
  invariant, for every stage that gives the model a test: each input
  of the decision whether a test may be made is the translation of one
  Rust annotation, or the program is out of range. What a test narrows
  is not covered by it: the model narrows its own type of the tested
  local, which it computed itself where the local was assigned. Any other kind is out of
  range, whatever the Rust checker made of the test: a program's module
  (the test would narrow to an including class's copy, which is below
  that class's superclass, where the Rust checker narrows to the
  module: the copies' view again; the test as the run time makes it,
  of every including class at once, is quarz#1392), a type parameter
  (the run time does not test it), `Shareable` and a class object's
  type (the model's `Object`), `Void` (the model's `Nil`), a
  `shareable` procedure type among a generic class's arguments (the
  model's procedure type), any of these in the receiver's type of a
  test of a generic class, a procedure
  type (the model has a class per arity; the run time's test passes any
  procedure), an inference variable; inside an array or a tuple, a
  generic class with arguments (the Rust checker allows it where the
  static type fixes them). `targets/` holds one program per kind, each
  saying on its first line what the translator must answer, which
  `conformance.sh` checks.
  Out of range too: tuple types of more than six members, destructuring, array and tuple
  patterns, `as`. `Set`, `Hash` and `Range`, which the run time also
  tests by their elements, have no such rule in the model yet: a test
  of one with arguments is out of range (the stage after this one).
  The methods an array has from the modules `Array` includes
  (`Enumerable[T]`) or that the prelude writes in Quarz are built-in
  calls too, as any built-in method's: the prelude's bodies are the Rust
  checker's to check, not the model's, which assumes their declarations
  hold as it does a native's. A built-in method's owner's parameters and
  `Self` are what the receiver gives them (its class's arguments, or a
  module's through its class's include: `Comparable[T]#clamp -> Self | T`
  on an `Int`); a program's class may include a module the prelude
  declares (`Comparable[T]`, `Enumerable[T]`), whose methods are then
  built-in calls through the receiver's class and its superclasses, under
  the same assumption. Out of range, where the built-in call would not
  run what Quarz runs: a call on `self` or a union; a program's class
  related to the receiver's defining a method of the name, or one of a
  name the module declares (its prelude extensions' too) with another
  signature than the module's (its body calls it: tree format 7 lists
  each class's and extension's method names, and holds the included
  modules' methods); an include whose module declares a name a program
  superclass defines (the module's comes first); an extension that
  includes a prelude module; a block with a receiver of its own
  (`instance_exec`), and a method whose block parameter's type has a
  receiver, named or not; a prelude module's type
  as a value. A module the program declares (stage 6a-2, design §16.4)
  is copied into each class that includes it: the copy, a class of the
  model with the class's parameters and no fields, goes between the
  class and its superclass, in the order of the checker's linearization
  (the tree's `ancestors`, format 8; since format 11 the checker's
  order of dispatch by name, `View::Lookup`: what a call on an object
  of the class looks through at run time, whichever extensions are
  active where the program is read), so a call dispatches as Quarz's
  does. A copy is not the Rust checker's view of the module: its
  `self` is below the including class's superclass and the copies of
  the modules included before it, so a body calling a method of those
  passes in the copy where the Rust checker, whose `self` is the
  module, refuses it. So the module has one class more, its own view
  (`M@self`): below `Object`, the copies of the modules it includes
  above it, the module's methods in it, no object ever of it. The
  model checks a module's method there with the Rust checker's `self`
  (but for class tests, out of range: below), and in each copy
  besides; and the module's type is the union of its
  copies and its own view, so a call on a value of the module's type,
  or its use as a value of another type, must hold for the module
  alone, as in Quarz. (Found by the audit after quarz#1387: until then
  the copies alone were checked, and "stricter than the Rust checker's
  one check" was claimed of them, which held for signatures and
  overrides, not for `self`.) A disagreement where the model refuses a
  copy that the own view passes is looked at as a Rust hole (a body
  accepted for every class that the check of one class refuses) before
  it is put down to the model's strictness. Out of range there: a generic
  module, a field or an `initialize` in a module, a module
  a generic class includes, used as a type, an enum
  including one, a class with both a program's module and a prelude's
  in its chain (its own or a superclass's), a program's module defining
  a name a prelude class or module in the chain defines (`to_s`,
  `Comparable#clamp`: a call the checker resolved there is a built-in call,
  which does not dispatch), and a program's extension
  with a program's module (it may include it in a class the copies do
  not cover);
  `super` in a module and modules' class methods (which `include`
  brings to the class side) are out of range as elsewhere. `Object`'s methods on an array are out of range.
  An extension's methods are in range on a program's class (stage 6c,
  above), its type parameters when they are the class's own, in order,
  unbounded and invariant (the Rust checker does not check an
  extension's methods for variance); out of range: an extension of a
  value or built-in type (`String`, `Int`, `Array`, the built-in
  exceptions), other type parameters, `super` or
  `initialize` in an extension, a call of one on a union receiver, and
  one named like an abstract method in the chain of its class or of a
  class below it, or like a prelude ancestor's method (the run time
  dispatches to an extension's implementation of an abstract method by
  its name: `World::ext_impls`).
  An extension's `include` (docs/01 §6) is in range when the extension
  is declared at a file's top level, without type parameters, on a
  program's class, and the module is a program's without arguments: the
  module's copy goes where the tree's `ancestors` has it, after the
  class's own includes and before its superclass, as an own include's
  does, and the class passes as the module everywhere. The order is the
  checker's, taken as given, and `order/` compares what it makes a call
  run with the run time (below); a tree forged to put a module in front
  of a superclass whose method it cannot override is a disagreement
  (`forged/extension_include_moved.qz`). Out of range: an extension in
  a module's body (the tree's `module`, format 11: it is active under
  `using` only, its module is not in the order of dispatch, and the
  run time's `is_a?` sees the module everywhere, quarz#1455; a library
  cog's top-level extension, declared in its root module, counts as
  one); an extension with type parameters,
  conditional or not (a conditional one's include takes no part in
  dynamic dispatch); one on a class not the program's, or on an enum or
  a variant; one of a generic or prelude module; an extension's own
  method named like a method, abstract or not, of a module the same
  extension includes or of a module that one includes (the run time
  takes it as the class's witness, so a call through the module runs
  it, where the model would run the module's); an extension's module
  that the order puts behind a module it includes, the class including
  that one itself (the copies would be in an order the including
  module's body is not checked in). The tree's `ancestors`
  are the checker's order of dispatch by name (`View::Lookup`, format
  11: own includes and top-level unconditional extensions' modules,
  whichever extensions are active; before, the static view, which read
  the set active when the tree was printed and so differed between a
  checked file and one taken from the cache); an include whose module
  the class's `ancestors` does not list is out of range. Where two top-level extensions of a
  class each include a module with a method, the tree's order decides
  (the first declared, quarz#1454). An abstract method is a method that
  raises in the model (its stub). Which method runs for a module's
  abstract method on a class's values is the checker's decision, by
  type (the witness record, `World::witness_record`, which the lowering
  ships to the run time); the tree gives it (`witnesses`, format 14:
  for each class, abstract ones too, and each abstract method of a
  program's module it conforms to, the method that runs or none, and
  the extension whose conformance it is), and the translator asks the
  model's own `Program.lookup` for the abstract method's name from the
  class: it must find that method. The translator changes nothing for
  it: the record is only checked against the lookup. Where the lookup
  finds an abstract method's stub in a copy of a program's module
  first (the declaration in front of an implementation farther up,
  which the run time skips: quarz#1456), the program is out of range
  (`an abstract method N in front of the method that runs`:
  `targets/witness_above.qz`, `targets/witness_narrower_result.qz`,
  the seven shapes of `targets/abstract_before_implementation.qz`);
  where it finds anything else, too (`a witness of N the model's
  lookup does not find`): the module's own method of a wider parameter
  type (`targets/witness_wider_overload.qz`), a method of another
  signature taking the calls by type (`targets/witness_by_type.qz`:
  another overload's name in the model). The record must be whole: a
  class with a stub of a name in its chain and no row for it is out of
  range (`a class without a row of the witness record for N`; by class
  and name: two requirements of one name ask the same lookup). A row
  without a witness (an abstract class with no implementation: the
  stub answers) is taken only where no method with a body of the name,
  of any overload, is in the class's chain in the model; else it is
  out of range (`a class without a witness of N that has a method N`):
  the checker prints no such row for a class that has an
  implementation of the requirement's signature. Nothing but the row
  and the model's program is asked there, so an abstract class whose
  only method of the name is another overload, which has such a row
  rightly, is out of range too
  (`targets/witness_none_beside_overload.qz`; it agreed before, with
  the run time's value). A row's `extension` is not read: it changes nothing the
  model has. An accessor of a name the program overloads is out of
  range wherever it is (`targets/witness_accessor_overloaded.qz`, and
  for an abstract class's method, which has no row,
  `targets/abstract_class_accessor_overloaded.qz`): it keeps its plain
  name in the model, its calls an overload's. Forged records
  (`forged/witness_*.qz`): none; a row naming the abstract method
  itself, another class's method of the name, or another class; a
  class's rows missing; every row without its witness; every row twice
  (the same facts: `agrees`). Trusted: the record is what the run time
  dispatches by. An abstract class's own abstract methods have no rows
  (the override chain decides them, as the model's lookup does).
  Dropping the stub that is in front, so that these programs come into
  range, was tried and given up: each of three reviews forged a record
  that made the model drop or keep a stub the run time does not, and
  what checked the record grew with each.
  `xs == nil` of an array narrows nothing (a class atom is not final),
  stricter than the Rust checker.
  `Kernel.name(args)` is the built-in function, as `name(args)` on the
  implicit receiver is.
  A top-level `def` is a function (docs/01 §2), which has no `self`:
  the checker refuses `self`, fields, `super` and implicit calls of a
  method of an object in its body. The model has it as a method
  `name@fn`, copied into each class right below `Object` (the top
  level's, the program's, the exception root), so a call the checker
  resolved to it, from any class or as `::name`, runs it statically,
  with the caller's object as `self`, which its body never reads; a
  call of one in `initialize` or a field's default is out of range (the
  model counts it as a use of the object, Quarz does not). A cog's public functions (`Key.f`)
  stay out of range, with every program of more than one file.
  A block given to a built-in method (`each`, `map`, `times`) is the
  translator's alone (design §14, part B): scoped as a block (its own
  locals and parameters, the two-locals rule), it becomes the call,
  its result held in a fresh local, then a loop running the body any
  number of times (`while` on a built-in `Bool`), its parameters
  assigned values of their types from built-in calls and its value
  given to one taking the block's result type, then the result. So
  `while`'s rule types it: the body starts with what it assigns and the
  pinned locals un-narrowed, and after it so are they, the rest kept. A
  `break`, `next` or `return` in such a block is out of range, as are a
  block the built-in keeps (`at_exit`'s, run later), one in a field
  default, and an annotated block parameter. (A model
  construct, `primBlk`, would be the alternative if a proof needs to
  tell such a block from a loop.)
  A procedure type `(A1, .., An) -> R` is the model's class
  `ProcN[in A1, .., in An, out R]` (kind `proc`: right below `Object`,
  without fields, no method, nothing below it and no `new` of it; its
  values are procedures), so procedure types compare as the variances
  say. A lambda's own locals (the names first assigned in it) are fresh
  at each call, as in Quarz. What the method's lambdas assign of its
  locals (`Ctx.pinned`) is un-narrowed after every call (a method's,
  a block's, `yield`, `new`, `super`, a procedure's, a built-in one,
  which may call the program's `to_s`, an `==` that may call one) and
  where a block, a `rescue` handler, an `ensure` clause and each pass of
  a loop start: any of these may run a lambda, which writes such a local at its
  declared type (the proof: the store marks the locations of pinned
  locals, ghost, and any call may write a marked location). The Rust
  checker never narrows such a local once the lambda is made, and
  narrows it before: the model un-narrows it after a call before the
  lambda is made too, so a program narrowing it there across a call
  disagrees (stricter, not unsound: design §13.10). The translator puts
  `!x` of an object out of range (a class may define `!`, which the
  model's `!` does not call). Its body sees the method's locals as declared, where the
  Rust checker keeps the narrowing of one assigned once (design §13.4,
  R2b, later), so a read the Rust checker narrows further is a model
  limit for now: the translator puts such a read out of range (one of a
  local or a field the body does not test itself), as it does a shareable
  procedure type (it captures by value). A named block parameter (a
  block the method may keep) is a last parameter of procedure type,
  `yield` a call of it (out of range when the method assigns it), and a
  block given to such a method a lambda; `&p` passes a procedure (into
  an anonymous block, a block calling it). Quarz reads `&p` where it is
  written among the arguments and the translation after them, so the
  receiver, the arguments and the procedure are plain reads, with no
  effect among them, or the call is out of range (to a method that
  keeps its block too: quarz#1489, `targets/block_pass_kept_*.qz`).
  Out of range: `&p` to a
  built-in method, `&` of an expression but a local, a block of a generic method keeping it, and a block given to a
  union receiver when a method of that name keeps its block. A `-> Void` block's body gets `nil` at its
  end, as a `-> Void` lambda's does. The Rust checker counts any block as one that
  may run later while the method it is given to is not known
  (`prescan_repeated`); the model resolves the call first, so it is only
  more precise there.
  `x op= e` (a local or a field of `self`) is `x = x op e`, the read of
  `x` at the type the checker gave its current value (`op_targets`, the
  tree's format 5), so its narrowing there is checked; `||=` and `&&=`
  with the model's `||` and `&&` (out of range where a program defines
  them), another operator the method the checker resolved: a call of
  its own on the node's `op_id` (format 15, quarz#1517; a tree without
  it is out of range), whose method must be named as the operator
  (else out of range, which a forged tree checks). `a && b`
  and `a || b` themselves are the model's too, and out of range
  likewise in a program that defines either: a class's own `&&` is a
  call taking the right operand as a block, with its own value, where
  the model would compute its own and could find dead the code that
  runs (`targets/program_and.qz`).
  A block that declares its result type (`do |x| -> T ... end`, the
  tree's `block_results`, format 6) has its body checked against `T`
  and gives `T`, as a `def`'s return type does (a built-in call taking
  the body's value at `T` and giving `T`); `-> Void` discards the value.
  This holds for a block given to a method, to a built-in method, and
  for one a method keeps. A generic built-in method's type
  parameters are what the call's result type says (the checker's
  instantiation; a lower bound widens it), as an array method's are.
  A block run in place (a yielding method's, a built-in's) has its
  parameters and own locals as locals of the method around it, one cell
  each, where Quarz makes them anew at each run: a lambda (or a kept
  block) made in such a block that reads or assigns one would see
  another run's value, and is out of range (quarz#1494,
  `targets/block_capture_*.qz`). A kept block is a lambda, its locals
  new at each call.
  A block's parameter named like a local in scope hides it for Quarz
  and is that local for the model: out of range, outside a lambda and
  in a lambda's body, where the names in scope include those around
  the lambda (quarz#1496, `targets/block_parameter_hides_in_*.qz`).
  A block given to a program's method takes the method's parameters,
  all and positional: fewer, or a `*rest`, is out of range
  (`targets/block_fewer_parameters.qz`, `targets/block_splat_parameter.qz`;
  a built-in's block run in place may take fewer, `3.times { }`, and a
  `*rest` is out of range there too).
  Closures' stage C2 (pinned locals un-narrowed only once a lambda
  assigning them is made, design §15) is deferred until a program needs
  it: none in the corpus, the fixtures or the examples does.
  A parameter with a default: a call leaving it calls its callee's
  class's wrapper of that arity (`name@d<k>`), which gives the rest
  their defaults (evaluated in the callee, the earlier parameters set)
  and calls the method, so the receiver's class's defaults are used (an
  override's are its own, docs/01 §3); `initialize`'s literal defaults
  are given at `new`. Out of range: other defaults of `initialize`, a
  `super` leaving parameters, defaults in a method with a block, and a
  default that makes a lambda (or gives a kept block): it closes over
  the method's parameters, which the wrapper's are not
  (`targets/default_with_lambda.qz`).
  Keyword arguments: to a built-in call, each typed by the parameter of
  its name; to the program's method, given to the parameters of their
  names (a keyword-only parameter has its place, its name part of the
  method's signature), the ones a call leaves through the wrapper for
  the set it gives (`name@k<i..>`). Out of range: keyword arguments out
  of their parameters' order or after a positional one, `**`, keyword
  arguments to a program's `new`.
  A program's method with a rest parameter (`*xs: T`), and a splat
  argument, are out of range: a rest takes any number of arguments, so
  which methods such a method overrides or implements is the checker's
  decision, which the tree does not yet give (quarz#1485 is one case
  where the recorded target is not the method that runs). A built-in
  method's rest after fixed parameters takes the arguments past them,
  each of its element type.
  `super` outside `initialize` calls the method the checker resolved it
  to by an alias in its class that nothing overrides (`name@of<id>`):
  statically, as Quarz's `super` (design §20); a bare one passes the
  method's parameters. Out of range: a target in a module, a built-in
  target, `super` in a class method or with a block.
  A generic method of the program's (its own type parameters,
  quarz#1388) is the model's (`Method.tparams`, above): its body
  translated once, its parameters `.param (n + j)` after the `n`
  parameters of the model's class it is in (a function is copied into
  every class below `Object`: each copy numbers them after that
  class's), in scope only while that method is translated
  (`Tables.methodParams`: one met elsewhere is out of range). A call
  of it gives the types the Rust checker recorded for the call
  (`type_args` in the tree, written or inferred): one for each
  parameter, in the method's order; a call without them is out of
  range, the translator solves nothing (`forged/
  generic_method_type_arguments_dropped.qz`). They are taken from
  the tree as given, and checked: the model compares each with its
  bound and the arguments with the signature read with them, so type
  arguments other than the Rust checker's would be another
  instantiation, itself checked, and a disagreement on a program that
  misbehaves with them, not an agreement. So the model checks the
  body with the parameters abstract, as the Rust checker does: `def
  id[T](x: T) -> T = 1` could not agree. In range (an allow-list,
  `Tables.inMethod` and `method`): an instance method of a class or a
  function; each parameter without a bound or with one upper bound,
  closed, of atoms taking no arguments; a block given at the call
  (its types read with the receiver's arguments and the call's type
  arguments); an override with as many type parameters, in a class
  with as many parameters as the overridden method's or with a
  signature that names none of its own (another one stops at the
  overloads' comparison, as "overloads of f" or "a generic
  overload"); a call on
  `self`, on a value of one class, or of a function, giving every
  parameter. Out of range, each with a program in `targets/
  generic_method_*.qz`: a lower bound; several bounds; a bound naming
  a parameter or taking arguments (the model would read it as
  `Object` in the body); an override with another number of type
  parameters, in a subclass or through an included module, wherever
  one class has both (the Rust checker compares a subclass's
  signatures as they are, and a module's not at all, quarz#1445; the
  model refuses); a default (the wrapper would call without type
  arguments); a kept block or a block pass; a module's, an
  extension's or a class method; an overload; `super` to one; a call
  on a union receiver; a test or a loop in a method with a bounded
  parameter (the model narrows without the bounds, as in a class with
  a bounded parameter). What the model must refuse is forged
  (`forged/generic_method_*.qz`): a type argument out of its bound, a
  type argument other than the argument's type, a body that calls a
  method of its bound's class without the bound. (A bound used only
  by a built-in call, `x + 1` on a `U <: Int`, is not checked by the
  model: the built-in call's receiver type is the translator's, the
  trust in built-in calls above.)
  (Until quarz#1387 the translator made a copy for each instantiation
  the checker gave its calls, design §21. The model then checked the
  body at each instance, where the Rust checker checks it once with the
  parameter abstract, so the verdict was about the instances the
  program makes, and the copies' names and which class got which copy
  were an encoding whose fidelity nothing tested.)
  A call on a union receiver whose members answer with different
  methods (quarz#1344): the Rust checker records a table for it, each
  tested member's type and its method in the order the run time tests
  them (`union_calls` in the tree, format 9: one entry for each class,
  a subclass before its superclass), and the run time tests the
  receiver's class against each entry and calls that entry's method,
  with a `TypeError` when none passes. The translator writes exactly
  that: a chain of class tests of the receiver, in the table's order,
  each calling its entry's method on the receiver read at the entry's
  type. The model then has to accept each test, by its own rule for a
  test (`testable`: of what is left of the receiver's type, a value
  passing the class test is of the entry's type), and each call. So an
  agreement says the table's choice of a method by class is right for
  every value the receiver can be. The model's rule for a test is by
  class: of a `Q[Int] | P[String]` (`Q[T] < P[T]`) it refuses the test
  `is_a?(Q[Int])`, whatever the two entries' methods are. The Rust rule
  for quarz#1344 (as amended on 2026-12-04) is about the methods: such a
  table is accepted when each value that reaches an entry gets a method
  that is right for it (its own member's, one dispatch leads to, or one
  that suits every instance of its class), and refused only when the
  method is tied to the type the call was checked at (a conditional
  extension's, or one whose signature mentions the class's parameters).
  The model's refusal of such a table would so not be about that rule
  (a subclass's own method beside an extension's on the superclass, an
  override beside what it overrides: right for every value, and
  refused by the model). So a table with
  a test the class does not decide is out of range ("a call of NAME on
  a union: a test the class does not decide"), and stays so. The
  model has the test of the class alone (`isC`: true for each
  remaining member's meet with the class), and a translation that
  checks each entry's call at that meet was written and withdrawn
  (#1424): it checks a call at a type the checker never checked it
  at, so the model's verdict is the checker's question only if the
  model's type means what the checker's means at EVERY type that
  check reads. That is a property of the mapping of types, not of a
  list of places, and the mapping does not have it ("Where the model's
  type is not the checker's", below). Each of its three reviews found an
  agreement on a program that fails when run, the second and the
  third through a `Class` or a `Shareable` (the model's `Object`) in
  a place the guards of the time did not look at; the third review's
  three programs, found with the
  receiver's type, the entries' types and the call's own type
  guarded: an argument's type
  (`targets/union_argument_class_1344.qz`), an entry method's
  parameter type with a plain argument
  (`targets/union_parameter_class_1344.qz`), a conditional
  extension's bound (`targets/union_bound_class_1344.qz`). What would
  have to be true to bring such tables in range: the model having
  `Class`, `Shareable` and a shareable procedure as types of their own
  (an exact mapping there), or the stage kept to programs that name
  none of them, in any type of the tree and of the declarations it
  reads. (A note, not a plan: the first is the honest route. The
  second is one more list unless it is one walk over every type the
  tree holds, and it would still rest on the other rows of that
  section, which were argued for the translation as it is, where a
  call is checked at the checker's own type.) The translator asks the
  model's own rule (`testable`) with the type the test's read is given,
  so for a chain the model reaches nothing else changes (one in dead
  code, which the model does not check, is put out of range too).
  That question is put in the model's types, so a receiver whose type
  names, at any depth, one the model has as another (`Class` and
  `Shareable` are its `Object`, `Void` its `Nil`, a shareable procedure
  its procedure: `conflated`, as for a written test) is out of range
  first: of a `Q[Class] | P[String]` with a covariant `Q`, the entry is
  the model's `Q[Object]`, which every `Q` is, and the table agreed
  while a `Q[String]` held as a `P[String]` ran `Q`'s method
  (`targets/union_class_object_1344.qz`,
  `targets/union_shareable_1344.qz`, and with a constant and a task,
  `const_union_shareable_1344.qz`, `task_shareable_1344.qz`; all four
  refused targets since the checker's fix, #1407).
  quarz#1344's two reproducers, which main
  runs into an internal error on, are such tables:
  `targets/union_extension_1344.qz` and
  `targets/union_conditional_extension_1344.qz` (under `known/` while
  the model's refusal of the test stood for the hole), refused targets
  since the checker's fix (#1344's rule, R-type′). This is live code (which method runs), so
  every piece of the translation is to be what the run time does:
  - the entries and their order are the checker's record itself, which
    the lowering reads (`tests/tree.rs` has the order for a subclass
    written after its superclass);
  - the test is of the class alone, as the table's is for a class: an
    entry of an array's or a tuple's type (which the run time tests by
    length for a tuple, and the model's test by its elements) is out
    of range;
  - each later test reads the receiver at what is left of its type,
    written as the receiver's type without the earlier entries' own
    types: the model judges a test against the type its read is given
    and checks that type against its own narrowing, so this is a hint
    the model verifies, not something it believes;
  - an entry's method is called as the run time calls it: an
    extension's by its own name (`name@ext<k>`, static), a class's own
    by name on the entry's class, and the translator checks that the
    lookup from that class finds that method (no nearer method of the
    name), or the call is out of range;
  - the chain ends in the run time's `TypeError`, which the model
    accepts anywhere, so the translator itself checks that every
    member of the receiver's type has its entry: a table without one
    is a disagreement (`forged/union_table_entry_dropped.qz`; not for
    a table whose entries all name one method, where the run time
    makes one call and no test);
  - a call the run time makes by name instead (`union_conflicts`) is
    out of range, and a table whose entries all name one method is a
    plain call of it, as at run time;
  - a tree with `union_groups` (a call's classes whose entry stands
    for the class's natives of the name, the arguments choosing among
    them at run time, so the entry's method is not the one that runs)
    is out of range as a whole (`forged/union_table_native_group.qz`);
    the field is absent from a tree with no such call;
  - a table of built-in methods only is one built-in call, typed by
    its declaration, where the declarations say the same (parameters with
    their names, result and block, no type parameters of their own, of
    types naming no type parameter: `to_s` of an
    `Int | String`); where they differ (`x * 2` of one) the call is
    out of range: typed by one member's declaration it would have the
    other members' results as nothing, and the code that runs for
    them as dead, which the model does not check
    (`targets/union_builtins_differ.qz`).
  A comparison with `nil` on such a receiver keeps its own
  translation (the model's test of `nil`, or a call by name narrowing
  nothing where a member's class defines `==`): its table holds only
  the classes' own `==`, which the call by name dispatches to as the
  table does (`corpus/data.qz`).
  Out of range too: two members of one class (`Box[Int] |
  Box[String]`: one entry, typed as the first), an array or a tuple
  among the members (`[Int, Int] | [String, String, String] | Other`:
  the record keys one entry for the class `Array`, typed as the first
  such member, and the run time tests that class; matching a member to
  the entry of its run-time class is for a later stage, quarz#1398), a program's module
  named in the receiver's type or a module's method in the table, a type
  parameter among the members (the checker keys its entry by its
  method's owner class, without arguments) or inside one (`Box[T] |
  Cat` in a generic class), a
  built-in or generated method beside a program's in the table (a
  table of built-in methods only is a built-in call typed by its
  declaration, as before), a class method, a block, keyword arguments,
  defaults, arguments that are not plain (each branch has its copy), a
  compound assignment on such a receiver, and the other things the
  checker makes tables for and the tree prints at their node (a block
  checked for each member, `&:name`, a setter). The tables the tree
  does not print (an interpolation's `to_s`, a compound assignment's
  getter and `&&=`/`||=`) are out of range by other rules only: an
  extension's `to_s`, an attribute's compound assignment. Two tests of the chain itself: `chain/` holds
  programs with `# run:` expressions, each evaluated by the run time
  and by the model's evaluator on the translated program
  (`conformance --run`, built-in calls answering nothing), which must
  give the same value, so the chain picks, for a value of each
  member's class, the method the run time runs (extensions of
  unrelated classes, of a class and its subclass that stay a union, of
  generic classes, own methods and an override); and `forged/` has a
  table with two entries' methods exchanged and one in the opposite
  order, which the model must refuse (`forge.py table swap|reverse`).
  `order/` holds programs of the same form for the model's lookup: which
  of a class's ancestors' methods a call runs (the class's own, a module
  it includes, a module an extension of it includes, the superclass's,
  the superclass's modules, in both orders of declaration), and which
  `initialize` a `super` reaches past a module's copy.
  What stays read, not tested: that the lowering tests the entries in
  the record's order (`emit_call_by`).
  A block pass to a built-in (design §22): `&:name` is the block calling
  the method the name finds on the block parameter's class (the
  program's by its model name, so by dispatch; a built-in one a built-in
  call), `&f` of a local procedure the block calling it with the block's
  parameters (as many).
  Tasks: a program with tasks is out of range. The model has no tasks,
  and none of the rules for what may cross to one (`Shareable`, a
  `shareable` procedure's captures, an object still under construction:
  docs/03 §5): its agreement would be about each task's body run alone,
  and two false agreements were of that kind (a value typed `Shareable`
  that was not, captured by a task; `self` leaving `initialize` to a
  task before its last field assignment, quarz#1423:
  `targets/task_init_escape_1423.qz`, which the checker refuses since
  its fix). Told from the standard library's
  declarations, not by name. The task classes are the built-in classes
  with a type parameter bounded by `Shareable` (today `Task`,
  `Channel`, `Atom`, `Task::Local`). A program has tasks when one of
  its expressions has a type naming a task class, or when a call's
  target (an entry of a union call's table too, where a block checked
  once for each member records one check's target only) is a method of
  a task class, is a method of the prelude with a `shareable`
  procedure in a parameter's or its block's type, or gives a value of
  a task class. That is more than
  the programs that start one: `Task.spawn`, `Task.blocking`, a
  scope's `spawn`, `Signal.trap` (a `shareable` block), `Task.timeout`
  (its block runs in a child task, and is not `shareable`), but also
  `Task.sleep`, `Task.scope` without a `spawn` and `Channel.select`,
  which start none: the cut is by class, every construct of the task
  classes, not by what runs concurrently. Not a program with tasks: one whose own method
  has a `shareable` parameter (its body, in the tree, starts a task
  only through one of the above), one that only names a task class in
  a declaration nothing uses, or only names a class inside one without
  a bounded parameter (`rescue Task::Timeout`). What would bring them back: a
  model of `Shareable` and of what crosses to a task.
  Without tasks (design §23): the Shareable and capture rules (a
  `shareable` procedure's captures by value, never assigned) are the
  Rust checker's, taken as given (a program it refuses for them is out
  of range, not a disagreement); the block `at_exit` keeps, which runs
  after the main code and outside every task, is a lambda given to it
  (Rust copies its captures, which the typing does not see) (an
  annotated parameter of one out of range), `shareable (A) -> R` a
  procedure type, `Shareable` as a type any value (`is_a?(Shareable)`
  and a pattern of it out of range).
  What a built-in may run of the program's (the invariant a built-in
  call rests on, being opaque to the model: checked against its
  declaration, its result the declared type): a built-in that, while it
  runs, sends a method a program can define must send it with values
  the method's own parameters accept, whatever the built-in's
  declaration lets through. Read from the run time, not from each
  native: the places where it runs a method of the program
  (`crates/quarz-vm`) are
  - `==`, `!=`, `===` of a value's class (equality of containers,
    `include?`, `index`, `delete`, keys, `when`, value patterns): the
    checker makes each take one `Object` and give a `Bool`
    (`targets/eq_signature.qz`, `targets/eq_result.qz`);
  - `hash`, `to_s`, `inspect` (keys, interpolation, `puts`, `p`,
    `format`, `join`): found by the id of `Object`'s, so an override
    of it, never an overload, and without arguments;
  - `each`, an enumerator's `next`, `to_json`: without arguments;
  - `<=>` through the `Comparable` requirement (`sort`, `min`, `max`,
    `clamp`, `between?`, `Array#<=>`, `Range#cover?`, ...): the
    declarations give both sides the type the requirement names
    (`T <: Comparable[T]`, `cover?(value: T)`), but for the test of a
    range, below;
  - a block or a procedure, at its declared type.
  No native sends `+`, `-`, `succ`, `coerce`, `eql?` or `call` by name.
  The exception is the test of a range (`Range#include?`, `Range#===`:
  `lo <=> v`, then `v <=> hi`, with a `v` declared `Object`; quarz#1413):
  a `<=>` written in Quarz (a program's, `Date`'s, `Decimal`'s) runs
  on, or with, a value of another class than its parameter's, and
  reads a field the value does not have. A program that can reach it
  so is out of range (`targets/range_*_1413.qz`): a call, anywhere in
  the program (a constant's initializer and a field's default too:
  every pass over the program's expressions walks the same four
  sections of the tree, `programExprs`, and a tree with syntax in
  another section is out of range), that the checker resolved to `Range#include?` or `Range#===`, to `Enumerable#include?`
  or `Enumerable#member?`, or to `Object#===`, unless (the same forms
  in `corpus/range_tests.qz`)
  - the receiver is a range and the argument's type is its element
    type;
  - or the receiver is a range, and its element's class and the
    argument's (each member of a union) are native-compared: a class
    all of whose `<=>` in std are natives, which raise on a value of
    another class, the test then answering false. They are `Int`,
    `Float`, `Integer`, `String`, `Symbol`, `Duration`, `Bytes`, `Time`
    (`nativeCompared`; `conformance.sh` compares the list with std's
    declarations and runs `ranges/native_compared.qz`, ranges of each
    class against values of every kind, which must end without an
    error);
  - or the receiver is a range literal with a lower bound of a
    native-compared class (`(1..5).include?(x)`, any `x`): `lo <=> v`
    raises before `v <=> hi` is tried. Not a range without a lower
    bound, where the argument is the receiver of `<=>`;
  - or, for the three inherited methods, the receiver's type is a
    class other than `Object` and `Range`, which no range is a value
    of (not a module's type, a union, a type parameter).
  `Test::Assertions#assert_includes` and `#refute_includes` pass their
  arguments on to it: out of range (as a program requiring `test` is
  already, for its tasks). `when` with a range and a range pattern are
  out of range as a `case` with such an arm is.
  Open, trusted and not read: that each built-in taking a block calls
  it with values of the block's declared parameter types, and that
  each native gives a value of its declared result type (the run time
  checks the latter under `QUARZ_VERIFY`); and the list above was read
  from the interpreter, which compiled programs share as their runtime
  library.
  Where the model's type is not the checker's (an audit of the
  translator, design §29). The invariant every translation keeps: a
  translation that replaces a call the checker resolved by a primitive
  of the model, or that decides something from a type, is right at the
  MODEL's type of the operand, not only at the checker's; and the
  model's judgement of a program is the checker's question only where
  the model's type means what the checker's does. The mappings that
  lose something, and what keeps each from being observed:
  - `Class` (a class object's type) and `Shareable` are the model's
    `Object`, `Void` its `Nil`, a `shareable` procedure type the
    procedure type, `T & C` (a narrowed parameter) `C`; a method's
    type parameter, `Self`, `Type[T]`, an inference variable have no
    form. These are what `conflated` answers for, at any depth of a
    type, with every type parameter (for a test's receiver, where a
    class's own parameter is the model's too, all but that one, and a
    module's type besides). Wider than the checker's, they are harmless in an
    annotation, where both ends of a flow are mapped alike and the
    flow is one the checker checked; they would be wrong in a test of
    a class with arguments, which the run time decides on the real
    type: a test's target and receiver (`testTarget`) and a union
    call's receiver and table (`unionCall`) are out of range when
    `conflated` (`targets/union_class_object_1344.qz`,
    `targets/union_shareable_1344.qz`: both agreed falsely while a
    test's target was guarded so and a union call's table was not).
  - A program's module is the classes that include it (a closed world;
    the checker's is open): fewer values. A test whose own receiver or
    subject names a module is out of range (`namesModule`: `is_a?`, a
    pattern's subject, a union call's receiver), and so is a class
    test in a body that holds a module-typed expression anywhere
    (`testBesideModule`: a method's body, a file's top level, a
    constant's initializer, a field's default), so that the rule does
    not rest on how the checker types a local a module's value was
    assigned to: a test the program writes (`is_a?`, `case/in`, `=>`,
    `in`) or one the translator writes for it (a union call's chain,
    told by any call with a table of differing methods; `x == V` of
    a variant, told by a `==` or `!=` in the body with any call one
    of whose operands' type names a variant or an enum: both more
    than what the translation makes a test of;
    `targets/union_chain_beside_module.qz`,
    `targets/variant_eq_beside_module.qz`). Not counted: the test a
    `rescue` clause is translated to, whose operand is the raised
    exception at the type `Exception`, never a module's.
  - `Type[C]` of a program's class without parameters is its metaclass,
    whose chain mirrors the classes'; the identity of class values is
    lost (`==` of two is an opaque built-in call). Other class objects
    are out of range.
  - Three losses are in a built-in's DECLARATION, not in a value's
    type, and `conflated` does not answer for them, on purpose: a
    built-in generic class's bounds are dropped (`Range[T <:
    Comparable[T]]` takes any argument in the model: the checker
    refuses the instantiation first, so no program in range has one;
    and a program with `Task`, `Channel`, `Atom` or `Task::Local`,
    bounded by `Shareable`, is out of range); a parameter or result
    type the translator cannot write is the top type for a built-in
    that is not an array's or a tuple's method, whose types must be
    written (`tyOrTop`: any argument passes, which the checker
    checked; a top result is refused where it flows, a disagreement,
    the safe side); and a built-in method's own type parameters are
    solved from the call's result type as the checker gave it, the
    first binding taken, a lower bound's type added, an upper bound
    not read (out of range on an array's method; a parameter the
    result does not name is the top type, or out of range on an
    array's method): the checker's answer, taken.
  - A built-in call's result is the DECLARED type through the
    receiver's view, not the checker's type of the node, but where the
    method has type parameters of its own, solved as above from the
    node's type; a local's type is the checker's type of its first
    value (of the declaration, for `y: T = e` and `y := e`); a block's
    parameters are the method's declared block types. A tuple's member
    by a literal index, the capture types of a pattern (`splitYes`)
    and the chain of a union call are the translator's own rules,
    which the model then checks against its own narrowing.
  The primitives that stand for a resolved call, and why each is right
  for any operand: `nil?` and `is_a?` (a program cannot define them);
  `== nil`, `== true`, `== false`, `!=` (a class's `==` takes one
  `Object` and gives a `Bool`, `targets/eq_signature.qz`,
  `targets/eq_result.qz`; an extension's, which may not, and a
  program's `!=` are out of range, the first by whichever rule its
  target meets: named like a prelude's method, an extension of
  `Object`, a class out of range; the test narrows only a path the
  model holds final, and a wider type is not final); `x == V` and
  `x != V` of a variant without fields, a class test (out of range in
  a program with any `==` or `!=` of its own); `!` (out of range where
  the model's type of the operand has a class atom, whose class may
  define `!`; not on a type parameter's value, where the run time does
  not dispatch it); the truth of a condition (the run time's: nil and
  false; a wider type narrows less); literal patterns (a structural
  comparison, not the subject's `==` or `===`); class and field
  patterns (a class test, fields through their readers; a method of a
  field's name is out of range); interpolation (always a `String`; a
  union table at one is out of range). Not right for any operand, and
  so guarded: `&&` and `||` (a program's own: out of range), a union
  receiver's differing built-ins (out of range unless declared alike),
  the test of a range, the one built-in found to call back with a
  value of another type (above; the other call-backs are argued from
  the run time's code, not guarded), a test of a class with arguments
  (`conflated`, above).
  Open, named and not decided:
  - whether some hole of the checker lets a wrong value into a
    `Class`, `Shareable` or `shareable`-procedure position by an
    ordinary flow (an assignment, an argument, a result). The model
    cannot see one, its types being wider there; the probes found
    none but through quarz#1344's tables (the three targets named
    with the union call, above), which are out of range;
  - whether two signatures the translator finds equal only by these
    mappings (`matchesModule`: a class's method against the one a
    prelude module, `Comparable` or `Enumerable`, declares for it)
    can differ for the checker in a way that matters. Argued harmless
    (the comparison only chooses in or out of range), not probed.
  And one thing no tree tests, forged or not: the test of the class
  alone (`isC`), which the translator does not write (a union
  call's chain is of `is_a?` tests; why, with the union call above). That a
  read annotated narrower than its meet (`meetCls`) is refused is
  pinned by `#guard`s alone: `Fuzz.lean`'s (a read as one member where
  the meet is two); `Examples.lean`'s pin the narrowing accepted, "no
  meet, no test", and a false-side read narrower than what is left.
  `x.m!` that the checker resolved to `m` (the sugar for `x = x.m`,
  docs/01 §10, on a local) is that assignment.
  What the conformance test shows, and what it cannot. The model's
  theorem is about a whole program: one that `check` accepts does not
  go wrong when run (`run_sound`). The test runs the model on programs
  the Rust checker accepts, so an agreement says: this program, as the
  translator read it, is safe. It says nothing of a program the Rust
  checker refuses, which gives no tree; so it cannot show that the Rust
  checker refuses enough where its rule asks more than the safety of
  the program at hand. Such rules are modular obligations, each about
  code or uses the program does not have:
  - a generic method's body, for every argument within the bounds (the
    model checks it so, `Method.tparams`, for the generic methods in
    the translator's range, quarz#1388);
  - a module's body and a value of its type, for every class that may
    include it, the unseen ones too (the model has the classes that
    do);
  - a branch that cannot run (`x.nil?` of a value that is never nil,
    `x == V` of a value that cannot be `V`, the `else` of an `if` on
    one that is always true): the Rust checker checks it, the model
    proves it dead and does not (quarz#1394);
  - that a concrete class implements its abstract methods (an abstract
    method is a method that raises in the model; quarz#1390), and
    visibility (`private`).
  A program breaking one of these does not go wrong when run, only
  when extended by a class, a call or an instantiation. A tree forged
  to break one can agree, and that is neither a hole in the model nor
  evidence of one in the Rust checker.
  The line for putting a program out of range (decided on quarz#333):
  if a program breaking a rule of the Rust checker can be written so
  that it goes wrong when RUN, the model must see what the checker saw
  or the program is out of range, since the agreement would otherwise
  be about another program than the one that runs. That is a matter of
  live code: which method a call runs (the order of the ancestors, the
  entries of a union call's table: quarz#1344), what a run-time test
  tests (`elements`, the allow-list), what a built-in returns. If it
  goes wrong only once extended, it is not the model's to check.
  Where the translator can give the model the Rust checker's view at
  no cost in range, it does, so that fewer of the first kind pass
  unseen; these are alignments, not a claim that the model checks
  every modular obligation, and not a proof that nothing else of the
  kind is left:
  - a program's generic method is one method with parameters of its
    own, checked once with them abstract, not a copy for each
    instantiation (quarz#1387, quarz#1388: the copies, their names
    and which class got which were an encoding whose fidelity nothing
    tested);
  - a module's method is checked in the module's own view (the Rust
    checker's `self`) and in each including class's copy, and the
    module's type is the union of the copies and the own view;
  - a class test that the model's closed reading of a module would
    make dead is out of range: one in a module's method (`self`, or a
    local holding it, is of no class in the own view), one in a body
    (a method's, a file's top level) where any expression's Rust type
    names a program's module (the whole body, so that the rule does
    not rest on how the Rust checker types a local such a value was
    assigned to), and a test or a pattern naming a module; the model
    reading a module as open is quarz#1392;
  - `x == V`, a variant, is a class test only where the model's type
    of `x` has the variant, its enum or `Object`; elsewhere it is out
    of range.
  The other things the translator writes more than once or elsewhere
  than Quarz has them are checked at the Rust checker's view, once or
  again: a field's default (in the declaring class, and in each
  inheriting class), a parameter's default, a `super` target's alias,
  an extension's method (`name@ext<k>`, a method of the extended
  class), a top-level function (`name@fn` in each class right below
  `Object`, where nothing reads `self`), a lambda's body,
  a block given to a built-in (a loop at the declared block type), a
  generic class's method (once, its parameters abstract, a call on a
  bounded parameter's value resolved on the bound).
  `forged/` holds tests of the module's own view: a program the Rust
  checker refuses gives no tree, so the test is a tree forged from an
  accepted program's (`forge.py`: a call made to name a method its
  receiver does not have for the Rust checker), on which the model
  must disagree; `conformance.sh` checks that the program as written
  agrees and that its forged tree gets the answer its `# expect:` line
  says, and fails when a forgery no longer applies to the tree.
  Smaller things of the same standing: `new` of an abstract class
  through a class method on a class value that holds it raises
  `TypeError` at run time (quarz#423), where the model builds the
  object; and an argument of a built-in method whose parameter's type
  the model has no type for (a module's type, a built-in enum, a type
  parameter the result does not fix) is not checked, as a built-in's
  declaration is not.
  What the translator takes from the Rust checker as given, the model
  checking only what follows from it: which method a call resolves to,
  which extension's method a call resolves to, with the `using`s in
  effect (the model checks the chosen method's body, as a method of its
  class, and the call against its signature: an extension's method of a
  program's class is that class's method of a name of its own,
  `name@ext<k>`, which nothing overrides or hides, so the call is
  static as Quarz's is, design §16.5; reports show its own name; a
  `using` statement does nothing in the model); each class's
  linearization, the order its methods are looked up in
  (`ancestors`, which `tests/tree.rs` compares with the run time's for
  each shape of includes: two includes, a diamond, a module included
  again below a superclass that includes it); the choice among
  overloads included (the model checks the chosen
  signature: an overloaded method's model name is its name and
  signature, `name#k`, as the runtime dispatches by signature, so a
  subclass's override of one overload leaves the others to the
  superclass; one of a generic signature is out of range; so is a
  method of other parameters that the run time takes for an override
  of another of the name because it takes its calls: two overloads in
  the model, which calls them apart. Which method overrides which is
  the checker's relation, read from the tree (`overrides`, format 13:
  the pairs a dynamic dispatch can put one method in the place of
  another by, `World::dispatch_pairs_over` over the override table and
  the include pairs of both sides): for each pair of the program's
  methods there, the two must have one signature, else `overloads of
  N: an override of other parameters`
  (`targets/override_module_before_superclass.qz`, quarz#1523,
  `targets/override_module_before_module.qz`,
  `targets/override_default_before_keyword.qz`,
  `targets/override_keywords_and_default.qz`). The translator has no
  test of its own for "takes the other's calls". Trusted: the rows are
  all the pairs the run time dispatches as overrides among the
  program's methods, an abstract method's dispatch apart (the other
  road, the witness record's). The guarantee is one-sided: a row can
  only take a program out of range, and a tree without the field is
  out of range (`forged/override_record_dropped.qz`), but a tree whose
  rows are taken out loses the check (`forged/override_row_removed.qz`)
  and nothing in the translator can notice. The check is by program, not
  by call: a pair that overrides in one class puts the program out of
  range whichever class its calls go through); a built-in
  method's type parameters solved from the call's result type (a lower
  bound widening them, the arguments checked against them); the types
  of nodes the model has no rule for (a built-in call's result, an
  op-assignment's target's current value, a block's declared result);
  the built-in classes' declarations (design §18): a class outside the
  program's files that the tree names, right below `Object` (not a value
  class, `Array`, `Proc`, `Type` or an exception), is an opaque class of the model (kind
  `builtin`: no fields, no methods, its declared variances, its bounds
  dropped), its values made by built-in calls (its literals, `new`), its
  methods and class methods (and a built-in module's, `Math.sqrt`)
  built-in calls typed by their declarations, a class method's class
  parameters solved from the call's result type; a standard library
  module the program loads (`require "json"`, or one it names) is as
  the prelude, its bodies the Rust checker's to check, not the model's.
  Out of range there: a built-in class below another (`TCPSocket < IO`),
  a built-in `enum` (`JSON::Value`, `Result`), a program's class below a
  built-in class, a built-in class's method on a receiver whose view of
  its parameters is unknown (a union), `==`/`!=` against `nil`, `true` or
  `false` of a built-in class's value (the Rust checker narrows it as a
  final class's).
  A program of several files (`require_relative`) runs each file's
  top-level statements in the checker's order (a required file's
  first), each file's locals its own (renamed apart).
  A program's class without type parameters has a metaclass in the
  model (design §19): the class of its class object, below its
  superclass's, its class methods its methods, so a class method runs
  on the class it is called on (its implicit calls go to that class's
  class methods, through a `Type[C]` value too) by the model's dispatch.
  A class written as a value is a new object of its metaclass (class
  values have no state; their identity is not compared); `Type[C]` is
  the metaclass's type, `Class` any value, whose methods are built-in
  calls. `x.class` (`Object#class`, a built-in) is in range only
  where the checker types the call `Class` itself, and not for a
  receiver whose type is a program's class without parameters, or a
  union with one (`the class of a program's class's value`,
  `targets/class_of_program_value.qz`, `targets/class_of_self.qz`,
  `targets/class_of_union.qz`): it is the value's own class's object,
  a subclass's too, and a built-in call gives no program's class
  object in the model. That reason is by the receiver's type, so those
  verdicts are the same whether the checker types the call `Class` or
  `Type[Self]` (quarz#427). Under the second typing every other
  `.class` is out of range too (`the class of a value, not typed
  Class`: a built-in class's value, a generic class's, a `data`
  type's, an enum's, a module-typed one; today they agree, `Class`
  being any value); a generated method per class, giving its
  class's object by dispatch, would bring it into range. `new` in a class method makes the
  receiver's class's object through the metaclasses' `new@meta`, each
  class's taking its `initialize`'s parameters (a subclass's of other
  parameters is out of range). Out of range there: a generic class's
  class methods and objects, a class method returning `Self` called on
  a subclass (the model's result is the method's class's instance), an
  included module's class methods on a class object, and an
  extension's class methods.
  A disagreement is the Rust checker narrowing further than the rules
  allow, or the model being stricter: either is looked at. The methods
  `attr_reader` and `attr_writer` make are methods of the model; another
  built-in method called on the implicit receiver is a `prim` taking
  `self` (it may read the fields), but for a `Kernel` function: so a
  call of either before every field is set disagrees (as `attr_reader`
  calls did before #70). Found by the model with generics: the Rust
  checker takes a value of a type parameter's type as always truthy
  (`if @v ... else @v end` with `@v : T` types the else branch
  `Nothing`), while an unbounded `T` may be `Bool` or `Int?` (a
  `T <: Shape` is indeed never falsy); the model keeps `T` on the falsy
  side. And: the Rust checker did not compare a superclass's type
  arguments with its bounds (`class G[U] < H[U]` with
  `class H[T <: Shape]` checked, and `G[Int].new` then read a field of an
  `Int` at run time), as the model's `wfClasses` does; #116 made it
  (superclasses, included modules' arguments and bounds too). And with variance: expansive inheritance
  (`class N[in Z]; class C[X] < N[N[C[C[X]]]]`), out of the model's
  range, made the Rust checker's subtype check recurse without end on
  `def f(x: C[Int]) -> N[C[Int]] = x` (a stack overflow); the class is
  now refused (docs/02 §3). And with
  `rescue`: `raise K, m` (and `raise K`) makes a `K` without running its
  `initialize` or its fields' defaults, so a field it declares is `nil`
  where its type says otherwise (the translator puts such a `raise` out
  of range); a clause's variable that names an existing local is
  narrowed to the exception's classes whatever its declared type; a
  `retry` in a block in a clause is accepted and fails at run time
  (these three fixed since: 8ccb796, quarz#126). And: in a
  generic class, `b : Box[T]` tested with `is_a?(IntBox)` (`IntBox <
  Box[Int]`) is narrowed to nothing by the Rust checker, so the branch
  goes unchecked (`s: String = b` checks, and fails at run time); the
  model's true side keeps `IntBox`.
- Known disagreements that are the model's limits, not the Rust
  checker's holes (none in the corpus, the fixtures or the examples):
  a class test of a type parameter's value (`x.is_a?(A)` or `in A` with
  `x : T`): the Rust checker narrows to `T & A`, still a `T`; the model,
  without intersection types, to `A`, so a use of `x` as a `T` after it
  is rejected. Two others the translator puts out of range: a read of a
  local not assigned on every path before it (`if c; x = 3; end; y =
  x`: the Rust checker reads it as `T?`, the model's environment has no
  entry for it; branches a test makes dead count here, so this is
  stricter than the model), and a name that is two locals for the Rust
  checker, docs/02 §6, and one for the model, which declares a name once
  per method: first assigned in a block and assigned again outside it or
  in another block, a block parameter named like another local, or two
  blocks' parameters of one name and different types (dead code counts:
  the model declares a name where it is first written).

## Setup

[elan](https://github.com/leanprover/elan) installs the toolchain
`lean-toolchain` names; `lake` fetches Batteries and Plausible.

```sh
cd formal/quarz-core
lake build                 # the model, the proofs, the examples' #guards
lake exe fuzz 20000
cargo build && ./conformance.sh
lake env lean Axioms.lean  # no sorryAx
```

Where `release.lean-lang.org` is not reachable (the devcontainer's
proxy), the toolchain is the GitHub release's archive, linked:
`elan toolchain link leanprover/lean4:v4.35.0 DIR`.
CI uses no elan: it downloads that archive and runs `lean` and `lake`
from its `bin/` (`.github/workflows/ci.yml`).
