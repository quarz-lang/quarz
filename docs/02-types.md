# Type System

Quarz is statically typed. The structure of classes, modules and methods is fixed at compile time, and every method call is resolved at compile time. To keep the Ruby feel, however, the language is designed so that you rarely need to write types anywhere other than at method boundaries.

Design principles:

1. **Write types at method boundaries, not inside them.** Parameter and return types are written (a method without a return type is `-> Void`: it returns nil); local variables are inferred. This keeps compile times short and error messages clear.
2. **nil is not a value of ordinary types.** A value of type `String` is never `nil`; if `nil` is possible, write `String?`.
3. **Union types and flow typing.** Union types such as `Int | String` can be used directly and narrowed with `if`/`case/in`/`is_a?`.
4. **Immutable means covariant.** Immutable collections are covariant in their element type, so an `Array[Int]` can be passed where an `Array[Int | Nil]` is expected.

## 1. Type Syntax

| Type | Example | Description |
|---|---|---|
| Class / module | `Int`, `String`, `Comparable[T]` | Nominal types |
| Generics | `Array[Int]`, `Hash[String, Int]` | Type arguments in square brackets |
| Nilable | `String?` | Shorthand for `String \| Nil` |
| Union | `Int \| String \| Nil` | |
| Tuple | `[Int, String]` | Fixed length and per-element types |
| Procedure | `(Int, String) -> Bool`, `() -> Void`, `(Int, *, scale: Int) -> Int` | Type of blocks and lambdas; keyword-only parameters after `*` (below) |
| Top | `Object` | Supertype of every type |
| Bottom | `Nothing` | Type of `raise`, `exit` and infinite loops. Subtype of every type |
| Discarded result | `Void` | Only as a result (`-> Void`, `(Int) -> Void`): the body's value is discarded and a caller gets `nil`, so a call's type is `Nil`, and `(Int) -> Void` is the same type as `(Int) -> Nil`. Not a value's type: `Void?`, `Array[Void]` or a parameter of type `Void` is an error. A `(T) -> Void` block (`&:name` too) discards its value, as does a block declared `-> Void` (01-syntax.md §9), and `next value` in it is an error (01-syntax.md §9) |
| Type variable | `T`, `K`, `V` | Declared type parameters |
| Class object | `Type[Point]`, `Type[T]` | The type of a class written in an expression (`Point`, `Array[Int]`). `Class` is `Type[Object]`. See below |
| Quoted block | `Quoted[(Int) -> Bool]` | A block received as a typed tree and a closure, by a block parameter of that type ([14-metaprogramming.md](14-metaprogramming.md) §6). Shareable when its procedure type is `shareable` |
| Self type | `Self` | The receiver's class (in a class method, its instances: `def self.build -> Self = new`), where a method hands a value out: `def dup -> Self`, `&: (Self) -> Void`, `-> Array[Self]` (an `out` argument). Not where the caller hands one in (a parameter, a block's result; in a method a subclass may override, also a procedure's parameter or an `in` or unmarked argument in the result: `-> (Self) -> String`, `-> Cell[Self]`, which an override would fill with its own; and an `attr_writer` of a field whose type has `Self`), nor in a type parameter's bound of a method a subclass may override (`def self.pick[A <: Type[Self]]`, `def take[U <: Self]`: the bound is met against the receiver's static class, the override run has a narrower `Self`): a subclass would receive its parent's values; use a type parameter (`Comparable[T]`). A method of a class that can have no subclass, which no override replaces, is out of the bound rule and the result rule: a `data` type, a variant, a built-in value class, `Integer`, or a standard-library class with its own `new` (`Random`, `TCPServer`: an `extension Random` may write `-> Range[Self]?`), which no program or cog can inherit from. An enum is not one: its `Self` may be a variant. (In any other class a `static def` is under them: an `override static def` replaces it at run time.) A bare lower bound (`def wrap[U >: Self]`) is out of the bound rule too: met against the static class, `U` is above any override's `Self` too. `Self` elsewhere in a lower bound is refused like an upper bound's (`U >: (Self) -> String` would let an override hand out a `(Sub) -> String`). The rule is "`Self` occurs only covariantly", read through aliases (`type Me = Self`), and through the arguments a class gives its superclass or an included module (`class Foo < Base[Self]` is refused where `Base`'s methods take a `T` in, except in a class no subclass can have). In the body, `Self` is the class or a subclass, not known which: only `self`, what calls on it return as `Self`, and `new` on a class method's receiver are a `Self` (`Shape.new` is not); a `Self` written in the body (a block's `-> Self`, a local's or a lambda parameter's type) is that one too. This holds in every method of a class, a module, a `data` type or an enum, whatever its signature (#1837, as Swift reads a class's `Self`): in an instance method, a local inferred from `self` is a `Self`, which a value of the class's type does not fill (annotate it with the class, `out: Changeset[M] = self`), and a type argument inferred from `self` is `Self` (name the type argument, `Changeset.cast[Post](self)` where `-> Changeset[Post]` is declared, or widen with `self.as(M[T])`: an annotated local is narrowed back to `Self`, #1853) |

Writing `Array[Int]` in expression context yields an expression denoting the type itself, so it can be used as in `Array[Int].new` (there is no `Array.[]` constructor as in Ruby). Its type is `Type[Array[Int]]`:

- A class written in an expression (`Point`, `Array[Int]`) is a value of type `Type[Point]`, `Type[Array[Int]]`; `Type[T]` with a type parameter takes any such class and binds `T` (`def name_of[T](t: Type[T]) -> String = t.name`, called as `name_of(Post)`). The argument of `Type[...]` is a class or a type parameter, not a union or a tuple.
- `Type[T]` is covariant: `Type[Post]` is a `Type[Model]` when `Post` is a `Model`, the type arguments included (`Type[Array[Int]]` is a `Type[Array[Object]]`, not a `Type[Array[String]]`). `Class` is `Type[Object]`, the type of every class value and of `x.class`; `Type` written alone is `Type[Object]` too. A run-time test (`is_a?`, `as`, `in`) can tell a class value from other values, and its class, not the class's arguments: `x.is_a?(Class)` and `case x in Type` test "is a class" and narrow to `Type[Object]`; `x.is_a?(Type[Model])` and `x.as?(Type[Model])` test for a class that is `Model` or a subclass of it (or includes it, for a module) and narrow to `Type[Model]`, for a class or module without type parameters, while `x.is_a?(Type[Array[Int]])` is an error (a pattern names `Type` alone: `in Type[...]` is a `Const[...]` pattern of its fields, [01-syntax.md](01-syntax.md) §11).
- A cog's root module as a value (a dependency's key, `cog` in a library cog) is a `Cog`, a `Type[Object]` whose `name` is its manifest's, `version` its version (its tag's) and `module_name` its module's name (10-cogs.md §6).
- A `Type[T]` value has `name`, `==` and `<=` (whether it is the other class or a subclass of it, or includes it: `Int <= Comparable`), and the class methods of `T`'s upper bound when the bound is a class (a module's singleton methods are not inherited), with `Self` standing for `T` (`def make[T <: Model](t: Type[T]) -> T = t.make`, for `def self.make -> Self` in `Model`). At compile time only, in a `static def` or a `static` statement, it also has the reflection `fields`, `field`, `methods`, `method?` and `includes?` ([14-metaprogramming.md](14-metaprogramming.md) §4).
- `new` is typed only where the class is written (`Point.new`, `Array[Int].new`) or on the receiver of a class method (`new` in `def self.build -> Self`): a `Type[Point]` held in a variable, a parameter or a field may be a subclass whose `initialize` takes other arguments, and `t.new` on a `Type[T]` has no signature to check against, so both are errors.
- At run time a class value carries no type arguments: `Array[Int] == Array[String]` is true, `Array[Int] <= Array[String]` is true and `name` is `"Array"`, while the static types `Type[Array[Int]]` and `Type[Array[String]]` differ.

A procedure type lists its parameters' types, positional and unnamed, then, after `*`, its **keyword-only parameters** by name: `(Int, *, scale: Int, label: String) -> String`. The names are part of the type (their order is not), and a call passes each by name, `p.call(2, scale: 3, label: "x")`, `yield 2, scale: 3, label: "x"` (01-syntax.md §9):

- A block or a lambda declares them as a method does, `{ |x, *, scale: Int| ... }`, `->(x: Int, *, scale: Int = 1) { ... }`, and only these take a default. A keyword with a default is optional for that procedure: the lambda above has the type `(Int, *, scale: Int = _) -> R`, called with or without `scale`. A written type lists required keywords only (`(Int, *, scale: Int = 1) -> R` is an error): what a caller of the type may count on.
- A procedure `V` is a `T` when, besides the positional parameters (contravariant) and the result (covariant), every keyword `T` lists is one `V` takes (optional in `V` where `T` has it optional), every keyword `V` requires is one `T` lists, and each keyword's type is contravariant. So `->(x: Int, *, scale: Int = 1) { }` is a `(Int) -> R` and a `(Int, *, scale: Int) -> R`, while a `(Int, *, scale: Int) -> R` is not a `(Int) -> R` (its callers would leave `scale` out), nor a `(Int, *, scale: Int, label: String) -> R`.
- A block given where `(T, *, k: U) -> R` is expected must declare `k` (with a default or not), and any other keyword it declares needs a default; a method that runs its block without keywords (`each`, `map`, any native) so cannot be given a block requiring one.
- Keyword sets never merge: two procedure types with different keywords, neither a subtype of the other, have no common procedure type (their union stays one, and calling it checks each member), as two classes without a common ancestor meet at `Object`.
- There is no `**rest` through a procedure (`|**opts|` is an error, and so is `**h` in its call): its type names every keyword it takes. `&:name` passes none, so it is no block for a type with keywords.
- A handle to a method (`obj.:name`, `Type.:name`) has the method's required keyword-only parameters in its type; one with a default stays out, and the handle uses the default.

## 2. Built-in Types

| Type | Ruby counterpart | Notes |
|---|---|---|
| `Nil` | `NilClass` | The only value is `nil` |
| `Bool` | `TrueClass`/`FalseClass` | `true`/`false` |
| `Int` | `Integer` | **64-bit**. Arithmetic whose result leaves the range raises `OverflowError` (so compiled code keeps every `Int` a machine word), and a negative exponent (`2 ** -1`) raises `ArgumentError` (`2.0 ** -1` is `0.5`). Integer literals are `Int`s |
| `Integer` | `Integer` | **Arbitrary precision**. Arithmetic with an `Int` gives an `Integer`; an `Int` becomes one only explicitly (`to_integer`), and a literal is one where an `Integer` is expected or when it is too large for an `Int`. `Integer#to_i` raises `OverflowError` when the value does not fit |
| `Int8`..`Int64`, `UInt8`..`UInt64` | - | Fixed-width integers (*planned*). Overflow raises an exception (always an exception, never undefined behavior or wrapping, even with `--release`) |
| `Float` | `Float` | IEEE 754 double precision |
| `Float32` | - | For FFI and numerical computation (*planned*) |
| `String` | `String` | Immutable. Always UTF-8 |
| `Bytes` | String (ASCII-8BIT) | Immutable byte sequence |
| `Symbol` | `Symbol` | |
| `Array[out T]` | `Array` | Immutable |
| `Hash[K, out V]` | `Hash` | Immutable, preserves insertion order |
| `Set[out T]` | `Set` | Immutable |
| `Range[T <: Comparable[T]]` | `Range` | |
| `Regexp`, `MatchData` | Same names | |
| `Proc` = `(A...) -> R` | `Proc` | Generic name for procedure types: every procedure is a `Proc`. A value typed `Proc` has `arity` but cannot be called: it carries no parameter or result types, no test narrows it to a procedure type, and `p === x` (`when p`) compares it with `==` as any object's does. A procedure is called through a procedure type (`f: (Int) -> Int`, `f.call(1)`) |
| `Enumerator[T]`, `Lazy[T]` | Same names | External iterators (`Lazy[T]` is *planned*) |
| `Channel[T]`, `Task[T]`, `Atom[T]`, `Task::Scope`, `Channel::Selector` | - | Concurrency primitives |
| `Array::Builder[T]`, `Hash::Builder[K, V]`, `String::Builder`, `Bytes::Builder`, `Set::Builder[T]` | Mutable `Array` etc. | Mutable, task-local |
| `Type[T]`, `Class` = `Type[Object]` | `Class` | A class as a value (§1): `name`, `==`, `<=`, the bound's class methods; `new` where the class is written. `Class` is a type alias of `Type[Object]`, the type of `obj.class`: a type, not a value; in a pattern or `when`, write `Type` (`case k in Type`) |

The values of `Nil`, `Bool`, `Int`, `Float`, `String`, `Symbol` and `Range` are made by their literals (`String::Builder.new` builds a string), not with `new`, which is a compile error for them; `Array`, `Hash` and `Set` have `new`, and so have the other built-in classes that declare a `self.new`. A class the runtime builds, or below one (a user's `class MyIO < IO`), is not made with `new` (a compile error, as `IO.new` is), and a module's class method calling `new` never reaches one: a class conforming to the module, through an `include` or an extension, is refused there (`Time` and the other built-in values, a class with a native `self.new` such as `Array` or `Random`, and their subclasses). A class with a native `self.new` of its own (`Random`, `Crypto::AES::GCM`, `TCPServer`, ...) cannot be inherited from (`class R < Random` is an error, #1417, #1620): its `new` makes its own object, never a subclass's. A subclass of `IO` is declared as before (`TCPSocket < IO`).

Numeric operations have the same meaning as in Ruby: `7 / 2` is `3`, `-7 / 2` is `-4`, `7 % -2` is `-1`, `1 + 1.5` is `2.5`. Mixed operations are defined as overloads such as `Int#+(Float) -> Float`. Fixed-width integers (planned) and `Int` will never be mixed implicitly; conversions will be explicit, with `to_i`/`to_i64` and friends.

## 3. Generics

```crystal
class Stack[T]
  @items: Array[T] = []
  def push(x: T) -> Stack[T] = Stack[T].from(@items.push(x))
  def peek -> T? = @items.last?
end

def max_by[T, U <: Comparable[U]](xs: Array[T], &key: (T) -> U) -> T?
  ...
end

module Container[out T]      # covariant
  abstract def get -> T
end
```

- Classes, modules, `data`, `enum` and methods can have type parameters.
- An upper bound is written `T <: Comparable[T]`: `T` is `Comparable[T]` or a subtype of it. Several are joined with `&`: `T <: Comparable[T] & Describable` (with any modules). A value of a type parameter has the methods of all its bounds (declared, narrowed by a class test, and through a bound that is another parameter; a tuple bound as the `Array` of its members' join, a procedure bound as a `Proc`, as a run-time test reads them: `v[0]` of `T <: [Int, String]` is an `Int | String`, #1669), ordered as the class of every such value orders their owners (a class before its ancestors, a module before a class that does not include it, `Object`'s last), each at the type arguments of the bound that gives the owner's most specific instantiation (narrowed to `R < Q[Int]` from `Q[Object]`, a method of `extension Q[T <: Int]` is found). A procedure's call is no `Proc` method: where a procedure type is a parameter's only bound (`F <: (Int) -> Int`), `f.call(x)`, `f.(x)`, `f[x]` and `f === x` call it, checked against that type as written, and so does a `when f` or `in ^f` (01-syntax.md §11); beside any other bound the first three are undefined and `===` is `Object`'s (`==`). Two extensions' own methods, as specific as each other, whose owners that order leaves unordered (`T <: M & N` with `extension M` and `extension N` each defining `to_s`: two modules no class bound includes) make the call ambiguous, and so does `.:to_s` or a `!=` that would run such an `==`: the value's class may order the owners either way, and an extension's method is chosen where the call is written. Where a bound orders them, the call takes the first (`T <: Q[Int] & M` takes `M`'s, a module coming before a class that does not include it; `T <: R`, `R` including both, takes the one `R` puts first, as `self.to_s` in `R` does). Between one module's plain method and another module's extension method, the two modules unordered, the written order of the bounds decides (`T <: M & N` takes `M`'s), whatever the value's class orders (#1878). A union bound (`T <: Int?`) gives `Object`'s methods only (#1877). The upper `<:` and lower `>:` (below) are those of Scala and Julia, and reflexive like them (`T <: X` lets `T` be `X` itself); the variance markers `out`/`in` are RBS's. The bounds are met wherever a class or module is given its arguments: in an annotation, a call or a construction, and in a superclass and the modules included or extended (with `class H[T <: Shape]`, `class J < H[Int]` is an error, and so is `class G[U] < H[U]`, `U` being any type, while `class G[U <: Shape] < H[U]` is not: a parameter meets a bound its own bounds imply). The same holds for every written type, in a signature, a field, a local's annotation, a cast, a type argument and a `Type[...]` alike: `Span[U]` in `def f[U <: Comparable[U]]` is accepted, with an unbounded `U` it is an error. A written type is checked where it is written, with the extensions active there (a conformance a conditional extension or a `using` gives counts), and `Self` stands for any class below the one declaring it (an extension's target), so `Range[Self]` needs that class to compare with itself, unless the class can have no subclass (a `data` type), where `Self` is the class. A `Self` written in a method's body is the opaque one in every method (the Self type above, #1837), so `Range[Self]` there needs the same as in a signature. `Self` in the bound of a class's or module's own type parameter (`class Foo[T <: Self]`, `module M[T <: Comparable[Self]]`) is the `Self` of the class or module whose head passes the argument: `class Sub < Foo[Self]` and `include M[Self]` meet `T <: Self`, and no other use does. A `data` type or an enum has no head passing it a `Self` (it has no subclass and is not included), so `Self` in the bound of its parameter is an error where it is written (#1766). A type alias's right side is checked where it is declared, except the parts naming its own parameters, which are checked at each use (#1524).
- Expansive inheritance is an error at the class (or extension) that makes it: a type parameter may not reach itself, through the type arguments of superclasses and included modules (an extension's includes too), along a path where some step nests it inside another argument (`class C[X] < N[N[C[C[X]]]]`: `X` grows through `C`). With variance, the subtype question would otherwise ask about ever larger types and never end (Kennedy and Pierce, 2007); without such a cycle the questions it asks are finitely many, and one asked again while it is being answered is answered no. Recursion without growth is fine (`class L[T]` with `include Comparable[L[T]]`, a field `Array[Tree[T]]`), and so is a union with the parameter as a member (`Opt[T?]`), which does not grow. Extended modules (`extend`) give class methods, not supertypes, and do not count.
- Variance is declared with `out` (covariant) / `in` (contravariant); unmarked parameters are invariant. The compiler checks the positions: a covariant parameter may appear where values come out (results, the parameters of a block the method takes, a lower bound), a contravariant one where they go in, and neither in a `var` field; an immutable field's type counts as a result (it is read, by its reader and by patterns too), and so do the type arguments of the superclass and of included modules (a value may be used as one of them). `initialize`, class methods and private methods are not checked, since they see the exact type. A class value does not: `Type[C[Object]]` may be `CI < C[Int]`. So on a class object that is not the class written (`C[Object]`, `CI`, `self`) and whose class has a variant parameter, a class method whose signature has that parameter against its variance, read at that class, is refused (`t.make("s")` with `def self.make(v: T) -> C[T]` and `class C[out T]`): called, referenced (`.:make`, `&:make`), or reached through a type parameter (`K <: Type[C[Object]]`, `Type[K]` with `K <: C[Object]`). A `Type[K]` whose `K` has several class bounds is read through none of them, and on it every class method is refused when one of those classes has a variant parameter (an approximation, #1961). A class with no variant parameter (`class D < C[Int]`) has no such method, nor does a class none inherits from (`Array`, `Set`); a block with a receiver's `self` is not the class written, even `C[Object].instance_exec { make("s") }` (#1956, #1964). A generic enum's class methods are refused so too, though no variant fixes its parameters (`t.make("s")` with `t: Type[E[Object]]`, #1965). A declared `def self.new` is such a member, here and for a bare class (#1955), while the built-in construction keeps `new`'s own rule (#1957, #1963).
- A method type parameter can have a **lower bound**, `U >: T`: `U` is `T` or a supertype of it (with an upper bound too, in either order: `[U >: T <: Object]`). This is how a covariant type takes values: `Array[out T]` has `push[U >: T](value: U) -> Array[U]`, so `[1].push("a")` is an `Array[Int | String]`, and an `Array[Int]` seen as an `Array[Object]` never receives a `String` itself. Without type arguments, `U` is the bound joined with the types the arguments give it. Methods that only look a value up take `Object` instead (`delete(value: Object)`, `-(other: Array[Object])`).
- A generic class written without arguments stands for some instantiation, not known which: an instantiation is one of it (`Box[Int]` where `Box` is expected), and it is none of the instantiations (the class object `Box` is no `Type[Box[Int]]`), #1862. A call does not decide a type parameter as a type that mentions such a class outside `Type[...]` where that parameter types a value: where it occurs outside `Type[...]` in a parameter's type, the block's or the result, or is the class's parameter at `new` (#1868). So `id(Box, Box.new("s"))`, with `def id[K](k: Type[K], x: K) -> K`, is refused at `Box`, with the arguments to write (`id(Box[String], ...)`), as are `only(Box)` for `def only[K](k: Type[K]) -> Array[K]` and `W.new(Box)` for `class W[K]`; a `K` used only in `Type[...]` and in upper bounds (`def nm[K](k: Type[K]) -> String`, `def cast[K, U <: K](k: Type[K], x: U) -> U`) may be the bare class. One named in the lower bound of a type parameter that types a value types a value too (`U >: K`: `U` is at least `K`). Where the type argument is a receiver's, not decided by the call, the same holds: `cast`/`cast?` on a class object typed `Type[Box]` (`Box` written, `t = Box`, `ts = [Box, DI]` with `class DI < Box[Int]`) would give a value typed by the bare `Box`, and are refused (#1925). So is a class-side method whose signature names the class's arguments (a parameter, the block, the result or `Self`), called or referenced (`.:make`, `&:empty`) on such a class object that is not the class written (`Box`, `self`): `ts[1].make("s")`, with `def self.make(v: T) -> Box[T] = new(v)`, would build a `DI` holding a `String`. `t = Box; t.make(x)` is refused too, having the same type, as `new` is (§1); a member that names none of them (`name`, `===`, `def self.label -> String`) stays (#1955). A payload-free variant is another case: `Opt::None` holds no `T` and is an `Opt[A]` for every `A`.
- A type parameter is a name of types only: it has no value at run time (type arguments are not kept), so in an expression it is an error (`` `T` is a type parameter here, which has no value at run time ... ``), and it hides a constant of its name there as in a type, an ancestor's or an enclosing scope's (write that one in full, `Base::T`). A class passed as a value is a `Type[T]` argument (`def f[T](t: Type[T])`), #1110.
- Type arguments of methods are inferred at the call site, from the arguments in a fixed order (#1090): first those given for a class-value parameter (`t: Type[U]`), whose class fixes `U` as written, then the others in declaration order. A type parameter takes the type of the first argument that binds it, and a later one must fit it (`f[U](x: U, y: U)` called with a `B` and then an `A`, `B < A`, is refused; with the `A` first, accepted). To be explicit: `max_by[Person, Int](people) { |p| p.age }`; a procedure type is written in its parentheses, `method_ref[(Int) -> Int](:fact)` (after `[`, a `(` starts types only when `(` follows the `]`: `a[(1 + 2)]` stays an index).
- The implementation defaults to **monomorphization**: specialized code is generated for each unboxed type such as `Int`/`Float`, while reference types share code. The interpreter follows the same policy. (Planned: today generic code is compiled once, over tagged values.)

## 4. Union Types and Nil Safety

```crystal
def find(id: Int) -> User?
  users[id]?
end

user = find(1)
user.name              # error: User? has no method name
user.name if user      # OK: narrowed
user&.name             # String?
name = user&.name || "anon"
u = find(1) || raise NotFound    # raise has type Nothing, so u is User
```

- `nil` is the only value of type `Nil`, and is not a value of any other type.
- `T?` is sugar for `T | Nil`. Arbitrary unions such as `Int | String | Nil` can also be written.
- `&.` is for a receiver that may be nil: on one whose type cannot hold nil it is an error, "`&.` on a receiver that cannot be nil: write `.`" (#1553). A type parameter may stand for a type that holds nil, so `x&.m` on a `T` in a generic body is accepted. An `&.` checked more than once (in a block checked once per member of a union, or once per type) is refused only when every check finds its receiver cannot be nil.
- On a value of union type you can only call methods that are common to all member types (with compatible return types). Anything else requires narrowing first.
- Unions are normalized: `Int | Int` → `Int`, `Int | Object` → `Object`, `(Int | String) | Nil` → `Int | String | Nil`.

## 5. Type Inference

Inference is **bidirectional and local**. Since parameter types are known, inference is confined to a single method body; there is no whole-program inference.

- **Local variables**: the type of the first assignment. `x = 1` gives `Int`.
- **Return type**: declared, not inferred. A method without one is `-> Void`, as Swift's `func` without `->` returns `Void`: its body's last value is not used and it returns nil (`def report` that prints, `def test_pop`, a setter). `-> Nil` is strict, as any type: its body must give `Nil`. A method defined with `=` gives a value, so it declares its type (`def area -> Float = w * h`; `def area = w * h` is an error). `abstract def` and `extern def` declare it too. `return x` with a value in a `-> Void` method is an error, and an override returns the overridden method's type or a subtype of it (covariantly: `-> Int` may override `-> Object`), so a `def to_s` without `-> String` is an error. Since a signature says everything a caller needs, each file can be checked on its own (05-execution.md §2), and no method's type depends on another's body.
- **Empty literals**: `[]`, `{}` and `Set[]` follow the expected type if there is one; otherwise they carry a type variable such as `Array[?T]`, fixed by the later uses in the same method. Only uses of the values fix it (an assignment to a typed place, an argument, `push`): a pattern or type test narrows a value of a type not fixed yet only inside its branch (and `case`/`in` on it needs no `else` to be exhaustive), an `if` whose value is not used does not join its branches, and joining it with another type leaves it undecided (`x = xs[0] if c` is `?T?`, `xs[0] || "s"` is `?T | String`); calling a method other than `Object`'s on such a union is a use that decides `?T` as the rest.

```crystal
counts = words.reduce({}) { |h, w| h.put(w, h.fetch(w, 0) + 1) }   # {} is Hash[String, Int]
names: Array[String] = []          # from the expected type
xs = []                            # Array[?T] for now
xs = xs.push(1)                    # ... fixed here: xs is Array[Int]
```

- **Block parameters**: determined by the type of the `&block` they are passed to. In `[1, 2].map { |x| x * 2 }`, `x` is `Int`.
- **Type arguments of generic methods**: determined by unification from the argument and block types.
- **Numeric literals**: `1` is treated as a `Float` when the expected type is `Float` (and as an `Int32` when the expected type is `Int32`, once fixed-width integers exist). The defaults are `Int`/`Float`. Among overloads, those that fit with each literal at its default come first (`x + 1` is `Int#+(Int)`, `1.5 / 2` is `Float#/(Int)`; docs/01 §9).
- **Symbol literals**: a symbol literal given as an argument where an enum is expected is that enum's variant (01-syntax.md §5, #879): a conversion at the literal, as an integer literal's to a `Float`, which relates no `Symbol` to an enum (a `Symbol` value never is one).
- **Tuples and arrays**: an array literal follows the expected type (a tuple or an array). With none, elements whose types join into a union make a tuple, and elements with a common type an array: `[w, w.size]` is `[String, Int]`, `[1, 2]` is `Array[Int]`, and `[circle, rect]` is `Array[Shape]`. `return a, b` and the right-hand side of a multiple assignment follow the same rule. A tuple is also an array of its elements' join, so array methods apply to it; tuples of comparable elements compare element by element (`<`, `<=>`, `sort`, `max`), as arrays of one comparable element type do. A local variable assigned a tuple literal (`t = [1, "a"]`) is declared as that array and narrowed to the tuple: `t[0]` is an `Int`, and `t = t.push(2)` is allowed.

## 6. Flow Typing (Narrowing)

Conditional branches narrow the types of local variables.

```crystal
def describe(x: Int | String | Nil) -> String
  return "nothing" if x.nil?          # from here on, x: Int | String
  if x.is_a?(Int)
    "int #{x + 1}"                    # x: Int
  else
    "str #{x.upcase}"                 # x: String
  end
end

case v
in Int => n then n + 1
in String => s then s.size
end

while (line = io.gets?)             # line: String (inside the loop)
  puts line
end
```

Conditions that narrow: truthiness tests (`if x`), `x.nil?`, `x.is_a?(T)`, `x in Pattern` (in the true branch only), `case/in`, `case/when` (a class written by its own name narrows its arm and is taken from what the later arms and `else` see; a class value, `when k` with `k: Type[Animal]`, narrows its arm only, since `k` may be any subclass, and a union of class values (`Type[Dog] | Type[Int]`, `Type[Animal]?`) narrows its arm to what some member's class (or `nil`) holds; any other pattern narrows nothing), `==`/`!=` comparisons against `nil`, `true`/`false` (the equal side is a `Bool`) and data-less enum variants (the equal side is the variant, the other side is not), combinations with `&&`/`||`/`!`/`and`/`or`/`not`, early exits via `return`/`raise`/`next`/`break`, and assignment.

A test narrows only to what holds when it passes. A number pattern matches equal numbers of the other number classes (`in 1` on an `Int | Float` leaves both), and a comparison with `nil`, `true`/`false` or a variant narrows only values of types that cannot be subclassed (the built-in value classes, `data` types, enums and their variants, and unions of these) whose `==` and `!=` are the built-in ones: a class or a module may have a subclass, in a file compiled on its own, that defines its own `==`, so `x == nil` does not narrow a `Foo?` (`x.nil?` and `if x` do). On the false side of a truthiness test, a value of a type parameter `T` stays a `T`: `T` may be `Bool` or `Int?`, so the value may be `false` or `nil` of it (unless a bound of `T` holds neither, as `T <: Int`). Likewise a module that `Nil` and `Bool` include (`Shareable`, as `Object`) may hold `nil` or `false`: whether a type may is decided by subtyping, not by its name. A generic class in a pattern or `when` without arguments (`in Box`, `when Box`) takes them from the value's type; where that does not give them, an `Object` is narrowed only to a class that admits no wrong value with `Object` arguments (the built-in collections, `data` types holding their parameters covariantly, classes whose parameters are covariant with bounds `Object` meets, as `is_a?` allows, §7), and otherwise stays an `Object`. The built-in value classes (`Int`, `String`, `Array`, ...) have no subclasses.

What gets narrowed: **local variables, immutable fields (`@x`), and `data` fields** (when read as `@name` in the `data` body; reader calls such as `p.name` are method calls). `var` fields and the results of arbitrary method calls (`user.name`) are not narrowed, because they may change in between; assign them to a local variable first. Since the default design has no mutable fields, most Ruby idioms such as `@x && @x.foo` work as is.

Closures capture locals by reference, so a closure that may run later (a lambda, a block given to a method that may keep it, 01-syntax.md §9) limits narrowing: a local it assigns is not narrowed from the point it is made (any call may run it, implicit ones such as `to_s` in an interpolation included; inside a loop or a body a `rescue` retries, from its start), and inside it a local that may change before it runs (assigned in two places, in a `while` loop, a parameter assigned, or rebound by a bang method) is not narrowed by tests outside it. A block that is only yielded to, as an iterator's, runs during the call and keeps both: `found = x` in an `each` block, then `if found`, narrows `found`. Code that may run again (a loop's body, a block, a lambda) is scanned before it is checked, when the methods its blocks are given to are not known yet: there any block counts as one that may run later, so a local assigned in a block inside a loop is not narrowed in the loop's body (`last = v` in an `each` block in a `while`, then `if last`, does not narrow `last`; assign the block's result instead). A local first assigned inside a closure is the closure's own, even if the body assigns the same name later, and is narrowed as any other. At the REPL's top level, which later inputs add to, a lambda narrows no outer local. A closure that may run later (a lambda, a block given to a method that may keep it, a task's block, a shareable procedure) reads an immutable field as its declared type, not as narrowed where it is made. (Since a field is no longer assigned once the object may have left `initialize`, 01-syntax.md §3, this is stricter than it needs to be for a closure made after the field's last assignment; relaxing it is its own change, quarz#1525.) Assign the field to a local first (`a = @a`, then `if a` and `-> { a + 1 }`). A block that is only yielded to keeps the field's narrowing. So does any closure in a `data` type without an `initialize` of its own: its generated constructor assigns every field before any of its code runs, and nothing subclasses it.

## 7. Casts

```crystal
n = obj.as(Int)         # TypeError on failure
n = obj.as?(Int)        # Int?
f = n.to_f              # a conversion method (not a cast)
```

Downcasts are checked at run time (`as`, `as?` and `is_a?`), together with the elements of built-in collections and tuples (`obj.as(Array[String])` checks every element; an empty array passes). Other type arguments cannot be checked at run time: `obj.as(Box[Int])` is an error unless `obj` may only be a `Box` that is already a `Box[Int]` (`Box[Int]?`), and so are `is_a?` and a `rescue` class (`rescue MyErr[Int] => e`: a generic exception class is rescued through a non-generic superclass, `rescue AppError => e`); an `Object` argument for a covariant parameter whose bound admits `Object` needs no check (`obj.is_a?(Box[Object])` with `Box[out T]`: every `Box` is one). A class value is checked for its class: `k.as(Type[Model])` takes a class that is `Model` or a subclass of it, for a `Model` without type parameters (`Type[Box[Int]]` is an error, §1). Unsafe reinterpreting casts exist only in the FFI layer (`Pointer#cast`). A test of a module an `extension` with bounds brings (`extension Box[T <: Int]; include Num`; outside the prelude such an include is not supported yet, #1899) is refused wherever the value may be of a class whose answer depends on its type arguments, which the run time does not see: it answers by the class alone (`Box` is a `Num`, a `D[T] < C[T]` whose `C[T <: Int]` brings it is not); the static type's arguments fix them (`x: Box[Int]`, `SI < Box[Int]` are answered); a value of `Object`, of a superclass or of a module type may be of any class that gets the module that way, so its test is refused; and so is a test that holds statically when the run time would answer otherwise (`x: D[Int]`). The same holds for the tests the run time does without being written: a call on a union, `!` on a union, a block checked once per type. A test in a library (or std, the prelude) that a program using it makes unanswerable, by a class or an extension, is reported at that declaration; in the REPL, a later input that does so is refused (#515). A test against a type parameter's class value (`x.is_a?(k)`, `when k`, with `k: Type[T]`) is refused where `T` may be such a module: every module `T`'s bounds admit is tested as above, so an unbounded `T` (which may be `Comparable`, which the prelude's conditional extensions bring) is refused; bound `T` by a class, or test against a type written out (#598).

Generic code that holds a class as a value casts with it: `t.cast?(v)` and `t.cast(v)` (`Type[T]#cast?(value: Object) -> T?` and `#cast(value: Object) -> T`, #944) give `v` as a `T` when its class is the class `t` holds or below it (or includes it), else nil, or the `TypeError` that `as` raises (`cannot cast Int to Settings`). This is where `v.as(T)` is refused, a type parameter being erased at run time, and `v.is_a?(t)` narrows nothing. It is sound because `Type` is covariant (§1): a `Type[T]` holds a class `C` that is a `T`, checked when the class value got its type (`t: Type[Shareable] = Prefs` holds `Prefs`, whose values are Shareable), so a value of `C`, or of a subclass of it (one with type parameters of its own too: a `D[X] < C` is a `C`), is a `T`. A class value carries no type arguments, so a `C` with type parameters (a generic class, module or `data` type, a variant of a generic enum, `Type` itself) raises `ArgumentError`: `Box[Int].cast?(Box.new("a"))` would otherwise pass. So does a module, for now: an approximation that refuses more than the run-time test rule above does (it refuses `Shareable`, whose test by class an `Array` of anything would pass, and a module an extension with bounds brings, but also a plain module the test would decide). #945 makes it exact, by that rule. A `Type[Box]` holding a non-generic subclass of `Box` would pass the guard of a generic class: `cast` and `cast?` on a `Type[Box]` are refused at compile time instead (§3, #1925). The `Type[T]` a `def_method` block captures works the same (docs/14 §5): a library that keeps values of a caller's class in an untyped store reads them back typed.

## 8. Method Resolution and Overloading

- Calls are resolved by the static type of the receiver. The candidates are the methods of that class, its superclasses, the modules it includes, and the `extension`s in effect in the scope.
- The ancestors are ordered as in Ruby: a class, then the modules it includes (the last included first, each followed by the modules it brings), then its superclass's ancestors. Including a module that is already there, through a module included before or through the superclass chain, does nothing, so the module stays below what included it first: when `class Base; include M; end` and `class Child < Base; include N; end` with `module N; include M; end`, Child's ancestors are `Child, N, Base, M, Object`, so a method of Base overrides M's for Child too. A generic module is included with one set of type arguments: including it again with others, where the superclass chain or another include already has it, is an error (with A including `Comparable[A]`, `class B < A; include Comparable[B]; end` is refused: one `<=>` would serve both at run time). B overrides the inherited `<=>(other: A)` instead.
- When a method name is overloaded, the most specific overload is chosen by the number of arguments, keywords and types. Ambiguity is an error. (Currently the first declared overload that matches is chosen, and ambiguity is not reported.)
- Methods that may be overridden in a subclass become virtual calls (vtable). Because the class hierarchy is fixed for the whole program, methods without overrides are replaced by static calls at link time (class hierarchy analysis).
- Calls on a receiver of module type are interface calls (a per-class module implementation table).
- There is no `respond_to?` (#948): a call of it is the undefined-method error, with a hint to test the type instead (`x.is_a?(T)`, a pattern, a module the class includes) or, in compile-time code, `Type#method?`; a class may define a method of the name, an ordinary one. `send`/`public_send`/`method`/`define_method`/`method_missing`/`instance_variable_get` do not exist.

## 9. Shareable

`Shareable` is a marker module denoting "a type whose values can safely be passed to another task". The compiler derives it for `data` and `enum` types from their fields; a class or module declares it with `include Shareable`, and the compiler holds it, and every class that inherits or includes it, to the rules. The details are in [03-data-model.md](03-data-model.md) §5; from the type system's point of view it is used as follows.

```crystal
class Channel[T <: Shareable]
class Atom[T <: Shareable]
def self.spawn[T <: Shareable](&block: () -> T) -> Task[T]   # the variables captured by the block must be Shareable too
```

A type parameter is Shareable when one of its bounds makes every type it admits Shareable: `Shareable` itself, a class or module that includes it (`U <: Int`, `U <: Sendable` for a module `Sendable` including `Shareable`), a Shareable `data` type or enum (nothing extends them), or another parameter that is. A class that is Shareable without including `Shareable` does not: a subclass of it may add a `var` field.

`include Shareable` is a promise that the subtypes keep: a value of a Shareable type is Shareable whatever its class. So whether a type is Shareable is decided where it is defined, from its own declaration and its ancestors', without looking at the rest of the program (which separate compilation needs).

A procedure type is not Shareable: a block reads and assigns the variables of the code around it, which another task must not. `shareable (A) -> R` is the type of one that is. A block or lambda written where such a type is expected (a block parameter `&job: shareable (Int) -> Void`, an argument, an annotated variable) captures by value, as a `Task.spawn` block does: the variables it reads are copied when it is made, their values must be Shareable (and so must `self`, if it uses it), and it cannot assign them; a block there cannot `return` or `break` either (01-syntax.md §9): it may run in another task or after its method has returned. Any task may then call it, at once with others: a worker pool or a server loop can take one and run it in tasks of its own. A block with a receiver (`shareable Foo.() -> R`) does not capture its `self`: that is the receiver given at each call, so calls on it, implicit or through `self`, are fine whatever `Foo` is; a call that falls through to the enclosing `self` (a method the receiver lacks, [01-syntax.md](01-syntax.md) §9) captures that one, which must then be Shareable.

```crystal
def each_in_tasks(n: Int, &job: shareable (Int) -> Void) -> Void
  Task.scope { |s| n.times { |i| s.spawn { job.call(i) } } }
end
label = "item"
each_in_tasks(3) { |i| puts "#{label} #{i}" }    # copies `label`
log: shareable (String) -> Void = ->(s: String) { STDERR.puts(s) }
```

A shareable procedure is a procedure (`shareable (A) -> R` is a subtype of `(A) -> R`); a procedure is not a shareable one, so `f: shareable () -> Int = g` with `g = ->() { 1 }` is an error: annotate where the lambda is written.

## 10. Alternatives Not Adopted

- **Structural typing (Go interfaces, TypeScript)**: attractive because it is close to duck typing, but in Ruby what we expect is not merely "has `each`" but "what `each` means". We chose nominal modules plus retroactive conformance via `extension`, which gives the same flexibility while making the intent to conform explicit.
- **A dynamic type `Dynamic`**: considered for prototyping convenience, but having even one requires run-time method tables for every class and hinders optimization in both the interpreter and the AOT compiler. Prototyping convenience will instead come from stronger inference.
- **Whole-program inference**: lets you omit parameter types, but sacrifices compile time and the quality of error messages. "Write types at method boundaries" is Quarz's trade-off.
- **A Shareable bound on a type not decided yet**: where a Shareable is required, a type still undecided (`a = []`, `Channel.new`) could take an upper bound `?v <: Shareable`, checked where the variable is decided, instead of being an error ([03-data-model.md](03-data-model.md)). Kept for later: it needs bounds in inference and their propagation through structure, and existing code already writes the type arguments (`Channel[Int].new`).
