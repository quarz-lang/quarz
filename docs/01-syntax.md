# Syntax

The syntax of Quarz is based on Ruby, with only the minimal changes needed to "define statically" and "default to immutable". This document focuses on the differences from Ruby. Everything that is the same as Ruby (operator precedence, string literals, heredocs, `%w[]`, the `if` modifier, `unless`/`until`, `begin/rescue/ensure`, the ternary operator, `&.`, and so on) follows the Ruby 3.x specification in principle.

## 1. Lexical structure

- Source files are UTF-8. The extension is `.qz`.
- Comments are `#` only (`=begin`/`=end` are dropped).
- Global variables starting with `$` and class variables starting with `@@` **do not exist** (to remove shared mutable state from the language; the replacement is `Atom` in [04-concurrency.md](04-concurrency.md)).
- Numeric literals: `42`, `1_000_000`, `0xff`, `0b1010`, `0o755`, `3.14`, `1e-9`. The `r`/`i` suffixes are dropped.
- Symbols `:foo`, `:"with space"`, `%i[a b]` are interned at compile time.
- Regexp literals `/.../` and `%r{...}` are compiled at compile time and become `Regexp` constants.
- String-like literals are `"..."`, `'...'`, `%q()`, `%Q()`, `%()`, `%w[]`, `%i[]` and heredocs (`<<~EOS`, `<<-EOS`, `<<EOS`, `<<~'EOS'`). Ruby's `?a` character literal, `%W`/`%I` (interpolating arrays), `%s`, `%x` and backquotes are dropped.
- Lexing stops at a line consisting only of `__END__`; the rest is ignored (reading it as `DATA`, an `IO`, is planned).

### Contextual keywords

The following words are treated as keywords **only in declaration positions**; elsewhere they are ordinary identifiers (`type = "json"` and `data = fetch` are valid).

| Word | Context in which it is recognized |
|---|---|
| `data` | At the start of a line, followed by `data ConstantName =` or `data ConstantName(` |
| `enum` | At the start of a line, followed by `enum ConstantName` |
| `variant` | In the body of an `enum`, followed by `variant ConstantName` |
| `var` | Followed by `var @name` / `var @name:` |
| `abstract` | `abstract class` / `abstract def` |
| `override` | `override def`, after the visibility (`private override def`), with the other modifiers (§3) |
| `extension` | At the start of a line, followed by `extension Type` |
| `using` | At the start of a line, followed by `using Constant` |
| `type` | At the start of a line, followed by `type Constant =` |
| `extern` | At the start of a line, followed by `extern def` / `extern "C"` (FFI is planned, §14) |
| `for` | `for variable in` (a comprehension, §11) |
| `static` | `static def` (a method callable at compile time) and `static(call)` (a value computed at compile time), [14-metaprogramming.md](14-metaprogramming.md) |

Of Ruby's reserved words, `defined?`, `undef`, `redo`, `BEGIN`, `END`, and `__ENCODING__` are dropped (`for` returns as a contextual keyword with a different meaning, §11). The others (`alias`, `retry`, `yield`, `super`, `self`, etc.) are kept; `and`, `or` and `not` stay reserved but are no operators (#1073): `a and b` is an error that names `&&` (`||`, `!`), whose precedence differs (`x = a or b` was `(x = a) or b`, `not a == b` was `!(a == b)`). They are still names after a `.`, as symbols and as labels (`x.not`, `:and`, `or:`).

## 2. Program structure

- One file = one compilation unit (module). `require "name"` loads a standard library module (`std/name.qz`, embedded in the interpreter) and `require_relative "path"` loads a file relative to the requiring one (`.qz` is appended when there is no extension). Both are resolved **at compile time**: the dependency graph is determined statically, each file is loaded once, and a circular `require` is an error. A standard library module that the program names (`JSON`, `TCPSocket`) is loaded without `require` too, unless the program declares one of its names itself. A **cog**, a package fetched from a git repository, is loaded whole from the manifest that names it, without `require`, and its declarations appear under its own module ([10-cogs.md](10-cogs.md)).
- Statements may appear at the top level. `quarz run hello.qz` runs a one-line script `puts "Hello"`. The top-level statements of a required file run once, before those of the file that requires it (dependencies first, in depth-first order).
- Classes, modules, data types, enums, constants and type aliases declared in a required file are visible everywhere; `using`s stay private to their file.
- A top-level `def` becomes a function (it does not become a private method of `Object` as in Ruby), visible in every file of its cog, or, in a script, in the file and the files that require it, directly or not (not in a file it requires); another cog's are not visible unless declared `public def`: a library cog's public functions are called `Key.f(args)` by the cogs that depend on it, `Key` the constant their manifest names the cog by, and `cog.f(args)` inside it, as functions (a static call; docs/10 §6). `private def` is the default spelled out; `protected` does not apply to a function, and `public` in an application or a script has no effect but to document. The top-level `def`s of one name a file sees are one set of overloads, wherever they are written (declarations are hoisted): two of the same signature are an error naming both files. A function has no `self`, wherever it is called from (a class's method, a block, a task or another file): in its body, its parameters' defaults and the blocks and lambdas in it, `super`, and (but in a block with a receiver, whose `self` is the receiver) `self`, a field (`@x`, `@x = v`) and an implicit call of a method of an object (`inspect`, `to_s`, `hash`, `instance_exec`, ...) are errors that say what to write instead ("a function has no `self`: `inspect` is a method of an object, not a function; call it on one (`x.inspect`)"): a value it needs is an argument, and state is kept in an object of a class, whose methods have one. An implicit call in a function finds functions only (below). A file's top-level statements, and the REPL's inputs, have a `self`, the file's top-level object (`main`). A function is not a method of that object, in its own file either: the top-level object answers `Object`'s methods only (at the top level, `self.helper` is an error and `self.inspect` is `Object#inspect` even beside a `def inspect`), and a `def` overrides nothing. A `def` of an `Object` method's name and signature (or an active `extension Object`'s) is thus reached as `::inspect` only (in a function, also as `inspect`), and gets a warning saying so.
- `Kernel`'s built-in functions (`puts`, `p`, `loop`, `rand`, ..., docs/06 §1) are functions too: `Object` does not include `Kernel`, so no object has them as methods (`1.puts` is an error), and no class or extension may include or extend it. A call of one is resolved where it is written and takes no `self`, so a method of the same name and signature in a subclass does not take over a superclass's call of it; a class's method of a built-in's name is a method of its own, of any signature, and `super` in it does not reach the built-in (call `Kernel.puts`). A function is written three ways:
  - `name(args)`, on the implicit receiver, in one order wherever it is written, a file's top level included: a method of `self` (its own, inherited or from an included module: inside a class with its own `puts`, `puts` is that method; at the top level, `Object`'s; in a function, which has no `self`, none), then the top-level `def`s the file sees, then `Kernel`'s built-in functions, which are not methods of `self`, then the functions the `extension Kernel`s active at the call give (below). These are one set of overloads, the first of each signature kept: a method of `self` hides a `def` or a built-in of its signature, and a `def` a built-in of its. So a cog's `def puts(s: String)` is the `puts` of a string in its every file, at the top level and in classes alike, unless the class has a `puts(String)` of its own (a class's `puts(n: Int)` leaves `puts "a"` to the cog's `def`, and `puts 1.5` to the built-in); `Kernel.puts` is the built-in. Like a built-in, a `def` found so is chosen where the call is written: a subclass's own `puts` does not take over a superclass's call of the cog's.
  - `::name(args)`, as in Crystal: a function where a method of `self` hides it, found as an implicit call at the file's top level finds it, wherever it is written: the top-level `def`s of the name the file sees (its cog's), then the built-in `Kernel` function's other overloads (a `def` of the same signature hides the built-in's), then those of the active `extension Kernel`s. So in a cog that defines its own `def puts(s: String)`, `::puts("a")` is that `def` and `::puts(2)` the built-in. A capitalized function is written so too, `::Integer("3")`, with `(` right after the name (`::Integer` alone is the constant).
  - `Kernel.name(args)`: always the built-in function, wherever it is written, also in a cog's own `def puts` that calls the built-in (where `puts` and `::puts` are the cog's). So an `extension Kernel` cannot declare a module method of a built-in function's name (`def self.puts`): an error at the declaration. Nor can it declare an instance method: `Kernel` holds functions, which no object inherits. Its module methods (`def self.shout`) are functions it gives where it is active (§7's rule of where an extension is): called `Kernel.shout`, and bare, `shout` and `::shout`, after the other functions (a standard library module's, `Decimal(text)`, with the built-ins: hidden by a method of `self` or a function of the program of its signature, its other overloads beside them, never ambiguous with them, #936), taking no `self` of the caller (in its body, `self` is the `Kernel` module, as in `Kernel.shout`), so a shareable block with parameters calls it without capturing anything (#885). A function of the program (a top-level `def` the call sees) of the same name beside an active extension's is an ambiguity at the bare call or `::name`, naming both (write `Kernel.shout` for the extension's, or rename one); two active extensions' are overloads, ambiguous with the same parameters as any two extensions' methods are. A `private def self.helper` is one too, called bare and as `::helper` where its extension is active but not as `Kernel.helper` (a helper a library's blocks call without a receiver). A quoted call of one carries the extension (`Meta::MethodRef#extension`).

  Nothing else is a function: a class's or module's methods and `Object`'s (`::inspect` is a `def inspect` the file sees, or an error), and `::name` naming none is an error. A method name followed by `::bar` (`puts ::bar`) passes the call `::bar` to it, as `puts ::Bar` passes the constant; after a local variable (`y ::bar`) or without the space (`x::bar`) it is a method call on it, as in Ruby.
- Declarations (`class`/`module`/`data`/`enum`/`def`/`type`/constants) are **hoisted**. They can be referenced from lines before their definition within the file, and mutual recursion can be written.
- Program arguments are `ARGV`, environment variables are `ENV`, and the standard streams are the constants `STDIN`/`STDOUT`/`STDERR`.

```crystal
# hello.qz
require "json"

def greet(name: String) -> String
  "Hello, #{name}!"
end

puts greet(ARGV.first? || "world")
```

## 3. Classes

```crystal
class Account
  @id: Int                 # immutable field; can only be assigned in initialize
  @owner: String
  var @balance: Int = 0    # mutable field; this class is no longer Shareable

  attr_reader :id, :owner, :balance

  def initialize(id: Int, owner: String)
    @id = id
    @owner = owner
  end

  def deposit(amount: Int) -> Void
    raise ArgumentError, "amount must be positive" unless amount > 0
    @balance += amount
  end

  override def to_s -> String = "#{owner}: #{balance}"
end

acct = Account.new(1, "alice")
acct.deposit(100)
puts acct          # => alice: 100
```

Differences from Ruby:

- **Fields must be declared.** They are declared with `@name: Type` (or `var @name: Type`), and the object layout is fixed at compile time. Assigning to an undeclared instance variable is a compile error. They are declared in a class's body, or by an `@` parameter of `initialize` (below); a `data` type's and an enum variant's are those of its header, and a module, an enum (whose variants are constructed from their headers alone) and a file's top level declare none.
- **Fields are immutable by default.** They must be assigned inside `initialize` (definite assignment analysis), where they may be reassigned, though not from a closure that may run after it (a lambda, a block a method may keep, §9). With an initializer (`@tags: Array[String] = []`) the assignment can be omitted.
- **A field is never seen before it is assigned.** A field whose type does not admit `nil` and that has no initializer (`var` or not) must be assigned on every path through `initialize`, and the object may not be used until all such fields are: no `self`, no read of a field not yet assigned, no call on the implicit receiver but to `Kernel`'s built-in functions (`puts`, `p`, `print`, ..., also written `::puts`) and to functions (top-level `def`s, which have no `self`, §2), and no block that does one of these. A method of the class or of a module it includes and an `Object` method (`inspect`, `hash`, `class`, `nil?`) receive the object, so calling one counts as a use. `raise`, and a method call whose result type is `Nothing` (`exit`, `abort`), ends a path; a `return` must come after the assignments. A subclass assigns its own such fields *before* calling `super` (so a method the superclass's `initialize` calls, and the subclass overrides, sees them), and `super` assigns the inherited ones (so what was narrowed of those before `super` is not after it). A class with such a field of its own must define `initialize`. Field initializers run first, in declaration order, and may read the fields declared before them but not use the object otherwise. Hence a field always holds a value of its declared type (`@x: Float` is a `Float`, never `nil`), which compiled code relies on.
- **Mutable fields are declared with `var`.** A class with a `var` field, or with a field of a non-Shareable type, is not Shareable ([03-data-model.md](03-data-model.md)).
- **A method is defined once.** Two definitions of one name with the same parameters (kinds and types, the names of keyword-only ones, the method's own type parameters renamed) and block in a class, module or extension are an error, whatever their result types, whether two `def`s, a `def` beside the method an `attr_*` makes, or two `alias`es; other parameters make an overload (§9).
- **Which `initialize` `new` takes.** A class with fields of its own to assign (without a default, of a type that does not admit `nil`; every field of a `data` type or a variant) is made only by its own `initialize` overloads, or the generated one: one from a superclass is not a constructor there, since it could not assign them (as Swift's designated initializers are not inherited once stored properties without defaults are added). A class without such fields inherits its superclass's, unless a class between them has such fields. An `initialize` from a module makes only a class with no fields to assign at all, its own or inherited. Where `new` in a class method the subclass inherits (or `Self.new` in an instance method, §9) builds a subclass, the subclass is built with the first of these overloads, in the order declared, that takes what that `new` passes, at compile time (in a `static` statement's run, [14-metaprogramming.md](14-metaprogramming.md)) as at run time. Whether an overload takes them is asked under the extensions active where that overload is declared (§7: the `using`s before it in its class body and file, its group's top-level extensions), and for one a `static` statement generates (`def_initialize`, [14-metaprogramming.md](14-metaprogramming.md) §5) where its block is written, where its parameter types are resolved: so one `new` builds a subclass with one overload, wherever the `new` is written and whatever is active there. An `initialize`'s visibility does not change which `initialize` `new` takes, nor who may call `new`: a `private` or `protected` `initialize` (or one `def_initialize` generates with `visibility:`, [14-metaprogramming.md](14-metaprogramming.md) §5) is a constructor as a public one is. A field of a type parameter's type counts as one to assign, whatever the parameter's bounds (`T?` admits `nil`): a class with such a field of its own must define `initialize` (`class G[T]; @v: T; end` is an error, `T` may be `Int`). `initialize` runs only from `new` and from `super` in an `initialize`: calling it otherwise, on any receiver (`c.initialize(5)`, `initialize(5)` from a method of the class or from `initialize` itself, `&:initialize`, `c.:initialize`), is an error, as is aliasing it, to or from. A made object's immutable fields are thus never written again, and a superclass's `initialize` cannot re-enter a subclass's. Likewise `deinitialize` is run by the runtime when the object is released ([03-data-model.md](03-data-model.md) §4), and otherwise only by `super` directly in a subclass's `deinitialize` (not in a block or lambda, which may run it again or after the release): calling it (`obj.deinitialize`, `deinitialize` on the implicit receiver, `&:deinitialize`, `obj.:deinitialize`, `method_ref(:deinitialize)`) or aliasing it is an error ("`deinitialize` runs when the object is released; it cannot be called"), so it runs once per object, as Swift's `deinit`; a class method of that name is an ordinary one. In both, `super` runs the parent's once per path: a second on a path (two in sequence, one in a loop, one again in a `rescue` or `ensure`, or a `retry` back to a `begin` body or a `rescue` clause that called one) is an error ("`super` runs the parent's `initialize` once: it is already called on this path"), one in each branch of an `if` is fine, as Swift refuses a second `super.init`. Neither is a field name: a field (a class's, with or without a reader, a `data` type's or a variant's, or `def_field`'s) named `initialize` or `deinitialize` is an error at its declaration, its reader being that method.
- **Classes cannot be reopened.** Defining a class with the same name twice is an error (so is a module's, §6). Adding methods to an existing class is done with `extension` (§7).
- **Class bodies contain only declarations.** Field declarations, method definitions, `include`, `attr_*`, constants, nested types and visibility specifiers (`private`/`protected`/`public`) are allowed. Arbitrary expressions are not. The one statement allowed is a call, on the class being declared, of a `static def` class method of a dependency (`has_many Comment`), which runs at compile time ([14-metaprogramming.md](14-metaprogramming.md) §2).
- **How a bare name is found** (#1105). A bare constant or type name (`Help`, `X`) is looked up from the code's class or module outwards: at each enclosing level its own members, then those it inherits (its superclass chain and included modules, in the method resolution order), then, at a library cog's root, the cogs its manifest names; last the top level and the standard library (inside a library, without the application's names). A type parameter in scope comes first in a type position. Where a name is found through an ancestor and, later in this walk, as an enclosing class's or module's own member (or a cog name), and the two are different things, it is an error naming both (`` `Help` names two things here: `M::Help`, a member of the enclosing module `M`, and `Base::Help`, inherited from `Base`; write the one you mean in full ``): what is written nearest and what is inherited would disagree (Ruby takes the first, Crystal the second). A class's own members, two ancestors (their order decides), the same thing found both ways, and the top level are never ambiguous; `::X` starts at the top level, `A::B` looks `B` up in `A` and its ancestors, and an extension's code sees its enclosing module's names, not those its target inherits.
- **Visibility is checked statically, as in Ruby.** A `private` method is called only on `self` (implicitly or as `self.`); a `protected` one also on another receiver, but only from code whose `self` is an instance of the class or module that defines it, or of a descendant (`def richer?(o: Account) -> Bool = balance > o.balance`). A class method's `self` is a class, so it cannot call an instance's protected method. A method reference (`obj.:name`) follows the same rule as a call (#582), and `&:name` calls only public methods. `private`/`protected`/`public` apply to the methods after them, to the one they prefix (`private def f`), or to the ones they name (`protected :f`).
- **The standard library keeps its `__` methods.** A method whose name starts with `__` and that is declared in the prelude or a standard library module is the library's own: a program or a cog may not call it (with a receiver or without, or through `super`) nor refer to it (`obj.:__name`, `&:__name`, `method_ref`, `class_method_ref`), whatever its visibility (#1224). What decides is where the method is declared, not its name: a program's or a cog's own `__` methods are theirs, called and defined as any other.
- `attr_reader`/`attr_writer`/`attr_accessor` are built-in declarations that generate accessor methods for declared fields (`attr_writer`/`attr_accessor` can only be used on `var` fields).
- Prefixing an `initialize` parameter with `@` assigns the field, and declares it when nothing else does (as Crystal does, #513). Only a method's parameter can be `@x`: a block's or a lambda's cannot (`|@x|` is an error; write `|x| @x = x`).
  - **Declaring.** An `@x: T` parameter of an `initialize` declares an immutable field `@x: T` when neither the class body, a superclass, nor an earlier parameter declares `@x`; `var @x: T` declares a mutable one. The type may come from a literal default, as for any parameter (`@n = 3`), but `@x: Int = 0` is the parameter's default, not a field initializer: another `initialize` must still assign `@x`. Without a type, or with one that uses `initialize`'s own type parameters, a parameter declaring a field is an error.
  - **Assigning a declared field.** Where `@x` is declared (in the body, inherited, or by an earlier parameter), the parameter assigns it: its type, if written, must be one the field holds (a subtype), and it may be omitted (`def initialize(@x)`), the field's type then being the parameter's. `var @x` on an immutable field is an error; on a `var` field it says again what is declared.
  - **Several `initialize`s.** The first `@x` parameter in text order declares the field, with its type; a later one must take a subtype of it (to give the field a wider type, declare it in the body), and an `initialize` without the parameter assigns `@x` in its body (definite assignment, above).
  - **Order and inheritance.** The parameter-declared fields come after the body's, in order of appearance (the `initialize`s in text order, parameters in order). A parameter naming a field a superclass declares assigns the inherited field; one naming no declared field declares a new field of the subclass. `data` types and enum variants are unchanged (their fields are their header), and an `initialize` a `static` statement generates declares none (`def_initialize`'s block takes no `@` parameter).
  - **Which form.** Declare a field in the body when it has an initializer or the class has several `initialize`s, so that the layout is read in one place; the parameter form suits a class with one `initialize` that takes each field.

```crystal
class Account
  var @balance: Int = 0

  def initialize(@id: Int, @owner: String); end   # declares @id and @owner
end

class Point
  @x: Int
  @y: Int
  def initialize(@x, @y); end                     # declared: the parameters take their types
  def initialize(@x)
    @y = 0
  end
end
```

### Inheritance and abstract classes

```crystal
abstract class Shape
  abstract def area -> Float

  def describe -> String = "#{self.class.name} with area #{area}"
end

class Circle < Shape
  @radius: Float
  def initialize(@radius: Float); end

  def area -> Float = Math::PI * @radius ** 2
end
```

- Single inheritance. An `abstract class` cannot be instantiated and an `abstract def` has no body.
- A method with the name of a parent's method overrides it, whether or not it says so with `override` (next paragraph). It overrides each ancestor method whose parameters it accepts (the same kinds, each of a type at least as wide, and any it adds optional), and then must return a subtype of that method's result, keep each default it has (it may add defaults; a default's value is its own), take a block of its block's type or wider (optional if that one is; a block type with other keywords is another signature, so its method is an overload, not an override), and keep the names of the parameters callers may pass by keyword (those before `*`): parameters contravariant, result covariant, block compatible (`def f(x: Object) -> String` cannot override `def f(x: Int) -> Int`), and its own type parameters taking what that method's do (each bound at least as wide, a lower bound at most as narrow: `def f[T <: Shape](x: T)` cannot override `def f[T](x: T)`); so must an extension's method the runtime runs in place of a module's, and a class method implementing or overriding an extended module's method. Where the overridden method's signature says `Self` (its result, a block's parameters or result), the override says `Self` there too, `Self` being compared as itself on both sides: `def twice -> C` cannot override `def twice -> Self`, since a subclass `D` inheriting it would get a `C` where its type says `D` (write `-> Self`, and build one with `Self.new`, §9). A class no class can inherit from, a `data` type, an enum variant or a built-in value class, is its own `Self` and may write its name; an enum is not one (its variants inherit from it). Methods `def_method` generates alike (their signature names the class, so they cannot override a method that says `Self`). The pairing is one rule, the same for the checker and the runtime (#536): a method replaces an ancestor's of the same name and side when it takes the ancestor's positional parameters (the ancestor's class arguments substituted) each at least as wide, any it adds optional or a rest, a block exactly when the ancestor has one and at least as wide, and every keyword call the ancestor takes, shared keywords at least as wide; or when it has the same signature as the runtime sees it (a method's own type parameter matching any); a module's method replaces a later ancestor's in a class including the module (its superclass's or an earlier-included module's), and an abstract one of such a module is replaced by what implements it later; the result type is not part of the pairing, it is checked after, as above. A class value carries no type arguments at run time, so a pair holds for every instantiation of a generic class or for none: an include (the class's own, or an extension's) whose method would replace another, or be replaced, only for some of the type arguments the class and the extension's bound admit is an error at that include, naming both methods and an instantiation for which it replaces and, when one is found, one for which it does not (`module G[U]; def m(x: U)` included as `G[T]` in `class Box[T] < EA` with `EA#m(x: Int)`, which it replaces for `Box[Int]` and not for `Box[Nil]`; #602). So is a generic class's own method that would replace a method a superclass brings (the superclass's own, or a module's it includes) only for some of the class's type arguments, at the method (`Sub[T] < Base[T]` with `def m(x: Int)` beside `Base[T]#m(x: T)`; #990). Give one of them another name, or parameters that do not depend on the class's type parameters.
- A method that replaces an inherited method says so: `override def to_s -> String`, `private override def f` (the visibility first), `override def self.name`, `override def ==(other: Object) -> Bool`. An `override` on a method that replaces none is an error, naming each inherited method of its name and what keeps the method from taking its calls; so is one on `initialize`, which is no override of an inherited one (docs/14 §5), on a function, or on an extension's own method (§7). The word changes nothing at run time: which method replaces which is the rule above, and `override` only tells the reader, and the checker, that an override is meant. It is required on every method that replaces a method with a body (a native one too), from its own class's superclasses or the modules it or they include, on the instance and the class side (a class method replacing the class object's `Type#name` too), operators, `deinitialize` and a re-abstraction (`abstract override def`, §6) included, as Kotlin, Swift and C# require for a superclass's method (Ruby and Crystal have no marker): a method that is an overload where an override was meant, or an override where a new method was meant, is an error at its `def` ("`B#to_s` replaces `Object#to_s`, which has a body: write `override def`"). Implementing only abstract declarations (a module's requirement, an `abstract def`) needs no `override`, and may say it; nor does a class's method that a module's default comes after only through an extension's `include` (its author could not know), `initialize`, or a `data` type's constructor, `with` and `to_h`. An accessor (`attr_reader`, `attr_writer`, `attr_accessor`, a `data` field, `def_field`'s) may not replace an inherited method with a body (`Object#hash` and `#to_s` included): it is an error at its declaration, and the method is written instead (`override def label -> String = @text`, the field under another name); an accessor implementing an abstract declaration (`abstract def name` met by `attr_reader :name`) is the ordinary way. `def_method` and `def_class_method` say it with `override: true` (docs/14 §5). A program's method that replaces a standard library `__` method is refused, with `override` or without (#1224, #1245).
- `nil?` and `is_a?` cannot be defined (in a class, a module or an extension, as an instance or a class method, by an `alias`, a `static` statement's `def_method` or `def_class_method`, or as a data field or `attr_reader`'s reader): the checker narrows types by them (`x.nil?`, `x.is_a?(T)`), so a definition of its own would let a value of another type through. Nor can `equal?`, which is identity (03-data-model.md §6): it is the one comparison a class cannot change; `as` and `as?`, since `x.as(T)` and `x.as?(T)` are casts the checker reads before any method lookup, so a method of the name would never be called; nor `class`, `shareable?` and `frozen?`, which say what the runtime knows of the value (its class, whether it may be shared, whether it is frozen) and which no class may answer otherwise (#948). A data field of such a name is refused with the advice to name it otherwise. (Open question: `final` for user classes and methods, which would let a class guarantee the same of its own methods, and let `==` narrow on its type, 02-types.md.)
- A class's own `==` or `!=` takes one parameter, of type `Object` (`def ==(other: Object) -> Bool = other.is_a?(Point) && x == other.x`, as Ruby's `other.is_a?(self.class)` and Java's `equals(Object)`): the runtime calls it by name with any value (`x == y` with an operand typed `Object`, `Array#==`, `case`/`when`), so a narrower parameter would receive a value not of its type. A method of another signature is an overload, not an override of `Object#==` (§9), and is rejected by the same rule. In an extension `==` and `!=` are ordinary methods: any parameters and result (`def ==(other: T) -> Cond` in a query DSL's `extension Column[T]`), chosen statically where the extension is in scope (§7) and never by the callers above, which use the class's own; an extension whose `==` does not return a `Bool` must define `!=` too, since `a != b` is otherwise `!(a == b)`.
- Since the class hierarchy is fixed at compile time for the whole program, the compiler automatically turns calls to methods that are never overridden into static calls (no `final` needed).
- `super` works as in Ruby, but for what it passes (below). `super` calls the next method of the signature that has a body: it passes over an abstract declaration on the way (a module's requirement, which what comes after implements), per signature: an owner with an abstract declaration of the name and no body the method replaces (an extension's body on it counts) is passed over, even when it has concrete overloads of other signatures; one with a body the method replaces is where `super` stops, its overloads chosen among as a call's (a call none of them takes is an error there, even when a method further up would take it); on the instance side and the class side, in the checker and both backends alike; with none left, `no superclass method` (#522). `super(...)` passes the method's own arguments, as `...` does in any call (§9): the method's parameter variables themselves, with their values and types where the `super` is (after `x = 5`, or narrowed by `if x`), not a variable that hides one's name there (a block's parameter, `x := ...`, a pattern's binding); and the block the method was given, even after its variable is assigned. `super()` passes no arguments, and `super(a, b)` those it names; neither passes the method's block unless written (`super(a, &)`, #1080). A bare `super` is the short form of `super()`, as `f` is of `f()`. Where it could be read both ways (the method has a parameter or a block, and `super(...)` would compile as well) it is an error: write `super()` to pass none, or `super(...)` to pass the method's arguments (#511). In an extension's method, `super` calls the method the extension hides (§7). In `initialize`, `super` is written directly in the body (in a branch of an `if` or in a loop is fine), not in a block or lambda, which could run again once the object is made (as Swift's `super.init`).

## 4. Data types (`data`)

Immutable record types, corresponding to Ruby 3.2's `Data`.

```crystal
data Point = (x: Int, y: Int)

data Line(from: Point, to: Point)
  def length -> Float
    Math.sqrt((to.x - from.x) ** 2 + (to.y - from.y) ** 2)
  end
end

p1 = Point.new(1, 2)
p2 = Point.new(x: 3, y: 4)         # keywords also work
p3 = p1.with(y: 10)                # a copy with some fields changed
p1 == Point.new(1, 2)              # => true (structural equality)
case p3
in Point(x:, y:) then puts "#{x}, #{y}"
end
```

`data` generates the following automatically: fields (immutable), reader methods, `initialize`, `==`/`hash`, `to_s`/`inspect`, `with`, `to_h`. Each is a default: a method of the same name in the body replaces it (`def to_s`, `def with(*, x: Int)`, `def initialize(s: String)`), and a body's `==` takes an `Object` as any class's does (§3). `with` builds its value through `initialize`, so what that checks holds for the copy: through the body's `initialize` when it takes the fields in order, positionally, with their types (`def initialize(lo: Int, hi: Int)`), which then runs on every field, changed or not, and with one of other parameters `with` is not generated (the body may define its own). As `initialize` runs on `new` and on `with`, it should validate or normalize, giving the same result when applied again, not accumulate. (`deconstruct`/`deconstruct_keys` methods are not generated: patterns read the declared fields directly, §11.) A `data` type without methods is written on one line with `=` (`data Point = (x: Int, y: Int)`), like the one-line `enum`; without `=`, a body with methods follows and `end` closes it. `data` types cannot be inherited (they can `include`).


- **`native class Name`** declares a class whose objects hold a cog's native data: a cog that brings native code makes them, in its native methods, and gives their methods ([15-native.md](15-native.md)). It is written only in such a cog. Such a class has no fields, no `initialize` and no `deinitialize` (its state is the native data, which the cog's code ends), nor does a `static` statement give it any; no constructor (`Self.new` is an error, and so is `Name.new` unless the class defines `self.new`, a `native def self.new` or a Quarz-written one returning what its natives made: the cog's natives make its objects), no superclass but `Object`, no subclass, no type parameters (its data is one Rust type, and a class value carries no type arguments at run time) and is not `abstract`. It may include modules (`Comparable`, `Enumerable`; `Shareable` only when the cog's native code marks the class so, its data being `Send + Sync`), be extended, and define `==` and `hash`, which are identity by default; its `inspect` is `#<Name>`, and `dup` is refused (there is no copy of the cog's data). `native` stays an ordinary name elsewhere (`native = 3`).

### Data values stored in place

A field (of a class or of another data type) whose declared type is a small immutable data type is stored *by value* inside the object: a data type whose fields are all `Int`, `Float`, `Bool` or such data types, with no type parameters, no `initialize` of its own (a read rebuilds the value with the generated `initialize`), and no `==`, `!=` or `hash` of its own or from a module it includes (an unconditional extension's included modules too, as dispatch finds them; not an extension's own method, which takes no part in dispatch, §7). `var @pos: Vec2` keeps `x` and `y` in the particle itself, so `@pos = @pos + @vel.scale(dt)` allocates nothing. Reading such a field gives a value equal to the one stored, but not the same object: `p.pos.equal?(p.pos)` is false, as it is for two `Vec2.new(1.0, 2.0)`. Everything else (`==`, `hash`, `inspect`, `with`, `to_h`, patterns, JSON) sees the declared fields. A nilable field (`Vec2?`), a union or a data type with such an equality or its own `initialize` keeps its reference. Whether a type is stored in place is decided with the program's declarations: a later declaration that would change it for a type a field already holds in place (an extension in a REPL input or a documentation example, including a module with an `==`) is an error, since what was compiled or made before keeps the layout. A `static` statement cannot give a type a field holds in place such an equality either (14-metaprogramming.md §5).

## 5. Enumerations (`enum`)

Sum types (algebraic data types). Each variant can carry data. A body declares them with `variant`; the one-line form separates them by `|`, as in a union type.

```crystal
enum Color = Red | Green | Blue              # no body: one line, no `end`

enum Shape
  variant Circle(radius: Float)
  variant Rect(width: Float, height: Float)
  variant Point

  def area -> Float
    case self
    in Circle(radius:) then Math::PI * radius ** 2
    in Rect(width:, height:) then width * height
    in Point then 0.0
    end
  end
end

s = Shape::Circle.new(2.0)
s.area
```

- Variants can be referenced as nested types like `Shape::Circle`, and each is a subtype of `Shape`.
- A variant without data (`Point`) is a singleton; writing `Shape::Point` yields the value.
- `case/in` checks exhaustiveness. Missing a variant is a compile error.
- **A symbol argument names a variant** (#879): a symbol literal given as an argument, positional or keyword, or as a parameter's default, where an enum is expected is that enum's variant without fields, its name in snake_case (`format: :json` is `Logger::Format::Json`, `:no_key_update` is `NoKeyUpdate`), checked when compiled: a name that is no such variant is an error listing the variants (one carrying fields needs its constructor). Only a literal converts (a `Symbol` in a variable stays one), only the argument itself (not `[:json]` for an `Array[E]`), and not through a type parameter; a procedure's call and `yield` convert as a method's argument does. An `E?` parameter converts; `E | F` converts when exactly one of them has the variant and is an error naming both when both do; a parameter that takes a `Symbol` (`Symbol | E`, `Object`) takes the symbol. Among overloads, one that takes the symbol as a `Symbol` comes first, as an integer literal at its default type does (§9), and two enum overloads with the variant are ambiguous, the message naming both variants. An assignment or a return does not convert (its error names the variant to write), and `value == :json` on an enum value, by the built-in `==` or `!=`, is a warning: nothing converts there, and an enum value never equals a symbol (as a `Date` never equals a `Time`, also a warning).
- In the block form, `variant` declares variants, one or several per line (`variant Hearts, Spades`), alongside the methods, as `def` declares methods. The one-line form `enum Name = A | B` declares an enum without a body and needs no `end` (like `data Name = (...)`); a line that ends with `|` continues on the next.
- A variant is generated the methods a `data` type is (§4), except those the enum's body defines (a `def to_h` there is every variant's), and `initialize`, which a variant always has its own of: an enum's body cannot define `initialize` (an enum has no fields, and a variant without fields has no `new`).
- The standard library's `Result[T, E]` is `enum Result[T, E] = Ok(value: T) | Err(error: E)` plus its methods.

## 6. Modules

As in Ruby, modules serve both as namespaces and as mixins. A module with abstract methods is the static replacement for Ruby's "interface expected through duck typing".

```crystal
module Comparable[T]
  abstract def <=>(other: T) -> Int

  def <(other: T) -> Bool = (self <=> other) < 0
  def between?(min: T, max: T) -> Bool = self >= min && self <= max
  # ...
end

data Version(major: Int, minor: Int)
  include Comparable[Version]
  def <=>(other: Version) -> Int
    [major, minor] <=> [other.major, other.minor]
  end
end
```

- `include` mixes a module's instance methods into the instance side and its `def self.` methods into the class side (there is no `extend`: it is an error with a hint, and no `included` hook is needed for the class methods). The module mixed in last comes first, as in Ruby: a method is looked up in the class, then in the modules it includes from the last to the first, then in its superclass; on the class side, in the class's own `def self.` methods, then in the class methods of the modules it includes from the last to the first (each with what it includes), then in the superclass's (a module's own class side alike: its class methods, then those of the modules it includes, so a module value finds them, #536). Whatever the call (`A.label`, an implicit `label` in a superclass's class method running for `A`, `k.label` with `k: Type[Shape]` holding `A`), the first found runs, so a method a module brings overrides one it comes before (a module's class method over the superclass's of its name and signature) and is checked as an override (§3); a class's own class method overrides an included module's as it would a superclass's. An extension's `include` (§7) brings the module's class methods too, as Swift's retroactive conformance: on the class side they come after the class's own includes and before its superclass's (an own include of the same module wins; several extensions in the fixed order of docs/14 §2, each extension's includes ordered as a class's own, the last written first, on both sides, #523), the checker sees them wherever the extension is active (as its instance methods), and a call through a `Type[M]` value runs, wherever the value goes, the witness the conformance recorded, resolved for the receiver: a subclass's own class method that overrides the module's takes its place for that subclass and below (§7, #681); an abstract one must be implemented, as on the instance side, by the extension's own `def self.`, by the class (its own class methods or a superclass's, or those of the modules they include), or by a module the extension's includes bring, else an error at the extension (#601); the one that takes the module's place is checked as an override at the extension, and is the extension's own, else the first of the signature in the class's class-side order with this extension alone active (#669): the class's own class methods, the modules it includes itself, the extension's includes (the last written first, each with what it brings, #523), then a superclass's with its includes; the included module's own class method, reached there, is its own witness (its default), an abstract one is passed over. A class method the module's own overrides (one of a module it includes, which the class includes itself) is never its witness (#680): through `Type[N]` the module's own runs, as on the instance side. No other extension supplies it, a sibling or a superclass's active where the extension is declared (an extension completes its conformance itself, as on the instance side). A class conforms to a generic module with one set of arguments, across its includes and extensions, and a conditional extension's include (`extension Box[T <: Int]`) counts only where its bounds hold; against a type argument not inferred yet (`Box.new([])`, a `Box[Array[?]]`, for `T <: Array[Int]`) a bound that could still hold is not known, so the class does not conform there: an error where the value is used as the module, and an overloaded call whose choice would turn on it is an error at the call, never another overload (#519); write the type argument (`Box[Array[Int]].new([])`). One that can never hold (`Box[Array[Array[?]]]`) simply does not. A type parameter bounded by a module (`T <: Named`) has the module's class methods on `Type[T]`, abstract ones too, run on the class `T` holds (`def show[T <: Named](t: Type[T]) = t.label`); the module itself (or an abstract class, for a class bound) also meets the bound: written as the argument (`show(Named)`), it is an error when a class method of the bound needs on it a class including the module, or a concrete class (abstract, `Self`-building, calling `new`), as the call written on it (`Named.make`) is; a value reaching the parameter otherwise (a `Type[M]` variable, `self` passed from the module's own class method) keeps the run-time errors of any `Type[M]` value holding it (#510 is the principled fix).
- In a module's `def self.` method, `self` is a class object and `Self` the including class's instances, as in a class's class methods (§9): `def self.build -> Self = new` builds the class it is called on, and every class including the module (or below one) must take `new`'s arguments in its `initialize` (none: a module declares no `initialize`) or override the method. Called on the module itself (`Base64.encode`, a namespace function), a module's class method runs as written, unless it depends on the class including the module: one that is abstract, has `Self` in its signature, calls `new`, or calls such a method of the module on `self` is an error there (`` cannot call `M.make` on the module itself ``), and through a `Type[M]` value holding the module itself `new` raises `TypeError` ("M is a module").
- **Contracts are checked.** A concrete class (a `class` that is not `abstract`, a `data`, an enum variant) must implement every abstract method it inherits or includes; a missing one is a compile error (`` `Version` must implement `<=>` (abstract in `Comparable`) ``). An abstract class's `abstract def` hides what is above it (re-abstraction, #687): a superclass's method of the name, or one of a module the abstract class (or a class above it) includes, comes after the declaration in a concrete subclass's lookup and does not implement it (`` `C` must implement `m` (abstract in `A`): `Base#m`, a superclass's, is hidden by the abstract declaration; define it in `C` or in a module it includes ``, or, for a module's method, `` … the module `N`'s `m`, which comes after it, is hidden by the abstract declaration … ``); the subclass implements it itself, in a module it includes, or by a top-level unconditional extension's module of it, which come before the abstract class. A module's requirement may be implemented further up (`class C < B; include M` with `B#m`): a call through the module does not stop at the requirement. A concrete class including `M` (or below an abstract one that does) implements `M`'s abstract class methods (`abstract def self.name`) as `def self.name`, or gets them from a superclass or another module after `M` in the lookup order. The module's default class methods work on the class side too (`include Named` makes `Thing.greeting` call `Thing.label`). A module declares no `initialize` or `deinitialize`: both belong to the class's construction chain (a module's would be what `super` in a class's `initialize` reaches, in place of the superclass's), so fields are initialized in the including class.
- A module plays one of three roles with one keyword: a namespace (`Math`, `JSON`), a contract with default methods (`Comparable`, `Enumerable`) or a marker (`Shareable`). Name contracts with adjectives or `-able`, namespaces with nouns. Including a namespace module adds its functions (`def self.` methods) to the class side, as class methods; including one with no methods at all (only types and constants) adds nothing, so it is a warning.
- **Modules cannot be reopened either.** To add a class or module to a namespace declared elsewhere (in another file), declare it under the qualified name: `class Geo::Line ... end` or `module Geo::Util ... end`, where `Geo` is declared anywhere in the program (declarations are hoisted, so before or after, in this file or another; the first part of the name is looked up as a constant from the file's top level, and must name a class or module, not a constant alias; the others are looked up inside it); inside, the namespace's names (its constants, classes, modules and type aliases) are visible as in `module Geo`, but not its `using`s nor the extensions it declares, which follow where the code is written (§7): `class Geo::Line` written elsewhere writes its own `using Geo`. A qualified declaration (`A::B`, `::A`, `cog::A`) is written at a file's top level, not inside another declaration, and adds only to the program's own classes and modules, of the same cog: not to a built-in one (`class Kernel::Foo`), one of the standard library (`class JSON::Mine`), or another cog's (`class Lib::Q`). A cog's files cannot declare a module named like its root module (`module Httpx` in the `Httpx` cog), nor anything named like one of its dependencies' keys, nor declare at the top level with `::`. All the files of a cog are the body of its root module without being wrapped in it ([10-cogs.md](10-cogs.md)). (Open question: whether a module used only as a namespace, with no methods of its own, may be reopened, as Ruby programs split a namespace across files with `module Geo` in each.)
- There are no dynamic mechanisms such as `prepend`, `module_function` or the `included` hook.
- Modules can be used as types (`def sort[T <: Comparable[T]](xs: Array[T])`).

## 7. Extensions (`extension`) and `using`

A mechanism for adding methods to existing types after the fact. It is the static version of Ruby's refinements and is confined to a **lexical scope**.

```crystal
module StringShout
  extension String
    def shout -> String = upcase + "!"
  end

  extension Int
    include Describable           # make an existing type conform to a module after the fact
    def describe -> String = "the number #{self}"
  end
end

using StringShout
"hi".shout          # => "HI!"
```

- `using` can be written in a file, inside a `class`/`module` body, or inside a method or block body, and is in effect from the `using` statement to the end of that lexical scope (the statement list it appears in): what is written above it does not see its extensions, at a file's top level and in a class or module body as in a method body. That holds for everything written in the scope: calls, methods (an extension's method is written in the extension's module, not in the class it extends), constants, field defaults and `static` statements, and what is nested in it. The extensions a module declares are in effect inside that module's body without a `using`, nested classes and modules included, so they see each other for calls; two extensions of one class declared in the same module reach each other, so a `super` in one that would take the other's method is an error (no order between them: put one in a module and `using` it from the other's, #585). Both are lexical: a class or module declared by its qualified name elsewhere (`class M::D` at a file's top level, §6) is not in `M`'s body, and sees neither `M`'s `using`s nor its extensions, nor those of the modules `M` is in (a library cog's top-level extensions, active in all its files, it does see). `using M do ... end` / `using M { ... }` is an expression: the extensions are active in its body only and its value is the body's. A body's value meets the type its context expects inside the body, where the body's `using`s are active (a method's, a typed local's, a lambda's, #762), but an argument is converted to its parameter's type at the call, which is written outside the argument: a `using` inside an argument's body (`k(begin; using Desc; v; end)`) is not active for that conversion, nor does a typed local inside it help, since it reads as its value's type there (#763). Write the `using` before the call, or give the value its type outside the call (`c: Comparable[V] = begin; using Desc; v; end`, then `k(c)`).
- An extension written at a file's top level (in a library cog, its root module's body) needs no `using`: it is active in every file of its cog, or of the application or script, and in none of the prelude, the standard library or other cogs, so it cannot change how they were checked (05-execution.md §2). A standard library module's top-level extensions are active, as the prelude's are everywhere, in every file of a cog, application or script one of whose files requires the module or names one of its constants (`Decimal`, what loads it without `require`, unless the group declares the name itself), and in a standard module that requires or names it; not further (a group that requires `http` does not have `uri`'s), so a cog's check does not depend on the program it is used in (#936). `Decimal(text)`, `Decimal(n)` and `URI(text)` are such functions.
- A block parameter can carry a `using`: `def where(&: () -> Cond using SqlDSL)`. A block literal written at a call site is then checked as if it began with `using SqlDSL` (nested blocks included), so a DSL applies its own extensions to the caller's block without the caller naming them; this is the static form of Ruby's `Proc#refined`. The `using` is not part of the procedure type: an existing procedure value passed with `&proc` is unaffected.
- An extension has a lexical part and a global part. Its own methods (the `def`s in its body) are chosen statically, where it is active, and take no part in dynamic dispatch. The modules its `include` brings are part of the class's conformance everywhere, wherever the extension is declared (in a module body as at the top level) and whichever extensions are active where the program is compiled: their methods are checked as overrides, the class's own methods and own includes overriding them (a conditional extension's where its bound holds, as below); they override the class's or its ancestors' methods only from an unconditional extension at the top level, which is active everywhere in its cog or application, on the classes its cog declares (a library never overrides a class from outside it, [10-cogs.md](10-cogs.md); a scoped or conditional extension's module never does). Where two active extensions of the same class include modules that give it a method of the same name, a call that finds them (no method of the class's own, of its own includes or of its top-level extensions' modules in front) is ambiguous, as for two extensions' own methods (#577); an abstract declaration gives no method (a requirement, #522): beside another's body, that body; the modules of a top-level conditional extension are among them, as a scoped one's (a top-level unconditional extension's are ordered as the class's own includes, after them; on the class side the class object's dispatch has them there at run time too, not only where a call is written, #681); within one extension, the last include comes first, as for a class's own includes. Resolution of extension methods is **entirely at compile time**. It is determined only by the static type of the receiver and the `using`s in effect at that position; there is no runtime table rewriting. In particular a module's extension does not take part in dynamic dispatch: a call through a supertype (`s.name` with `s: Shape` holding a `Circle`) runs the class's method even inside `using`, and outside `using` the extension is unreachable. The exception is conformance: the methods of a module the extension `include`s dispatch to the extension's implementations wherever the value goes, since a value typed as that module may have been made where the extension was visible. `&:name` uses the method resolved for the block's parameter type where it is written. A top-level extension is no different: it takes no part in dynamic dispatch either, so `puts x`, `p x` or a collection's `==` (which the prelude's natives call as `Object`'s methods, by their ids, #1333) use the class's own `to_s`, `inspect` or `==`, not an extension's (whereas `JSON.generate` calls `JSON::Serializable#to_json`, a requirement, so an extension's include of that module, a scoped one's too, counts there wherever the value goes, a conditional one's not: [06-stdlib.md](06-stdlib.md)'s `json`); an interpolation `"#{x}"`, written where the extension is active, calls the `to_s` it finds for `x`'s type. A call on a union receiver whose members the active extensions answer differently tests the receiver's class and calls each member's (a subclass before its superclass); so does a call in a block checked once per type of what it is given. Only an extension's conformance holds everywhere, through its witnesses (as Swift's): for an abstract instance method of a module it includes, the implementation the extension or the class gives; for each class method of the module, the extension's own `def self.` or the class's (else the module's own), or, for a subclass, a class method of its own or of a class between it and the extended class that overrides the module's, which a call through a `Type[M]` value runs (a class method called on the class written by name where the extension is active, `C.tag` under `using`, or where a top-level conditional extension's bound holds, `Box[Int].tag`, is lexical instead: found in the instance side's order (the class's own class methods, its own includes' and top-level extensions' modules, the active scoped extensions' modules, then the superclass), it is the method that runs, #580; through a `Type[C]` or `Type[M]` value, `self` in a class method, or a `T <: M`, the call is typed as the module's method and dispatches on the class object: through the class's own class methods, the modules it includes itself, then the top-level unconditional extensions' modules (#681), then the superclass's, with the witness in the module's place, the class's own or inherited class method, which was checked as an override of the module's at the extension, or a subclass's that overrides the module's, checked as an override at the subclass wherever the extension is): so a class that includes `N` itself and conforms to `Parsable` through an extension with its own `def self.describe` runs `N`'s `describe` through `Type[N]` and the extension's through `Type[Parsable]`, wherever the value goes. A witness is resolved for the receiver, as on the instance side (#681): through `Type[M]`, a class method of the receiver's class, or of a class between it and the class the witness was recorded for, that overrides the module's (the lowest such) takes the witness's place for that class and below (a `super` in it is resolved statically, as any `super`: where the extension is active, to the extension's own method); else the witness runs, an extension's own as it is (nothing overrides it) and a class's dispatched for the receiver as any class method. What stays fixed: a subclass's class method of the name that does not override the module's (another overload) does not take its place, nor does anything above the class the witness was recorded for. A subclass may also conform on its own (its own `include M` or an extension of it), whose witnesses then apply to it and below. On the instance side a witness that is a method of a class or a module (the first, in the order a call on the target sees with the extension active, that takes the requirement's calls by type: the target's own methods and own includes, then the extension's modules, #557, then its superclasses', #632) is dispatched for the receiver, as a call typed through its owner is: a subclass's override of it runs through the module too (#632); an extension's own method, which nothing overrides, runs as it is. An extension cannot include a module the class already has through its own or a superclass's own `include` (the class overrides with its own `def self.` there, by ordinary dispatch); a superclass's conformance through an extension does not count. Nor can an extension include a module the class already conforms to through another extension of it, directly or through a module either of them includes, whatever the two extensions' bounds (disjoint ones too: a class value carries no type arguments at run time, so nothing could choose between two witnesses) and wherever they are declared: a class conforms to a module once, on both sides (#517), and the error, at the later one, names the other. An extension that includes a module completes that conformance where it is declared: each abstract instance method of the module, and of the modules it brings, is implemented by a method that takes its calls among the extension's own methods, the methods of the modules the extension includes, or the target's own methods, own includes' and superclasses' (an `abstract def` there counts, and leaves it to the target's concrete classes); otherwise the extension is an error, whatever its bounds. A method that another extension's module gives does not implement it (#555). Conversely, an abstract method from the class's own side (a module it includes itself, or a superclass) is implemented on that side, by its own methods, own includes or superclasses: an extension's method is never its implementation, whether the extension is top-level, scoped or conditional (#605, #607, #608). It may include one that brings such a module: for that module the class's own conformance holds (ordinary dispatch through `Type[M]`), and the extension's witnesses apply to the others (through `Type[N]`); a class method the extension defines for that module's is an extension method of the class, chosen statically where the extension is active, as above. An extension of a module may add methods to it but cannot include a module: the classes including the module would conform through such an extension, away from both the module and the classes (#609, #610); include it in the module itself, or in the classes. An extension does not define an instance method that a module it includes gives with a body when that module's method overrides an ancestor's: calls through the module and through the ancestor would run different methods (#603); leave it to the module, or define it in the class. The rule is the instance side's. On the class side, an extension's own class method is the witness of every class method of its name that its includes bring, so through each of those modules the same method runs, the extension's. Where the class reaches the ancestor's class method by ordinary dispatch on its own side (a module the class or a superclass includes itself, or a superclass's own class method), a call through that type runs the method of the class's own side, and a call through the extension's module runs the extension's: `B` including `O` (which includes `R`) with its own `def self.label = "B"`, and `extension B; include N; def self.label = "ext"; end` with `N` including `R` and giving `label`, run `B` through `Type[R]` and `ext` through `Type[N]`. That program is accepted (#761). Each method a class runs for a module's method through a conformance is checked for that class, with its own type arguments: one that does not take the module method's place for one of the conforming classes, or a module method nothing implements for one of them, is an error at what makes the conformance (the extension, or the class), even when the same method passes for another class (#641, #642). When a class test cannot choose and a call by name would not find the right method (an extension's method, or one of a class's own overloads), the call is an error: two members of one class that differ only in type arguments (`Array[Int] | Array[String]` with `extension Array[T <: Int]` and `extension Array[T <: String]`), overloads chosen by the type of an argument that differs between members, or a module and a member it is not related to (a value may be both, and its class decides which method comes first). Two class objects are not told apart by a class test either: a class method called (or named by `.:name`, `&:name`) on `Type[P] | Type[Q]`, or `Type[T] | Type[Q]`, that finds different methods for the members is an error, unless one of them is a class method the others override (of the same signature, none an extension's): the call runs the receiver's own, as a class method called on any class object does. Give the value one type first (`case`/`in`, `is_a?`). The same holds for `obj.:name` and `&:name` in such a block, which choose by the receiver's class as a call does; a receiver of a class none of the checks saw is a `TypeError`, never looked up by name (a subclass, perhaps in another file, may add an overload of other types: 05-execution.md §3). Natives' overloads (`Int#+(Int)` and `Int#+(Float)`) are called by name, which finds them.
- An extension cannot define `initialize`: objects are made by their class's own (§3), and `new` in an inherited class method would not find it.
- An extension declares no abstract method (`abstract def`, on either side, whatever its target): nothing would implement it; the requirement belongs to the module or abstract class itself.
- If an extension defines a method with the same name as an existing one, the extension's method is statically chosen within that scope (the same "override only where visible" as Ruby's refinements; so may `==` and `!=`, with a signature and result of their own, §3: a DSL gives `Column[T]` a `==` that builds a condition, while `Array#==`, `Hash` keys and `case`/`when` keep the class's own). `super` in it calls the method it hides: the class's own (chosen among its overloads, §9, together with the methods of any other extension of the class active where the extension is declared, which come in front: an extension reaching another, the other active where it is declared, comes before it and hides its methods of the same parameters; two with no order between them are ambiguous; one that reaches this extension back, directly or through others, is an error at the `super`, there being no order between them; a `using` inside the method of a module that extends the same class makes its `super` an error, #593: such candidates would have no order, and two methods could call each other in a loop; write the `using` at the declaration level, #585), or, when the class has none, the ancestors', as for a class's own `super`; compare `super` in a Ruby refinement.
- `include` inside an extension makes an existing type conform to a module after the fact (equivalent to Swift's `extension Int: Describable`). This is the only way to "make a class you did not write satisfy an interface".
- Generic types can be extended too, with constraints on the type arguments: `extension Array[T <: Describable]; def describe_all -> String = map(&:describe).join(", "); end`. Each name in the brackets declares a type parameter, so an extension covers every instantiation: one for a single instantiation is not supported (`extension Array[Int]` is an error, `Int` being a built-in type). The include of a conditional extension (`extension Box[T <: Int]; include M; end`) takes no part in dynamic dispatch, a class value carrying no type arguments at run time (02-types.md §1): through a supertype the class's or superclass's method runs; where the static type meets the bound, the module's is chosen; and the class's own methods (or a subclass's), and the modules it includes itself, override the module's where the bound holds, checked as overrides (that the bound may hold is approximated toward pairing: arguments that mention the class's parameters count, #556). A pair whose methods' parameters depend on the class's type parameters is not paired under the bound (`extension Box[T <: Int]; include G[T]` with `Box#m(x: Int)` and `G[U]#m(x: U)`): such an include is an error, as an own include replacing only for some arguments is (§3, #602).

## 8. Type aliases and constants

```crystal
type UserId = Int
type Handler = (Request) -> Response

MAX_RETRY = 3
DEFAULT_HEADERS = { "Content-Type" => "application/json" }
```

- Constants are bound once, and their values must be Shareable (constants are visible from all tasks).
- Constant initializers are evaluated once, in dependency order, when the module is loaded. (Currently each is evaluated at the constant's first use: a task that uses a constant whose initializer another task is running waits for it, a constant used by its own initializer raises `RuntimeError`, and one whose initializer raised is evaluated again at its next use.)
- A constant whose initializer is a constant path naming a class or module is also an alias of it: after `P = Geometry::Point`, `P` serves in constant paths (`G::Point` after `G = Geometry`), types (`p: P`), patterns (`in P`) and `is_a?`, as well as a value (`P.new`). The class keeps its name (`P.name` is `"Geometry::Point"`).

## 9. Method definitions

```crystal
def name(a: Int, b: String = "x", *rest: Int, *, flag: Bool, limit: Int? = nil, **opts: String, &block: (Int) -> Void) -> Ret
```

| Syntax | Meaning |
|---|---|
| `a: Int` | Required parameter. Can be passed positionally or by keyword (`name(a: 1)`) |
| `b: String = "x"` / `b = "x"` | Optional parameter. The type may be omitted if it can be inferred from the default value |
| `@x` / `@x: Int` / `var @x: Int` (`initialize`) | Assigns the field `@x`, declaring it when nothing else does (§3); the type may be omitted when the field is declared |
| `*rest: Int` | Variadic parameter. The type of `rest` is `Array[Int]` |
| `*` | Everything after this is keyword-only (the same holds after `*rest`) |
| `flag: Bool` (after `*`) | Required keyword parameter |
| `**opts: String` | Remaining keywords. The type is `Hash[Symbol, String]` |
| `&block: (Int) -> Void` | Block parameter. The type is a procedure type; `block` is a procedure value (`block.call`, `block.()`, `block[]`) |
| `&: (Int) -> Void` | Anonymous block parameter: only `yield` and forwarding with `f(&)` can use it |
| `&cond: Quoted[(Int) -> Bool]` | A block received as a typed tree as well as a closure: the block written at the call is checked as the procedure type and `cond` is a `Quoted` (its tree `cond.expr`, its closure `cond.proc`); only a block literal, or another `Quoted` with `&`, can be given ([14-metaprogramming.md](14-metaprogramming.md) §6) |
| `-> Ret` | Return type, declared (not inferred). Without it the method is `-> Void`; `def f = expr` requires it |

- **Parameter types are required** (except where they can be inferred from a default value). Because types are fixed at method boundaries, compile times stay short and error messages clear.
- Ruby 3's "separation of positional and keyword arguments" is unnecessary in Quarz because an argument list never implicitly becomes a `Hash`. Parameters before `*` can be passed either positionally or by keyword (same as Python/Crystal), except an operator method's (`==`, `<=>`, `+`, `[]`) or a setter's (`x=`), which takes no keyword argument (`a.==(other: b)` is an error, in `super` too), and not by keyword in a call with a splat (`f(*xs, a: 1)`), which may fill that position. A `**hash` argument supplies `**kw`; a named parameter is given by an explicit keyword (an entry of its name stays in `**kw`). When a keyword and a `**hash` entry, or two entries, name the same key for `**kw`, the later one in the call wins (`f(**h, a: 9)` gives `a: 9`). Keyword arguments (and `**hash`) go after the positional ones (and `*splat`), as in Ruby: `g(a: 1, 2)` is a syntax error.
- **Forwarding: `...`.** Written as a call's whole argument list, `...` passes the enclosing method's arguments on, to any call: `super(...)`, a delegate (`@inner.m(...)`), a function (`log(...)`), a constructor (`new(...)` in a class method, `Self.new(...)` in an instance method). It stands for the method's parameter variables themselves, with their values and types where the call is (after `x = 5`, or narrowed by `if x`), not a variable that hides one's name there (a block's parameter, `x := ...`, a pattern's binding), each passed as the method takes it: positional parameters by position, keyword-only ones by keyword, `*rest` and `**opts` splatted. The block the method was given goes too (`&` when anonymous), even after its variable is assigned, unless the call has a block of its own (`f(...) { |x| ... }`), which replaces it. The call is then checked as if those arguments were written: overloads are chosen among as for any call, and the block counts as given, so a callee that takes no block is an error (`` g(x: Int) -> Int does not take a block ``), as is an anonymous block passed to one that may keep it. In a block or lambda, `...` is the enclosing method's arguments, as `super` there is the method's; in a block given to `def_method` (or `def_class_method`, `def_initialize`), the block's parameters, which become the generated method's ([14-metaprogramming.md](14-metaprogramming.md) §5); one given with `keywords:` is an error, since the keywords are known only when the statement runs. The parentheses may hold newlines (`f(\n  ...\n)`); elsewhere `...` is the exclusive range (`f(...b)`, `f(a...)`). Refused, each with its error: `...` beside other arguments (`f(1, ...)`, `f(..., k: 2)`: `` `...` forwards the method's arguments and is written alone: `f(...)` ``), without parentheses (`f ...`: `` `f ...` is not a call: write `f(...)` to forward the method's arguments (an endless range is written `f...`) ``), in a parameter's default, where the parameters after it have no value yet (`` `...` in a parameter's default: the parameters after it have no value yet; write the arguments ``), outside a method (`` `...` forwards the enclosing method's arguments: there is no method here ``), as `yield`'s arguments (`` `...` forwards the method's arguments to a call: `yield` passes values to the block, write them ``) and in a quoted block ([14-metaprogramming.md](14-metaprogramming.md) §6). It is no parameter: `def f(...)` is an error, since parameters are typed (`*rest: T, **opts: U, &` is the typed form).
- A method declared `-> Void` discards the value of the last expression in its body and returns nil: a caller sees its result as `Nil`. A method without a return type is `-> Void`. `-> Nil` is a type like any other: the body's value must be `Nil` (a body ending in an `Int` is an error that suggests `-> Void`). The same holds for blocks and lambdas, by the procedure type expected (`&: (T) -> Void`) or declared (`->(x: Int) -> Void { }`): `&:name` given to a `(T) -> Void` block discards the call's value, as `{ |x| x.name }` would; `return value` in a `-> Void` method or lambda and `next value` in a block whose result is `Void` are errors, a bare `return`/`next` (or one with `nil`) is not. `Void` is written only as a result (02-types.md §1), and `Self`, `Void` and `Nothing` cannot name a class, module, `data`, `enum`, type alias, constant or type parameter. Nor can a type parameter (of a class, module, method or extension) have the name of a type of the prelude or the standard library (`class Box[Int]` is an error); a type the program declares is hidden by a type parameter of its name, as any outer name.
- Methods of the same name can be **overloaded** by parameter count and types, and by the names of keyword-only parameters (`def f(*, a: Int)` and `def f(*, b: Int)`: a call binds them by name, as with Swift's argument labels). Resolution is at compile time, over every overload that fits the call:
  1. Those that fit with each integer literal at its default type (`Int`, or `Integer` for one too large for an `Int`; docs/02 §5) come first: `x + 1` is `Int#+(Int)`, though `1` would also fit `Int#+(Float)` as a `Float`; only when none fits is a literal taken as a `Float` or an `Integer`.
  2. Among them, the most specific: each of its parameter's types within the other's (positional ones by place, keyword ones by name, with the receiver's type arguments in; a type parameter of the other's own takes anything, wherever it appears; a fixed parameter is more specific than a rest one).
  3. Of two equally specific, the one whose block takes as many parameters as the call's block (`gsub(re) { |m| }` takes the `(String)` block over `(String, MatchData)`; `&:name` and `|*xs|` count as one; a block with fewer parameters than every overload's takes the one with the fewest, so `gsub(re) { "0" }` is the `(String)` form; a block that declares no parameters takes a block run on a receiver, `T.() -> R`, over one given an argument, `(T) -> R`, a `Quoted` block parameter counting as its procedure type, #901), then an extension's method in scope over the class's own, then a subclass's over its ancestors'. A class's own `initialize` hides its ancestors', and one that inherits them takes those of the nearest ancestor that has one, alone (they hide theirs in turn); its own include those a `static` statement generates (`def_initialize`, [14-metaprogramming.md](14-metaprogramming.md) §5), overloads as written ones are.
  4. An argument whose type is still to be inferred (an element of `[]`) fits every overload by binding it: the first that fits, in declaration order, takes it.
  5. A tie among methods one of which overrides all the others (§3; an extension's method or a top-level function overrides nothing, and a class's own method overrides an included module's extension method) goes to that one, as dispatch runs it: `def with(*, a: Int = 0, b: Int = 0, c: Int = 0)` overriding a parent's `with(*, a: Int = 0, b: Int = 0)` takes `with(a: 1)`, which fits both. The override relation is not transitive: with `C < B < A`, `C#m` may override `A#m` and only overload `B#m`, so on a `C` a call typed `B` runs `B#m` and one typed `A` runs `C#m`.
  6. Any other tie is an error listing the overloads: `def g(*, a: Int, b: Int = 0)` and `def g(*, b: Int, a: Int = 0)` both fit `g(a: 1, b: 2)`, `def k(a: Int = 0)` and `def k(a: Int = 0, b: Int = 0)` both fit `k`. Pass arguments that fit one (a typed block parameter, `{ |x: Int| }`).
- One-line definitions (endless def) such as `def x -> Int = @x` are allowed.
- Operator methods (`+`, `[]`, `<=>`, `-@`, `==`, `call`, etc.) are defined with the same names as in Ruby. `[]=` can only be defined on mutable types (not checked yet). The unary operators are `-@`, `+@`, `~` and `!` (`!` and `~` may also be written `!@`/`~@`); `!x` calls the type's own `!` when it defines one and is the built-in negation (`true` for `nil` and `false`) otherwise. The static type decides, so an operand typed `Object` is negated even if its class defines `!`, and the built-in negation costs no check at run time. On a union, each value uses its member's `!` when that member defines one and the built-in negation otherwise (`!u` with `u: Cond | Nil` asks a `Cond`, negates `nil`), so a value answers the same through `Cond` and `Cond | Nil`; the type test this takes is paid only where such a union is the static type.
- `&&` and `||` can be defined too, taking the right operand as a block with no parameters: `def &&(&rhs: () -> Cond) -> Cond`. `a && b` (and `a || b`) is then the call `a.&&() { b }`, and the method decides whether `b` is evaluated, by calling the block; it may return any type (a query DSL builds an expression). `x &&= v` is `x = x.&&() { v }`, stored whatever it returns. As for `!`, the static type of the left operand decides, with no check at run time; unlike `!`, a union (`Cond?`) keeps the built-in short circuit, so `c && c.name` still narrows `c`. They cannot be defined on `Bool` or `Nil`.
- `def self.create(...)` defines a class method. As in Ruby, a class method runs on the class it is called on: in `Circle.describe`, inherited from `Shape`, an implicit call (`label`) goes to `Circle.label`, and `new` builds a `Circle` (`def self.build -> Self = new` gives a `Circle`). A subclass that inherits a class method calling `new` must take the same arguments in its `initialize` (it may add optional ones), or override the class method; so must a `data` type or an enum's variant including a module whose class method calls `new` (its generated `initialize` takes its fields, #527). An extension's class method calling `new` is bound statically (§7), so overriding does not help there: every class a call of it can reach (the target's subclasses, or the classes including a module the extension targets) must take its arguments, whatever class methods of its name they declare (#526). An abstract class's class method may call `new` too, for the concrete subclasses it is called on (`def self.run -> Void = new.perform`, then `Welcome.run`): calling it with the abstract class written as the receiver (`J.run`) is an error at the call, and through a `Type[J]` value that holds `J` itself it raises `TypeError` ("J is abstract"). In an instance method (and the blocks and lambdas in it), `Self.new(args)` builds an instance of `self`'s run-time class in the same way (Ruby's `self.class.new`, Swift's `Self(...)` with a `required init`), typed `Self` (the class, where the signature does not mention `Self`): `def twice -> Self = Self.new(@n * 2)` on a `D` gives a `D`. The same rule holds: a subclass inheriting the method keeps a compatible `initialize` or overrides the method, else its `initialize` is an error naming the method. `Self` is a value only there, as the receiver of `new`; not in a module's method (its includers' `initialize`s differ), a class method (write `new`), a function, or a block with another receiver (whose `self` hides the method's). A class that can have no subclass (§3) builds itself. A class method of the name and a replacing signature (§3) of a method of `Type` (`name`, `inspect`, `to_s`, `==`, ...) replaces it on the class's value, also where the value is typed `Type` (`def f(k: Type) -> String = k.name` given `A` calls `A.name`): it is an override, checked as one (`def self.name -> Int` is an error, and so is `def self.to_s(x: Int = 0) -> Int`, whose added optional parameter still replaces `to_s`), and the names no program may define (`nil?`, `is_a?`, `equal?`, `as`, `as?`, `class`, `shareable?`, `frozen?`, §3) are refused for it as for an instance method; one that does not replace it is an overload. So is a class method of a module the class includes, which the class's value finds too. A method of the class value's class whose result names the class it is called on (`Self`, which on a class value is `Type[C]`, or the class's type parameter: `Object#dup`, `Object#tap`, `Meta::ClassDef`'s generators and handles; `Meta::ClassDef#type` aside, which no class method replaces, docs/14) cannot be replaced: such a class method would be checked for its class alone and inherited by its subclasses, for which the result is wrong (a `Type[B]` holding `A`), so a class method of its name and a replacing signature is an error at its declaration (at the `static` statement for one `def_class_method` generates, and at the module, once, for a module's), whatever it returns (#950); another name, or other parameters, make an ordinary class method. `private`/`protected`/`public` are written as in Ruby and checked at compile time.
- `alias new_name old_name` creates an alias statically.

### Blocks, `yield` and procedures

```crystal
def each_pair(&: (Int, Int) -> Void) -> Void     # anonymous block: used with yield
  yield 1, 2
  yield 3, 4
end

def map[U](&: (T) -> U) -> Array[U]
  Array.build do |out|
    each { |x| out << yield(x) }
  end
end

def twice(&block: (Int) -> Int) -> Int          # named: a procedure value
  block.call(1) + block.(2) + block[3]
end

def forward(&: (Int, Int) -> Void) -> Void = each_pair(&)  # `&` passes the anonymous block on

each_pair { |a, b| puts a + b }
each_pair do |a, b|
  puts a * b
end

double = ->(x: Int) { x * 2 }          # a procedure (equivalent to a Ruby lambda)
[1, 2, 3].map(&double)
[1, 2, 3].map(&:to_s)
```

- Block parameter types are inferred from the type of the callee's block parameter. To be explicit, write `{ |x: Int| ... }`; a union there goes in parentheses, `|x: (Int | String)|`, since `|` closes the parameters. Destructuring parameters (`|(a, b), c|`) are not supported; match in the body (`pair => [a, b]`). A block given one tuple but declaring several parameters spreads it over them, only into its arity (`hash.each { |k, v| }`; `|a, b|` for a three-element tuple is an error); a `*rest` takes the elements left, of the type of its remaining elements taken as an array's (`|a, *r|` over `[Int, Int, String]`: `r` is an `Array[Int | String]`), at least one being left (`|a, b, *r|` over a pair is an error). An `Array[T]` element is not spread, unlike Ruby (#1072): its length is not known, so neither is how many parameters it would fill, and a block declaring several (`|a, b|`, `|a, *rest|`) for one is an error (`` block given an `Array[Int]` element declares 2 parameters, but an array's length is not known: ... ``); take the element as one parameter and match it in the body (`rows.each { |row| row => [a, b] }`). So `each_slice(2) { |a, b| }` and a block over `combination`'s results take the slice whole. A block's or a lambda's positional parameters take no default (`{ |x = 1| }`, `->(x: Int = 1) { }` are errors): the procedure type it is given for, or each call, gives every one, so a default would never be used (the blocks given to `def_method` took none already, 14-metaprogramming.md §5).
- **Keyword parameters.** A procedure type may list keyword-only parameters after `*` (`&: (Int, *, scale: Int) -> Int`, 02-types.md §1), and a block or a lambda declares them as a method does: `{ |x, *, scale| x * scale }` (typed by the procedure type it is given for, as its other parameters), `->(x: Int, *, scale: Int = 1) { x * scale }`. Only these take a default, which makes the keyword optional for that procedure (a written type lists required keywords only). They are passed by name, each required one once and no other: `yield 2, scale: 10`, `blk.call(3, scale: 2)`, `blk.(3, scale: 2)`, `blk[3, scale: 2]`. A block given for a type with keywords declares each (`run { |x| x }` is an error for the `run` above), and a keyword the type does not list needs a default, so a block requiring one cannot be given to a method that runs it without (`each`, `map`). A DSL's block can be keywords only: `def field(&b: (*, name: String) -> Void)`, given `do |*, name| ... end`. There is no `**rest` in a block or a lambda, and `&:name` passes no keywords. A handle (`obj.:name`) takes the method's required keywords; one with a default takes its default.
- **`it`** names the argument of a block written without parameters, with no `| |` (Ruby 3.4's and Kotlin's `it`): `xs.map { it * 2 }`, `xs.select { it > 1 }` are `{ |it| ... }`, and the block takes that one parameter, typed as `|x|` would be. The block type must take exactly one argument: under `each_with_index` (two) or `loop` (none), and in a block with a receiver (`Html.() -> Void`), `it` is an error. `it` is a name, not a keyword: a local `it` in scope wins, `it(x)` and `it x` call a method, and outside a block a bare `it` is a call too. In a block that declares parameters (`{ |x| it }`, and `{ || it }`) and in a lambda (`-> { it }`, which declares its parameters), `it` is an error. A nested block that says `it` has its own; when an enclosing block says `it` too, it hides that one, with a warning. There are no numbered parameters (`_1`).
- A block may declare its result type after its parameters, where a lambda declares its: `xs.map do |x: Int| -> String ... end`, `{ |x| -> Int x + 1 }`, `do -> Void ... end` with no parameters. It means what a `def`'s return type means: the block's procedure type has that result (not the body's inferred type), the body's value and every `next` value must conform to it, `-> Void` discards the body's value (and `next value` is an error), `-> Nothing` requires the body to diverge, and the callee's block result must accept it (an expected `Void` accepts any; an inference variable, `map`'s `U`, is bound to it). A union is written as is, `-> Int | String`, with no parentheses, since nothing closes the type but the body.
- `yield` requires a block parameter (named or anonymous), since the block's type comes from its declaration; calling such a method without a block is a compile error, so an optional block is written `&block: ((Int) -> Void)?`: the parameter is then `nil` when the caller gives no block, so the body calls it with `block.call` where it is not `nil` (`yield` cannot run it), and `&block` passes it on to another optional block.
- **Whether a method keeps its block is part of its signature** (as Swift's `@escaping`). An anonymous block (`&:`) does not outlive the call: it is only run with `yield`, or passed on with `&` to another method whose block is anonymous; `yield` in a lambda (or in a block given to a method that may keep it, or a task's) is an error, as is passing `&` to a named `&blk`. A named block parameter may be kept (stored, returned, run later). `yield` in a task's block or a shareable procedure (or a block inside one) captures the named block as `blk.call` would, so the block must then be declared `shareable` (`&blk: shareable () -> R`, [04-concurrency.md](04-concurrency.md) §3). An override cannot turn an anonymous block into a named one, since callers rely on it. A native that keeps its block names it too (`at_exit(&blk)`).
- A block that is only invoked with `yield` (a non-escaping block) is expanded by the compiler without allocating a closure. Only when `&block` **escapes**, by being stored in a variable or returned, does it become a heap-allocated closure.
- `break`/`next`/`return` inside a block mean the same as in Ruby. `next` returns the block's value, `break` exits the call the block was passed to, and `return` returns from the enclosing method (or the innermost lambda around it). A block run in another task (`Task.spawn`, `scope.spawn`, `Task.blocking`, `Task.timeout`) cannot `return` or `break`: no method or call around it is running there to leave; `next value` (or its last expression) gives the task's result. Nor can any block written where a `shareable` procedure type is expected (`&job: shareable (Int) -> Void`): it may run in another task or after its method has returned; `next value` gives its value (a `shareable` lambda's `return` is its own, as any lambda's). A kept block called after its method has returned has no method to return from: a `return` there ends the program with a `RuntimeError` that says so (as `break` from a block whose call has returned).
- `->(x) { }` is the same as a Ruby lambda (strict arity, `return` returns from the procedure). `Proc.new` and `proc` are dropped; procedures are created with `->` or from blocks.
- `&:name` is a compile-time transformation to `{ |x| x.name }`. As with Ruby's `Symbol#to_proc`, the method must be public: a private or protected one is an error, even where `x.name` could call it (`[1].each(&:puts)` is an error too: `puts` is a function, no method of `Int`). It calls the method with no argument and no block, and chooses among the receiver type's methods and extensions as a call does: an extension's method only where its bounds hold (`[[1.5]].map(&:sum)` takes `extension Enumerable[T <: Float]`'s `sum`; `["a".."b"].map(&:size)` is an error, `size` being defined for `Range[T <: Int]`), and an overload that needs an argument or a block is passed over.
- Procedure types are written like `(Int, String) -> Bool`. Passing a block to a method that does not take one is a compile error.

### Blocks with a receiver

A procedure type can name a receiver: `Html.() -> Void` is a block that runs with `self` = an `Html` (Kotlin's `Html.() -> Unit`). Such a block is declared as a named block parameter and run with `instance_exec`, which replaces its `self`; it is how DSLs are built.

```crystal
class Html
  var @parts: Array[String] = []
  def title(s: String) -> Void = (@parts = @parts.push("<title>#{s}</title>"))
  def body(&b: Body.() -> Void) -> Void
    node = Body.new
    node.instance_exec(&b)              # the block's self is `node`
    @parts = @parts.push(node.render)
  end
end

def html(&build: Html.() -> Void) -> Html
  h = Html.new
  h.instance_exec(&build)
  h
end

page = html do
  title "Hello"                         # Html#title
  body do
    p "world"                           # Body#p
  end
end
```

- Inside the block, `self` is the receiver and an implicit-self call is looked up on the receiver first. A method the receiver does not have is looked up on the enclosing receivers and finally on the lexical `self` (so `html { title(page_title) }` reaches the enclosing class's `page_title`); when both have it, the receiver's is called and the compiler warns. An enclosing `self` whose type is a union answers when its members do, each value running its class's method; when only some members have the method, the call is an error naming one that lacks it (as for a union receiver, below), not a step further out. The arguments and block of a call that goes to an enclosing `self` are checked where they are written, so their own implicit calls go out the same way (`outer(foo)`). A block given to a union receiver (`h.with { ... }`, `h: HA | HB`) is checked once per member, with that member's block receiver, and compiled once: an implicit call that one member's receiver answers and another's leaves to an enclosing `self`, that is a function for one member and a method for another, or that chooses another overload of one enclosing `self` per member is an error that says to write the receiver or narrow `h` with `case`; a call or `self` each member resolves on the block's own `self` (its receiver, or the enclosing `self` where its block has none) is accepted, the method chosen by that `self`'s class. The same holds for a block whose receiver type is itself a union (a generic `T.()` block with `T` bound to `P | Q`): an implicit call the receiver answers for one member and leaves to the enclosing `self` for another is an error; one every member answers runs the method of the receiver's class, and `new` builds the receiver's class.
- `@x` refers to the receiver's fields but is only allowed when the block is lexically inside that class's body, like any other field access.
- `return` returns from the enclosing method, `break` from the `instance_exec` call, `next` from the block, and `yield` goes to the enclosing method's block, as in any block.
- `super` is the enclosing method's `super`, run on the method's `self`, not on the receiver (as Ruby's `instance_exec` does): its overloads are those the method's class inherits, whatever the receiver's class, and the block runs it the same whether it is compiled in place or as a closure (the closure reads the method's `self` from a hidden slot, as an implicit call that falls through to it does).
- `instance_exec` is `Object#instance_exec[R](&: Self.() -> R) -> R` (with one- and two-argument overloads), so `5.instance_exec { self * 2 }` is `10`. A block with a receiver and keywords (`&b: Html.(*, id: String) -> Void`) is run by `instance_exec` given them: `h.instance_exec(id: "main", &b)`, with positional arguments before them as a procedure call takes (`h.instance_exec(1, id: "main", &b)`); with keywords, `instance_exec` is a call of the block, so a literal block is checked as the type the arguments make (`5.instance_exec(k: 3) { |*, k| self * k }` is `15`). `yield` cannot run a block with a receiver: name the parameter and call `recv.instance_exec(&name)`. A `->` lambda takes its receiver from the type it is assigned to (`f: String.() -> String = -> { upcase }`).
- The receiver position is contravariant: an `Object.() -> R` block can be passed where `Html.() -> R` is expected; a block with a receiver is not interchangeable with one without.
- A class that includes the marker module `DslScope` keeps nested builders apart: inside a block whose receiver is marked, the receivers of enclosing blocks that are marked too are not implicit (name them), while the enclosing method's `self` stays reachable. This is Kotlin's `@DslMarker`.
- A literal block given directly to `instance_exec` (`h.instance_exec { ... }`) is compiled in place, with `self` replaced by the receiver and no closure created, unless its body creates a closure of its own; a block passed on by name (`&build`) is a real closure.

## 10. Variables and assignment

```crystal
x = 1                  # inferred as Int
x = "one"              # error: a local variable's type is fixed at declaration (reassignment must have the same type)
y: Int? = nil          # with a type annotation
y = 10                 # OK
z := compute()         # declared, with the value's type
a, b = 1, "x"          # multiple assignment (the right-hand side is a tuple [Int, String])
first, *rest = [1, 2, 3]
count += 1
name ||= "anon"        # when name is T?
xs.push!(4)            # xs = xs.push(4): `!` on an immutable value rebinds its receiver
```

- The type of a local variable is determined by its first assignment or its declaration.
- **Explicit declarations.** `y: T = e` declares `y` with the type `T`, and `y := e` with the type of `e` (as `y = e` gives a new name: `y := nil` is `Nil`; widen with an annotation). Either makes a new variable in the innermost scope: the method body, a block, a lambda, a `case/in` arm (its guard and body), a rescue clause or the file's top level (an `if`, `while` or `begin` body is not a scope of its own, so a declaration there is in the enclosing one). A variable of the name already in that scope (declared, assigned, a parameter, an arm's pattern name, a rescue clause's variable) is an error, since a local variable's type is fixed at its declaration. One in an outer scope is hidden until the inner scope ends and is not changed, as a block parameter of its name hides it; the value is read before the declaration, so `y := y + 1` reads the outer `y`. Plain `y = e` keeps Ruby's rule: a new variable when no enclosing scope has `y`, else an assignment to it. A declaration starts a statement (in parentheses too: `p((y := 3))`), for a local only (`@x := e`, `X := e` and `a, b := ...` are errors). A closure keeps the variable it saw: one declared in a `while` body is one variable across iterations, as any local of the loop body, and one in an `each` block is new on each call.

  ```crystal
  total = "none"
  [1, 2].each do |x|
    total := x * 10      # the block's own; the outer `total` is hidden
    p total + 1          # => 11, 21
  end
  p total                # => "none"
  ```
- After an assignment the type is narrowed by **flow typing** (after `y = 10`, `y` can be treated as `Int`). A declaration's initializer narrows as any assignment does: after `a: A = B.new`, `a` is a `B` until it is assigned again, though its declared type, which later assignments must fit, stays `A`. A call's overload is chosen for the narrowed type (§9), so on such a local a subclass's overload that does not override the declared type's method (§3) can be chosen where, through a value typed `A`, it would not:

  ```crystal
  class A
    def narrow(x: Object) -> String = "A#narrow"
  end
  class B < A
    def narrow(x: Int) -> String = "B#narrow"   # an overload: `Int` is narrower than `Object`
  end
  def call(a: A) -> String = a.narrow(3)
  call(B.new)        # => "A#narrow": `a` is an `A` here
  a: A = B.new
  a.narrow(3)        # => "B#narrow": `a` is narrowed to `B`, whose `(Int)` is the most specific
  a.narrow("s")      # => "A#narrow"
  ```
- The rules for variable declaration and scope (a variable assigned inside an `if` is visible afterwards, block parameters are visible only within the block, etc.) are the same as in Ruby. Where such a variable may not have been assigned (after an `if` that assigns it in one branch only, after a `while` that assigns it in its body, in a `rescue` when the body assigns it), it is `nil` as in Ruby, and its type there is nilable: `y = n if n > 0` followed by `y + 1` is an error, while `y + 1 if y` is not.
- Assignment to an `@ivar` is only possible inside `initialize` if the field is immutable.
- `x.foo!(args)` is sugar for `x = x.foo(args)` when the receiver's type is immutable and has no method `foo!`. Immutable here means the built-in immutable types (03-mutability.md §2), tuples, a `data` type or enum, or a class with no `var` field (judged on the receiver's static class: a subclass that adds one does not change the call's reading); a union when every member is, a type parameter when one of its bounds is. On a mutable receiver (a builder, a class with a `var` field, a native such as `IO`), a missing `foo!` is an undefined method, so a `!` call never rebinds a variable holding a mutable object: there it is a method of the object (the builders' change it). A type that defines `foo!` itself, mutable or not, has it called as any method (a library's `insert!` that raises where `insert` returns an error). The receiver must be a local variable or a field, the result must fit its type (`s.size!` is an error), and the value of the expression is the new value. A chain rebinds the same place step by step (`s.strip!.upcase!`). Only the variable is rebound; the old value is unchanged for anything else that refers to it (`b = a; a.push!(1)` leaves `b` as it was), which differs from Ruby's mutating `!` methods: those are the builders' (`sort!` on an `Array::Builder`), called as usual and seen by every alias. The common collection updates (`push!`, `put!`, `add!`, `set!`, `delete!`) run in place when nothing else refers to the collection. The receiver cannot be another object's attribute: `obj.items.push!(x)` is an error, and `obj.items = obj.items.push(x)` copies the array every time (the object still holds it while `push` runs; in a loop that is quadratic). To update a collection another object holds, give that object a method and write `@items.push!(x)` inside it, where the update is in place.

## 11. Expressions and control structures

Same as Ruby: `if`/`unless`/`elsif`/`else`, `while`/`until`, their modifier forms (not `rescue`'s, §12), `case/when`, `case/in`, `begin/rescue/else/ensure`, `loop`, `break`/`next`/`retry`/`return`, `&&`/`||`/`!` (not `and`/`or`/`not`, §1), `..`/`...` (including endless ranges), `&.`, `=>` (rightward assignment / pattern), `in` (pattern test), string interpolation `#{}`, `__FILE__`/`__LINE__`/`__method__` (a `String` in Quarz, a `Symbol` in Ruby).

Different from Ruby:

- **`case/when` and `===`** (#1075, #1085). `when p` (and a value pattern of `case/in`, a literal or a range) tests `p === subject`, as in Ruby, by `p`'s class at run time: `Type#===` is `is_a?` (`when Int`), `Range#===` whether the range covers the subject, `Regexp#===` whether it matches a `String` or `Bytes`, and `Object#===` is `==`, a class's own `==` included. These built-in tests are what `when` runs for such patterns (`Interp::case_eq`, the one function the prelude's `===` natives run too), and no program changes them. A class takes part by defining `===(other: Object) -> Bool`, under `==`'s rule (one `Object` parameter, a `Bool`: it is called with any value); its subclasses inherit or override it. A class pattern (`when Foo`) narrows the subject and counts for exhaustiveness (a `case` whose class patterns cover the subject's type needs no `else`); any other pattern narrows nothing. Refused: `def self.===` and `def_class_method(:===)` (`` `===` on the class side would replace `Type#===`, which `when` uses for class patterns: it cannot be defined ``); an extension's `===` where active at a `when` (`` `when` calls `===` on the pattern's class, not an extension's: ... ``), since `when` calls by the class at run time and never sees it. A pattern whose static type is a procedure type is called with the subject (`p === x` is `p.call(x)`): the procedure takes one positional parameter the subject's type fits and returns a `Bool`, else an error at the pattern (`` `when` calls the procedure with the subject: `(Int) -> Bool` takes `Int`, not `String`; ... ``, `` ... takes 2 arguments ``, `` ... gives `Int`; return a `Bool` from it ``). Whether `when` calls its pattern is decided when compiling: a pattern that may be a procedure or not (`Int | (Int) -> Bool`) is an error, and a procedure that reaches `===` any other way (a pattern typed `Object`, a type parameter) is compared with `==`, never called. A test that is never true is an error at the pattern (#1087): a pattern compared by the built-in `==` (no `===` or `==` of its own) whose type shares no value `==` finds equal with what the arms before it left of the subject, a range whose bounds never equal or compare with it, a regexp over a subject that is neither a `String` nor `Bytes` (`` this `when` compares `Bool` with the subject, an `Int`: they are never equal, so it is never taken; for conditions write `case` without a subject ... ``). "May be equal" follows the built-in `==` (`World::may_equal`): numbers of any class, a tuple and an array, two empty collections, a range by its bounds, a `data` value by its fields; a class with its own `==`, `Object` and a type parameter always may. The written `==`/`!=` of two values never equal, and a built-in search (`include?`, `index`, ...) for a value no element can equal, are warnings by the same rule.
- `for … do … end` is the comprehension expression below; where its value is not used it runs as a loop (nested `each`), building nothing.
- All control structures are expressions (as in Ruby), but if the branches of an `if` have different types, the result is a union type. An `if` without `else` has type `T?`.
- Truthiness is as in Ruby: only `nil` and `false` are falsy. However, a condition that is known from its type to be always true / always false (`if 3`, `if some_int`) produces a warning.
- Variable types are narrowed by `while` and `if` conditions ([02-types.md](02-types.md) §6).
- `break v` in a `while`/`until` loop ends it with the value `v`: the loop's type is `Nil` (its value when the condition ends it) joined with the types of its breaks, and a loop with no normal exit (`while true`) has only the breaks' types (`Nothing` without any).
- `break v` in a block ends the call that the block was given to, with the value `v`: the call's type includes the types of its block's breaks (`xs.map! { break v }`, which is `xs = xs.map { break v }`, stores `v`). `loop { }` without a `break` never returns; with one, it may also end with `nil` at a `StopIteration`. `break` and `next` in a block or a lambda leave it, not a loop around it; `break` in a lambda is an error (use `next` or `return`).

### `for` comprehensions

An expression that flattens nested blocks: it desugars to a chain of `flat_map`/`filter`/`map` (the shape of Ruby's Feature #22132). The body follows `do`, or starts on the next line.

```crystal
def pairs(n: Int, v: Int) -> Array[[Int, Int]]
  for i in 0...n,
      j in 0...n when i + j == v
    [i, j]
  end
end
# => (0...n).flat_map { |i| (0...n).filter { |j| i + j == v }.map { |j| [i, j] } }

for x in xs when x.even? do x * 2 end       # one line
for k, v in hash do "#{k}=#{v}" end          # tuple destructuring, as for block parameters
for u in find_user(id), o in latest_order(u) do [u, o] end   # Result[[User, Order], E]
```

- One iterator uses `map`; with several, all but the last use `flat_map`. `when` filters that iterator's sequence. The right-hand side of `in` and the guard are argument-level expressions (no commas, no modifier `if`).
- The variables are block parameters, so nothing leaks out; later iterators, guards and the body see the earlier variables. The guard's block and the body's block are siblings, so a temporary assigned in a guard is not visible in the body.
- Any type with `flat_map`/`map` (and `filter`, for `when`) works: `Enumerable`, `Range`, `Result` (`flat_map` is an alias of `and_then`; guards are not available). The type is inferred from the desugared expression as usual.
- The body runs once per combination, in order, and its value is the element of the result; `next v` gives `v` for that element, and `return` returns from the enclosing method. `break` inside the body or a guard is a compile error (it could only leave the innermost generated block).
- Where its value is not used (a statement before the last of a body, the last of a body whose value is discarded: a method or block declared `-> Void`, a file's top level), a `for` whose sources all have `each` runs as nested `each` calls instead (`source.each { |x| if guard then … end }`), which build no collection; the body still runs once per combination, in order. With a source that has no `each` (a `Result`), it is the comprehension wherever it is.
- `for` is a contextual keyword: only `for variable in` starts a comprehension.

### Pattern matching

Ruby 3's `case/in` is adopted as is, with static checks added.

```crystal
case event
in Click(x:, y:) if x > 100 then handle_right(x, y)
in Key(code: :escape | :q) then quit
in Key(code:) then type(code)
in [first, *rest] then ...
in { name: String => name, age: Int => age } then ...
in ^expected then ...
in Int | Float => n then ...
in nil then ...
end
```

- Available patterns: value patterns, pin `^x`, alternatives `|`, array patterns (`*rest`, find pattern), hash patterns, `Const(...)`/`Const[...]` (matching the declared fields of the class, `data` or variant), binding `=> name`, guards `if`/`unless`, `nil`.
- `case/in` on `data`/`enum`/union types checks exhaustiveness. If the patterns are not exhaustive, an `else` is required; without either exhaustiveness or `else` it is a compile error. A subject of type `Self` (`case self` in a method returning `Self`) is matched as a value of the receiver's class where a pattern names a class or variant (an enum's `case self` covers its variants); a binding keeps `Self`. `case/in` on a class hierarchy is open, so without an `else` it raises `NoMatchingPatternError` at runtime (with a warning).
- The variables bound by a pattern and the narrowed type of the receiver are statically known within that branch.
- `expr => Point(x:, y:)` raises on failure; `expr in Point` returns a `Bool` and narrows.
- A pattern binds its names only when it matches whole (with its guard): one that fails partway leaves every variable as it was (in Ruby, the names bound before the failure keep their new values). The names a `case/in` arm's pattern binds are the arm's own, as a block's parameters: declared there, shadowing an outer local of the same name, which the arm does not change, and not visible after the arm (after the `case`, the name is the outer local, a method, or undefined). So two arms may bind one name to different types. `expr in pattern` and `expr => pattern` bind into the enclosing scope, as in Ruby, once the whole pattern matched.
- Exhaustiveness is by type, not by value: `in true | false` does not cover `Bool` (write `in Bool`, or add an `else`).
- An alternative pattern (`a | b`) binds no names, as in Ruby ("illegal variable in alternative pattern"): which alternative matched, and so what it bound, is not known after it. `_` there is a wildcard. Match the alternatives in arms of their own to bind in each.
- A class pattern (`Point(x:, **rest)`) takes no `**rest`: an object has fields, not a rest of keys. A hash pattern keeps it (`{a: 1, **rest}`), on a `Hash` (not on a `data` value, for the same reason).

## 12. Exceptions

```crystal
class ParseError < StandardError
  @line: Int
  attr_reader :line
  def initialize(message: String, @line: Int)
    super(message)
  end
end

begin
  parse(src)
rescue ParseError => e
  warn "line #{e.line}: #{e.message}"
  retry if (tries += 1) < 3
rescue IOError, SystemCallError => e
  warn "I/O error: #{e.message}"
else
  puts "ok"
ensure
  cleanup
end
```

- There is no `rescue` modifier (Ruby's `value = risky rescue default`, #1074): it would rescue every `StandardError` the expression raises, a `KeyError` meant as well as a `NoMethodError` from a typo, with no way to name the class. It is a syntax error (`` Quarz has no `rescue` modifier: ... ``): write `begin ... rescue K ... end` naming the class (it is an expression: `value = begin` with `risky`, `rescue KeyError`, `default` and `end` on the lines after it), or use a method's `?` variant where there is one (`[]?`, `first?`, `Date.parse?`), which returns `nil` instead of raising.

- The exception hierarchy follows Ruby (`Exception` > `StandardError` > ...). The argument of `raise` is an exception class, an exception object, or a string (`RuntimeError`). `raise K, message` is `raise K.new(message)`: `K`'s `initialize` (and its fields' defaults) runs, and must take one String (its other parameters optional), else it is an error. `raise K` is `raise K.new("K")` (the class name as the message, `raise ArgumentError`'s message is `"ArgumentError"`), or `raise K.new` when `initialize` takes no String but needs no argument (`raise SystemExit`). Of several `initialize` overloads, the most specific that fits is run, as `new` would. An abstract class, or one that defines or inherits `self.new`, cannot be raised by name: build the exception and raise it. The class is written by name: raising a class value (`k: Type[StandardError]`, `raise k, message`) is an error, for the same reason `k.new` is: `k` may be a subclass whose `initialize` takes other arguments, so which `initialize` runs, and with what, is not known. The ways around it (with a `FooError` whose `initialize` takes a message and a code):

  ```crystal
  raise FooError.new(msg, 42)            # build the exception by name
  e = FooError.new(msg, 42)              # or build it first, raise it later
  raise e

  # Choosing the exception at run time: pass what builds it, not its class.
  def fail_with(make: (String) -> StandardError) -> Nothing = raise make.call("bad input")
  fail_with(->(m: String) { ArgumentError.new(m) })
  ```

- `retry` is directly in a `rescue` clause (not in a block or lambda there, nor in the `ensure` body of a `begin` there, which a jump out of that `begin` runs: as in Ruby). A bare `raise` in a `rescue` clause (also inside a block there, but not in a `def`) re-raises the exception being handled, keeping its backtrace; elsewhere it is a compile error. `raise e` does the same with `rescue E => e` (also with `rescue A, B => e`). A clause's variable (`rescue E => e`) is the clause's own, as a block's parameter is: declared there with the clause's class (`A | B` for `rescue A, B => e`), it shadows an outer local of the same name, which the clause does not change, and the `else` and `ensure` bodies and the code after the `begin` do not see it (in Ruby it is a local of the method). So separate `begin`s may each bind `e` to another class. A `rescue` class is a run-time test, which sees the class and not its type arguments ([02-types.md](02-types.md) §7): `rescue MyErr[Int]` is an error, and a generic exception class (`class MyErr[T] < AppError`) is rescued through a non-generic superclass (`rescue AppError => e`).
- Exceptions are handled within the task that raised them. The handling of exceptions that escape a task is described in [04-concurrency.md](04-concurrency.md).
- Exception objects must be Shareable (because they propagate to other tasks; not enforced yet).
- The type of `raise` is `Nothing` (the bottom type), so narrowing such as `x = arg || raise ArgumentError` is possible.

## 13. String, array and hash literals

```crystal
s  = "name: #{name}\n"     # String
s2 = 'raw \n'
s3 = <<~EOS
  heredoc
EOS
a  = [1, 2, 3]             # Array[Int]
t  = [1, "a"]              # [Int, String]: elements of different types make a tuple (02-types.md §5)
h  = { name: "alice", age: 30 }     # Hash[Symbol, String | Int]
h2 = { "a" => 1, "b" => 2 }         # Hash[String, Int]
r  = 1..10                 # Range[Int]
set = Set[1, 2, 3]         # Set[Int]
bytes = b"\x00\xff"        # Bytes (binary)
```

- Strings are always UTF-8 and immutable. Binary data is a separate type, `Bytes`.
- A Bytes literal holds ASCII and escapes only. `b"..."` reads escapes as a double-quoted string does (`\xff`, `\377`, `\0`, `\n`, `\t`, `\e`..., and `\uXXXX`, four digits, for an ASCII character), without interpolation; `b'...'`, as Ruby's single quotes, reads only `\\` and `\'`, any other backslash being itself. A character beyond ASCII, written or as `\u00e9`, is an error, as in Python and Rust: binary data is not text, and `"é".to_bytes` gives the UTF-8 bytes of text.
- `Array`/`Hash`/`Set` created from literals are immutable: updates return new values. The empty literals `[]` and `{}` take their element types from the context ([02-types.md](02-types.md) §5).
- The keys of `{ a: 1 }` are `Symbol`s; the keys of `{ "a" => 1 }` are `String`s. Mixing them gives `Hash[Symbol | String, Int]`.

## 14. FFI

```crystal
extern "C"
  def strlen(s: CString) -> SizeT
  def getpid -> Int32
end

puts strlen("hello")
```

C functions can be declared and called directly. There are FFI types such as `CString`, `Pointer[T]` and the fixed-width integers. C functions that may block are called inside `Task.blocking { }`. (FFI is planned: the parser accepts `extern "C"` blocks, but the checker rejects them, and the FFI types do not exist yet.)
