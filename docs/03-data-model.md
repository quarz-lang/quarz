# Data Model and Immutability

The principle in Quarz is "values are immutable by default; mutability is explicit and task-local". This principle supports both the safety of concurrent programming (no shared mutable state) and execution efficiency (uniqueness detection via reference counting lets immutable values be updated in place).

## 1. Everything Is an Object

As in Ruby, integers and `nil` are objects with methods (`3.times`, `nil.to_s`). The representation, however, is chosen by the compiler. Small `Int` values are tagged immediates, `Float` is an unboxed double wherever the type is statically known, and `Bool`/`Nil` are immediates. Only strings, collections, instances of user-defined classes, `Integer`s and closures live on the heap.

## 2. Immutable Built-in Data

The following types are **immutable**. There are no methods that modify a value; there are only methods that return "the modified new value".

| Type | Implementation | Main "update" operations (return a new value) |
|---|---|---|
| `String` | Flat UTF-8 byte sequence (at most 14 bytes inside the value itself) | `+`, `*`, `sub`, `gsub`, `upcase`, `strip`, `insert`… |
| `Array[T]` | Flat vector (an array of only `Int`s or only `Float`s stores machine words) | `push`, `pop`, `shift`, `unshift`, `set`, `insert`, `delete_at`, `+`, `map`, `select`, `sort`, `concat`… |
| `Hash[K, V]` | Hash table that keeps insertion order (one whose keys and values are all `Int` is stored unboxed) | `put`, `delete`, `merge`, `update`, `select`, `transform_values`… |
| `Set[T]` | Hash set that keeps insertion order | `add`, `delete`, `\|`, `&`, `-`… |
| `Range[T]`, `Tuple`, `Symbol`, numbers, `Bool`, `Nil`, `Regexp` | | |

These flat structures are the design, not a stage on the way to persistent ones. An update is in place when the reference is unique, as below, and otherwise copies the whole collection, in O(n). The unique case is the common one, and flat storage serves it best: a lookup or an index touches one contiguous block, and compiled code reads an element directly. Persistent collections, which share structure between versions so that updating a shared value costs O(log n) (an insertion-ordered persistent map being an intricate structure), may be added later as separate types where the sharing is the point, if a use shows the need; nothing is planned.

```crystal
a = [1, 2, 3]
b = a.push(4)        # a is still [1, 2, 3], b is [1, 2, 3, 4]
h = { name: "alice" }
h2 = h.put(:city, "Paris")
s = "abc"
t = s + "d"
```

Of Ruby's destructive methods (`push`/`<<`/`[]=`/`sort!`/`map!`/`concat`/`delete`/`clear`/`gsub!`…), the immutable types only have the "return a new value" versions. `<<`, `[]=` and `!`-suffixed methods are not defined on immutable types: on them `x.foo!` is sugar for `x = x.foo` ([01-syntax.md](01-syntax.md), assignment), which it is only on an immutable receiver (these, a `data` type, an enum, a class with no `var` field). If you write `arr << x`, the compiler reports an error suggesting that you use `Array::Builder` or write `arr = arr.push(x)` (likewise `<<` on `Set`, `String` and `Bytes`, and `[]=` on `Array` and `Hash`).

Discarding the result of a pure method produces a warning: today the methods of the built-in immutable types (`Array`, `Hash`, `Set`, `String`, `Bytes`, and `Enumerable`/`Comparable` on them) that take no block, so `xs.push(1)` or `xs.sort` as a statement is reported. Marking other methods or types is planned.

```crystal
arr.push(4)          # warning: result unused. arr does not change
arr = arr.push(4)    # OK
```

### Complexity and "update in place when unique"

An update of a shared collection copies it, in O(n). Since Quarz's memory management is reference counting ([05-execution.md](05-execution.md) §5), if there is only one reference to `arr` at the point of `arr.push(4)`, the **original array's storage is updated in place** instead of creating a new array.

```crystal
def collect(n: Int) -> Array[Int]
  acc: Array[Int] = []
  n.times { |i| acc = acc.push(i * i) }   # acc always has exactly one reference → appended in place every time, amortized O(1)
  acc
end
```

Passing a value on does not add a reference when the variable is not read again: the value moves into the call, and a parameter takes it over. A helper that returns the updated collection keeps it unique, so this loop is linear as well:

```crystal
def add(xs: Array[Int], v: Int) -> Array[Int] = xs.push(v)

ys: Array[Int] = []
n.times { |i| ys = add(ys, i) }   # ys moves into add, xs.push updates it in place
```

This is the same technique as "functional but in-place" in Lean 4 / Koka, and it lets straightforward Ruby-style loops run about as fast as with a mutable array. If the reference is shared, it automatically falls back to copying the collection, so the semantics always remain immutable.

## 3. Builders (Mutable, Task-Local)

For complex construction, the boundary with FFI, and algorithms that genuinely need mutation (heap sort, the visited set in a graph search, and so on), mutable versions of the types are provided.

```crystal
buf = String::Builder.new
buf << "hello" << " " << "world"
buf.drain                           # => "hello world" (O(1): hands the contents over, leaving buf empty)

squares = Array.build do |b|        # b: Array::Builder[Int]
  10.times { |i| b << i * i }
end                                 # => Array[Int]

index = Hash.build do |b|           # b: Hash::Builder[String, Int]
  words.each_with_index { |w, i| b[w] = i }
end

str = String.build { |b| b << "x" * 3; b << "y" }
```

- Builders have almost the same API as Ruby's mutable `Array`/`Hash`/`String` (`<<`, `[]=`, `push`, `pop`, `sort!`, `map!`, `delete`, `clear`, `concat`…). Destructive methods return `self`. Their `!` methods are the destructive ones, seen by every alias of the builder; `!` on an immutable value rebinds the variable instead.
- `drain` extracts the immutable value in O(1) on every builder (`Bytes::Builder` and `Set::Builder` included): it hands the contents over and leaves the builder empty, ready to be filled again. Two limits: a `String::Builder` or `Bytes::Builder` may copy contents of less than 32 KiB, so that the value keeps no spare room (for larger ones the spare room is given back by the platform's allocator, which moves nothing with glibc); and an `Array::Builder` whose elements are all `Int`, all `Float` or all objects converts them to the array's own form, in O(n) (#1990). The conversions (`to_a`, `to_h`, `to_s`, `to_set`, `to_bytes`) and `snapshot` copy (O(n)) and leave the builder as it was, as a conversion does on any other type (#1571): a function written for an `Enumerable` or an `Object` does not empty the builder it is given.
- Builders are **not Shareable**. Sending one over a channel, capturing one in a `Task.spawn` block, putting one in an `Atom` or making one a constant are compile errors, and a class with a Builder field is not Shareable.
- In the `Array.build { }` form, the compiler can guarantee that the Builder does not escape the block, and can optimize the allocation.

## 4. Immutability of User-Defined Classes

```crystal
class Node
  @value: Int
  @children: Array[Node] = []
  def initialize(@value: Int, @children: Array[Node] = []); end
  def add(child: Node) -> Node = Node.new(@value, @children.push(child))
end

class Counter
  var @count: Int = 0
  def increment -> Void
    @count += 1
  end
end
```

- Fields are immutable by default. They are assigned in `initialize` and cannot be changed outside it.
- `var @x: T` makes a field mutable. An object with mutable fields is a **mutable object**.
- A mutable object can only be used inside the task that created it (§5; not yet enforced everywhere: a task's result is not checked).
- All fields of a `data` are immutable; `with` creates "a copy with some fields changed".

The Ruby-style design of "line up `attr_accessor`s and change state through setters" requires writing `var` in Quarz, making the intent explicit. The number of `var`s is a measure of how risky a class is with respect to concurrency.

### Lifetimes and `deinitialize`

Memory is reference counted ([05-execution.md](05-execution.md) §5), so a value is released when its last reference goes, and most values are released at their last use. A variable holding a value whose release can be observed lives to the end of its scope instead, as in Swift (since 5.7), C++ and Rust:

```crystal
class TempFile
  @path: String
  def initialize(@path: String) end
  def deinitialize
    File.delete(@path)
  end
end

def with_scratch -> Void
  f = TempFile.new("/tmp/scratch")
  File.write("/tmp/scratch", "data")   # f is not used after this line,
  run_tool("/tmp/scratch")             # but the file is still there
end                                    # here f goes, and the file with it
```

- `def deinitialize` (no parameters; in a class, not in a module, a `data` type, enum, built-in value class, extension or exception class) runs when an instance's last reference goes, once: nothing else may call it (01-syntax.md §3) but `super` directly in a subclass's `deinitialize`, which chains its parent's. An exception it raises is reported on standard error as a warning and goes no further.
- What runs `deinitialize` is never copied, so that what it owns is released once, as Swift allows `deinit` only on classes, which are shared rather than copied, and on noncopyable types. Classes are reference types: assigning or passing an instance shares it. The copies there are, are refused: `dup` of such an instance is an error (at compile time when the receiver's type says so, a `TypeError` otherwise: an instance of a subclass, a type parameter's value), and `Task.blocking`, which copies what its block uses to the helper thread, raises an `ArgumentError` for one, in what the block uses, returns or raises. `data` types and enums are copied freely by the implementation (held in place in a field, not allocated, returned by `with`), and an exception is copied when raised while referred to (06-stdlib.md), so neither has a `deinitialize`. (Open question: a noncopyable value type, as Swift's `~Copyable`, for what a compile-time check of use after release would need; not planned.)
- A local variable, parameter or block parameter lives to the end of its scope (the method, each pass of the block, or a file's top level, where a variable a block captured goes too, unless a block kept past it holds the top level's variables; an `at_exit` block or a handler holds copies), or until it is reassigned, when its type may hold such a value: any class or module type (a subclass may define `deinitialize` or hold an IO handle, and subclasses are not looked at, as for Shareable), a procedure (what it captured), an `Enumerator`, a `Task` or `Task::Scope` (a failed task holds its exception, a scope its tasks and their closures), a type parameter, and a built-in collection, `data` type, enum, union or tuple holding one of these. `Int`, `String`, `Array[Int]` and `data Point = (x: Float, y: Float)` are released at their last use, and the in-place updates of §2 are unaffected. So a server socket used only to learn its port stays open: `server = TCPServer.new(host, 0); port = server.local_address.port` and the rest of the method can connect to it.
- A temporary of such a type (a statement's unused value, `Lock.new(..)` on its own line; a receiver or an argument made for one call) is released somewhere from its last use to the end of the scope it is in (the method, or the pass of the block: on a normal end a pass's temporaries are gone when the pass ends, as a method's are when it returns), and, when an exception, a `break` or a `return` leaves the code it is in, before whatever catches that flow goes on (a `rescue`, an `ensure` body, the caller; below): at which point is not specified. One returned from the method lives on with the caller.
- `deinitialize` runs where the release happens when that is the end of a scope, the point a temporary goes at, or the reassignment of such a variable that no block captures (the old value goes there, even when it was last read earlier, by a loop over it, say). The reassignment of a variable a block captures releases the old value there, and its `deinitialize` runs there or, at the latest, when the method returns or at the next end of a scope: which is not specified (#1970; at once where the block was copied into the method). For any other release elsewhere (an element dropped from a collection), `deinitialize` runs when the method that released the value returns, or at the next end of a scope, whichever comes first. A scope also ends when an exception, `break` or `return` leaves it: what it releases is finalized before whatever catches that flow runs (#1232). An argument that a call's caller made for it alone, a temporary, is among them (so is a `yield`'s argument): it is released before the caller's handler runs, and, where a parameter of the callee took it and a `break` out of the block given to the call ends the call, before the caller goes on (#2102; a positional argument past the sixty-third, or a keyword argument past the sixty-fourth, may go later). An argument passed beside a splat, and an element written in an array or hash literal that is the argument, are taken by no parameter: on a `break` they are the caller's temporaries, released as on a normal end (#2106). So is the receiver made for a call alone when an exception leaves: it is released before the caller's handler runs. A `break` out of the call's block ends the block and the callee, not the code of the caller that the receiver is a temporary of: the receiver is then released as on a normal end, somewhere from its last use to the end of the scope it is in, and a method copied into its caller and one that is called may release it at different points (#2104). While a stack exhaustion (`SystemStackError`) goes out, the `deinitialize`s of what it released wait for the next point past it (a call's end or a statement's), since at the depth the stack ran out at they might exhaust it again. The first use of a constant whose initializer has yet to run is such a point too, and for anything that waits: what waits for its `deinitialize` then runs before the initializer starts, not inside it, so it may use that constant as any code may (#2065). A `deinitialize` that the initializer itself brings about (it releases the object, whose scope ends before the initializer does) and that uses the constant fails as any use of a constant by its own initializer does (`RuntimeError`, reported as a warning as above): the constant has no value yet. A `deinitialize` runs on the worker that dropped the last reference, as part of the task running there.
- **What is guaranteed, and what is not** (#2060). Guaranteed: `deinitialize` runs once, when the last reference goes; a variable whose release can be observed lives to the end of its scope, where on a normal end its value is released, or to its reassignment, where the old value is released; what an exception, a `break` or a `return` releases is finalized before whatever catches that flow (a handler, the caller) goes on, but for a stack exhaustion (above). When an exception, a `break` or a `return` leaves the code a handler (`rescue`, an `ensure` body) covers, the handler, where it runs (a `rescue` only for an exception), runs after that code's temporaries went (on a normal end an `ensure` body may run before them); the variables of the scope the handler is in live on to the end of that scope, whether or not anything still reads them. Not specified: the order among the values one flow releases (the variables of one scope, a variable and a temporary, the scopes an exception, `break` or `return` ends at once: an inner scope's values need not go before those of the scope around it; the fields of one object, or the elements of one collection, that are released together); the point a temporary is released at, within the bounds above; and that any of these is the same under `quarz run`, in compiled code and in the REPL, or for a method the compiler copied into its caller and one it calls. What needs an order is written with `ensure` or a block-taking API (below). Known exceptions to what is guaranteed: where a `return` or a `break` leaves through an `ensure`, a temporary that is made after it in code that runs again (a loop's body, a `rescue` clause that retries), and holds a value from an earlier round, may be released after the `ensure` body (#2134; a variable of a block the jump ends is released before it); in the REPL and in code run at compile time (14-metaprogramming.md), neither of which runs the passes over the whole program, a temporary that an exception leaves behind in the code a handler covers is released at the end of its function, after the handler (#1995); a task that ends releases its `Task::Local` bindings, and its value when nothing holds the task any more (it was spawned and let go), as part of itself, but the value of a task that something still holds when it ends is released where that holder lets the task go, even when the holder never reads it (a scope its child, a test of `quarz test` the tasks spawned in it, a statement's temporary: #2220); and when a holder on another worker lets go just as the task ends, the last reference may be left to the task's worker after its last finalize point, where the value is finalized only once a later task runs there, and never if none does (#2219). A `deinitialize` may take a handle of the task it runs in (`Task.current`) and pass it on; one that runs once the task has given its value up (the value's own, or another finalized at that point) hands on a task whose `await` gives nil, the value being what is finalized. (The REPL's top-level variables live as long as the session, which is their scope.)
- An object in a cycle that nothing else refers to (two objects pointing at each other, an object holding a procedure that captures it) is released by the cycle collector (05-execution.md §5), not where its last outside reference went: its `deinitialize` runs at a later call boundary, with the rest of the cycle still intact, and in no particular order among the cycle's objects.
- An `initialize` that fails (raises, or is left by a `break` or `return` out of the block given to `new`) runs the object's `deinitialize` only if it fails after the object became usable, as Swift runs `deinit` only when an `init` fails after its first phase. The object is usable from where it may be used: where all of its fields that need assigning are assigned on every path to it, as the checker sees them (01-syntax.md §3, "A field is never seen before it is assigned"; an exception raised after which an `ensure` assigns the last of them fails before that point), its own and the inherited ones (a subclass assigns its own before `super`, so when the superclass has such fields, the point is in the superclass's `initialize`, and a failure after `super` returns runs it). Before that point nothing has seen the object: its `deinitialize`, which may read any field, does not run, and the fields already assigned are released as any value is (their own `deinitialize` runs). After it, the object may already be held elsewhere: its `deinitialize` runs when the last reference goes, as for any object. A field default or a parameter default that raises fails before that point (as Swift evaluates default arguments before the `init` runs).
- When the program ends (its end, an uncaught exception, `exit`), the top level's values are finalized first and the `at_exit` blocks run after (#2062; but for a stack exhaustion, above, and for what an `at_exit` block itself holds). Objects still referenced when the program exits are not finalized. Use `ensure` (or a block-taking API, `File.open(path) { }`) for what must happen at a definite point; `deinitialize` is for releasing what an object owns.

## 5. Shareable

A type is `Shareable` when its values **can safely be passed to another task**. For `data` and `enum` types the compiler derives it from their fields; a class declares it with `include Shareable` (or inherits it), and the compiler checks the class and every subclass against the rules where each is defined. A class is not Shareable just because its fields are: a subclass could add mutable state, and a value of the class's type may be of the subclass.

Shareable:

- `Nil`, `Bool`, numbers, `Symbol`, `String`, `Bytes`, `Regexp`, `Range[T]` (T Shareable), class values (`Type[T]`, a `Shareable` as `Type` includes it)
- Immutable collections `Array[T]`/`Hash[K, V]`/`Set[T]`/tuples (all element types Shareable): a built-in special case, Shareable by their arguments; seen as `Shareable` or a module that includes it (`x: Shareable = [...]`), only when those are, as for a generic `data` type (a tuple by its elements: `[counter, 1]` is no `Shareable`). A run-time test (`is_a?`, `in`, `as`) against `Shareable` or a module that promises it sees the class only, so it is a compile error on a value whose Shareability depends on what it holds (a collection, a tuple, a generic `data` type or enum, or `Object`, a module or a parameter that may be one): "cannot be checked at run time"
- `data` types (all fields Shareable), `enum` types (all variants' fields Shareable); a generic one when its fields are with its type arguments put in (`Box[Int]` for `data Box[T] = (v: T)`, but not `Box[Counter]`; `data Ops[T] = (f: shareable (T) -> Int)` is Shareable whatever `T` is, a `shareable` procedure type being Shareable for any parameter type, and so is a variant without fields, `L::Nil[Counter]`). A class that promises Shareable is Shareable whatever its type arguments (below), so a field of a generic `data` type it holds is judged so too (`@ops: Ops[T]?` in a `class Query[T]` that includes `Shareable`). Such a type is a `Shareable` without including it (`x: Shareable = Point.new(1, 2)`, `[Point.new(1, 2)]`), and a non-generic one answers `is_a?(Shareable)` at run time too
- Classes that include `Shareable`, directly or through an ancestor or an included module: each must have no `var` fields and only Shareable fields, and so must every subclass, or its definition is an error (`class Oops < RuntimeError` with a `var` field is one: `Exception` includes `Shareable`). The promise holds for every instance, whatever its type arguments: a type parameter a field's type uses must be bounded by a Shareable type (`Shareable`, a class or module that includes it, a Shareable `data` type, enum or built-in value class, or another such parameter), so `class Holder[S]` with `include Shareable` and a field `@y: S` is an error until `S <: Shareable`. (a parameter that cannot make the field non-Shareable needs no bound: `@t: Type[T]`; an F-bound `U <: B[U]` with `B` promising is Shareable). A generic `data` type or enum that takes the promise from a module (`include Sendable`, not `Shareable` itself) follows the same rule, since the module's methods see its values as the module's type, which carries no arguments. Hence a value of a type that includes `Shareable` is Shareable, and an upcast keeps it so
- `Channel[T]`, `Task[T]`, `Atom[T]`, `Task::Scope` (these are internally synchronized)
- A value whose type is not yet known where a Shareable is required (sent on a channel, captured or returned by a task block, given to `Channel.new`/`Atom.new` without type arguments, wrapped in a generic `data` type seen as `Shareable`) is an error: what decides its type later might not be Shareable, and the value has crossed already. Annotate it (`a: Array[Int] = []`; `Channel[Int].new` rather than `Channel.new` when nothing before decides the element type). A call with overloads is not silently given another of them for it: when one is refused only because such a type is not yet known, the choice is made again as if it were known, and where that chooses another method, or ties the first choice with another, the call is an error asking for the annotation (the tie is judged as if every such type were Shareable; an argument still being inferred takes the first declared overload that fits, docs/01 §9, but not in the choice made as if known, which keeps its ranking: an overload that fits only once the type is known, and is then chosen or tied with, is that error in every order of the declarations; one that is then beaten by an overload that fitted without knowing the type is not taken, and overloads that all fit without knowing the type are no error).
- Shareable procedures, `shareable (A) -> R` ([02-types.md](02-types.md) §9): a block or lambda written where one is expected captures by value, like a `Task.spawn` block, so its captured values must be Shareable and it cannot assign them. A `yield` in it runs the method's block, a capture too: it is an error unless that block is declared `shareable`. Other procedure types are not Shareable
- Exception objects (`Exception` includes `Shareable`, so every exception class is held to the rules)
- `IO` handles (the standard streams, open files, sockets): the runtime serializes access

Not Shareable:

- The various Builders
- `Enumerator` (it has a position, and its receiver may be a mutable object)
- Classes that do not include `Shareable` (whatever their fields); including it is an error for one with `var` or non-Shareable fields
- Modules that do not include `Shareable`; a module that does can only be included by Shareable classes. An `extension` that includes it holds its target to the rules of a class's own `include Shareable`, its type parameters by the extension's bounds (`extension Box[T]` with `include Sendable` is an error for `class Box[T]` holding a `@v: T`; `class Box[T <: Shareable]` may include `Sendable` itself, while the bounded `extension Box[T <: Shareable]` is what 0.1.0 does not support, #1899), and every subclass of the target too, wherever it is declared (another cog, an extension under `using`): the extension makes their values values of the module, which another task may hold. A subclass is judged with its own fields (`class Holder < Box[Counter]` holding a `@c: Counter`, under `extension Box[T]; include Sendable`, is refused)
- Procedures that capture Builders or mutable objects, procedures that assign to outer local variables

Where Shareable is required:

| Place | Reason |
|---|---|
| `T` of `Channel[T]` | Sent to other tasks |
| Variables captured by `Task.spawn`/`scope.spawn` blocks | Executed in a new task |
| `T` of `Atom[T]` | Read and written from multiple tasks |
| Constants | Visible from every task |
| `T` of `Task[T]` (return value) | Passed to another task via `await` (the `Task.spawn`, `scope.spawn` or `Task.blocking` block's result) |
| Exceptions | Propagate across task boundaries |

```crystal
counter = Counter.new            # mutable
Task.spawn { counter.increment }      # error: Counter is not Shareable

total = 0
Task.spawn { total += 1 }             # error: a spawn block cannot assign to outer variables

n = Atom.new(0)
Task.spawn { n.update { |v| v + 1 } } # OK

class Account
  include Shareable              # a promise, checked here and in every subclass
  @inbox: Channel[Msg]
end
class Audited < Account
  var @count: Int = 0            # error: `Audited` must be Shareable
end
```

To pass a mutable object to another task, convert it to an immutable value. A Builder's `drain` hands its contents over (§3).

**Three notions, decided in three places.**

- **Shareable** is a property of a type, decided at compile time by the rules above. It is what `Task.spawn`, `shareable` procedures, channels, atoms and constants require. A test of a value against `Shareable` (`is_a?`, `in`, `as`) sees its class only, so it is a compile error on a value whose Shareability depends on what it holds (above).
- **`shareable?`** (`Object#shareable?`) is a property of a value, decided at run time by looking at it all the way down, in time linear in its size:
  - a collection, tuple or range is Shareable when every element is;
  - a `data` value or enum variant when its type is Shareable by its fields, or, for a generic one, when what its fields hold is;
  - an instance of a class when the class includes `Shareable`;
  - `Atom`, `Channel`, `Task` and exceptions are; builders are not;
  - a `shareable` procedure (a block or lambda written where one is expected, an `&:name` given there, a task's block) when what it holds is: the values it captured, and its creator's `self` and method block when its body uses them. Its copy keeps neither when the body does not, so a `shareable` lambda written in a method of a non-Shareable class that does not use `self` answers by its captures alone, as `Task.spawn` accepts such a block (#706). So an object with `deinitialize` whose method spawns a task that does not use `self` may be released, and its `deinitialize` run, before that task ends. Any other procedure is not, whatever it captures.

  It answers true for every value whose type is Shareable. It may answer true where the type is not, which is what it is for: `[1, 2]` held as an `Array[Object]` is Shareable, and `Box[Int]` answers true although `is_a?(Shareable)` cannot be asked of it.
- **Copyable to a helper thread** is what `Task.blocking` needs, checked at run time when the block is sent. The helper thread runs a program of its own, made from the caller's program image (`transfer::run_on_thread` loads it with its own symbols, constants and scheduler). So a value crosses by being copied there and copied back, never shared, and a value that belongs to the caller's program cannot cross: a `Channel`, `Atom`, `Task` or scope (its waiters are the caller's tasks), an IO handle, a `MatchData`, and an instance of a class with `deinitialize` (the copy would be released twice). These are refused with `ArgumentError` even though they are Shareable. That check and `shareable?` are one walk over the value with two rules (`transfer::walk`).

## 6. Equality and Identity

- `==` is **structural equality**. It is generated automatically for `data`/`enum`, element-wise for collections, and defaults to identity for user classes (overridable: a class's own `==` takes an `Object` and tests the class itself, 01-syntax.md §3).
- `hash` is defined consistently with `==`. Generated automatically for `data`/`enum`/collections.
- `equal?` is identity, and cannot be redefined. Do not attach meaning to the identity of immutable values; the implementation is free to share or copy equal values (interning of small strings, returning `self` from `with` when no field changes, and so on).
- `eql?` is dropped. Static typing turns confusions like `{ 1 => "a" }[1.0]` into type errors, so the single pair `==`/`hash` suffices.
- `Hash` keys and `Set` elements must be `Hashable` (have `==` and `hash`). They do not need to be Shareable, but as in Ruby, be aware that using a mutable object as a key means its `hash` may change. (There is no `Hashable` constraint yet: every value can be a key.) Keys compare by `==` and hash by `hash`: the built-in values, and `data`/`enum` values by their fields, as they always do; an instance of a class with its own `==` or `hash` (not an extension's, which takes no part in dynamic dispatch, 01-syntax.md §7) by calling them, the key looked up being the receiver of `==` (a `data` type or an enum defining them is compared so too, not by its fields); an exception as the same exception as its copies (06-stdlib.md); any other class's instances by identity. A class that defines one of `==` and `hash` but not the other gets a warning, since equal keys must hash the same. What they raise is raised by the operation that used the table. An update in place (`Hash#put`, `Hash::Builder#[]=`, `Set::Builder#<<`, ...) of a key that may run them (such an instance, or a value holding one) hashes the key once and looks it up while the table is only read, then places it without hashing or comparing again: what they raise leaves the table as it was, and they may read the builder being updated (changing it raises a `RuntimeError`). An update of several keys (`merge!`) stops at the first that raises. A key changed after it went in, so that its `hash` changed, may no longer be found, as in Ruby. Everything else that looks for a value asks the element's own `==`, with the element as the receiver, as Ruby does: `include?`, `index`, `rindex`, `find_index`, `count`, `delete`, `Hash#value?` and `Hash#key`, and `Array#==` and `Hash#==` compare elements and values so (keys as keys compare).

## 7. Strings

- `String` is always a valid UTF-8 sequence and is immutable. Ruby's multiple encodings do not exist. Other encodings are handled with `Bytes`, `String#encode` and `Bytes#decode` (UTF-8, ASCII, ISO-8859-1; an `Encoding` module is planned).
- `size`/`[]`/`each_char` work in code points, `bytesize` in bytes (`byteslice` is planned), and `graphemes` in grapheme clusters. O(1) indexing of ASCII-only strings through an internal flag is planned.
- String interpolation `"#{a}#{b}"` and chains of `+` are combined by the compiler into a single buffer allocation.
- `Symbol` and `String` are distinct types. Convert with `to_sym`/`to_s`.

## 8. Rewriting Ruby Idioms

| Ruby | Quarz |
|---|---|
| `arr << x` | `arr = arr.push(x)`, or `Array.build { \|b\| b << x }` |
| `h[k] = v` | `h = h.put(k, v)` |
| `h[k] \|\|= []` | `h = h.put(k, h.fetch(k, []))`, or `h.fetch(k) { [] }` |
| `str << "x"` | `String.build { \|b\| b << "x" }` |
| `arr.sort!` / `arr.map!` | `arr = arr.sort` / `arr = arr.map { }` |
| `arr.delete(x)` | `arr = arr.delete(x)` |
| `obj.freeze` | Unnecessary (immutable by default) |
| `obj.dup` | Unnecessary for immutable values (`dup` returns a built-in immutable value as it is) |
| `Struct.new(:a, :b)` | `data X = (a: T, b: U)` |
| `attr_accessor :x` | `var @x: T` + `attr_accessor :x` |
| `@cache \|\|= compute` | `var @cache: T? = nil` + `@cache \|\|= compute` (`Lazy`/`memoize` are planned) |
| `$stdout.puts` | `STDOUT.puts` |
| `@@count += 1` | `COUNT = Atom.new(0)` + `COUNT.update { \|n\| n + 1 }` |

## 9. Alternatives Not Adopted

- **Rust-style ownership and borrowing**: lets the type system track "moves" of mutable objects, but loses the Ruby feel. Quarz simply confines mutable objects to a task and requires conversion to an immutable value when crossing the boundary. Since freezing a Builder is O(1), we judged the practical loss to be small.
- **Erlang-style deep copying of messages**: immutable values can be shared, so copying is unnecessary.
- **Dynamic per-object immutability via `freeze`**: immutability does not appear in the type, so it cannot be used for static checking.
- **Mutable collections by default with `freeze` recommended**: improves compatibility with Ruby but is not "safe by default". Keeping Ruby's mutable API intact on the Builder side keeps the rewriting burden low.
