# Concurrent Programming

Quarz's concurrency model consists of three parts.

1. **Tasks** — lightweight threads corresponding to goroutines / Erlang processes. They are M:N scheduled, and hundreds of thousands can run at once. (Currently a task stays on the worker thread it starts on; see §7.)
2. **Channels** — typed message queues. All communication and synchronization between tasks goes through them.
3. **Atom** — a shared cell holding an immutable value. Updated via CAS, so multiple tasks can read and write it safely.

And there is one rule that spans the whole language: **mutable objects never cross task boundaries** ([03-data-model.md](03-data-model.md) §5). This eliminates data races at compile time. The language provides no locks (a `Mutex` for FFI purposes, in an `FFI` module, is planned along with FFI).

## 1. Tasks

```crystal
t = Task.spawn { heavy_computation(42) }   # Task[Int]
puts t.await                          # wait for completion and receive the value

Task.sleep(100.ms)
Task.yield                            # yield to other tasks
Task.current                          # the current Task
```

- `Task.spawn { }` creates a new task, registers it with the scheduler, and returns immediately. The `T` in the returned `Task[T]` is the type of the block.
- The block **captures by value**. Outer local variables are copied at the time of `Task.spawn`, and the block cannot assign to outer variables. Every captured value must be Shareable, and so must `self` when the block uses it (its fields, its methods, or `self` itself): a `Task.spawn` block in a method of a mutable class cannot touch the object. Calling `Kernel`'s built-in functions (`puts`) and functions (top-level `def`s, which have no `self`, 01-syntax.md §2) does not use it. A `yield` runs the method's block, which the block then captures: the method must declare it `shareable` (`def each_in_tasks(&blk: shareable (Int) -> Int)`), or the `yield` is an error that says so. A block for a parameter of a shareable procedure type (`&job: shareable (Int) -> Void`) captures the same way, so that a method can run it in tasks of its own ([02-types.md](02-types.md) §9). So does an `at_exit` block, which runs after the main code, outside every task, while other tasks may still be running (`Kernel#at_exit(&blk: shareable () -> Void)`): its captures are copied when `at_exit` is called, so `count = 0; at_exit { puts count }; count = 3` prints 0, where Ruby prints 3. Their block parameters say so (`&blk: shareable () -> R`), so a procedure passed with `&` (`Task.spawn(&f)`, also to `Task.blocking` and `scope.spawn`) must be a `shareable` one (`f: shareable () -> Int = -> { ... }`), whose captures were checked so where it was made.
- `await` waits for the task to complete and returns its value. If the task ended with an exception, that exception is re-raised on the side that called `await`.
- Tasks switch cooperatively, as in Kotlin: only at operations that wait (a channel operation that must wait, `sleep`, `await`, IO) and at `Task.yield`. A loop that does neither, `loop` or `while` alike, keeps its worker until it finishes; the other workers go on running their own tasks (§7). The compiler inserts no safepoints. Switching at safepoints (method entry, loop back-edges, allocation), so that a computational loop cannot hold its worker, is planned as preemption (#340, §7).
- Each task has its own stack (§7), so Ruby methods can be called recursively as usual. There is no function coloring like `async`/`await`. Blocking operations (channels, IO, `sleep`) can be called from anywhere, and only the calling task stops.

### Task-local values (`Task::Local`)

A value that follows the flow of control without being a parameter of every method in between: the span a request is in, its id, a deadline (#1213).

```crystal
REQUEST_ID = Task::Local[String?].new(nil)     # the key, and its default

REQUEST_ID.with("r-42") do
  REQUEST_ID.value          # => "r-42"
  handle(request)           # everything it calls, and the tasks it spawns, read "r-42"
end
REQUEST_ID.value            # => nil, the default
```

**Keys, binding and reading.**
- `Task::Local[T <: Shareable].new(default)` makes a key. A key is a Shareable value, usually a constant. Keys are equal when they are the same key. A key's `inspect` is `#<Task::Local>`, never what is bound.
- `key.with(value) { ... }` binds the key to `value` for the block, on the current task, and gives the block's value. The binding ends when the block is left, however it is left: a value, an exception, `break`, `return`, a cancellation. The bindings are then exactly those found at the call. The block is an ordinary non-escaping one (`with` takes it anonymously and does not keep it): it may read and assign the enclosing method's locals, and a method may `yield` its own block inside it.
- `key.value` is the innermost binding on the current task, else the default.
- There is no assignment. A nested `with` rebinds a key for its own block only, so a method never leaves a binding behind for its caller.
- `T` is Shareable, so a bound value is immutable or an identity type (`Atom`, `Channel`), as a constant's is.

**Tasks.**
- A spawned task starts with its spawner's bindings, as they are at the spawn: `Task.spawn`, `Task::Scope#spawn`, `Task.timeout`'s block, and the tasks the standard library starts for its caller (an HTTP server's task for a connection starts with the bindings of the task that called `serve`).
- A binding made in a child is its own: the parent and the siblings never see it.
- A task the standard library starts once for the whole program (`Signal`'s dispatcher) starts with the defaults, as do the main task, `at_exit` blocks, an event's task in a program that serves (`JS.serve`), the REPL's inputs and the compile-time runs of `static`.
- `deinitialize` runs with the defaults: it runs when the object goes, where no binding of the releasing task's means anything to it.
- `Task.blocking`'s block reads every key's default: no binding crosses to its helper. A block that needs a value binds it itself: `id = ID.value; Task.blocking { ID.with(id) { ... } }`. (Decided on #1213: a key's identity on the helper could not be kept soundly in general, and the explicit form says what crosses.)

**Compile time.** A compile-time run may make keys, bind and read them, as at run time. A key made at compile time is never baked into the program: its identity is the compiler's.

**Cost.** In a compiled program:
- `value` is a call of the runtime's by-reference entry and a walk of the bindings: tens of instructions.
- `with` costs what a native method called with a block costs (#1223).
- A task switch moves one reference each way only for a task that has bindings.
- A spawn costs a program that binds nothing about 1.5% (86 instructions of about 5,700), and each binding the new task inherits about 100 more.

## 2. Structured Concurrency (`Task.scope`)

In practice, most concurrent work is "throw out some jobs and wait for all of them." `Task.scope` is the basic form for writing that safely.

```crystal
results = Task.scope do |scope|
  tasks = urls.map { |url| scope.spawn { fetch(url) } }
  tasks.map(&:await)
end
```

- The block gets a `Task::Scope`. When leaving the `Task.scope` block, it waits for every task created with `scope.spawn` to complete. The value of the block is the value of `Task.scope`.
- If a task in the scope ends with an exception, **the remaining tasks are cancelled, and so is the block while it runs**: its next wait raises `Task::Cancelled`, and so does every wait after it until the block ends (`ensure` runs as usual; a wait in `Task.uncancellable` completes). Once the block has ended and the tasks have been waited for, the exception is re-raised to the caller of `Task.scope`; the block's value, and what the block raised once cancelled (`Task::Cancelled`, or an exception raised after it), are dropped. A block that does not wait is not interrupted (scheduling is cooperative, as below): the scope raises the exception when the block ends. If several tasks failed, the first to fail in time is raised and the rest are attached as a `cause` chain (currently the others are discarded).
- If the block itself raises first, the same holds the other way: the tasks are cancelled and waited for before the block's exception propagates. The block's exception counts from when it leaves the block, after its `ensure`: a task that fails while that `ensure` runs fails first, and a wait in that `ensure` raises `Task::Cancelled`.
- Scopes can be nested. Cancellation propagates inward through nested scopes. A scope whose own task is cancelled cancels its children and still waits for them, so their `ensure` bodies run before the cancellation leaves the scope.
- A top-level `Task.spawn` (without a `scope`) belongs to the program's root scope. When the main top-level code finishes, the program exits and any remaining tasks are cancelled (the same as Ruby's main thread exiting). (Currently they are dropped without running their `ensure` clauses.) Long-lived services should wait explicitly with `Task.scope`.

### Cancellation

```crystal
Task.scope do |scope|
  worker = scope.spawn { loop { process(queue.receive) } }
  Task.sleep(1.second)
  worker.cancel
end

Task.timeout(5.seconds) { slow_call }     # raises Task::Timeout when exceeded; the block runs in a child task
```

- `cancel` marks the target task cancelled. It raises `Task::Cancelled` at the next blocking operation it performs (channel, IO, `sleep`, `await`), or when it calls `Task.check_cancel`. A task cancelled before it starts does not run its block at all: awaiting it raises `Task::Cancelled`.
- Cancellation is a state, not an event, as in Trio ("level-triggered"), Kotlin, C#'s `CancellationToken` and Go's `context`: a cancelled task stays cancelled, and every wait from then on raises `Task::Cancelled` again. A task that rescues it cannot go on waiting (a loop that only rescues it around its wait spins instead of stopping); cancelling twice is cancelling once. File IO is a wait like the others: a cancelled task stops waiting for it while the helper thread finishes it, so a write that must be complete before the task goes on goes in `Task.uncancellable`.
- Cleanup that must wait goes in `Task.uncancellable { }` (Trio's shielded cancel scope, Kotlin's `NonCancellable`): its waits do not raise `Task::Cancelled` (an `exit` from another task still reaches it), and the cancellation applies again after it. Without it, a wait in an `ensure` of a cancelled task is interrupted at once, which keeps `Task.timeout` and a failing scope within their bounds. A `deinitialize` run as a cancelled task leaves a method meets a wait the same way: interrupted at once, unless the wait is inside `Task.uncancellable`. A scope or `Task.timeout` waits uncancellably for the children it has cancelled, so that their `ensure` clauses run before it ends.
- `Task::Cancelled` is a direct subclass of `Exception`, not `StandardError`, so `rescue => e` does not catch it. `ensure` runs as usual, so cleanup goes there.
- Cancellation is a request, not a force. Scheduling is cooperative, as in Kotlin and Trio: a task gives way to others only where it waits, at `Task.yield` (Kotlin's `yield()`) and in a `Channel.select_loop` that does not wait (after each select that takes `default`, every 64 that find a case ready), and is cancelled (or reached by an `exit` from another task) there, at `Task.check_cancel`, which does not give way, and at every `send`, `receive` and `select` of a channel, which check even when they need not wait, as Kotlin's do (`try_send` and `try_receive` do not). No loop does so by itself, `loop` and `while` alike, so one that only computes calls `Task.yield` now and then, or it keeps the other tasks of its worker from running and cannot be cancelled. Preemption (as Go's since 1.14, by a signal) is an open question. Likewise `Task.timeout` interrupts its block only at a wait; cancelling the task that waits in `Task.timeout` cancels the block too. Once the deadline has passed, `Task.timeout` raises `Task::Timeout` if and only if a wait in the block raised `Task::Cancelled` (whether or not the block rescued it); otherwise it gives the block's own result, even when the deadline passed before the caller looked, so `Task.timeout(d) { ch.receive }` never loses a value it received.
- `Task#done?` tells whether a task has finished; `Task::Scope#cancel` cancels the scope's children, and the scope then returns normally.

## 3. Channels

```crystal
ch = Channel[String].new               # capacity 0 (synchronous)
ch = Channel[String].new(capacity: 16) # bounded buffer

ch.send("hello")     # waits until received if the buffer is full
msg = ch.receive     # waits until sent if empty. Channel::Closed if closed and empty
msg = ch.receive?    # nil if closed and empty (type is String?)
ch.try_send("x")     # returns Bool without waiting
ch.close             # send raises Channel::Closed afterwards. Remaining elements can still be received
ch.each { |m| ... }  # keeps receiving until closed
```

`try_receive`, `closed?`, `empty?` and `size` are also available, and a channel is `Enumerable`.

- The `T` of `Channel[T]` must be Shareable, and known where it is required: a value of a type not yet known cannot be sent (annotate it; [03-data-model.md](03-data-model.md)).
- A channel with capacity 0 is a rendezvous between sender and receiver and can be used for synchronization.
- `send`/`receive` establish happens-before. Updates made before a `send` are visible after the corresponding `receive`. This is the entirety of Quarz's memory model (since there is no shared mutable state, there is nothing else to specify).
- If every task is waiting on a channel and the program deadlocks, the runtime stops the program with `DeadlockError` (the same as Go's "all goroutines are asleep"). It prints the blocked tasks, on every worker (`name (number)`, the number prefixed with the worker's on other workers than the main one: `task (1:0)`), and exits with status 1; it is not an exception that can be rescued, and `ensure` and `at_exit` do not run.

### `Channel.select`

Executes exactly one of several channel operations, whichever becomes possible first. When several are ready, the first one written wins; a closed channel in a `receive` or `send` raises `Channel::Closed`.

```crystal
Channel.select do |s|
  s.receive(jobs) { |job| handle(job) }
  s.receive(quit) { |_| done = true }
  s.send(results, value) { puts "sent" }
  s.after(1.second) { puts "timeout" }
  s.default { puts "nothing ready" }       # makes it non-blocking when present
end
```

The block gets a `Channel::Selector`, on which `receive`, `send`, `after` and `default` register the cases. (A class method of `Channel` rather than a function: Ruby's `Kernel#select` and `IO.select` wait for IO, and `select` is also `Enumerable#select`.) Since `Channel.select` is often used in the same shape inside a `loop`, `Channel.select_loop` is provided as well. Calling `s.stop` inside a handler exits the loop (each handler is a separate block, so by Ruby's rules `break` only exits `s.receive` and does not stop the loop).

## 4. Atom

State that is updated from multiple tasks goes into an `Atom`. Its contents are an immutable value, so an update is the operation "compute a new value from the old one and swap it in."

```crystal
counter = Atom.new(0)
counter.update { |n| n + 1 }         # atomic update via a CAS loop. The block is re-run on conflict
counter.value                        # read (also `get`)
counter.set(0)
counter.compare_and_set(old, new)    # Bool: whether it was still `old` (identity)

registry = Atom[Hash[String, Channel[Message]]].new({})
registry.update { |h| h.put(name, ch) }
```

- Keep the `update` block pure, without side effects (it may be re-executed).
- `compare_and_set(expected, replacement)` compares by identity, as Java's `AtomicReference`, Swift's atomic references and Clojure's `compare-and-set!` do: it replaces the value only if it is still the one `expected` is, which is the value read (`get`) before computing the replacement. An equal value made apart does not count, except for those compared by their contents: a number of the same class and value (`1` is not `1.0`), a string, a symbol, `Bytes`, a `Time` instant, a `Duration`, `nil`, a boolean. Since the identity of other immutable values carries no meaning otherwise (03-data-model.md §6), keep the value read and pass it back: one that went through a field holding a small `data` type by value is rebuilt there, and is not the one read. No `==` runs: a comparison under the atom's lock runs no Quarz code.
- `update` on an `Atom` holding a collection copies it each time, in O(n): the atom keeps the value it holds while the block computes the next one (to compare when it stores it), so the value the block is given is never the only reference, and collections are flat structures, not persistent ones ([03-data-model.md](03-data-model.md) §2). A large collection that changes often costs that copy per update (#756).
- Putting an `Atom` in a constant gives you a replacement for Ruby's class variables and global variables.

```crystal
STATS = Atom.new({ requests: 0, errors: 0 })
STATS.update { |s| s.put(:requests, s[:requests] + 1) }
```

**When to use an `Atom`.** An `Atom` suits small values and values that change rarely: a counter, a configuration, a small registry. Each `update` of a collection copies it, in O(n) (#756), so a large collection that changes often belongs to one task instead. The task keeps it in a local variable, receives requests on a `Channel`, and answers a lookup on a reply channel the request carries (the actor of §5). Its reference is unique there, so every update is in place ([03-data-model.md](03-data-model.md) §2):

```crystal
enum CountReq
  variant Add(name: String, n: Int)
  variant Get(name: String, reply: Channel[Int])
  variant Stop
end

def count_table(inbox: Channel[CountReq]) -> Void
  counts: Hash[String, Int] = {}
  inbox.each do |req|
    case req
    in CountReq::Add(name:, n:)
      counts = counts.put(name, counts.fetch(name, 0) + n)   # unique here: in place
    in CountReq::Get(name:, reply:)
      reply.send(counts.fetch(name, 0))
    in CountReq::Stop
      break
    end
  end
end

Task.scope do |scope|
  inbox = Channel[CountReq].new(capacity: 64)
  scope.spawn { count_table(inbox) }
  10_000.times { |i| inbox.send(CountReq::Add.new("k#{i % 1000}", 1)) }
  reply = Channel[Int].new
  inbox.send(CountReq::Get.new("k7", reply))
  puts reply.receive          # => 10
  inbox.send(CountReq::Stop)
end
```

Its 10,000 updates copy nothing, where the same counts kept in an `Atom[Hash[String, Int]]` copy the hash at each `update` (`QUARZ_COUNT_COPIES=1` prints the count, interpreted and compiled). What it costs: a read is a message round trip through the owning task, and the code is longer than an `update` block.

## 5. Actors and Erlang-style Design

An Erlang process + mailbox can be expressed as a task + a single channel. If the message type is an `enum`, the combination of `receive` and `case/in` gets exhaustiveness checking.

```crystal
enum Msg
  variant Deposit(amount: Int)
  variant Withdraw(amount: Int, reply: Channel[Result[Int, String]])
  variant Balance(reply: Channel[Int])
  variant Stop
end

def account_actor(inbox: Channel[Msg]) -> Void
  balance = 0
  inbox.each do |msg|
    case msg
    in Msg::Deposit(amount:)
      balance += amount
    in Msg::Withdraw(amount:, reply:)
      if amount <= balance
        balance -= amount
        reply.send(Result::Ok.new(balance))
      else
        reply.send(Result::Err.new("insufficient funds"))
      end
    in Msg::Balance(reply:)
      reply.send(balance)
    in Msg::Stop
      break
    end
  end
end

Task.scope do |scope|
  inbox = Channel[Msg].new(capacity: 64)
  scope.spawn { account_actor(inbox) }

  inbox.send(Msg::Deposit.new(100))
  reply = Channel[Result[Int, String]].new
  inbox.send(Msg::Withdraw.new(30, reply))
  case reply.receive
  in Result::Ok(value:) then puts "balance: #{value}"
  in Result::Err(error:) then warn error
  end
  inbox.send(Msg::Stop)
end
```

The actor's state (`balance`) is a local variable of the task, so nothing outside that task can touch it. Mutable objects such as Builders are also fine as long as they are used strictly inside the actor.

### Supervision and Restart

An Erlang supervisor can be written as a combination of `Task.scope` and a restart loop. The standard library will provide `Supervisor` (*planned*, as is `Task#on_exit` below).

```crystal
Supervisor.run(strategy: :one_for_one, max_restarts: 5, within: 10.seconds) do |sup|
  sup.child(:db) { db_actor(db_inbox) }
  sup.child(:http) { http_server(8080) }
end
```

- When a child task ends with an exception, it is restarted according to the strategy.
- `Task#on_exit { |result| }` delivers an exit notification (the equivalent of Erlang's `monitor`). The equivalent of `link` is `Task.scope` itself.

## 6. Blocking Operations and IO

- IO in the standard library only suspends the calling task; code is written synchronously. Sockets (`TCPSocket`, `TCPServer`, `UDPSocket`, `UNIXSocket`, `UNIXServer`) are non-blocking descriptors that the scheduler's reactor (`epoll`/`kqueue`, through the `polling` crate) watches: an operation that would block parks the task until the descriptor is ready, and the run loop waits on the reactor when nothing is runnable. Work that may wait for the disk, the terminal or another process runs on a helper thread that wakes the task through the reactor: whole-file operations (`File.read`, `File.write`, …), directory and metadata operations (`Dir.children`, `Dir.glob`, `File.exist?`, `File.size`, …), name resolution and child processes run to completion (`Process.run`). Name resolution has threads of its own, at most `QUARZ_LOOKUP_THREADS` (16 when it is unset, malformed or below 1, read as `QUARZ_THREADS` is), so that names a peer chooses cannot take a thread each; a lookup beyond them waits for one, and a lookup whose task is cancelled while it waits is dropped unrun. The other helper threads are unbounded. A helper thread the system will not start is not fatal: while the pool has another, the job waits for it; with none, the operation raises `SystemCallError` ("start a helper thread: …", the system's reason). A spawned child's pipes are non-blocking descriptors the reactor watches, as sockets are, and `Process::Child#wait` waits on a pidfd there (Linux; elsewhere a helper thread reaps the child, and the waiting task waits for it on a helper thread of its own). A TCP `connect` does not block: the task waits for the socket to become writable, so `Socket.tcp` races its attempts in tasks ([06-stdlib.md](06-stdlib.md)). An open `File` and standard input are buffered: a read the buffer can answer (a line it holds, `n` bytes it has) and a write that fits in it are done in place, while filling or flushing the buffer, `rewind` and `close` go to a helper thread. Writes to standard output and standard error are synchronous (they wait only when the reader of a pipe falls behind).
- A parked IO operation is interrupted like any other wait: `Task.timeout` and `cancel` raise in the waiting task, and the socket stays usable afterwards.
- The standard streams (`STDIN`, `STDOUT`, `STDERR`) are blocking for now: reading from the terminal stops the scheduler.
- `IO` handles are Shareable: any task may read and write them, and the runtime serializes access. What that guarantees:
  - **One write call goes out whole.** The bytes of one `write`, `print`, `puts`, `printf` or `<<` are never interleaved with another task's output on the same handle (a socket write that has to wait keeps its turn; the others wait for it; a `TLSSocket`'s write makes its plaintext into records of its own and keeps its turn until they are sent, so two tasks' bytes never share a record). The writes of one task appear in its order; between tasks, the order of the calls is whatever the scheduling gives.
  - **One read call takes a whole unit.** `gets` returns a whole line and `read(n)` up to `n` bytes taken together. When several tasks read the same handle, which task receives which line is not specified, but nothing is read twice or lost. Nor does a reader wait for what is already read: a task that reads more than it takes (the rest of a segment, a `TLSSocket`'s records, `wait_readable`) leaves it in the handle's buffer and wakes the tasks waiting on it.
  - **Closing fails what waits.** When a task closes a handle that another task is waiting on, the waiting operation raises `IOError` (`closed stream`), as does any later use.
- `Task.blocking { }` runs its block on a helper thread (one is started whenever none is idle, so a long computation never holds up file IO), and only the calling task waits. The helper thread runs a program of its own, made from the caller's program image (its own symbols, constants and scheduler), so the block is *copied* to the helper. Its captured variables must be Shareable (the same rule as `Task.spawn`, checked at compile time), and they cannot be assigned inside the block. Of the Shareable values, those that belong to the caller's program cannot be copied: a `Channel`, `Atom`, `Task` or scope (its waiters are the caller's tasks), an IO handle, a `MatchData`, and an instance of a class with `deinitialize`. They are rejected with `ArgumentError` when the block is sent ([03-data-model.md](03-data-model.md) §5). Numbers, strings, symbols, collections, ranges, `data`/`enum` values, exceptions, instances of Shareable classes and `shareable` procedures are copied. The block's result or exception comes back the same way, and what it prints is written out when it finishes. Cancelling the waiting task raises in it, but the helper thread runs the block to its end. Tasks the block spawned and left running are cancelled when it returns, and waited for, as a scope's. Use it for long computations and for blocking foreign functions; for IO, the standard library already suspends only the task.

```crystal
digest = Task.blocking { expensive_hash(data) }     # the scheduler keeps running other tasks
```

```crystal
rows = Task.blocking { legacy_c_query(sql) }
```

## 7. Runtime Structure

Each item says what the runtime does today, checked against `quarz-vm`'s code, then what is planned and where it is tracked.

- **Scheduler**: worker threads (M:N), `QUARZ_THREADS` of them, by default as many as the CPUs the process may use: its affinity and, on Linux, its cgroup's CPU quota, as Go's `GOMAXPROCS` (`sched::Workers`). `QUARZ_THREADS=1` keeps everything on one thread, which tests use for determinism. Each worker has its own run queue, timers and epoll/kqueue reactor (see [05-execution.md](05-execution.md) §9). A new task goes to each worker in turn and stays there (`Workers::place`), except a `Task.timeout` block's task, which runs on its caller's worker. A task woken from another worker goes to its own worker's inbox. Planned: work stealing, so that a woken task does not wait behind a CPU-bound one on its worker (#338).
- **Stacks**: each task has a virtual stack reserved with `mmap` (corosensei's `DefaultStack`), with a guard page; physical pages are committed only when touched. The size is fixed: 16 MiB per task (`sched::TASK_STACK`), and 256 MiB for the main task, the REPL's and `Task.blocking`'s helper task. Overflow raises `SystemStackError`. So does a walk the runtime makes over a value nested too deeply for the stack left (`inspect`, `to_s`, `==`, `hash`, `<=>` of a list built 100,000 cells deep: "a value nested too deeply to inspect"), and freeing such a value never recurses (#437). On 64-bit systems the address space is ample, so even with a million tasks, real memory is only what is actually used (typically 4–8 KiB per task). Stack copying as in Go was not adopted because it would require rewriting pointers into the stack in AOT-compiled code. Choosing a task's stack size (`Task.spawn(stack:)`) is not offered; #709 tracks it, after 0.1.0.
- **Preemption**: none. Scheduling is cooperative (§1), and the compiler inserts no safepoints. Planned: safepoint preemption (#340), leaving room for asynchronous signal-based preemption later.
- **Timers**: a binary heap per worker, of deadlines and the tasks waiting on them (`sched.rs`). Used by `sleep`, `after` and `timeout`.
- **Channels**: a channel's buffer and its lists of waiting senders and receivers are under one spin lock (`ChannelInner`, `SpinLock` in `sched.rs`), which is a plain store to take while there is one worker.
- **WebAssembly** (experimental, wasm32-wasip1, #1676): the interpreter runs there, and so do programs compiled with `quarz build --target wasm32-wasip1` (#1680), which needs wasi-sdk (`WASI_SDK_PATH`), Binaryen's `wasm-opt` and the runtime built for the target. The differences from the above:
  - `quarz build --target wasm32-wasip1 --js` (experimental) builds the program as a WASI reactor, with the JS glue that drives it written beside it (`OUT.mjs` for `OUT.wasm`). The glue gives the module the WASI calls it makes: its output goes to the console a line at a time, and files and directories are not there, so `File` and `Dir` raise `SystemCallError` (but for `File.chmod` and `perm:`, which raise `NotImplementedError` on wasm whatever the host gives; sockets raise it too, as below). It runs the run loop and returns to the JS event loop at each wait, coming back for a timer (`setTimeout`) or when a promise the program awaits (`JS::Value#await`, 06-stdlib.md §10) settles: a promise's handlers only queue its settlement, and the glue delivers the queue between two runs of the loop (`quarz_complete`), never while one is in progress. After 64 turns in one run, the run loop hands JS a turn at the first turn something waits on the host (a promise awaited, or a timer, which on a Worker fires only when the clock moves between turns): one macrotask, a second when nothing settled in the first, as a microtask lets nothing in. The macrotask is `setImmediate` where there is one (Node, whose `setTimeout(0)` waits a millisecond at least, and workerd with the `nodejs_compat` flag) and `setTimeout(0)` elsewhere (workerd without it, where a `MessageChannel` message lets nothing in either, #1755). A program left waiting on promises that never settle ends with 70 on Node, saying so. On Node it starts when the module is loaded (`node tools/wasm-node.mjs OUT.mjs [ARGS...]`), as one instance of the module. A Worker may not make random values or set timers in its global scope, so on workerd a request starts an instance, whose top level runs in that request (its runs handed to the request's `waitUntil`); a Worker keeps a pool of instances (#1681), each taking one request at a time:
    - A program that never calls `JS.serve` runs its top level once: the request that started it answers once it has ended, with its exit code, and every later request with the same, running nothing. (A request that comes while it runs starts an instance of its own.)
    - A program that serves (`JS.serve`) does not end with its top level. Each request goes to an idle instance, or to a new one under the cap, whose top level runs first; the instance gives it to the handler (`quarz_event`, which starts the event's task and runs the loop, its runs handed to the request's `waitUntil`), and the handler's return answers it. `quarz_run` says when the top level or an event has ended, with no task left (`QUARZ_READY`) or with tasks left (`QUARZ_EVENT_DONE`). An instance whose event left tasks takes no other event (`quarz_event` refuses), and one whose top level left tasks takes one event: each is dropped, saying why once. So is an idle instance whose memory is over `QUARZ_IDLE_MEMORY_LIMIT`.
    - When every instance is busy and the pool is at `QUARZ_MAX_INSTANCES`, a request polls for one on its own timer (from 5 ms, doubling to 80 ms; a request may not wait on what another request's context settles) for `QUARZ_BUSY_WAIT`, then answers 503 with `Retry-After: 1`.
    - A request whose instance fails answers 500 ("Internal Server Error"), the cause logged, and the instance is dropped; the next request gets a new one. The failures: an exception nothing rescued at the top level (the next request runs the top level again), an instance that could not be made (out of memory, say), a trap, a run cut off in the module (by the platform's CPU limit, say), an `exit` in a handler (which cancels the event's tasks and runs the `at_exit` blocks), and a deadlock in an event (reported, the `at_exit` blocks run, the event's tasks left where they wait). A handler's value that is not a `Response` (nor a promise of one, which answers with it) answers 500, and the instance goes on.
    - A request aborted before its answer (its `signal`) cancels its event (`quarz_cancel_event`, delivered between two runs): the event's tasks see `Task::Cancelled` at their next wait; one aborted before its event started (while its instance's top level ran, or while it waited for an instance) answers 500 and leaves the instance to the next request. With `QUARZ_REQUEST_TIMEOUT`, a request unanswered that long after it came answers 504, and the instance it was given (or whose top level it was running) is dropped. The timeout counts from the request's arrival, so it bounds the top level the request waits on too: on a Worker a top level must end within it, and a longer one (a slow start, or a long run of a program that never calls `JS.serve`) needs a longer timeout, or `off` (decided on #1681). After the answer, an event may run on for 30 seconds (`waitUntil`'s limit) and 5 more; an instance still running it then is dropped at the next request. A task that writes the response's body (`JS.write_body`, cloudflare#7) is not held to that: while it runs, a timer of the event's own beats every 10 seconds, and the 35 count from its last beat, or from the task's end. The timer stops with the event, so an event the platform ended in the middle of its body lets its instance go, while a body that only pauses does not; the request's `signal` cannot tell, as it aborts only at the next write after the client left. So a client that leaves while the body pauses holds the instance until the next write, and a write into a stream nobody reads (one that was not the response) holds it for ever, unless the program bounds each write (`Task.timeout`). An event answered 500 for want of a response has the 35 seconds whatever it writes. (Measured on a local workerd. How Cloudflare's production ends such an event, and whether `waitUntil`'s 30 seconds count while a body is being sent, is not known.) The timeout is on by default: workerd cancels a request whose event waits before its answer on what never comes (a JS promise that never settles) as hung, without aborting its `signal`, and without the timeout its instance would stay held, taking no other request until the Worker's isolate goes (#1681). A handler that may wait longer (a long poll) needs a longer timeout, or `off`.
    - The settings are the deployment's variables, read at the first request: `QUARZ_MAX_INSTANCES` (8), `QUARZ_IDLE_MEMORY_LIMIT` (bytes, or with `KiB`, `MiB` or `GiB`; 32 MiB), `QUARZ_REQUEST_TIMEOUT` (milliseconds, or `off`; 60000) and `QUARZ_BUSY_WAIT` (milliseconds; 1000). A bad value (0 for a limit or the timeout among them) is logged and the default kept. The cloudflare cog's `test/workerd/run.sh` (quarz-lang/cloudflare) checks the pool on a local workerd (not in CI).

    On Node the program is one instance, which `fetch` gives events to while it is between them (503 otherwise), with no settings. On Node, a program serving with no event running ends with 0 when nothing else is left to run, without its `at_exit` blocks. With `--js`, `OUT` must end in `.wasm`. Such a module switches tasks with JSPI rather than Asyncify (below), so the engine must have `WebAssembly.Suspending` and `WebAssembly.promising` (Node 25 or later, workerd); on one without them the program ends at its start with 70, saying so. It links the runtime built with JSPI (`libquarz_vm_jspi.a`, the `quarz-vm-jspi` package, built for the target in a cargo invocation of its own; `QUARZ_WASM_JSPI_RT_LIB` names another), and `quarz build` refuses a runtime built with the other kind of switching, for either. What the glue exports, and how it drives the module, may change.
  - **For a quick build while developing, set `QUARZ_AOT_OPT=0`.** Most of a build's time is `wasm-opt` optimizing the module, most of which is the runtime. The setting compiles the program at -O0 and runs `wasm-opt` without its optimizer (it is still needed, for Asyncify and to strip the module); the runtime is prebuilt and stays as it was compiled. For a small program (`crates/quarz-cli/tests/threads/channels.qz`, on two CPUs) a build takes 2.6 s instead of 19, and with `--js` 1.5 s instead of 6.7. The module is twice as large (with `--js`, a seventh larger) and runs slower, so it is not the one to deploy or to measure: build that without the setting. In a module for WASI hosts, a very deep recursion that waits may also abort at this level, where it should raise `SystemStackError` (#2257).
  - One worker: `QUARZ_THREADS` is ignored.
  - Task switching uses Binaryen's Asyncify instead of corosensei, but in a `--js` module, which uses JSPI (#1682): there the engine keeps each task's wasm frames on a stack of its own, and a switch suspends and resumes it through the glue, with no buffer and no Asyncify pass at build time (#1682 measured it faster, and its modules smaller). Each task gets a shadow stack in linear memory, sized from the native stack size (1/64 of it, between 64 KiB and 1.5 MiB: 256 KiB for a spawned task, 1.5 MiB for the main task), and, under Asyncify, a buffer that holds the frames of a task waiting at any depth its shadow stack allows (#1727): 9/32 of the area (about 13% to spare) in the interpreter and in a module built at -O1 or above, the whole area in one built at -O0, whose frames are several times larger (one shape measured needs still more, and aborts: #2257). A parked task so takes 328 KiB of linear memory under Asyncify, 256 KiB under JSPI, whose engine stack is outside linear memory (what V8 keeps for it is not counted there; on Workers it is not measured). The engine's own stack is out of the module's reach, so the interpreter's native recursion is also counted, at each place that checks the stack (a call that recurses natively, a walk over a nested value). Past 512 such levels, `SystemStackError` is raised (`QUARZ_MAX_DEPTH` changes the limit). The count is an estimate, as a level's engine frames vary with what it runs: V8 traps past about 940 levels of the shapes measured (#1679), so a program whose levels take more than about 1.7 times as much ends with the engine's trap first. The interpreter does not recurse natively on every call, so a simple recursive method reaches between 2,000 and 3,000 levels in the main task (raising the limit reaches about 2,800 at most, where the main task's shadow stack runs out). A spawned task's shadow stack (256 KiB) runs out first, between 400 and 600 levels; natively the limit is in the tens of thousands. Compiled code compares the shadow stack with its limit, as natively, but does not count its levels, so `SystemStackError` comes first only where the engine's stack holds the frames that fill the shadow stack. The main task's 1.5 MiB is sized for that (#1695): on Node and on a local workerd, under Asyncify, every frame shape measured raises `SystemStackError` with at least a quarter of the engine's stack to spare (a simple recursive method reaches about 13,000 levels; one with eight `Int` arguments about 1,700). The engine stack of Cloudflare's production Workers is not measured, nor the margin under JSPI (a `--js` module's main task runs on an engine stack of its own; tools/wasm-build-smoke.sh checks `SystemStackError` there on Node). Under wasmtime's default engine stack (512 KiB; `tools/wasm-run.sh` gives 4 MiB), a deep recursion in the main task ends the instance with the engine's trap instead of `SystemStackError`, in compiled code and in the interpreter (which traps there past about 280 counted levels, #1679).
  - The run loop never blocks. When nothing is runnable, it returns to the host with the time until the next timer, or with no deadline when it waits only for an operation the host completes. On the WASI command line, it sleeps instead.
  - Work that goes to a helper thread natively (file and directory operations) runs in place and holds up the other tasks while it waits.
  - `Task.blocking` raises `NotImplementedError`, as processes, signals and sockets do (`TCPSocket.connect`, `TCPServer.new`, `UDPSocket.new`, `UNIXSocket`, `UNIXServer`), and the lookup of a host name (`TCPSocket.new("localhost", 80)`, `Socket.getaddrinfo`; a numeric address needs none, and reaches the connect). There is no other thread to run it on, and no build-time refusal either. So does an OS facility the platform lacks, rather than give a made-up value (decided on #1705 and #1707): `Process.pid` (there are no process ids) and `Dir.tmpdir` (there is no temporary directory). A compiled program that calls any of these links and raises at the call, as do those that call a native of a feature the runtime is built without (`tls` in CI's build) (#1712).
  - A Rust panic in the runtime ends the instance with a trap; what the program had written to its standard output is written out first (#1708), unless the panic came while that output was being written. An abort that is no panic does not (running out of memory, a task found to have overflowed its stack area).
  - A task never resumed when its scheduler goes is not unwound (wasm has no unwinding): its stack area is freed, but its `ensure` clauses do not run, and what its frames hold is never released. The program is ending then, except in an embedder that drops an interpreter.
- **Relation to reference counting**: a value that crosses a task boundary (sent on a channel, captured by `Task.spawn`, placed in an `Atom`, returned by a task, held by a constant) gets a "shared" flag set at that moment, on it and everything it refers to, and only its subsequent reference-count operations become atomic (the same scheme as Lean 4; `rc.rs`, `Value::share`). Constants are immortal: their counts are never updated. Channels, tasks, scopes, atoms and IO handles are shared from the start. Values confined to a task keep non-atomic count operations, and an update that finds itself holding a shared value's only reference makes it local again and changes it in place.

## 8. Rejected Alternatives

- **Locks and shared mutable memory (Java/Go's Mutex)**: even Go relies on detection tools for data races. Confining mutable objects to tasks and sharing only immutable values and `Atom`s eradicates "forgot the lock" bugs, for Ruby programmers too.
- **async/await (function coloring)**: requires marking the call sites of blocking operations, making naive Ruby-style code (just calling `gets`) impossible. Lightweight tasks with their own stacks are cheap and preserve the Ruby feel.
- **Erlang-style per-process heaps**: given that immutable values can be shared, the reason to separate heaps is not to avoid message copying but GC independence; with reference counting there are no GC pauses in the first place.
- **Mutable task-local storage** (Ruby's `Thread.current[:x] =`, Crystal's fiber properties): a callee could change what its caller reads next, and a pooled or reused task would carry one request's value into the next. `Task::Local` takes Java's `ScopedValue` rule instead: no assignment, a rebinding scoped to a block (§1).
- **Ruby's Ractor**: the goals are close, but Quarz checks Shareable statically as a type rather than turning it into a runtime error.
