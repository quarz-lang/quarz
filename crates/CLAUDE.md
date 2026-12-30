# Working in the crates

Loaded when a file under `crates/` is read or edited, beside the
repository's `CLAUDE.md` (whose "One computation per relation" applies
to every change here).

## Invariants that are easy to break

- Lowering ends with: copy propagation → `release::drop_unobserved` →
  `borrow::mark_borrows` → `regshare` (register sharing) →
  `live::mark_moves` (`Take`, `Call::moved`, `OwnedCall::unused`,
  `OwnedCall::moved`, and dropping constants and copies nothing reads
  into registers that never hold a counted value: overwriting one that
  may releases it) →
  `own_dying_receivers`. Anything that renumbers or moves instructions
  must run before `mark_moves` (`own_dying_receivers` alone inserts
  after it: a `Take` right after the call it rewrites, with the call's
  line).
- `Inst::Release` ends the scope of a variable whose release may be
  observed (`World::release_observable`: IO, `deinitialize`, any class
  type, procs, type parameters); it reads and writes the same register,
  so a pass that redirects reads must not redirect it to another
  variable (see `copyprop::consumes`).
- A borrowed element register (`ArrayGetReg` with `borrow`) holds no
  count in compiled code: register sharing keeps it to itself,
  `mark_moves` never moves it, and the AOT never releases it.
- An object's fields are laid out by `quarz_ir::field_slots` (a field
  declared `Int`/`Float`/`Bool` is a machine word, its mark meaning
  "kept aside"): the runtime and `gen.rs` must both go through it, and
  only the runtime may write a mark or the aside list.
- A compiled program carries no QIR instructions and no interpreter:
  an instruction its code does not do inline calls the runtime's entry
  for its kind (`ffi_ops.rs`, `qz_op_*`, listed in `gen::OPS`), which
  runs the interpreter's code for it (`ops.rs`). Only the `quarz`
  command installs the interpreter (`Interp::install_interpreter`: for
  `run`, the REPL, and the compile-time runs of `static` statements in
  `check` and `build`); nothing a compiled program reaches may name
  `Inst`, `Block` or the interpreter, or the linker keeps them.
- Natives are registered with `native!`/`fast!`/`owned!`
  (`natives/mod.rs`): each is a function of its own, exported as
  `qzn.` and each of its keys (`native!`) or as `qzf.`/`qzo.` and its
  first key (`fast!`, `owned!`), and a compiled program's table lists
  only those its methods use. A compiled program takes the symbols from
  the host build: a native the wasm runtime is not built with is a stub
  there, made with the same macro (so with the same symbols), raising
  `NotImplementedError` (`tools/wasm-native-symbols.sh`, in CI, #1712).
  Register a key once (a second one is a duplicate symbol), and build
  the full registries (`natives::all`) only through the installed
  interpreter.
- `quarz_ir::shake` keeps a method found by name only when its owner
  can have values. A native must declare, in its result or block type,
  every class whose values it makes (beyond the literals' classes and
  exceptions, which are always live): a value of a class shake thought
  dead finds its methods dropped, in compiled programs only.
- A native may be declared with an anonymous block (`&:`) only when it
  is listed in `quarz_ir::KEEPS_NO_BLOCK` (#1323; a cog's never is):
  read its code for every road (a store, a task, a lazy value, an error,
  what it hands the block to) before listing it, or name its block.
- In register sharing, a result never shares with its own operands (the
  AOT may release a destination before reading operands), counted and
  non-counted registers stay apart (`live::heap_possible`, shared with
  the AOT), and `ClearRegs` keeps clearing registers that may hold a
  counted value: a stale reference keeps a collection shared.
- Arguments the caller does not read again move into the call, and the
  callee's `Arg` takes them out of an argument list the call owns
  (`Activation::args_owned`). A pure-region entry and a failed typed
  check must not re-read an `Arg` that already took its value.
- The interpreter's function tables (`Interp::funcs`, `pools`, the
  bodies) are extend-only: entries are pushed, never removed, replaced or
  moved (`vm::entry` reads them without borrowing, for tasks suspended in
  a call while the REPL loads more).
- An instruction that names a frame (`FrameGet`, `FrameSet`,
  `VarLoc::Frame`) is read by `Function::frame_facts`, whose match lists
  every instruction: a new form goes there and into `quarz-lower`'s
  `demote` (#1285).
