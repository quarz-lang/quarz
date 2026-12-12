// The JS glue of a Quarz program built with `quarz build --target
// wasm32-wasip1 --js` (#1680): it instantiates the program's module (a
// WASI reactor), gives it the WASI calls it makes, and drives its run
// loop, which returns here rather than block (a timer: `setTimeout`).
// Tasks switch through JSPI (#1682): the engine must have
// `WebAssembly.Suspending` and `WebAssembly.promising` (Node 25 or later,
// workerd), or the program ends at its start with 70, saying so.
// Experimental: what this file exports and how it drives the module are
// not settled until the bridge to the host is (#1681).
//
// It runs as a Worker's module on workerd, which imports the `.wasm` as a
// compiled module, and on Node with `tools/wasm-node.mjs`, whose hook
// imports it the same way.
import wasm from "./@WASM@";

const ESUCCESS = 0;
const EBADF = 8;
const ENOSYS = 52;

/// How the program ended: the `proc_exit` call, as an exception.
class Exit {
  constructor(code) {
    this.code = code;
  }
}

/// The program's standard output and error, a line at a time to the
/// console.
class Lines {
  constructor(write) {
    this.write = write;
    this.decoder = new TextDecoder();
    this.pending = "";
  }
  push(bytes) {
    this.pending += this.decoder.decode(bytes, { stream: true });
    let nl;
    while ((nl = this.pending.indexOf("\n")) >= 0) {
      this.write(this.pending.slice(0, nl));
      this.pending = this.pending.slice(nl + 1);
    }
  }
  flush() {
    this.pending += this.decoder.decode();
    if (this.pending !== "") {
      this.write(this.pending);
      this.pending = "";
    }
  }
}

// (workerd has a `process` too: a Worker is told by its user agent.)
const inWorker = globalThis.navigator?.userAgent === "Cloudflare-Workers";
const nodeProcess = !inWorker && globalThis.process?.versions?.node ? globalThis.process : undefined;
// The program's arguments: its name, then Node's after the script.
const args = [decodeURIComponent("@WASM@"), ...(nodeProcess ? nodeProcess.argv.slice(2) : [])];
const encoder = new TextEncoder();
const stdout = new Lines((line) => console.log(line));
const stderr = new Lines((line) => console.error(line));

/// The tasks started and not finished, by id (`quarz_vm::coro`'s
/// `jspi`): what the scheduler's `start` or `resume` waits for (`waiter`,
/// settled when the task suspends or ends) and what goes back into the
/// suspended task (`resume`).
const tasks = new Map();
/// The module's `quarz_jspi_entry`, through `WebAssembly.promising`.
let taskEntry;

/// The switching imports (`quarz_jspi`). `start` and `resume` suspend the
/// scheduler's engine stack until the task suspends (1) or returns (0); a
/// JS exception out of the task (`Exit`, a trap) rejects them instead, and
/// goes on through the scheduler to `drive`.
function switching() {
  const settleWaiter = (id, how, value) => {
    const t = tasks.get(id);
    const w = t.waiter;
    t.waiter = null;
    w[how](value);
  };
  return {
    start: new WebAssembly.Suspending(
      (id, f) =>
        new Promise((res, rej) => {
          tasks.set(id, { waiter: { res, rej }, resume: null });
          taskEntry(id, f).then(
            () => {
              settleWaiter(id, "res", 0);
              tasks.delete(id);
            },
            (e) => {
              settleWaiter(id, "rej", e);
              tasks.delete(id);
            },
          );
        }),
    ),
    resume: new WebAssembly.Suspending(
      (id) =>
        new Promise((res, rej) => {
          const t = tasks.get(id);
          t.waiter = { res, rej };
          const r = t.resume;
          t.resume = null;
          r();
        }),
    ),
    suspend: new WebAssembly.Suspending(
      (id) =>
        new Promise((res) => {
          tasks.get(id).resume = res;
          settleWaiter(id, "res", 1);
        }),
    ),
    // (A suspended task dropped: its engine stack goes to the collector.)
    release(id) {
      tasks.delete(id);
    },
  };
}

let instance;
const memory = () => instance.exports.memory.buffer;
const view = () => new DataView(memory());

/// `strings` into the module's memory as WASI's `args_get` and
/// `environ_get` lay them out.
function putStrings(strings, ptrs, buf) {
  const dv = view();
  const bytes = new Uint8Array(memory());
  for (const s of strings) {
    dv.setUint32(ptrs, buf, true);
    ptrs += 4;
    const b = encoder.encode(s);
    bytes.set(b, buf);
    bytes[buf + b.length] = 0;
    buf += b.length + 1;
  }
  return ESUCCESS;
}

function sizes(strings, countPtr, sizePtr) {
  const dv = view();
  dv.setUint32(countPtr, strings.length, true);
  dv.setUint32(sizePtr, strings.reduce((n, s) => n + encoder.encode(s).length + 1, 0), true);
  return ESUCCESS;
}

// The bridge to JS (`require "js"`, #1681; `quarz_vm`'s `natives/js.rs`):
// a table of the JS values the program holds, and the imports
// (`quarz_js`) that act on them. A handle is an index and its
// generation, which moves on when the index is released, so that a
// stale handle is refused rather than read. Each import is wrapped
// (`guarded`) so that no JS exception crosses a wasm frame: a throw
// returns `THREW`, with the handle of what was thrown in `out`.

const THREW = 1;
const STALE = 2;
const WRONG_TYPE = 3;
const NOT_UNICODE = 4;
const NO_TEXT = 5;
const ABSENT = 6;

/// The values by index, and their generations (index 0 is never used).
const values = [undefined];
const generations = [0];
const freeIndices = [];
/// Thrown inside an import for a stale handle: `STALE`.
const staleHandle = Symbol("stale handle");
const noBytes = new Uint8Array(0);
/// What the last import left for the module to `take`.
let pending = noBytes;
/// The identities `hash` gives objects and symbols, at their first hash
/// (a symbol's is kept for good: symbols are few).
const objectIds = new WeakMap();
const symbolIds = new Map();
let nextId = 1;
const utf8 = new TextDecoder();
const TYPES = ["undefined", "object", "boolean", "number", "bigint", "string", "symbol", "function"];

/// `v` into the table: its index.
function store(v) {
  let i = freeIndices.pop();
  if (i === undefined) {
    i = values.length;
    values.push(v);
    generations.push(1);
  } else {
    values[i] = v;
  }
  return i;
}

/// Index `i` let go: its generation moves on.
function drop(i) {
  values[i] = undefined;
  generations[i] = (generations[i] + 1) >>> 0 || 1;
  freeIndices.push(i);
}

/// `v` into the table: its handle written at `out`.
function putValue(out, v) {
  const i = store(v);
  const dv = view();
  dv.setUint32(out, i, true);
  dv.setUint32(out + 4, generations[i], true);
}

/// The promises the program awaits that settled, in order, for `drive`
/// to deliver between two runs of the loop: the host operation each
/// settles (`quarz_vm`'s `Scheduler::start_host_op`), the value, and
/// whether it was a rejection. A promise's handlers only queue: nothing
/// calls into the module from them, so nothing enters it while a run
/// is suspended in a task's switch.
let settledPromises = [];
/// What ends `drive`'s wait for the next turn, while it waits.
let wakeDriver;

function settlePromise(op, value, rejected) {
  // (After the end there is nothing to deliver to.)
  if (instance === undefined) return;
  settledPromises.push({ op, value, rejected });
  wakeDriver?.();
}

/// Deliver the settled promises (`quarz_complete`): the value's index in
/// the status (`-1 - index` for a rejection). One the runtime refuses,
/// whose task stopped waiting, is let go here.
function deliver() {
  const batch = settledPromises;
  settledPromises = [];
  for (const { op, value, rejected } of batch) {
    const i = store(value);
    if (instance.exports.quarz_complete(op, rejected ? -1 - i : i, 0, 0) === 0) drop(i);
  }
}

/// The value of a handle; `staleHandle` thrown for a released one. (A
/// wasm `u32` arrives as a signed number: `g >>> 0` is the generation
/// as the table keeps it.)
function valueOf(i, g) {
  if (i === 0 || i >= values.length || generations[i] !== g >>> 0) throw staleHandle;
  return values[i];
}

/// A number (a flag, a code, a length) written at `out`.
function putWord(out, n) {
  view().setUint32(out, Number(n) >>> 0, true);
}

const text = (ptr, len) => utf8.decode(new Uint8Array(memory(), ptr, len));

/// The `n` handles at `ptr`, as their values.
function valuesAt(ptr, n) {
  const dv = view();
  const vs = new Array(n);
  for (let k = 0; k < n; k++) vs[k] = valueOf(dv.getUint32(ptr + 8 * k, true), dv.getUint32(ptr + 8 * k + 4, true));
  return vs;
}

/// `s` for the module to `take`: its length at `out`.
function putText(out, s) {
  pending = encoder.encode(s);
  putWord(out, pending.length);
}

function stringHash(s) {
  let h = 0x811c9dc5;
  for (let k = 0; k < s.length; k++) h = Math.imul(h ^ s.charCodeAt(k), 0x01000193);
  return h >>> 0;
}

const scratch = new DataView(new ArrayBuffer(8));

/// A hash that agrees with `Object.is`: from the value for a primitive
/// (`NaN` one value, `+0` and `-0` apart), from an identity for an object
/// or a symbol.
function hashOf(v) {
  switch (typeof v) {
    case "undefined":
      return 1;
    case "boolean":
      return v ? 3 : 2;
    case "number":
      if (Number.isNaN(v)) return 4;
      scratch.setFloat64(0, v);
      return (scratch.getUint32(0) ^ scratch.getUint32(4)) >>> 0;
    case "string":
      return stringHash(v);
    case "bigint":
      return (stringHash(v.toString()) ^ 0x5bd1e995) >>> 0;
    case "symbol": {
      let id = symbolIds.get(v);
      if (id === undefined) symbolIds.set(v, (id = nextId++));
      return id;
    }
    default: {
      if (v === null) return 5;
      let id = objectIds.get(v);
      if (id === undefined) objectIds.set(v, (id = nextId++));
      return id;
    }
  }
}

/// What `inspect` shows, running no JS: a primitive as itself, anything
/// else by its kind and index.
function describe(v, i) {
  switch (typeof v) {
    case "string":
      return JSON.stringify(v);
    case "number":
      return Object.is(v, -0) ? "-0" : String(v);
    case "bigint":
      return `${v}n`;
    case "boolean":
    case "undefined":
      return String(v);
    default:
      return v === null ? "null" : `#<JS::Value ${typeof v} #${i}>`;
  }
}

/// An error's text for `JS::Error` (`text`'s modes 4 to 6), never
/// throwing: `ABSENT` when there is none.
function errorText(v, mode) {
  try {
    if (mode === 4) {
      const m = v?.message;
      return (typeof m === "string" ? m : String(v)).toWellFormed();
    }
    const t = v?.[mode === 5 ? "name" : "stack"];
    return typeof t === "string" ? t.toWellFormed() : ABSENT;
  } catch {
    return ABSENT;
  }
}

/// An import that never lets a JS exception out: `THREW` with the thrown
/// value's handle at `out` (its last parameter), `STALE` for a released
/// handle; otherwise what it returns, or 0.
function guarded(f) {
  return (...a) => {
    try {
      return f(...a) ?? 0;
    } catch (e) {
      if (e === staleHandle) return STALE;
      putValue(a[a.length - 1], e);
      return THREW;
    }
  };
}

/// The bridge's imports (`quarz_js`).
function bridge() {
  const imports = {
    constant(which, out) {
      putValue(out, which === 0 ? globalThis : which === 1 ? undefined : null);
    },
    number: (n, out) => putValue(out, n),
    boolean: (b, out) => putValue(out, b !== 0),
    string: (ptr, len, out) => putValue(out, text(ptr, len)),
    bytes: (ptr, len, out) => putValue(out, new Uint8Array(memory(), ptr, len).slice()),
    get: (i, g, ptr, len, out) => putValue(out, valueOf(i, g)[text(ptr, len)]),
    get_index: (i, g, n, out) => putValue(out, valueOf(i, g)[n]),
    set(i, g, ptr, len, vi, vg) {
      valueOf(i, g)[text(ptr, len)] = valueOf(vi, vg);
    },
    has: (i, g, ptr, len, out) => putWord(out, text(ptr, len) in valueOf(i, g)),
    remove: (i, g, ptr, len, out) => putWord(out, delete valueOf(i, g)[text(ptr, len)]),
    call(i, g, ptr, len, args, argc, out) {
      const self = valueOf(i, g);
      putValue(out, Reflect.apply(self[text(ptr, len)], self, valuesAt(args, argc)));
    },
    invoke: (i, g, args, argc, out) => putValue(out, Reflect.apply(valueOf(i, g), undefined, valuesAt(args, argc))),
    construct: (i, g, args, argc, out) => putValue(out, Reflect.construct(valueOf(i, g), valuesAt(args, argc))),
    type_of: (i, g, out) => putWord(out, TYPES.indexOf(typeof valueOf(i, g))),
    instance_of: (i, g, ci, cg, out) => putWord(out, valueOf(i, g) instanceof valueOf(ci, cg)),
    is: (i, g, j, h, out) => putWord(out, Object.is(valueOf(i, g), valueOf(j, h))),
    hash: (i, g, out) => putWord(out, hashOf(valueOf(i, g))),
    text(i, g, mode, out) {
      const v = valueOf(i, g);
      let s;
      if (mode === 0) {
        if (typeof v !== "string") return WRONG_TYPE;
        s = v;
      } else if (mode === 1) {
        s = String(v);
      } else if (mode === 2) {
        s = JSON.stringify(v);
        if (s === undefined) return NO_TEXT;
      } else if (mode === 3) {
        s = describe(v, i);
      } else {
        s = errorText(v, mode);
        if (s === ABSENT) return ABSENT;
      }
      if (!s.isWellFormed()) return NOT_UNICODE;
      putText(out, s);
    },
    take(ptr) {
      new Uint8Array(memory()).set(pending, ptr);
      pending = noBytes;
    },
    read_number(i, g, out) {
      const v = valueOf(i, g);
      if (typeof v !== "number") return WRONG_TYPE;
      view().setFloat64(out, v, true);
    },
    read_bool(i, g, out) {
      const v = valueOf(i, g);
      if (typeof v !== "boolean") return WRONG_TYPE;
      putWord(out, v);
    },
    read_bytes(i, g, out) {
      const v = valueOf(i, g);
      let b;
      if (v instanceof ArrayBuffer) b = new Uint8Array(v);
      else if (ArrayBuffer.isView(v)) b = new Uint8Array(v.buffer, v.byteOffset, v.byteLength);
      else return WRONG_TYPE;
      pending = b.slice();
      putWord(out, pending.length);
    },
    array: (args, n, out) => putValue(out, valuesAt(args, n)),
    object(pairs, n, out) {
      // (`fromEntries` defines each property, so a key `__proto__` is a
      // property, not the prototype.)
      const kv = valuesAt(pairs, 2 * n);
      const entries = [];
      for (let k = 0; k < n; k++) entries.push([kv[2 * k], kv[2 * k + 1]]);
      putValue(out, Object.fromEntries(entries));
    },
    parse: (ptr, len, out) => putValue(out, JSON.parse(text(ptr, len))),
    release(i, g) {
      valueOf(i, g);
      drop(i);
    },
    // (A thenable's `then` runs later, in a job, not inside the import.)
    // The handler's response (`JS.serve`): the event's answer.
    // (A promise, as `fetch(request)` gives, answers with what it
    // settles to.)
    respond(i, g) {
      const v = valueOf(i, g);
      const said = describe(v, i);
      const checked = (r) => {
        if (typeof Response !== "function" || r instanceof Response) return r;
        console.error(`quarz: the handler gave ${said}, not a Response`);
        return internalError();
      };
      const rejected = (e) => {
        console.error(`quarz: the handler's promise rejected: ${e}`);
        return internalError();
      };
      answer(typeof v?.then === "function" ? Promise.resolve(v).then(checked, rejected) : checked(v));
    },
    respond_error(ptr, len) {
      console.error(`quarz: the handler raised ${text(ptr, len)}`);
      answer(internalError());
    },
    await_promise(i, g, op) {
      Promise.resolve(valueOf(i, g)).then(
        (v) => settlePromise(op, v, false),
        (e) => settlePromise(op, e, true),
      );
    },
    generation: (i, out) => putWord(out, generations[i]),
  };
  for (const name of Object.keys(imports)) imports[name] = guarded(imports[name]);
  return imports;
}

// The WASI calls the runtime makes. Files, directories and sockets are not
// there (`ENOSYS`, no preopened directory): `File` and `Dir` raise
// `SystemCallError`, as on Workers (#1676).
const calls = {
  args_sizes_get: (countPtr, sizePtr) => sizes(args, countPtr, sizePtr),
  args_get: (ptrs, buf) => putStrings(args, ptrs, buf),
  environ_sizes_get: (countPtr, sizePtr) => sizes([], countPtr, sizePtr),
  environ_get: () => ESUCCESS,
  clock_time_get(id, _precision, resultPtr) {
    // 0: the realtime clock; the others: monotonic.
    const ns = id === 0 ? BigInt(Date.now()) * 1000000n : BigInt(Math.round(performance.now() * 1e6));
    view().setBigUint64(resultPtr, ns, true);
    return ESUCCESS;
  },
  random_get(ptr, len) {
    // (`getRandomValues` fills at most 65536 bytes a call.)
    for (let at = 0; at < len; at += 65536) {
      crypto.getRandomValues(new Uint8Array(memory(), ptr + at, Math.min(65536, len - at)));
    }
    return ESUCCESS;
  },
  fd_write(fd, iovs, iovsLen, writtenPtr) {
    const out = fd === 1 ? stdout : fd === 2 ? stderr : undefined;
    if (!out) return EBADF;
    const dv = view();
    let n = 0;
    for (let i = 0; i < iovsLen; i++) {
      const ptr = dv.getUint32(iovs + i * 8, true);
      const len = dv.getUint32(iovs + i * 8 + 4, true);
      out.push(new Uint8Array(memory(), ptr, len));
      n += len;
    }
    view().setUint32(writtenPtr, n, true);
    return ESUCCESS;
  },
  fd_close: (fd) => (fd <= 2 ? ESUCCESS : EBADF),
  fd_prestat_get: () => EBADF,
  fd_prestat_dir_name: () => EBADF,
  // Only a blocking wait reaches this, which the driven run loop never
  // makes: every subscription is reported as due at once.
  poll_oneoff(subs, events, n, countPtr) {
    const dv = view();
    for (let i = 0; i < n; i++) {
      const userdata = dv.getBigUint64(subs + i * 48, true);
      const tag = dv.getUint8(subs + i * 48 + 8);
      dv.setBigUint64(events + i * 32, userdata, true);
      dv.setUint16(events + i * 32 + 8, ESUCCESS, true);
      dv.setUint8(events + i * 32 + 10, tag);
    }
    dv.setUint32(countPtr, n, true);
    return ESUCCESS;
  },
  sched_yield: () => ESUCCESS,
  proc_exit(code) {
    throw new Exit(code);
  },
};

// Every other WASI call: not there.
const wasi = new Proxy(calls, {
  get: (target, name) => target[name] ?? (() => ENOSYS),
});

let settle;
/// The program's exit code, once it ended.
const finished = new Promise((resolve) => {
  settle = resolve;
});

/// End the run with `code`: the output flushed, the instance dropped.
function finish(code) {
  stdout.flush();
  stderr.flush();
  // (Everything that holds the instance: the suspended tasks' stacks and
  // the wrapped exports too, so that its memory goes on a Worker.)
  instance = undefined;
  tasks.clear();
  taskEntry = run = begin = eventEntry = undefined;
  serving = undefined;
  if (currentEvent) answer(internalError());
  values.length = generations.length = 1;
  freeIndices.length = 0;
  pending = noBytes;
  settledPromises = [];
  wakeDriver = undefined;
  if (nodeProcess) nodeProcess.exitCode = code;
  settle(code);
}

/// `quarz_run`'s results for a program that serves (`JS.serve`, #1681),
/// as `quarz_vm::ffi` names them: serving with no task left (the
/// instance may take another event), and with tasks left, by the top
/// level or an event (it takes none).
const QUARZ_READY = -(2n ** 63n);
const QUARZ_EVENT_DONE = QUARZ_READY + 1n;

/// Once the top level ended after `JS.serve`: whether the instance takes
/// another event (`reusable`), and the event it runs, if any.
let serving;
/// The event running: what answers its request.
let currentEvent;
/// What settles when the top level ends, or the program does.
let settleTopLevel;
const topLevel = new Promise((resolve) => {
  settleTopLevel = resolve;
});

/// The event's answer, once (a later one is dropped).
function answer(response) {
  const e = currentEvent;
  if (e === undefined || e.answered) return;
  e.answered = true;
  e.resolve(response);
}

const internalError = () => new Response("Internal Server Error\n", { status: 500 });

/// Run the program: call into the module (`call`: `quarz_start`,
/// `quarz_event`, then `quarz_run`, through `WebAssembly.promising`)
/// until it ends or serves, and between two runs wait for what it waits
/// on (`nextTurn`) and deliver the promises that settled. A run returns
/// the exit code, a wait for a timer (`-2 - µs`; 0 µs when the run loop
/// hands JS a turn while busy) or for the host alone (`-1`), or one of
/// the serving results (a deadlock ends the program, with 1). One loop
/// at a time, so that runs never overlap: an event's starts only once
/// the previous one returned.
async function drive(call) {
  for (;;) {
    let r;
    try {
      r = await call();
    } catch (e) {
      if (e instanceof Exit) return finish(e.code);
      // What the program printed is still in the runtime's buffer (#1722).
      try {
        instance.exports.quarz_flush_output();
      } catch {
        // (Trapping again: what was written out so far is kept.)
      }
      stdout.flush();
      stderr.flush();
      console.error(`quarz: the program trapped: ${e}`);
      return finish(134);
    }
    if (r >= 0n) return finish(Number(r));
    if (r === QUARZ_READY || r === QUARZ_EVENT_DONE) {
      serving = { reusable: r === QUARZ_READY };
      // (An event that ended without an answer: its handler's task was
      // cancelled.)
      answer(internalError());
      currentEvent = undefined;
      settleTopLevel();
      return;
    }
    call = run;
    // (A timer's delay is at most 2^31 - 1 ms: Node would fire a longer
    // one at once, warning each time. Woken early, the program says how
    // long is left.)
    await nextTurn(r === -1n ? undefined : Math.min(Number(-(r + 2n)) / 1000, 2 ** 31 - 1));
    deliver();
  }
}

/// Run `f` in a macrotask, which lets in what JS settled meanwhile
/// (a microtask lets nothing in, #1681's probe P4): `setImmediate` where
/// there is one (Node, whose `setTimeout(0)` waits a millisecond at
/// least, and workerd under `nodejs_compat`), `setTimeout(0)` elsewhere
/// (workerd without it; a `MessageChannel` message lets nothing in
/// there: #1755's probe). What stops it.
const macrotask =
  typeof setImmediate === "function"
    ? (f) => {
        const t = setImmediate(f);
        return () => clearImmediate(t);
      }
    : (f) => {
        const t = setTimeout(f, 0);
        return () => clearTimeout(t);
      };

/// Wait until a promise the program awaits has settled, or its timer is
/// due (`ms`; none when it waits on the host alone). Due now (0, the run
/// loop handing JS a turn while busy), it waits a macrotask, and a
/// second when nothing settled in the first.
function nextTurn(ms) {
  return new Promise((resolve) => {
    let stop = () => {};
    const done = () => {
      stop();
      wakeDriver = undefined;
      resolve();
    };
    if (settledPromises.length > 0) return done();
    wakeDriver = done;
    if (ms === 0) {
      stop = macrotask(() => {
        stop = macrotask(done);
      });
    } else if (ms !== undefined) {
      const t = setTimeout(done, ms);
      stop = () => clearTimeout(t);
    }
  });
}

let started = false;
/// The run loop's entries, through `WebAssembly.promising`: a task's
/// switch suspends them.
let run, begin, eventEntry;
/// Start the program, once: the module instantiated and initialized, and
/// its top level run until it ends or waits. When instantiating or
/// initializing it fails, or the engine has no JSPI, it ends there with
/// 70 (as the runtime's internal errors), saying why: on a Worker, later
/// requests answer with that end rather than with 503 (#1735).
function start() {
  if (started) return;
  started = true;
  try {
    if (typeof WebAssembly.Suspending !== "function" || typeof WebAssembly.promising !== "function") {
      throw new Error(
        "this engine has no JSPI (WebAssembly.Suspending and WebAssembly.promising), which a --js module switches tasks with: Node 25 or later, or workerd",
      );
    }
    instance = new WebAssembly.Instance(wasm, {
      wasi_snapshot_preview1: wasi,
      quarz_jspi: switching(),
      quarz_js: bridge(),
    });
    instance.exports._initialize();
    taskEntry = WebAssembly.promising(instance.exports.quarz_jspi_entry);
    run = WebAssembly.promising(instance.exports.quarz_run);
    begin = WebAssembly.promising(instance.exports.quarz_start);
    eventEntry = WebAssembly.promising(instance.exports.quarz_event);
  } catch (e) {
    if (e instanceof Exit) return finish(e.code);
    // (What initialization printed, if it got that far, as `drive` does.)
    try {
      instance?.exports?.quarz_flush_output?.();
    } catch {
      // (Trapping again: what was written out so far is kept.)
    }
    stdout.flush();
    stderr.flush();
    console.error(`quarz: the program could not start: ${e}`);
    return finish(70);
  }
  drive(begin);
}

// On Node the program starts when this module is loaded. A Worker may
// not make random values or set timers in its global scope, which the
// runtime does from its start: there the program starts on the first
// request.
if (!inWorker) start();

// On Node, a program left waiting on promises that never settle would
// end silently when nothing else is left to run: it ends with 70, saying
// so.
nodeProcess?.once("beforeExit", () => {
  if (ended !== undefined || instance === undefined) return;
  // (A program serving, between events: nothing more comes on Node.)
  if (serving && currentEvent === undefined) return finish(0);
  console.error("quarz: the program waits on JS promises that never settle");
  finish(70);
});

export { finished };

let ended;
finished.then((code) => {
  ended = code;
  settleTopLevel();
});

/// Why the instance took no event, each said once.
const refusalsSaid = new Set();
function refuse(why) {
  if (!refusalsSaid.has(why)) console.error(`quarz: ${why}`);
  refusalsSaid.add(why);
  return new Response("Service Unavailable\n", { status: 503, headers: { "Retry-After": "1" } });
}

/// Run one event (`quarz_event`, its handle the event's): its answer,
/// once the handler gave it or the event ended without one. The event's
/// runs go on after the answer until it ends (`waitUntil`).
function serveEvent(event, ctx) {
  const response = new Promise((resolve) => {
    currentEvent = { resolve, answered: false };
  });
  const i = store(event);
  const g = generations[i];
  const done = drive(() => eventEntry(i, g));
  ctx?.waitUntil?.(done);
  return response;
}

export default {
  // (A Worker. The first request starts the program. A program that
  // never calls `JS.serve` answers with how it ended, once it has, and
  // every later request with the same; `waitUntil` keeps its timers going
  // if its client goes. A program that serves gives each request to its
  // handler, one at a time: a request while another runs, or after the
  // top level or an event left tasks behind, answers 503 (the pool of
  // instances that takes them is #1681's next part).)
  async fetch(request, env, ctx) {
    if (ended === undefined && serving === undefined) {
      // (Only the request that started the program waits for its top
      // level: another may not wait on what that request's context
      // settles.)
      if (started) return refuse("the program is starting");
      start();
      // (Its top level only: a program that serves runs on after it.)
      ctx?.waitUntil?.(topLevel);
      await topLevel;
    }
    if (ended !== undefined) return new Response(`exit ${ended}\n`);
    if (currentEvent !== undefined) return refuse("an event is running; one at a time on an instance");
    if (!serving.reusable) return refuse("tasks were left running (by the top level or an event): the instance takes no event");
    return serveEvent({ type: "fetch", request, env, ctx }, ctx);
  },
};
