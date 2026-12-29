// The JS glue of a Quarz program built with `quarz build --target
// wasm32-wasip1 --js` (#1680): it instantiates the program's module (a
// WASI reactor), gives it the WASI calls it makes, and drives its run
// loop, which returns here rather than block (a timer: `setTimeout`).
// Tasks switch through JSPI (#1682): the engine must have
// `WebAssembly.Suspending` and `WebAssembly.promising` (Node 25 or later,
// workerd), or the program ends at its start with 70, saying so.
// On a Worker it keeps a pool of instances of the module, each taking one
// request at a time (#1681). Experimental: what this file exports and how
// it drives the module may change.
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
const utf8 = new TextDecoder();
const TYPES = ["undefined", "object", "boolean", "number", "bigint", "string", "symbol", "function"];

// The bridge to JS (`require "js"`, #1681; `quarz_vm`'s `natives/js.rs`):
// each instance keeps a table of the JS values its program holds, and
// the imports (`quarz_js`) that act on them. A handle is an index and its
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

/// The identities `hash` gives objects and symbols, at their first hash
/// (a symbol's is kept for good: symbols are few). Shared by the
/// instances: an object's hash is the same in each.
const objectIds = new WeakMap();
const symbolIds = new Map();
let nextId = 1;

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

/// `quarz_run`'s results for a program that serves (`JS.serve`, #1681),
/// as `quarz_vm::ffi` names them: serving with no task left, and with
/// tasks left (by the top level: the instance takes one event; by an
/// event: it takes no other).
const QUARZ_READY = -(2n ** 63n);
const QUARZ_EVENT_DONE = QUARZ_READY + 1n;

const internalError = () => new Response("Internal Server Error\n", { status: 500 });

/// The pool's timings (#1681): a busy request polls from 5 ms, doubling
/// to 80 ms; an event's runs may go on 30 s after its response
/// (`waitUntil`'s limit), and 5 s more, before its instance is forgotten.
const POLL_FIRST_MS = 5;
const POLL_MAX_MS = 80;
const AFTER_RESPONSE_MS = 35_000;
/// While a task writes the response's body (`JS.write_body`), those 35 s
/// count from the last beat of a timer of the event's own, this often.
/// The timer stops with the event: an event the platform ended in the
/// middle of its body, whose task then never ends, is let go 35 s later,
/// and one whose body only pauses is not. (The request's `signal` does
/// not tell: it aborts at the next write after the client left.)
const BODY_BEAT_MS = 10_000;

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

/// One instance of the module: its program, the JS values it holds, its
/// tasks' stacks, and the state of its top level and its event.
function createInstance() {
  const stdout = new Lines((line) => console.log(line));
  const stderr = new Lines((line) => console.error(line));
  let instance;
  const memory = () => instance.exports.memory.buffer;
  const view = () => new DataView(memory());
  /// The run loop's entries, through `WebAssembly.promising`: a task's
  /// switch suspends them.
  let run, begin, eventEntry;
  /// The tasks started and not finished, by id (`quarz_vm::coro`'s
  /// `jspi`): what the scheduler's `start` or `resume` waits for
  /// (`waiter`, settled when the task suspends or ends) and what goes
  /// back into the suspended task (`resume`).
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

  /// The values by index, and their generations (index 0 is never used).
  const values = [undefined];
  const generations = [0];
  const freeIndices = [];
  /// Thrown inside an import for a stale handle: `STALE`.
  const staleHandle = Symbol("stale handle");
  const noBytes = new Uint8Array(0);
  /// What the last import left for the module to `take`.
  let pending = noBytes;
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
        const event = currentEvent;
        const checked = (r) => {
          if (typeof Response !== "function" || r instanceof Response) return r;
          console.error(`quarz: the handler gave ${said}, not a Response`);
          return failure(event);
        };
        const rejected = (e) => {
          console.error(`quarz: the handler's promise rejected: ${e}`);
          return failure(event);
        };
        answer(typeof v?.then === "function" ? Promise.resolve(v).then(checked, rejected) : checked(v));
      },
      respond_error(ptr, len) {
        console.error(`quarz: the handler raised ${text(ptr, len)}`);
        answer(failure(currentEvent));
      },
      body_started: () => bodyStarted(),
      body_ended: () => bodyEnded(),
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

  /// How the instance's program ended: its exit code, once it has.
  let ended;
  let settleEnd;
  const finished = new Promise((resolve) => {
    settleEnd = resolve;
  });
  /// Whether its top level failed (an exception nothing rescued, a trap,
  /// or the instance running out of memory as it was made) rather than
  /// ended: a host that serves tries another instance.
  let failed = false;
  /// Once the top level ended after `JS.serve`: whether the instance
  /// takes one event only (its top level left tasks running).
  let serving;
  /// The event running: what answers its request.
  let currentEvent;
  /// When an event's runs must have ended (its response's time, then
  /// `waitUntil`'s 30 s and a margin), past which the instance is
  /// forgotten.
  let deadline;
  /// How many `JS.write_body` tasks run, and the timer that beats
  /// meanwhile (`BODY_BEAT_MS`).
  let bodies = 0;
  let bodyBeat;
  /// Whether a run is in progress: the module entered, its promise not
  /// yet settled.
  let running = false;
  /// Whether a run was cut off: still in progress at the macrotask after
  /// its start. A run's switches settle in microtasks (every `Suspending`
  /// promise is settled by the run itself), so a run that outlives a
  /// macrotask was stopped in the module (the platform's CPU limit, or a
  /// request cancelled), and its instance is poisoned.
  let cutOff = false;
  let currentRun;
  /// Whether the instance was forgotten: its runs and entries end.
  let forgotten = false;
  /// A cancellation of the event to deliver between runs (an abort).
  let cancelling = false;
  /// Whether a request holds it for its event (from its creation, for
  /// the request that starts it): no other takes it meanwhile.
  let reserved = true;
  let settleTopLevel;
  /// What settles when the top level ends, or the program does.
  const topLevel = new Promise((resolve) => {
    settleTopLevel = resolve;
  });

  /// The event's answer, once (a later one is dropped).
  function answer(response) {
    const e = currentEvent;
    if (e === undefined || e.answered) return;
    e.answered = true;
    clearTimeout(e.timer);
    deadline = Date.now() + AFTER_RESPONSE_MS;
    e.resolve(response);
  }

  /// The 500 of an event whose handler gave no response: nobody reads a
  /// body it writes, whose writes may then never settle, so the event has
  /// the 35 s of any other.
  function failure(event) {
    if (event !== undefined) {
      event.failed = true;
      if (event === currentEvent) stopBeat();
    }
    return internalError();
  }

  /// The event's body is being written: its time after the response
  /// starts again.
  function beat() {
    if (deadline !== undefined && !currentEvent?.failed) deadline = Date.now() + AFTER_RESPONSE_MS;
  }

  /// (On a Worker only: on Node nothing reads the deadline, and a timer
  /// would keep a program that waits for ever from being ended.)
  function bodyStarted() {
    bodies++;
    beat();
    if (!inWorker || bodyBeat !== undefined || currentEvent?.failed) return;
    // (Another request's sweep may forget the instance, and cannot clear
    // this event's timer: the timer then clears itself.)
    const timer = setInterval(() => {
      if (bodyBeat === timer) beat();
      else clearInterval(timer);
    }, BODY_BEAT_MS);
    bodyBeat = timer;
  }

  function bodyEnded() {
    if (bodies > 0) bodies--;
    beat();
    if (bodies === 0) stopBeat();
  }

  /// No timer is left on an instance whose event, or program, ended.
  function stopBeat() {
    clearInterval(bodyBeat);
    bodyBeat = undefined;
  }

  /// End the instance's program with `code`: the output flushed, the
  /// module let go.
  function finish(code) {
    stdout.flush();
    stderr.flush();
    release();
    if (nodeProcess && !inWorker) nodeProcess.exitCode = code;
    ended = code;
    settleEnd(code);
    settleTopLevel();
  }

  /// Let go of everything that holds the module (the suspended tasks'
  /// stacks, the wrapped exports), so that its memory goes on a Worker;
  /// an event still unanswered answers 500.
  function release() {
    stopBeat();
    instance = undefined;
    tasks.clear();
    taskEntry = run = begin = eventEntry = undefined;
    values.length = generations.length = 1;
    freeIndices.length = 0;
    pending = noBytes;
    settledPromises = [];
    wakeDriver = undefined;
    answer(internalError());
  }

  /// Run the program: call into the module (`call`: `quarz_start`,
  /// `quarz_event`, then `quarz_run`, through `WebAssembly.promising`)
  /// until it ends or serves, and between two runs wait for what it
  /// waits on (`nextTurn`), deliver the promises that settled and a
  /// cancellation. A run returns the exit code, a wait for a timer
  /// (`-2 - µs`; 0 µs when the run loop hands JS a turn while busy) or
  /// for the host alone (`-1`), or one of the serving results. One loop
  /// at a time per instance, so that its runs never overlap.
  async function drive(call, topLevelRun) {
    for (;;) {
      if (forgotten || ended !== undefined) return;
      let r;
      running = true;
      const thisRun = {};
      currentRun = thisRun;
      macrotask(() => {
        if (running && currentRun === thisRun) cutOff = true;
      });
      try {
        r = await call();
      } catch (e) {
        running = false;
        if (forgotten) return;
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
        failed = topLevelRun;
        return finish(134);
      }
      running = false;
      if (forgotten) return;
      if (r >= 0n) {
        failed = topLevelRun && instance.exports.quarz_top_level_failed() === 1;
        if (!topLevelRun) console.error(`quarz: an instance was dropped: its program ended in an event (exit ${r})`);
        return finish(Number(r));
      }
      if (r === QUARZ_READY || r === QUARZ_EVENT_DONE) {
        const left = r === QUARZ_EVENT_DONE;
        // (The top level leaving tasks makes an instance that takes one
        // event; an event leaving them, one that takes no other.)
        serving = topLevelRun ? { singleUse: left, served: false, left: false } : { ...serving, left };
        // (An event that ended without an answer: its handler's task
        // was cancelled.)
        answer(internalError());
        currentEvent = undefined;
        deadline = undefined;
        bodies = 0;
        stopBeat();
        settleTopLevel();
        return;
      }
      call = run;
      // (A timer's delay is at most 2^31 - 1 ms: Node would fire a
      // longer one at once, warning each time. Woken early, the program
      // says how long is left.)
      await nextTurn(r === -1n ? undefined : Math.min(Number(-(r + 2n)) / 1000, 2 ** 31 - 1));
      if (forgotten) return;
      if (cancelling) {
        cancelling = false;
        instance.exports.quarz_cancel_event();
      }
      deliver();
    }
  }

  /// Start the program: the module instantiated and initialized, and its
  /// top level run until it ends, serves or waits. When instantiating or
  /// initializing it fails, or the engine has no JSPI, it ends there with
  /// 70 (as the runtime's internal errors), saying why; out of memory, it
  /// is `failed` too.
  function start() {
    const jspi = typeof WebAssembly.Suspending === "function" && typeof WebAssembly.promising === "function";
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
      // (What initialization printed, if it got that far, as `drive`
      // does.)
      try {
        instance?.exports?.quarz_flush_output?.();
      } catch {
        // (Trapping again: what was written out so far is kept.)
      }
      stdout.flush();
      stderr.flush();
      console.error(`quarz: the program could not start: ${e}`);
      // (Running out of memory may pass: a host that serves tries another
      // instance. A module that traps or does not link, or an engine
      // without JSPI, never runs it: the program ends, #1735.)
      failed = jspi && e instanceof RangeError && /out of memory/i.test(e.message);
      return finish(70);
    }
    drive(begin, true);
  }

  /// Run one event (`quarz_event`, its handle the event's): its answer,
  /// once the handler gave it or the event ended without one. The
  /// event's runs go on after the answer until it ends (`waitUntil`).
  /// `timeout` (ms), when given, answers 504 and forgets the instance if
  /// no answer came by then.
  function serve(event, ctx, signal, timeout) {
    reserved = false;
    const response = new Promise((resolve) => {
      currentEvent = { resolve, answered: false, timer: undefined };
    });
    const e = currentEvent;
    if (timeout !== undefined) {
      e.timer = setTimeout(() => {
        if (e.answered) return;
        e.answered = true;
        e.resolve(new Response("Gateway Timeout\n", { status: 504 }));
        forget("a request timed out (QUARZ_REQUEST_TIMEOUT)", true);
      }, timeout);
    }
    // (A client gone before the answer cancels the event; after it, the
    // event's `JS.wait_until` tasks run on.)
    signal?.addEventListener?.("abort", () => {
      if (currentEvent !== e || e.answered) return;
      cancelling = true;
      wakeDriver?.();
    });
    const i = store(event);
    const g = generations[i];
    const done = drive(() => eventEntry(i, g), false);
    ctx?.waitUntil?.(done);
    return response;
  }

  /// Forget the instance (`why` logged, unless the caller said why):
  /// its runs stop at their next return, its entries refuse, an
  /// unanswered event answers 500. `wake`, from the event's own request
  /// only, ends a driver waiting for its next turn (another request may
  /// not settle what this one awaits; a driver left waiting is let go
  /// with the instance).
  function forget(why, wake = false) {
    if (forgotten || ended !== undefined) return;
    forgotten = true;
    if (why !== undefined) console.error(`quarz: an instance was dropped: ${why}`);
    stdout.flush();
    stderr.flush();
    if (wake) wakeDriver?.();
    release();
    settleTopLevel();
  }

  return {
    start,
    serve,
    forget,
    topLevel,
    finished,
    /// Its exit code, once its program ended.
    get ended() {
      return ended;
    },
    get failed() {
      return failed;
    },
    get forgotten() {
      return forgotten;
    },
    /// Whether its top level ended after `JS.serve`.
    get serving() {
      return serving !== undefined;
    },
    /// Why it takes no other event, if so.
    get spent() {
      if (serving?.left) return "an event left tasks running";
      if (serving?.singleUse && serving.served) return "its top level left tasks running";
      return undefined;
    },
    /// Hold it for a request's event (`idle` was true just now).
    reserve() {
      reserved = true;
      if (serving) serving.served = true;
    },
    /// Give it back unused (its request went before its event started).
    unreserve() {
      reserved = false;
      if (serving) serving.served = false;
    },
    /// Whether it may take an event now.
    get idle() {
      return ended === undefined && !forgotten && !reserved && serving !== undefined && currentEvent === undefined && !running;
    },
    /// Whether a run was cut off in the module (see `cutOff` above).
    get cutOff() {
      return cutOff;
    },
    get eventRunning() {
      return currentEvent !== undefined;
    },
    get pastDeadline() {
      return deadline !== undefined && Date.now() > deadline;
    },
    /// Its linear memory's size, in bytes.
    get memoryBytes() {
      return instance ? instance.exports.memory.buffer.byteLength : 0;
    },
  };
}

// On Node the program starts when this module is loaded, as one
// instance. A Worker may not make random values or set timers in its
// global scope, which the runtime does from its start: there the first
// request starts an instance, and the pool below gives requests to
// instances.
const nodeInstance = inWorker ? undefined : createInstance();
nodeInstance?.unreserve();
nodeInstance?.start();

// On Node, a program left waiting on promises that never settle would
// end silently when nothing else is left to run: it ends with 70, saying
// so. A program serving with no event running ends with 0 (without its
// `at_exit` blocks): nothing more comes on Node.
nodeProcess?.once("beforeExit", () => {
  if (nodeInstance === undefined || nodeInstance.ended !== undefined || nodeInstance.forgotten) return;
  if (nodeInstance.serving && !nodeInstance.eventRunning) {
    nodeProcess.exitCode = 0;
    return;
  }
  console.error("quarz: the program waits on JS promises that never settle");
  nodeProcess.exitCode = 70;
});

/// The program's exit code: on Node, when it ended; on a Worker, when a
/// program that does not serve ended (every later request answers with
/// it).
let settleProgram;
const programEnded = new Promise((resolve) => {
  settleProgram = resolve;
});
const finished = nodeInstance ? nodeInstance.finished : programEnded;
export { finished };

/// The settings (#1681), read once from the deployment's variables at
/// the first request: a bad value is logged and the default kept.
/// QUARZ_REQUEST_TIMEOUT is 60 s unless set (`off` turns it off): workerd
/// cancels a request that waits on what never comes as hung without
/// aborting its signal, so without a timeout its instance would stay
/// held (decided on #1681, 2026-12-12).
let settings;
function readSettings(env) {
  const s = { maxInstances: 8, idleMemoryLimit: 32 * 2 ** 20, requestTimeout: 60_000, busyWait: 1000 };
  const read = (name, parse) => {
    const v = env?.[name];
    if (v === undefined || v === null) return undefined;
    const got = parse(String(v).trim());
    if (got === undefined) console.error(`quarz: ${name}=${JSON.stringify(String(v))} is not valid: the default is kept`);
    return got;
  };
  const count = (t) => (/^[1-9][0-9]*$/.test(t) ? Number(t) : undefined);
  // (A timer's delay is at most 2^31 - 1 ms: Node fires a longer one at
  // once.)
  const delay = (t) => {
    const n = count(t);
    return n !== undefined && n < 2 ** 31 ? n : undefined;
  };
  const ms = (t) => (/^[0-9]+$/.test(t) ? Number(t) : undefined);
  const bytes = (t) => {
    const m = /^([1-9][0-9]*)\s*(KiB|MiB|GiB)?$/.exec(t);
    return m ? Number(m[1]) * { undefined: 1, KiB: 2 ** 10, MiB: 2 ** 20, GiB: 2 ** 30 }[m[2]] : undefined;
  };
  s.maxInstances = read("QUARZ_MAX_INSTANCES", count) ?? s.maxInstances;
  s.idleMemoryLimit = read("QUARZ_IDLE_MEMORY_LIMIT", bytes) ?? s.idleMemoryLimit;
  const timeout = read("QUARZ_REQUEST_TIMEOUT", (t) => (t === "off" ? null : delay(t)));
  s.requestTimeout = timeout === null ? undefined : (timeout ?? s.requestTimeout);
  s.busyWait = read("QUARZ_BUSY_WAIT", ms) ?? s.busyWait;
  return s;
}

/// The instances a Worker has: starting, serving or idle.
const pool = [];
/// The exit code of a program that ended without serving (W4): every
/// later request answers with it, running nothing.
let programEnd;

/// Why an instance was dropped, or a request refused, each said once.
const said = new Set();
function sayOnce(what) {
  if (!said.has(what)) console.error(`quarz: ${what}`);
  said.add(what);
}

function remove(inst) {
  const k = pool.indexOf(inst);
  if (k >= 0) pool.splice(k, 1);
}

/// Drop the instances that cannot take an event again: ended, forgotten,
/// spent, cut off, over the idle memory limit, or past their deadline.
function sweep() {
  for (const inst of [...pool]) {
    if (inst.ended !== undefined || inst.forgotten) remove(inst);
    else if (inst.pastDeadline) {
      inst.forget("its event ran past 30 s after its response (waitUntil's limit)");
      remove(inst);
    } else if (inst.cutOff) {
      inst.forget("a run was cut off in the module");
      remove(inst);
    } else if (inst.idle && inst.spent) {
      sayOnce(`an instance was not reused: ${inst.spent}`);
      inst.forget();
      remove(inst);
    } else if (inst.idle && inst.memoryBytes > settings.idleMemoryLimit) {
      sayOnce(`an instance was not reused: its memory is over QUARZ_IDLE_MEMORY_LIMIT (${settings.idleMemoryLimit} bytes)`);
      inst.forget();
      remove(inst);
    }
  }
}

const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));
const exitResponse = (code) => new Response(`exit ${code}\n`);
const busy = () => new Response("Service Unavailable\n", { status: 503, headers: { "Retry-After": "1" } });
const timedOut = () => new Response("Gateway Timeout\n", { status: 504 });

/// The one instance on Node (#1763's serving, unchanged): its event when
/// it is between events, else 503.
async function acquireOnNode(signal) {
  await nodeInstance.topLevel;
  if (nodeInstance.ended !== undefined) return exitResponse(nodeInstance.ended);
  if (signal?.aborted) return internalError();
  if (!nodeInstance.idle || nodeInstance.spent) return busy();
  nodeInstance.reserve();
  return nodeInstance;
}

/// An instance that takes this request's event (a new one's top level run
/// in this request), or the response that answers it instead. `due`,
/// when given, is when QUARZ_REQUEST_TIMEOUT answers 504: a top level
/// still running then has its instance dropped.
async function acquire(ctx, due) {
  const since = Date.now();
  let wait = POLL_FIRST_MS;
  for (;;) {
    if (programEnd !== undefined) return exitResponse(programEnd);
    if (due !== undefined && Date.now() >= due) return timedOut();
    sweep();
    const idle = pool.find((inst) => inst.idle);
    if (idle) {
      idle.reserve();
      return idle;
    }
    if (pool.length < settings.maxInstances) {
      const inst = createInstance();
      pool.push(inst);
      inst.start();
      // (Its top level, in this request's context: a program that serves
      // runs on after it, a program that does not runs to its end.)
      ctx?.waitUntil?.(inst.topLevel);
      if (due === undefined) await inst.topLevel;
      else {
        let timer;
        const late = await Promise.race([
          inst.topLevel.then(() => false),
          new Promise((resolve) => {
            timer = setTimeout(() => resolve(true), Math.max(0, due - Date.now()));
          }),
        ]);
        clearTimeout(timer);
        if (late) {
          inst.forget("a request timed out in its instance's top level (QUARZ_REQUEST_TIMEOUT)", true);
          remove(inst);
          return timedOut();
        }
      }
      if (inst.ended === undefined && !inst.forgotten) {
        inst.reserve();
        return inst;
      }
      remove(inst);
      if (inst.failed) return internalError();
      // (A program that does not serve: W4, today's answer.)
      if (programEnd === undefined && inst.ended !== undefined) {
        programEnd = inst.ended;
        settleProgram(programEnd);
      }
      return exitResponse(inst.ended ?? 70);
    }
    // (Every instance busy, at the cap: a request may not wait on what
    // another's context settles, so it polls on its own timer.)
    if (Date.now() - since >= settings.busyWait) {
      sayOnce("a request found every instance busy (QUARZ_MAX_INSTANCES)");
      return busy();
    }
    await sleep(due === undefined ? wait : Math.max(0, Math.min(wait, due - Date.now())));
    wait = Math.min(wait * 2, POLL_MAX_MS);
  }
}

export default {
  // (A Worker. Each request goes to an instance of the program, one
  // request at a time on each: an idle one, or a new one under the cap,
  // whose top level runs first; when every instance is busy it waits for
  // one, then answers 503. A program that never calls `JS.serve` answers
  // with how it ended, and every later request with the same. A request
  // whose instance fails (a trap, an exception at its top level, an
  // `exit` or a deadlock in its event) answers 500, and the instance is
  // dropped.)
  async fetch(request, env, ctx) {
    settings ??= readSettings(env);
    const timeout = nodeInstance ? undefined : (settings.requestTimeout ?? undefined);
    const due = timeout === undefined ? undefined : Date.now() + timeout;
    const got = nodeInstance ? await acquireOnNode(request?.signal) : await acquire(ctx, due);
    if (got instanceof Response) return got;
    // (Its time ran out just as it got an instance: the instance, which
    // has done nothing wrong, goes back.)
    if (due !== undefined && Date.now() >= due) {
      got.unreserve();
      return timedOut();
    }
    // (A request aborted before its event started gives the instance
    // back: its client is gone.)
    if (request?.signal?.aborted) {
      got.unreserve();
      return internalError();
    }
    return got.serve({ type: "fetch", request, env, ctx }, ctx, request?.signal, due === undefined ? undefined : due - Date.now());
  },
};
