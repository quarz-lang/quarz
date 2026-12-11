// The JS glue of a Quarz program built with `quarz build --target
// wasm32-wasip1 --js` (#1680): it instantiates the program's module (a
// WASI reactor), gives it the WASI calls it makes, and drives its run
// loop, which returns here rather than block (a timer: `setTimeout`).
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
  instance = undefined;
  if (nodeProcess) nodeProcess.exitCode = code;
  settle(code);
}

/// Call into the module (`quarz_start`, `quarz_run`) and act on what it
/// returns: the exit code, or a wait for a timer (`-2 - µs`) or for the
/// host (`-1`, which nothing starts before #1681).
function drive(call) {
  let r;
  try {
    r = call();
  } catch (e) {
    if (e instanceof Exit) return finish(e.code);
    // What the program printed is still in the runtime's buffer (#1722).
    // Asyncify instruments the call (its writer is called indirectly): a
    // trap in the middle of a task switch left it unwinding or rewinding,
    // which would have the call restore another frame's state. Stopped
    // first, the call runs as a plain one.
    try {
      const x = instance.exports;
      if (x.asyncify_get_state() !== 0) x.asyncify_stop_unwind();
      x.quarz_flush_output();
    } catch {
      // (Trapping again: what was written out so far is kept.)
    }
    stdout.flush();
    stderr.flush();
    console.error(`quarz: the program trapped: ${e}`);
    return finish(134);
  }
  if (r >= 0n) return finish(Number(r));
  if (r === -1n) return;
  // (A timer's delay is at most 2^31 - 1 ms: Node would fire a longer one
  // at once, warning each time. Woken early, the program says how long is
  // left.)
  const ms = Math.min(Number(-(r + 2n)) / 1000, 2 ** 31 - 1);
  setTimeout(() => drive(() => instance.exports.quarz_run()), ms);
}

let started = false;
/// Start the program, once: the module instantiated and initialized, and
/// its top level run until it ends or waits. When instantiating or
/// initializing it fails, it ends there with 70 (as the runtime's
/// internal errors), saying why: on a Worker, later requests answer with
/// that end rather than with 503 (#1735).
function start() {
  if (started) return;
  started = true;
  try {
    instance = new WebAssembly.Instance(wasm, { wasi_snapshot_preview1: wasi });
    instance.exports._initialize();
  } catch (e) {
    if (e instanceof Exit) return finish(e.code);
    // (What initialization printed, if it got that far, as `drive` does.)
    try {
      const x = instance?.exports;
      if (x?.asyncify_get_state?.() !== 0) x?.asyncify_stop_unwind?.();
      x?.quarz_flush_output?.();
    } catch {
      // (Trapping again: what was written out so far is kept.)
    }
    stdout.flush();
    stderr.flush();
    console.error(`quarz: the program could not start: ${e}`);
    return finish(70);
  }
  drive(() => instance.exports.quarz_start());
}

// On Node the program starts when this module is loaded. A Worker may
// not make random values or set timers in its global scope, which the
// runtime does from its start: there the program starts on the first
// request.
if (!inWorker) start();

export { finished };

let ended;
finished.then((code) => {
  ended = code;
});

export default {
  // (A Worker. The first request starts the program and answers with how
  // it ended, once it has; `waitUntil` keeps its timers going if its
  // client goes. A request while it runs answers at once, with 503: it
  // may not wait on what another request's context settles. After the
  // end, every request answers with the exit code.)
  async fetch(_request, _env, ctx) {
    if (ended !== undefined) return new Response(`exit ${ended}\n`);
    if (started) return new Response("the program is running\n", { status: 503 });
    start();
    ctx?.waitUntil?.(finished);
    const code = await finished;
    return new Response(`exit ${code}\n`);
  },
};
