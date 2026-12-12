// Send requests to a Quarz program built with `quarz build --target
// wasm32-wasip1 --js` as a Worker gets them (#1681): the glue's `fetch`,
// with the program started by the first request, as on workerd. Each
// argument after the program is a group of paths, separated by commas,
// fetched at once; the groups one after the other, each after what the
// previous one handed to `waitUntil` has ended. A path ending in `!N` is
// aborted after N ms (its request's `signal`). `--env NAME=VALUE`, before
// the paths, sets a deployment variable (the glue's settings). It prints
// each answer's status and body, in the order of the paths. The exit
// code is that of a program that ended without serving, else 0.
//
//   node tools/wasm-fetch.mjs path/to/program.mjs [--env NAME=VALUE]... /a /b,/c!20 ...
import { registerHooks } from "node:module";
import { pathToFileURL } from "node:url";

registerHooks({
  load(url, context, next) {
    if (url.endsWith(".wasm")) {
      return {
        format: "module",
        shortCircuit: true,
        source:
          "import { readFileSync } from 'node:fs';" +
          `export default await WebAssembly.compile(readFileSync(new URL(${JSON.stringify(url)})));`,
      };
    }
    return next(url, context);
  },
});

const [glue, ...rest] = process.argv.slice(2);
const env = {};
while (rest[0] === "--env") {
  const [name, ...value] = rest[1].split("=");
  env[name] = value.join("=");
  rest.splice(0, 2);
}
const groups = rest;
if (!glue) {
  console.error("usage: node tools/wasm-fetch.mjs PROGRAM.mjs PATHS...");
  process.exit(2);
}
process.argv.splice(1, process.argv.length - 1, glue);
// (A Worker's: the program starts on the first request.)
Object.defineProperty(globalThis, "navigator", { value: { userAgent: "Cloudflare-Workers" } });
const { default: worker, finished } = await import(pathToFileURL(glue).href);
for (const group of groups) {
  const kept = [];
  const ctx = { waitUntil: (p) => kept.push(p) };
  const answers = await Promise.all(
    group.split(",").map((spec) => {
      const [path, after] = spec.split("!");
      const abort = new AbortController();
      if (after !== undefined) setTimeout(() => abort.abort(), Number(after));
      return worker.fetch(new Request(`http://localhost${path}`, { signal: abort.signal }), env, ctx);
    }),
  );
  for (const r of answers) console.log(`${r.status} ${(await r.text()).trim()}`);
  await Promise.allSettled(kept);
}
const now = new Promise((resolve) => setImmediate(() => resolve(0)));
process.exitCode = await Promise.race([finished, now]);
