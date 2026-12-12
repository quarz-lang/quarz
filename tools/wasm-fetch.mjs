// Send requests to a Quarz program built with `quarz build --target
// wasm32-wasip1 --js` as a Worker gets them (#1681): the glue's `fetch`,
// with the program started by the first request, as on workerd. Each
// argument after the program is a group of paths, separated by commas,
// fetched at once; the groups one after the other, each after what the
// previous one handed to `waitUntil` has ended. It prints each answer's
// status and body, in the order of the paths. The exit code is the
// program's when it ended, else 0.
//
//   node tools/wasm-fetch.mjs path/to/program.mjs /a /b,/c ...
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

const [glue, ...groups] = process.argv.slice(2);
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
    group.split(",").map((path) => worker.fetch(new Request(`http://localhost${path}`), {}, ctx)),
  );
  for (const r of answers) console.log(`${r.status} ${(await r.text()).trim()}`);
  await Promise.allSettled(kept);
}
const now = new Promise((resolve) => setImmediate(() => resolve(0)));
process.exitCode = await Promise.race([finished, now]);
