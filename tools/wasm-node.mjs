// Run a Quarz program built with `quarz build --target wasm32-wasip1 --js`
// on Node (#1680): the glue imports its `.wasm` as workerd does, a compiled
// module, which this hook gives it. The exit code is the program's.
//
//   node tools/wasm-node.mjs path/to/program.mjs [ARGS...]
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
if (!glue) {
  console.error("usage: node tools/wasm-node.mjs PROGRAM.mjs [ARGS...]");
  process.exit(2);
}
// The program's arguments, as the glue reads them (after the script).
process.argv.splice(1, process.argv.length - 1, glue, ...rest);
await import(pathToFileURL(glue).href);
