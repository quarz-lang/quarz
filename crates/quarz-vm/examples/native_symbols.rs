//! Print every native symbol this build's registries name, one per line,
//! sorted: the `qzn.`/`qzf.`/`qzo.` symbols a compiled program may refer
//! to, and the `qzfc.` entry of each `qzf.` twin (#1712). Built for the
//! host, it is what `quarz build` takes the symbols from;
//! tools/wasm-native-symbols.sh checks that the wasm runtime defines
//! them all.

fn main() {
    let mut out: Vec<String> = Vec::new();
    for (i, map) in quarz_vm::natives::symbols().iter().enumerate() {
        for symbol in map.values() {
            out.push(symbol.to_string());
            if i == quarz_vm::natives::FAST {
                out.push(format!("qzfc.{}", symbol.trim_start_matches("qzf.")));
            }
        }
    }
    out.sort();
    out.dedup();
    for s in out {
        println!("{s}");
    }
}
