// On wasm targets, the shadow stack pointer's accessors that coro.rs's
// Asyncify back end calls (`src/wasm_sp.c`); nothing elsewhere.
fn main() {
    println!("cargo:rerun-if-changed=src/wasm_sp.c");
    let family = std::env::var("CARGO_CFG_TARGET_FAMILY").unwrap_or_default();
    if family.split(',').any(|f| f == "wasm") {
        cc::Build::new()
            .file("src/wasm_sp.c")
            .compile("quarz_wasm_sp");
    }
}
