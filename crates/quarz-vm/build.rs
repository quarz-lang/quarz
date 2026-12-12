// On wasm targets, the shadow stack pointer's accessors that coro.rs's
// wasm back ends (Asyncify and JSPI) call (`src/wasm_sp.s`); nothing elsewhere. The
// assembler is the one `CC_<target>` names, else wasi-sdk's under
// `WASI_SDK_PATH`.
fn main() {
    println!("cargo:rerun-if-changed=src/wasm_sp.s");
    println!("cargo:rerun-if-env-changed=WASI_SDK_PATH");
    let family = std::env::var("CARGO_CFG_TARGET_FAMILY").unwrap_or_default();
    if !family.split(',').any(|f| f == "wasm") {
        return;
    }
    let mut build = cc::Build::new();
    let target = std::env::var("TARGET").unwrap_or_default();
    let named = std::env::var_os(format!("CC_{}", target.replace('-', "_"))).is_some();
    if let (false, Some(sdk)) = (named, std::env::var_os("WASI_SDK_PATH")) {
        let bin = std::path::Path::new(&sdk).join("bin");
        build
            .compiler(bin.join("clang"))
            .archiver(bin.join("llvm-ar"));
    }
    // (cc passes its C flags to the assembler too.)
    build.flag("-Wno-unused-command-line-argument");
    build.file("src/wasm_sp.s").compile("quarz_wasm_sp");
}
