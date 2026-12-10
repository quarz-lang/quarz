//! Compiled frames on wasm targets (#1679): there is no C unwinder and
//! no executable to read, and compiled functions will push activations
//! there (`lazy_act: false`, decided on #1676), so no compiled frame is
//! found on the native stack. `table`, which `quarz build` runs on the
//! host after linking, has nothing to read here.

use quarz_ir::FuncId;

/// The section a stripped executable keeps its table in.
pub const SECTION: &str = ".quarz_bt";

/// The name of the compilation unit of the code `quarz build` generates.
pub const UNIT_NAME: &str = "quarz";

/// `quarz build`'s table of an executable: not on a wasm host, which
/// builds nothing (`quarz` itself built for wasm runs programs only).
pub fn table(_exe: &[u8], _function: &dyn Fn(&str) -> Option<FuncId>) -> Result<Vec<u8>, String> {
    Err("no backtrace table on a wasm host".to_string())
}

/// No typed entry is found on the native stack.
pub fn frames() -> Vec<(usize, FuncId, u32)> {
    Vec::new()
}
