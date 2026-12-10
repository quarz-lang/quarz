//! Compiled frames on wasm targets (#1679): there is no C unwinder and
//! no executable to read, and compiled functions will push activations
//! there (`lazy_act: false`, decided on #1676), so no compiled frame is
//! found on the native stack. `table`, which `quarz build` runs on the
//! host, is not built here.

use quarz_ir::FuncId;

/// The section a stripped executable keeps its table in.
pub const SECTION: &str = ".quarz_bt";

/// The name of the compilation unit of the code `quarz build` generates.
pub const UNIT_NAME: &str = "quarz";

/// No typed entry is found on the native stack.
pub fn frames() -> Vec<(usize, FuncId, u32)> {
    Vec::new()
}
