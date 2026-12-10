//! `Signal` on wasm targets (#1679): the host has no signals; each
//! native raises as a native that is not built in does (`no_tls`).

use crate::interp::NativeFn;

pub fn register(m: &mut super::Registry<NativeFn>) {
    native!(
        m,
        [
            "Signal.number",
            "Signal.names",
            "Signal.watch",
            "Signal.action",
            "Signal.reader"
        ],
        |i, _, _| {
            Err(i.raise(
                i.program.exc.not_implemented,
                "signals are not supported on this target (wasm)",
            ))
        }
    );
}

/// No signals: nothing to ignore.
pub fn ignore_sigpipe() {}
