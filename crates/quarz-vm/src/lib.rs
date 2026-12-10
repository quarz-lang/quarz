//! The Quarz runtime and VM: values, the QIR interpreter, the scheduler
//! and the native methods. Compiled programs (`quarz build`) link this
//! crate as their runtime.

#[cfg(feature = "mimalloc")]
pub mod alloc;
pub mod coro;
pub mod cycles;
pub mod deinit;
#[cfg(target_os = "linux")]
mod epoll;
#[cfg(target_family = "wasm")]
#[path = "host_poll.rs"]
mod epoll;
pub mod ffi;
pub mod ffi_ops;
pub mod interp;
pub mod keys;
pub mod layout;
pub mod methods;
#[cfg(not(target_family = "wasm"))]
pub mod native_bt;
#[cfg(target_family = "wasm")]
#[path = "native_bt_wasm.rs"]
pub mod native_bt;
pub mod native_ext;
pub mod natives;
pub mod ops;
pub mod ptr64;
pub mod rc;
pub mod reflect;
pub mod sched;
pub mod table_hasher;
pub mod task_local;
pub mod transfer;
pub mod value;
pub mod verify;
pub mod vm;

pub use interp::{Interp, SharedState};
pub use quarz_ir::Module;

/// Run a lowered program with the given arguments; returns the exit code.
pub fn run(module: Module, argv: Vec<String>) -> i32 {
    let interp = Interp::new(module, argv);
    interp.run()
}

/// A writer collecting output into a shared buffer (for tests).
pub struct SharedBuffer(pub std::sync::Arc<std::sync::Mutex<Vec<u8>>>);

impl std::io::Write for SharedBuffer {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        crate::interp::lock(&self.0).extend_from_slice(buf);
        Ok(buf.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// Run a lowered program capturing its standard output. Returns the exit
/// code and the output.
pub fn run_capturing(module: Module, argv: Vec<String>) -> (i32, String) {
    let buffer = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    let interp = Interp::with_output(module, argv, Box::new(SharedBuffer(buffer.clone())));
    let code = interp.run();
    drop(interp);
    let out = String::from_utf8_lossy(&crate::interp::lock(&buffer)).into_owned();
    (code, out)
}
