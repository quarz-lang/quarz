//! `Process` on wasm targets (#1679): the host runs no processes; each
//! native raises as a native that is not built in does (`no_tls`), and no
//! `Process::Child` value is ever made.

use crate::interp::{Flow, Interp, NativeFn};
use crate::value::*;

/// A child process: none exists on this target.
pub enum ChildState {}

impl std::fmt::Debug for ChildState {
    fn fmt(&self, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match *self {}
    }
}

impl Watched for ChildState {
    fn watch(&mut self) -> &mut IoWatch {
        match *self {}
    }
    fn closed(&self) -> bool {
        match *self {}
    }
}

pub fn register(m: &mut super::Registry<NativeFn>) {
    native!(
        m,
        [
            "Process.spawn",
            "Process.exec",
            "Process::Child#pid",
            "Process::Child#wait",
            "Process::Child#status",
            "Process::Child#running?",
            "Process::Child#signal",
            "Process::Child#stdin",
            "Process::Child#stdout",
            "Process::Child#stderr"
        ],
        |i, _, _| Err(unsupported(i))
    );
}

fn unsupported(i: &Interp) -> Flow {
    i.raise(
        i.program.exc.not_implemented,
        "processes are not supported on this target (wasm)",
    )
}

pub fn inspect_child(st: &IoCell<ChildState>) -> String {
    match *st.borrow() {}
}
