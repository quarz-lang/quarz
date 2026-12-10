//! The poller on wasm targets (#1679), with `epoll.rs`'s interface: no
//! descriptor can be waited on there (no sockets, no pipes), so a wait
//! only sleeps until its timeout. The run loop that returns to the host
//! instead of waiting replaces this wait (#1676 plan §2a).

use std::io;
use std::os::fd::RawFd;
use std::time::Duration;

/// What happened to a descriptor (never, on this target).
#[derive(Clone, Copy)]
pub struct Event {
    pub fd: RawFd,
    pub readable: bool,
    pub writable: bool,
    pub failed: bool,
}

pub struct Poller;

impl Poller {
    pub fn new() -> io::Result<Poller> {
        Ok(Poller)
    }

    pub fn add(&self, _fd: RawFd) -> io::Result<()> {
        Ok(())
    }

    pub fn delete(&self, _fd: RawFd) -> io::Result<()> {
        Ok(())
    }

    /// One thread, nothing to wake.
    pub fn notify(&self) -> io::Result<()> {
        Ok(())
    }

    /// Sleep for `timeout`; no event ever arrives. Without a timeout there
    /// is nothing to wait for: return at once.
    pub fn wait(&self, _out: &mut Vec<Event>, timeout: Option<Duration>) -> io::Result<()> {
        if let Some(t) = timeout {
            std::thread::sleep(t);
        }
        Ok(())
    }
}
