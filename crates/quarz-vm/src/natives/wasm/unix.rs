//! UNIX sockets on wasm targets (#1679): none exist. The types stand in
//! for `std::os::unix::net`'s in `Stream` and `Listener`; the natives
//! raise `NotImplementedError` before making one (#1724), and making one
//! fails as an unsupported operation anyway, so no value of them is ever
//! made.

use std::io;
use std::os::fd::{AsRawFd, RawFd};
use std::path::Path;

fn unsupported<T>() -> io::Result<T> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "UNIX sockets are not supported on this target (wasm)",
    ))
}

#[derive(Debug)]
pub enum UnixStream {}

impl UnixStream {
    pub fn connect<P: AsRef<Path>>(_: P) -> io::Result<UnixStream> {
        unsupported()
    }
    pub fn set_nonblocking(&self, _: bool) -> io::Result<()> {
        match *self {}
    }
    pub fn shutdown(&self, _: std::net::Shutdown) -> io::Result<()> {
        match *self {}
    }
}

impl AsRawFd for UnixStream {
    fn as_raw_fd(&self) -> RawFd {
        match *self {}
    }
}

impl io::Read for UnixStream {
    fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
        match *self {}
    }
}

impl io::Write for UnixStream {
    fn write(&mut self, _: &[u8]) -> io::Result<usize> {
        match *self {}
    }
    fn flush(&mut self) -> io::Result<()> {
        match *self {}
    }
}

#[derive(Debug)]
pub enum UnixListener {}

impl UnixListener {
    pub fn bind<P: AsRef<Path>>(_: P) -> io::Result<UnixListener> {
        unsupported()
    }
    pub fn set_nonblocking(&self, _: bool) -> io::Result<()> {
        match *self {}
    }
    pub fn accept(&self) -> io::Result<(UnixStream, ())> {
        match *self {}
    }
}

impl AsRawFd for UnixListener {
    fn as_raw_fd(&self) -> RawFd {
        match *self {}
    }
}
