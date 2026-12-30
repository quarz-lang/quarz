//! Sockets: TCPSocket, TCPServer, UDPSocket, UNIXSocket and UNIXServer,
//! and the primitives of the `Socket` module (whose `tcp`, written in
//! the prelude, races connections to a host's addresses).
//!
//! Every socket is non-blocking. An operation that would block parks the
//! task on the scheduler's reactor until the descriptor is ready, so
//! only the calling task waits: a TCP `connect` too, which waits for the
//! socket to become writable. Name resolution runs on a helper thread
//! for the same reason. `close` releases the descriptor at once rather
//! than when the value is dropped.

#[cfg(target_family = "wasm")]
use super::unix_wasm::{UnixListener, UnixStream};
use crate::rc::Rc;
use std::io::{Read, Write};
#[cfg(not(target_family = "wasm"))]
use std::net::TcpStream;
use std::net::{SocketAddr, TcpListener, UdpSocket};
use std::os::fd::{AsRawFd, RawFd};
#[cfg(not(target_family = "wasm"))]
use std::os::unix::net::{UnixListener, UnixStream};

/// On wasm, the address families by the numbers `Socket.getaddrinfo`
/// reads (as Linux's); nothing is connected or resolved there.
#[cfg(target_family = "wasm")]
mod libc {
    pub use ::libc::c_int;
    pub const AF_UNSPEC: c_int = 0;
    pub const AF_INET: c_int = 2;
    pub const AF_INET6: c_int = 10;
}

use crate::interp::{Args, EvalResult, Flow, Interp, NativeFn};
use crate::value::*;

use super::io::{io, io_of, os_error};
use super::{int, string};

pub fn register(m: &mut super::Registry<NativeFn>) {
    // Socket
    native!(m, "Socket.getaddrinfo", |i, _, a| {
        let host = string(i, a.arg(0), "host")?.to_string();
        let port = port_number(i, a.arg(1))?;
        let family = match a.pos.get(2) {
            None | Some(Value::Nil) => libc::AF_UNSPEC,
            Some(v) => match int(i, v, "family")? {
                4 => libc::AF_INET,
                6 => libc::AF_INET6,
                _ => return Err(i.err_arg("family: 4, 6 or nil")),
            },
        };
        let addrs = getaddrinfo(i, host, port, family)?;
        Ok(Value::array(
            addrs
                .into_iter()
                .map(|a| address_value(i, a))
                .collect::<Result<Vec<_>, _>>()?,
        ))
    });
    // TCPSocket
    native!(m, "TCPSocket.connect", |i, _, a| {
        let addr = address_of(i, a.arg(0))?;
        tcp_connect(i, addr)
    });
    // TCPServer
    native!(m, "TCPServer.new", |i, _, a| {
        let (host, port) = match a.pos.len() {
            1 => ("0.0.0.0".to_string(), int(i, a.arg(0), "port")?),
            _ => (
                string(i, a.arg(0), "host")?.to_string(),
                int(i, a.arg(1), "port")?,
            ),
        };
        if cfg!(target_family = "wasm") {
            return Err(unsupported_on_wasm(i, "TCP servers"));
        }
        let label = format!("{host}:{port}");
        let addr = label.clone();
        let listener = i
            .block_on(move || TcpListener::bind(addr.as_str()))?
            .map_err(|e| os_error(i, e, &label))?;
        listener
            .set_nonblocking(true)
            .map_err(|e| os_error(i, e, "listen"))?;
        Ok(make_listener(i, Listener::Tcp(listener), None))
    });
    native!(m, "TCPServer#accept", listener_accept);
    native!(m, "UNIXServer#accept", listener_accept);
    // UNIXSocket / UNIXServer
    native!(m, "UNIXSocket.new", |i, _, a| unix_connect(i, &a));
    native!(m, "UNIXSocket.open", |i, _, a| {
        let sock = unix_connect(i, &a)?;
        with_closing(i, sock, &a)
    });
    native!(m, "UNIXServer.new", |i, _, a| {
        let path = string(i, a.arg(0), "path")?;
        if cfg!(target_family = "wasm") {
            return Err(unsupported_on_wasm(i, "UNIX sockets"));
        }
        let listener = UnixListener::bind(path).map_err(|e| os_error(i, e, path))?;
        listener
            .set_nonblocking(true)
            .map_err(|e| os_error(i, e, path))?;
        Ok(make_listener(
            i,
            Listener::Unix(listener),
            Some(path.to_string()),
        ))
    });
    // UDPSocket
    native!(m, "UDPSocket.new", |i, _, _| {
        let socket = udp_bind(i, "0.0.0.0:0")?;
        let local = socket.local_addr().ok();
        Ok(io(IoKind::Udp(IoCell::new(UdpState {
            socket: Some(socket),
            local,
            closed: false,
            watch: IoWatch::new(),
        }))))
    });
    native!(m, "UDPSocket#bind", |i, r, a| {
        // Binding after creation replaces the descriptor.
        let host = string(i, a.arg(0), "host")?;
        let port = int(i, a.arg(1), "port")?;
        let st = udp(i, r)?;
        let socket = udp_bind(i, &format!("{host}:{port}"))?;
        let old_fd = udp_fd(i, st)?;
        let waiters = {
            let mut s = st.borrow_mut();
            i.sched.borrow_mut().deregister(old_fd);
            s.local = socket.local_addr().ok();
            s.socket = Some(socket);
            // A new descriptor: it is registered anew where waited on.
            std::mem::take(&mut s.watch).waiters
        };
        for w in waiters {
            i.wake_ref(w);
        }
        Ok(Value::Nil)
    });
    native!(m, "UDPSocket#connect", |i, r, a| {
        let host = string(i, a.arg(0), "host")?.to_string();
        let port = port_number(i, a.arg(1))?;
        let addr = resolve(i, &host, port)?;
        let st = udp(i, r)?;
        let r = match &st.borrow().socket {
            Some(s) => s.connect(addr),
            None => return Err(i.raise(i.program.exc.io_error, "closed stream")),
        };
        r.map_err(|e| os_error(i, e, &format!("{host}:{port}")))?;
        Ok(Value::Nil)
    });
    native!(m, "UDPSocket#send", |i, r, a| {
        let data = payload(i, a.arg(0))?;
        let st = udp(i, r)?;
        let fd = udp_fd(i, st)?;
        let target = match a.pos.len() {
            3 => {
                let host = string(i, a.arg(1), "host")?.to_string();
                let port = port_number(i, a.arg(2))?;
                Some(resolve(i, &host, port)?)
            }
            _ => None,
        };
        loop {
            let r = {
                let s = st.borrow();
                let Some(socket) = s.socket.as_ref() else {
                    return Err(i.raise(i.program.exc.io_error, "closed stream"));
                };
                match target {
                    Some(addr) => socket.send_to(&data, addr),
                    None => socket.send(&data),
                }
            };
            match r {
                Ok(n) => return Ok(Value::Int(n as i64)),
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => i.wait_io(st, fd, true)?,
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
                Err(e) => return Err(os_error(i, e, "send")),
            }
        }
    });
    native!(m, "UDPSocket#recvfrom", |i, r, a| {
        udp_recv(i, r, &a, true, false)
    });
    native!(m, "UDPSocket#recvfrom_bytes", |i, r, a| {
        udp_recv(i, r, &a, true, true)
    });
    native!(m, "UDPSocket#recv", |i, r, a| udp_recv(
        i, r, &a, false, false
    ));
    native!(m, "UDPSocket#recv_bytes", |i, r, a| {
        udp_recv(i, r, &a, false, true)
    });
    // Addresses.
    native!(
        m,
        [
            "TCPSocket#local_address",
            "TCPServer#local_address",
            "UDPSocket#local_address"
        ],
        // While open, what the descriptor answers (a UDP socket's changes
        // with `connect`, which picks the source address of one bound to
        // the wildcard), remembered; once closed, the last one remembered
        // (#1184). An `IOError` when the system gave none, never nil (the
        // result is a `Socket::Address`).
        |i, r, _| {
            let addr = match &io_of(i, r)?.kind {
                IoKind::Socket(st) => st.borrow().local,
                IoKind::Listener(st) => {
                    let mut s = st.borrow_mut();
                    if let Some(Listener::Tcp(l)) = &s.listener {
                        if let Ok(a) = l.local_addr() {
                            s.local = Some(a);
                        }
                    }
                    s.local
                }
                IoKind::Udp(st) => {
                    let mut s = st.borrow_mut();
                    if let Some(a) = s.socket.as_ref().and_then(|u| u.local_addr().ok()) {
                        s.local = Some(a);
                    }
                    s.local
                }
                _ => return Err(i.err_type("not a socket")),
            };
            match addr {
                Some(a) => address_value(i, a),
                None => Err(i.raise(i.program.exc.io_error, "the socket has no local address")),
            }
        }
    );
    native!(m, "TCPSocket#remote_address", |i, r, _| {
        match &io_of(i, r)?.kind {
            IoKind::Socket(st) => {
                // As of the connection, kept after `close` (#1184).
                let peer = st.borrow().peer;
                match peer {
                    Some(a) => address_value(i, a),
                    None => Err(i.raise(i.program.exc.io_error, "the socket has no peer address")),
                }
            }
            _ => Err(i.err_type("not a socket")),
        }
    });
    // Streams in general (sockets and files).
    native!(m, "IO#readpartial", |i, r, a| {
        let max = int(i, a.arg(0), "length")?.max(0) as usize;
        match read_partial(i, r, max)? {
            Some(bytes) => Ok(Value::string(String::from_utf8_lossy(&bytes).into_owned())),
            None => Err(i.raise(i.program.exc.eof_error, "end of file reached")),
        }
    });
    native!(m, "IO#readpartial?", |i, r, a| {
        let max = int(i, a.arg(0), "length")?.max(0) as usize;
        Ok(match read_partial(i, r, max)? {
            Some(bytes) => Value::string(String::from_utf8_lossy(&bytes).into_owned()),
            None => Value::Nil,
        })
    });
    native!(m, "IO#read_bytes", |i, r, a| {
        let max = int(i, a.arg(0), "length")?.max(0) as usize;
        Ok(Value::bytes(read_partial(i, r, max)?.unwrap_or_default()))
    });
    native!(m, "IO#close_write", |i, r, _| {
        shutdown(i, r, std::net::Shutdown::Write)?;
        Ok(Value::Nil)
    });
    native!(m, "IO#close_read", |i, r, _| {
        shutdown(i, r, std::net::Shutdown::Read)?;
        Ok(Value::Nil)
    });
}

// ----- construction ----------------------------------------------------------------

/// Connect to one address without blocking the thread: start the
/// connection, wait for the socket to become writable (only this task
/// waits; `Task.timeout` and `cancel` interrupt it, closing the socket),
/// then read the outcome.
#[cfg(target_family = "wasm")]
fn tcp_connect(interp: &Interp, _: SocketAddr) -> EvalResult {
    Err(unsupported_on_wasm(interp, "TCP connections"))
}

/// `NotImplementedError` for a kind of socket wasm targets lack (#1724,
/// the maintainer's rule of #1705: a missing OS facility raises it, as
/// `Task.blocking` does), raised before the call that would fail with a
/// `SystemCallError`.
fn unsupported_on_wasm(interp: &Interp, what: &str) -> Flow {
    interp.raise(
        interp.program.exc.not_implemented,
        &format!("{what} are not supported on this target (wasm)"),
    )
}

#[cfg(not(target_family = "wasm"))]
fn tcp_connect(interp: &Interp, addr: SocketAddr) -> EvalResult {
    use std::os::fd::FromRawFd;
    let label = addr.to_string();
    let domain = if addr.is_ipv6() {
        libc::AF_INET6
    } else {
        libc::AF_INET
    };
    // SAFETY: plain system calls; the descriptor is owned by the stream
    // from here on (closed when it is dropped, on every error path).
    let fd = unsafe {
        libc::socket(
            domain,
            libc::SOCK_STREAM | libc::SOCK_NONBLOCK | libc::SOCK_CLOEXEC,
            0,
        )
    };
    if fd < 0 {
        return Err(os_error(interp, std::io::Error::last_os_error(), &label));
    }
    let stream = unsafe { TcpStream::from_raw_fd(fd) };
    let (storage, len) = sockaddr_of(addr);
    let r = unsafe {
        libc::connect(
            fd,
            &storage as *const libc::sockaddr_storage as *const libc::sockaddr,
            len,
        )
    };
    if r < 0 {
        let e = std::io::Error::last_os_error();
        if e.raw_os_error() != Some(libc::EINPROGRESS) {
            return Err(os_error(interp, e, &label));
        }
    }
    let sock = make_socket_from(interp, Stream::Tcp(stream), None, Some(addr));
    if r < 0 {
        let st = socket(interp, &sock)?;
        // Until the connection is made or fails: a wake that is not the
        // socket's (a cancellation, in `Task.uncancellable`) finds it still
        // in progress.
        let waited = loop {
            if let Err(e) = interp.wait_io(st, fd, true) {
                break Err(e);
            }
            let mut err: libc::c_int = 0;
            let mut n = std::mem::size_of::<libc::c_int>() as libc::socklen_t;
            // SAFETY: reads an int option into `err`.
            let r = unsafe {
                libc::getsockopt(
                    fd,
                    libc::SOL_SOCKET,
                    libc::SO_ERROR,
                    &mut err as *mut libc::c_int as *mut libc::c_void,
                    &mut n,
                )
            };
            if r < 0 {
                break Err(os_error(interp, std::io::Error::last_os_error(), &label));
            }
            if err != 0 {
                break Err(os_error(
                    interp,
                    std::io::Error::from_raw_os_error(err),
                    &label,
                ));
            }
            // SAFETY: writes at most `len` bytes of a peer address.
            let mut peer: libc::sockaddr_storage = unsafe { std::mem::zeroed() };
            let mut len = std::mem::size_of::<libc::sockaddr_storage>() as libc::socklen_t;
            let r = unsafe {
                libc::getpeername(
                    fd,
                    &mut peer as *mut libc::sockaddr_storage as *mut libc::sockaddr,
                    &mut len,
                )
            };
            if r == 0 {
                break Ok(());
            }
            let e = std::io::Error::last_os_error();
            if e.raw_os_error() != Some(libc::ENOTCONN) {
                break Err(os_error(interp, e, &label));
            }
        };
        if let Err(e) = waited {
            let _ = close(interp, &sock);
            return Err(e);
        }
        // The addresses, now that there is a connection: the peer as the
        // system gives it (127.0.0.1 for a connection to 0.0.0.0), or
        // `addr` when it has reset since.
        let mut s = st.borrow_mut();
        if let Some(Stream::Tcp(t)) = &s.stream {
            let (local, peer) = (t.local_addr().ok(), t.peer_addr().ok());
            s.local = local;
            s.peer = peer.or(Some(addr));
        }
    }
    if let Some(Stream::Tcp(t)) = &socket(interp, &sock)?.borrow().stream {
        let _ = t.set_nodelay(true);
    }
    Ok(sock)
}

/// `addr` as a C socket address.
#[cfg(not(target_family = "wasm"))]
fn sockaddr_of(addr: SocketAddr) -> (libc::sockaddr_storage, libc::socklen_t) {
    // SAFETY: an all-zero sockaddr_storage is valid, and each arm writes a
    // sockaddr that fits in it.
    let mut storage: libc::sockaddr_storage = unsafe { std::mem::zeroed() };
    let len = match addr {
        SocketAddr::V4(a) => {
            let sin = libc::sockaddr_in {
                sin_family: libc::AF_INET as libc::sa_family_t,
                sin_port: a.port().to_be(),
                sin_addr: libc::in_addr {
                    s_addr: u32::from_ne_bytes(a.ip().octets()),
                },
                sin_zero: [0; 8],
            };
            unsafe { std::ptr::write(&mut storage as *mut _ as *mut libc::sockaddr_in, sin) };
            std::mem::size_of::<libc::sockaddr_in>()
        }
        SocketAddr::V6(a) => {
            let sin6 = libc::sockaddr_in6 {
                sin6_family: libc::AF_INET6 as libc::sa_family_t,
                sin6_port: a.port().to_be(),
                sin6_flowinfo: a.flowinfo(),
                sin6_addr: libc::in6_addr {
                    s6_addr: a.ip().octets(),
                },
                sin6_scope_id: a.scope_id(),
            };
            unsafe { std::ptr::write(&mut storage as *mut _ as *mut libc::sockaddr_in6, sin6) };
            std::mem::size_of::<libc::sockaddr_in6>()
        }
    };
    (storage, len as libc::socklen_t)
}

/// The addresses of `host` for `port` in `family` (`AF_INET`, `AF_INET6`
/// or `AF_UNSPEC`), in the resolver's order: at once for a numeric
/// address, else on a helper thread. A failure is a `SocketError` (as
/// for a family the host has no address in). On wasm, where there is no
/// resolver, a name raises `NotImplementedError` (decided on #1737, as
/// for the other missing OS facilities).
fn getaddrinfo(
    interp: &Interp,
    host: String,
    port: u16,
    family: libc::c_int,
) -> Result<Vec<SocketAddr>, Flow> {
    if let Ok(ip) = host.parse::<std::net::IpAddr>() {
        let fits = match family {
            libc::AF_INET => ip.is_ipv4(),
            libc::AF_INET6 => ip.is_ipv6(),
            _ => true,
        };
        return Ok(if fits {
            vec![SocketAddr::new(ip, port)]
        } else {
            Vec::new()
        });
    }
    #[cfg(target_family = "wasm")]
    {
        Err(unsupported_on_wasm(interp, "host name lookups"))
    }
    #[cfg(not(target_family = "wasm"))]
    {
        let label = host.clone();
        let found = interp.block_on_kind(crate::sched::JobKind::Lookup, move || {
            lookup(&host, port, family)
        })?;
        found.map_err(|e| {
            interp.raise(
                interp.program.exc.socket_error,
                &format!("getaddrinfo: {label}: {e}"),
            )
        })
    }
}

/// `getaddrinfo(3)` for stream sockets.
#[cfg(not(target_family = "wasm"))]
fn lookup(host: &str, port: u16, family: libc::c_int) -> Result<Vec<SocketAddr>, String> {
    let c_host = std::ffi::CString::new(host).map_err(|_| "a NUL in the host name".to_string())?;
    // SAFETY: the hints are zeroed but for what is set; the result list is
    // read, then freed once.
    unsafe {
        let mut hints: libc::addrinfo = std::mem::zeroed();
        hints.ai_family = family;
        // No `AI_ADDRCONFIG`: on a host whose only IPv6 address is the
        // loopback's, it would hide `::1` for `localhost` (an attempt to
        // an unreachable family fails at once anyway).
        hints.ai_socktype = libc::SOCK_STREAM;
        let mut res: *mut libc::addrinfo = std::ptr::null_mut();
        let rc = libc::getaddrinfo(c_host.as_ptr(), std::ptr::null(), &hints, &mut res);
        if rc != 0 {
            let msg = std::ffi::CStr::from_ptr(libc::gai_strerror(rc));
            return Err(msg.to_string_lossy().into_owned());
        }
        let mut out = Vec::new();
        let mut p = res;
        while !p.is_null() {
            let ai = &*p;
            if !ai.ai_addr.is_null() {
                match ai.ai_family {
                    libc::AF_INET => {
                        let sin = &*(ai.ai_addr as *const libc::sockaddr_in);
                        let ip = std::net::Ipv4Addr::from(sin.sin_addr.s_addr.to_ne_bytes());
                        out.push(SocketAddr::new(ip.into(), port));
                    }
                    libc::AF_INET6 => {
                        let sin6 = &*(ai.ai_addr as *const libc::sockaddr_in6);
                        let ip = std::net::Ipv6Addr::from(sin6.sin6_addr.s6_addr);
                        out.push(SocketAddr::V6(std::net::SocketAddrV6::new(
                            ip,
                            port,
                            sin6.sin6_flowinfo,
                            sin6.sin6_scope_id,
                        )));
                    }
                    _ => {}
                }
            }
            p = ai.ai_next;
        }
        libc::freeaddrinfo(res);
        out.dedup();
        Ok(out)
    }
}

fn port_number(interp: &Interp, v: &Value) -> Result<u16, Flow> {
    let port = int(interp, v, "port")?;
    u16::try_from(port).map_err(|_| interp.err_arg(&format!("port {port} out of range")))
}

/// A `Socket::Address` as a socket address (its host is numeric).
fn address_of(interp: &Interp, v: &Value) -> Result<SocketAddr, Flow> {
    let Value::Object(obj) = v else {
        return Err(interp.err_type("expected a Socket::Address"));
    };
    let host = obj.field(0).unwrap_or(Value::Nil);
    let host = string(interp, &host, "host")?;
    let port = port_number(interp, &obj.field(1).unwrap_or(Value::Nil))?;
    let ip: std::net::IpAddr = host
        .parse()
        .map_err(|_| interp.err_arg(&format!("not a numeric address: {host}")))?;
    Ok(SocketAddr::new(ip, port))
}

/// `addr` as a `Socket::Address`.
fn address_value(interp: &Interp, addr: SocketAddr) -> EvalResult {
    let value = interp.construct(
        interp.program.rt.socket_address,
        None,
        smallvec::SmallVec::from([]),
        Vec::new(),
        None,
    )?;
    if let Value::Object(obj) = &value {
        obj.set_field(0, Value::string(addr.ip().to_string()));
        obj.set_field(1, Value::Int(addr.port() as i64));
    }
    Ok(value)
}

fn unix_connect(interp: &Interp, args: &Args) -> EvalResult {
    let path = string(interp, args.arg(0), "path")?;
    if cfg!(target_family = "wasm") {
        return Err(unsupported_on_wasm(interp, "UNIX sockets"));
    }
    let stream = UnixStream::connect(path).map_err(|e| os_error(interp, e, path))?;
    stream
        .set_nonblocking(true)
        .map_err(|e| os_error(interp, e, path))?;
    Ok(make_socket(
        interp,
        Stream::Unix(stream),
        Some(path.to_string()),
    ))
}

fn udp_bind(interp: &Interp, addr: &str) -> Result<UdpSocket, Flow> {
    if cfg!(target_family = "wasm") {
        return Err(unsupported_on_wasm(interp, "UDP sockets"));
    }
    let socket = UdpSocket::bind(addr).map_err(|e| os_error(interp, e, addr))?;
    socket
        .set_nonblocking(true)
        .map_err(|e| os_error(interp, e, addr))?;
    Ok(socket)
}

pub(crate) fn make_socket(interp: &Interp, stream: Stream, path: Option<String>) -> Value {
    make_socket_from(interp, stream, path, None)
}

/// A socket on `stream`, whose peer is `peer` when the system no longer
/// gives it (a peer that has reset since `accept` or `connect`).
fn make_socket_from(
    _: &Interp,
    stream: Stream,
    path: Option<String>,
    peer: Option<SocketAddr>,
) -> Value {
    let (local, peer, unix) = match &stream {
        Stream::Tcp(s) => (s.local_addr().ok(), s.peer_addr().ok().or(peer), false),
        Stream::Unix(_) => (None, None, true),
        Stream::Pipe(_) => (None, None, false),
    };
    // (A pipe's end is set by its maker, `process::pipe_io`.)
    let pipe = matches!(stream, Stream::Pipe(_)).then_some(PipeEnd::Read);
    io(IoKind::Socket(IoCell::new(SocketState {
        stream: Some(stream),
        unix,
        pipe,
        rbuf: Vec::new(),
        rbuf_appended: 0,
        eof: false,
        closed: false,
        path,
        local,
        peer,
        writing: false,
        write_waiters: std::collections::VecDeque::new(),
        watch: IoWatch::new(),
    })))
}

fn make_listener(_: &Interp, listener: Listener, path: Option<String>) -> Value {
    let unix = matches!(listener, Listener::Unix(_));
    let local = match &listener {
        Listener::Tcp(l) => l.local_addr().ok(),
        Listener::Unix(_) => None,
    };
    io(IoKind::Listener(IoCell::new(ListenerState {
        listener: Some(listener),
        local,
        unix,
        closed: false,
        path,
        watch: IoWatch::new(),
    })))
}

/// `open` with a block: yield the socket and close it afterwards.
fn with_closing(interp: &Interp, sock: Value, args: &Args) -> EvalResult {
    let Some(b) = &args.block else {
        return Ok(sock);
    };
    let result = interp.call_block(b, smallvec::SmallVec::from([sock.clone()]));
    let _ = close(interp, &sock);
    result
}

/// Resolve `host:port` on a helper thread; the port was checked by
/// `port_number` (#1130).
fn resolve(interp: &Interp, host: &str, port: u16) -> Result<SocketAddr, Flow> {
    use std::net::ToSocketAddrs;
    let label = format!("{host}:{port}");
    let host = host.to_string();
    let addrs = interp
        .block_on_kind(crate::sched::JobKind::Lookup, move || {
            (host.as_str(), port)
                .to_socket_addrs()
                .map(|a| a.collect::<Vec<_>>())
        })?
        .map_err(|e| os_error(interp, e, &label))?;
    addrs.into_iter().next().ok_or_else(|| {
        interp.raise(
            interp.program.exc.system_call_error,
            &format!("{label}: no address"),
        )
    })
}

fn listener_accept(interp: &Interp, recv: &Value, _: Args) -> EvalResult {
    let IoKind::Listener(st) = &io_of(interp, recv)?.kind else {
        return Err(interp.err_type("not a server socket"));
    };
    loop {
        let accepted = {
            let s = st.borrow();
            let Some(listener) = s.listener.as_ref() else {
                return Err(interp.raise(interp.program.exc.io_error, "closed stream"));
            };
            match listener {
                Listener::Tcp(l) => l.accept().map(|(s, a)| (Stream::Tcp(s), Some(a))),
                Listener::Unix(l) => l.accept().map(|(s, _)| (Stream::Unix(s), None)),
            }
        };
        match accepted {
            Ok((stream, peer)) => {
                let path = st.borrow().path.clone();
                let label = path.clone().unwrap_or_else(|| "accept".to_string());
                match &stream {
                    Stream::Tcp(s) => {
                        s.set_nonblocking(true)
                            .map_err(|e| os_error(interp, e, &label))?;
                        let _ = s.set_nodelay(true);
                    }
                    Stream::Unix(s) => s
                        .set_nonblocking(true)
                        .map_err(|e| os_error(interp, e, &label))?,
                    Stream::Pipe(_) => unreachable!("accepted a pipe"),
                }
                return Ok(make_socket_from(interp, stream, path, peer));
            }
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                let fd = listener_fd(interp, st)?;
                interp.wait_io(st, fd, false)?
            }
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            Err(e) => return Err(os_error(interp, e, "accept")),
        }
    }
}

// ----- stream operations (used by the IO natives) ---------------------------------

#[cfg_attr(target_family = "wasm", allow(dead_code))]
pub(crate) fn socket<'a>(interp: &Interp, v: &'a Value) -> Result<&'a IoCell<SocketState>, Flow> {
    match &io_of(interp, v)?.kind {
        IoKind::Socket(st) => Ok(st),
        _ => Err(interp.err_type("not a stream socket")),
    }
}

fn udp<'a>(interp: &Interp, v: &'a Value) -> Result<&'a IoCell<UdpState>, Flow> {
    match &io_of(interp, v)?.kind {
        IoKind::Udp(st) => Ok(st),
        _ => Err(interp.err_type("not a UDP socket")),
    }
}

fn socket_fd(interp: &Interp, st: &IoCell<SocketState>) -> Result<RawFd, Flow> {
    match &st.borrow().stream {
        Some(s) => Ok(s.fd()),
        None => Err(interp.raise(interp.program.exc.io_error, "closed stream")),
    }
}

fn listener_fd(interp: &Interp, st: &IoCell<ListenerState>) -> Result<RawFd, Flow> {
    match &st.borrow().listener {
        Some(l) => Ok(l.fd()),
        None => Err(interp.raise(interp.program.exc.io_error, "closed stream")),
    }
}

fn udp_fd(interp: &Interp, st: &IoCell<UdpState>) -> Result<RawFd, Flow> {
    match &st.borrow().socket {
        Some(s) => Ok(s.as_raw_fd()),
        None => Err(interp.raise(interp.program.exc.io_error, "closed stream")),
    }
}

/// A stream the read natives take from: the bytes read but not yet
/// taken, whether the stream has ended, and how to read more without
/// waiting (a socket, or a TLS connection over one).
///
/// The buffer grows only at its end (`fill`) and is taken from only at
/// its front, so a buffered byte keeps its offset in the stream,
/// `appended() - buffer.len() + index`, until it is taken: `socket_gets`
/// resumes its search from such an offset (#1135).
pub(crate) trait Readable: Watched {
    fn buffer(&mut self) -> (&mut Vec<u8>, bool);
    /// How many bytes `fill` has ever appended to the buffer.
    fn appended(&self) -> u64;
    fn fill(&mut self, chunk: &mut [u8]) -> Fill;
    /// Not to read from (the end of a pipe the program writes).
    fn write_only(&self) -> bool {
        false
    }
}

/// What reading more without waiting gave.
pub(crate) enum Fill {
    /// Bytes, or the end of the stream: look again.
    More,
    /// Nothing until the descriptor is readable.
    Wait(RawFd),
    Closed,
    Failed(StreamError),
}

/// A failure of a stream, made into an exception once its state's lock
/// is released.
pub(crate) enum StreamError {
    Os(std::io::Error, &'static str),
    Tls(super::tls_io::TlsFailure),
}

pub(crate) fn stream_error(interp: &Interp, e: StreamError) -> Flow {
    match e {
        StreamError::Os(e, what) => os_error(interp, e, what),
        StreamError::Tls(f) => super::tls_io::tls_error(interp, f),
    }
}

pub(crate) fn closed_stream(interp: &Interp) -> Flow {
    interp.raise(interp.program.exc.io_error, "closed stream")
}

impl Readable for SocketState {
    fn buffer(&mut self) -> (&mut Vec<u8>, bool) {
        (&mut self.rbuf, self.eof)
    }

    fn appended(&self) -> u64 {
        self.rbuf_appended
    }

    fn write_only(&self) -> bool {
        self.pipe == Some(PipeEnd::Write)
    }

    fn fill(&mut self, chunk: &mut [u8]) -> Fill {
        let Some(stream) = self.stream.as_mut() else {
            return Fill::Closed;
        };
        match stream.read(chunk) {
            Ok(0) => self.eof = true,
            Ok(n) => {
                self.rbuf.extend_from_slice(&chunk[..n]);
                self.rbuf_appended += n as u64;
            }
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => return Fill::Wait(stream.fd()),
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            Err(e) => return Fill::Failed(StreamError::Os(e, "read")),
        }
        Fill::More
    }
}

/// Read from the stream until `take` can take what it wants from the
/// buffer (it sees whether the stream has ended, and the buffer's
/// `Readable::appended`). Taking, and reading
/// more when it cannot, happen under the state's lock, released only to
/// wait for the descriptor: with tasks on several threads, a read call
/// takes a whole unit (a line, all of the rest) however they interleave.
///
/// Tasks sharing the stream wake each other: one that finds nothing
/// registers its wait before releasing the lock, and one that leaves
/// bytes in the buffer (or has seen the end) wakes the waiters, since
/// the descriptor, drained, tells them nothing more (#345).
fn read_with<S: Readable, R>(
    interp: &Interp,
    st: &IoCell<S>,
    mut take: impl FnMut(&mut Vec<u8>, bool, u64) -> Option<R>,
) -> Result<R, Flow> {
    if st.borrow().write_only() {
        return Err(interp.raise(interp.program.exc.io_error, "not opened for reading"));
    }
    let mut chunk = [0u8; 8192];
    loop {
        let mut s = st.borrow_mut();
        // Whether this call read into the buffer (or saw the end).
        let mut filled = false;
        let fd = loop {
            let appended = s.appended();
            let (buf, ended) = s.buffer();
            if let Some(r) = take(buf, ended, appended) {
                let others = leftover_waiters(&mut *s);
                drop(s);
                wake_all(interp, others);
                return Ok(r);
            }
            match s.fill(&mut chunk) {
                Fill::More => filled = true,
                Fill::Wait(fd) => break fd,
                Fill::Closed => {
                    drop(s);
                    return Err(closed_stream(interp));
                }
                Fill::Failed(e) => {
                    drop(s);
                    return Err(stream_error(interp, e));
                }
            }
        };
        // What this call read and could not take (half a line) may be
        // what another waiter wants (any byte, for `readpartial` or
        // `wait_readable`): it is woken before this one parks. (Waking
        // under the state's lock is safe: it touches only the
        // scheduler and the other workers' inboxes.) Only when this
        // call read something, so that two readers of half a line do
        // not wake each other in turn.
        if filled {
            let others = leftover_waiters(&mut *s);
            wake_all(interp, others);
        }
        interp.wait_io_held(st, s, fd, false)?;
    }
}

/// The tasks waiting on the stream, when there is something for them:
/// bytes left in the buffer, or the end of the stream (which the
/// descriptor will not report again). Taken under the state's lock;
/// woken (`wake_all`) once it is released.
fn leftover_waiters<S: Readable>(s: &mut S) -> Vec<crate::sched::TaskRef> {
    let (buf, ended) = s.buffer();
    if buf.is_empty() && !ended {
        return Vec::new();
    }
    s.watch().waiters.clone()
}

fn wake_all(interp: &Interp, tasks: Vec<crate::sched::TaskRef>) {
    if tasks.is_empty() {
        return;
    }
    let mut sched = interp.sched.borrow_mut();
    for t in tasks {
        sched.wake_ref(t);
    }
}

/// One line including its newline; `None` at the end of the stream.
/// With `limit`, a line of more than `limit` bytes before its newline
/// raises `IO::LineTooLong` and is left in the buffer (#1135), checked as
/// the bytes come: a peer that sends no newline does not make the buffer
/// grow past the limit's chunk.
pub(crate) fn socket_gets<S: Readable>(
    interp: &Interp,
    st: &IoCell<S>,
    limit: Option<usize>,
) -> Result<Option<String>, Flow> {
    // The stream offset up to which the buffer was searched and holds no
    // newline: each fill's bytes are searched once, not the whole buffer
    // again (#1135).
    let mut searched = 0;
    let over = |n: usize| limit.is_some_and(|l| n > l);
    let got = read_with(interp, st, |buf, ended, appended| {
        if let Some(pos) = find_newline(buf, appended, &mut searched).0 {
            if over(pos) {
                return Some(Err(()));
            }
            let line: Vec<u8> = buf.drain(..=pos).collect();
            return Some(Ok(Some(String::from_utf8_lossy(&line).into_owned())));
        }
        if over(buf.len()) {
            return Some(Err(()));
        }
        if !ended {
            return None;
        }
        if buf.is_empty() {
            return Some(Ok(None));
        }
        let rest = std::mem::take(buf);
        Some(Ok(Some(String::from_utf8_lossy(&rest).into_owned())))
    })?;
    got.map_err(|()| line_too_long(interp, limit.unwrap_or(0)))
}

/// `IO::LineTooLong` for a line past `limit` bytes.
pub(crate) fn line_too_long(interp: &Interp, limit: usize) -> Flow {
    interp.raise(
        interp.program.exc.line_too_long,
        &format!("line longer than {limit} bytes (limit:)"),
    )
}

/// The bound a line read from a socket or a TLS stream has unless the
/// call gives one (`limit:`), as Go's `bufio.Scanner` and Python's asyncio
/// streams have (#1135); pipes, files and standard input have none.
pub(crate) const SOCKET_LINE_LIMIT: usize = 65_536;

/// The index of the first newline in `buf`, whose end is the stream
/// offset `appended`, searching from the stream offset `searched` (which
/// moves to the end when there is none); and how many bytes it looked
/// at. Bytes taken from the front by another reader meanwhile only move
/// the start past `searched`.
fn find_newline(buf: &[u8], appended: u64, searched: &mut u64) -> (Option<usize>, usize) {
    let start = appended.saturating_sub(buf.len() as u64);
    let from = (searched.saturating_sub(start) as usize).min(buf.len());
    match buf[from..].iter().position(|b| *b == b'\n') {
        Some(i) => (Some(from + i), i + 1),
        None => {
            *searched = appended;
            (None, buf.len() - from)
        }
    }
}

/// Everything up to the end of the stream, or up to `limit` bytes.
pub(crate) fn socket_read<S: Readable>(
    interp: &Interp,
    st: &IoCell<S>,
    limit: Option<usize>,
) -> Result<Vec<u8>, Flow> {
    read_with(interp, st, |buf, ended, _| {
        if let Some(n) = limit {
            if buf.len() >= n {
                return Some(buf.drain(..n).collect());
            }
        }
        ended.then(|| std::mem::take(buf))
    })
}

/// Whatever is available, up to `max` bytes (one read when the buffer is
/// empty); `None` at the end of the stream.
pub(crate) fn socket_read_partial<S: Readable>(
    interp: &Interp,
    st: &IoCell<S>,
    max: usize,
) -> Result<Option<Vec<u8>>, Flow> {
    read_with(interp, st, |buf, ended, _| {
        if !buf.is_empty() {
            let n = max.min(buf.len());
            return Some(Some(buf.drain(..n).collect()));
        }
        ended.then_some(None)
    })
}

/// `IO#wait_readable`: wait until a read would not wait (bytes buffered
/// or readable, or the end of the stream), reading into the stream's
/// buffer but taking nothing from it; false when `deadline` passes
/// first. A cancellation or `Task.timeout` interrupting the wait leaves
/// the stream as it was: what was read stays buffered.
pub(crate) fn socket_wait_readable<S: Readable>(
    interp: &Interp,
    st: &IoCell<S>,
    deadline: Option<std::time::Instant>,
) -> Result<bool, Flow> {
    if st.borrow().write_only() {
        return Err(interp.raise(interp.program.exc.io_error, "not opened for reading"));
    }
    let mut chunk = [0u8; 8192];
    let mut timer = None;
    let r = loop {
        let mut s = st.borrow_mut();
        let fd = loop {
            let (buf, ended) = s.buffer();
            if !buf.is_empty() || ended {
                break None;
            }
            match s.fill(&mut chunk) {
                Fill::More => {}
                Fill::Wait(fd) => break Some(Ok(fd)),
                Fill::Closed => break Some(Err(None)),
                Fill::Failed(e) => break Some(Err(Some(e))),
            }
        };
        let fd = match fd {
            None => {
                // What it read is there for the other readers too.
                let others = leftover_waiters(&mut *s);
                drop(s);
                wake_all(interp, others);
                break Ok(true);
            }
            Some(Ok(fd)) => fd,
            Some(Err(None)) => {
                drop(s);
                break Err(closed_stream(interp));
            }
            Some(Err(Some(e))) => {
                drop(s);
                break Err(stream_error(interp, e));
            }
        };
        if let Some(d) = deadline {
            // (The timer fired, or the deadline passed: either ends the
            // wait; testing only `now()` races with a timer that fired.)
            let fired = timer.is_some_and(|t| !interp.sched.borrow().timer_pending(t));
            if fired || std::time::Instant::now() >= d {
                drop(s);
                break Ok(false);
            }
            if timer.is_none() {
                let me = interp.sched.borrow().current_ref();
                timer = Some(interp.sched.borrow_mut().add_timer_at(d, me.id));
            }
        }
        if let Err(e) = interp.wait_io_held(st, s, fd, false) {
            break Err(e);
        }
    };
    if let Some(t) = timer {
        interp.sched.borrow_mut().cancel_timer(t);
    }
    r
}

pub(crate) fn socket_eof<S: Readable>(interp: &Interp, st: &IoCell<S>) -> Result<bool, Flow> {
    // (As for a `File` not opened for reading.)
    if st.borrow().write_only() {
        return Ok(true);
    }
    read_with(interp, st, |buf, ended, _| {
        if !buf.is_empty() {
            return Some(false);
        }
        ended.then_some(true)
    })
}

/// A stream whose writers take turns: one write call goes out whole.
pub(crate) trait WriteTurn {
    /// Whether a task is in the middle of a write, and the writers
    /// waiting for their turn.
    fn turn(
        &mut self,
    ) -> (
        &mut bool,
        &mut std::collections::VecDeque<crate::sched::TaskRef>,
    );
}

impl WriteTurn for SocketState {
    fn turn(
        &mut self,
    ) -> (
        &mut bool,
        &mut std::collections::VecDeque<crate::sched::TaskRef>,
    ) {
        (&mut self.writing, &mut self.write_waiters)
    }
}

/// Run `body` (a write) in this task's turn: a write that has to wait
/// for the descriptor keeps its turn, and another task's write waits
/// until this one is done, so the bytes of one call are never
/// interleaved with another's.
pub(crate) fn with_write_turn<S: WriteTurn, R>(
    interp: &Interp,
    st: &IoCell<S>,
    body: impl FnOnce() -> Result<R, Flow>,
) -> Result<R, Flow> {
    let me = interp.sched.borrow().current_ref();
    loop {
        {
            let mut s = st.borrow_mut();
            let (writing, waiters) = s.turn();
            if !*writing {
                *writing = true;
                break;
            }
            // Woken by something else (a cancellation, uncancellable),
            // it may be listed already.
            if !waiters.contains(&me) {
                waiters.push_back(me);
            }
        }
        if let Err(flow) = interp.park() {
            // Leaving: a turn this task was woken for (the stream free)
            // goes to the next writer, or nobody would wake it.
            let next = {
                let mut s = st.borrow_mut();
                let (writing, waiters) = s.turn();
                waiters.retain(|t| *t != me);
                if *writing {
                    None
                } else {
                    waiters.pop_front()
                }
            };
            if let Some(next) = next {
                interp.wake_ref(next);
            }
            return Err(flow);
        }
    }
    let r = body();
    let next = {
        let mut s = st.borrow_mut();
        let (writing, waiters) = s.turn();
        *writing = false;
        waiters.pop_front()
    };
    if let Some(next) = next {
        interp.wake_ref(next);
    }
    r
}

/// Write all of `data`, in this task's write turn.
pub fn socket_write(interp: &Interp, st: &IoCell<SocketState>, data: &[u8]) -> Result<(), Flow> {
    if st.borrow().pipe == Some(PipeEnd::Read) {
        return Err(interp.raise(interp.program.exc.io_error, "not opened for writing"));
    }
    with_write_turn(interp, st, || socket_write_all(interp, st, data))
}

fn socket_write_all(interp: &Interp, st: &IoCell<SocketState>, data: &[u8]) -> Result<(), Flow> {
    let fd = socket_fd(interp, st)?;
    let mut written = 0;
    while written < data.len() {
        let r = {
            let mut s = st.borrow_mut();
            let Some(stream) = s.stream.as_mut() else {
                return Err(closed_stream(interp));
            };
            stream.write(&data[written..])
        };
        match r {
            Ok(0) => return Err(interp.raise(interp.program.exc.io_error, "connection closed")),
            Ok(n) => written += n,
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => interp.wait_io(st, fd, true)?,
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            Err(e) => return Err(os_error(interp, e, "write")),
        }
    }
    Ok(())
}

/// `readpartial` / `read_bytes` for any stream kind.
fn read_partial(interp: &Interp, recv: &Value, max: usize) -> Result<Option<Vec<u8>>, Flow> {
    match &io_of(interp, recv)?.kind {
        IoKind::Socket(st) => socket_read_partial(interp, st, max),
        IoKind::Tls(st) => socket_read_partial(interp, st, max),
        _ => {
            let text = super::io::read_limited(interp, recv, max)?;
            Ok(text.map(|t| t.into_bytes()))
        }
    }
}

fn shutdown(interp: &Interp, recv: &Value, how: std::net::Shutdown) -> Result<(), Flow> {
    let r = match &io_of(interp, recv)?.kind {
        // A pipe goes one way: `close_write` on the end the program
        // writes (a child's stdin) closes it, ending the child's input,
        // as `close_read` on the one it reads; the other does nothing.
        IoKind::Socket(st) if st.borrow().pipe.is_some() => {
            let end = st.borrow().pipe;
            let mine = match how {
                std::net::Shutdown::Write => end == Some(PipeEnd::Write),
                std::net::Shutdown::Read => end == Some(PipeEnd::Read),
                std::net::Shutdown::Both => true,
            };
            if mine {
                close(interp, recv)?;
            }
            return Ok(());
        }
        IoKind::Socket(st) => shutdown_stream(&st.borrow(), how),
        IoKind::Tls(st) => {
            if how == std::net::Shutdown::Write {
                return super::tls_io::close_write(interp, st);
            }
            shutdown_stream(&st.borrow().sock, how)
        }
        _ => return Err(interp.err_type("not a stream socket")),
    };
    match r {
        Some(r) => r.map_err(|e| os_error(interp, e, "shutdown")),
        None => Err(closed_stream(interp)),
    }
}

/// Shut down one side of a socket's stream; `None` once it is closed.
pub(crate) fn shutdown_stream(
    s: &SocketState,
    how: std::net::Shutdown,
) -> Option<std::io::Result<()>> {
    Some(match s.stream.as_ref()? {
        Stream::Tcp(t) => t.shutdown(how),
        Stream::Unix(u) => u.shutdown(how),
        // (A pipe goes one way: `close` ends it.)
        Stream::Pipe(_) => Err(std::io::Error::from(std::io::ErrorKind::Unsupported)),
    })
}

/// Close a stream socket's state: deregister the descriptor from the
/// reactor and release it. The tasks waiting on it, returned, are to be
/// woken (they find it closed).
pub(crate) fn close_stream(interp: &Interp, s: &mut SocketState) -> Vec<crate::sched::TaskRef> {
    if let Some(stream) = s.stream.take() {
        interp.sched.borrow_mut().deregister(stream.fd());
        let _ = match &stream {
            Stream::Tcp(t) => t.shutdown(std::net::Shutdown::Both),
            Stream::Unix(u) => u.shutdown(std::net::Shutdown::Both),
            // (Dropped below, which closes it.)
            Stream::Pipe(_) => Ok(()),
        };
    }
    s.closed = true;
    let mut w = std::mem::take(&mut s.watch.waiters);
    w.extend(s.write_waiters.drain(..));
    w
}

/// Close any socket kind: deregister from the reactor, then release the
/// descriptor.
pub fn close(interp: &Interp, recv: &Value) -> Result<(), Flow> {
    // The tasks waiting on the descriptor, on whatever worker: woken, they
    // find it closed.
    let waiters = match &io_of(interp, recv)?.kind {
        IoKind::Socket(st) => close_stream(interp, &mut st.borrow_mut()),
        IoKind::Tls(st) => super::tls_io::close(interp, st),
        IoKind::Listener(st) => {
            let mut s = st.borrow_mut();
            if let Some(listener) = s.listener.take() {
                // (Its address as of now, for `local_address` after it,
                // whatever was asked before, #1184.)
                if let Listener::Tcp(l) = &listener {
                    if let Ok(a) = l.local_addr() {
                        s.local = Some(a);
                    }
                }
                interp.sched.borrow_mut().deregister(listener.fd());
                if let (Listener::Unix(_), Some(path)) = (&listener, &s.path) {
                    let _ = std::fs::remove_file(path);
                }
            }
            s.closed = true;
            std::mem::take(&mut s.watch.waiters)
        }
        IoKind::Udp(st) => {
            let mut s = st.borrow_mut();
            if let Some(socket) = s.socket.take() {
                // (Its address as of now: a `connect` may have changed it.)
                if let Ok(a) = socket.local_addr() {
                    s.local = Some(a);
                }
                interp.sched.borrow_mut().deregister(socket.as_raw_fd());
            }
            s.closed = true;
            std::mem::take(&mut s.watch.waiters)
        }
        _ => Vec::new(),
    };
    for w in waiters {
        interp.wake_ref(w);
    }
    Ok(())
}

pub fn is_closed(io: &IoVal) -> bool {
    match &io.kind {
        IoKind::Socket(st) => st.borrow().closed,
        IoKind::Tls(st) => st.borrow().sock.closed,
        IoKind::Listener(st) => st.borrow().closed,
        IoKind::Udp(st) => st.borrow().closed,
        IoKind::File(f) => f.borrow().closed,
        _ => false,
    }
}

pub fn socket_path(io: &IoVal) -> Option<String> {
    match &io.kind {
        IoKind::Socket(st) => st.borrow().path.clone(),
        IoKind::Listener(st) => st.borrow().path.clone(),
        _ => None,
    }
}

// ----- UDP ---------------------------------------------------------------------------

fn udp_recv(
    interp: &Interp,
    recv: &Value,
    args: &Args,
    with_addr: bool,
    binary: bool,
) -> EvalResult {
    let max = int(interp, args.arg(0), "length")?.max(0) as usize;
    let st = udp(interp, recv)?;
    let fd = udp_fd(interp, st)?;
    // A datagram holds at most 65,535 bytes: room for more is never
    // filled, and a `length` from input must not size the buffer (#1141).
    let mut buf = vec![0u8; max.clamp(1, 1 << 16)];
    loop {
        let r = {
            let s = st.borrow();
            let Some(socket) = s.socket.as_ref() else {
                return Err(interp.raise(interp.program.exc.io_error, "closed stream"));
            };
            socket.recv_from(&mut buf)
        };
        match r {
            Ok((n, from)) => {
                buf.truncate(n);
                let data = if binary {
                    Value::bytes(buf)
                } else {
                    Value::string(String::from_utf8_lossy(&buf).into_owned())
                };
                return Ok(if with_addr {
                    Value::array(vec![data, address_value(interp, from)?])
                } else {
                    data
                });
            }
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                interp.wait_io(st, fd, false)?
            }
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            Err(e) => return Err(os_error(interp, e, "recv")),
        }
    }
}

// ----- helpers ---------------------------------------------------------------------

/// The bytes of a String or Bytes argument.
pub fn payload(interp: &Interp, v: &Value) -> Result<Vec<u8>, Flow> {
    Ok(match v {
        Value::Bytes(b) => b.to_vec(),
        other => interp.to_s(other)?.as_bytes().to_vec(),
    })
}

pub fn inspect_socket(interp: &Interp, io: &Rc<IoVal>) -> String {
    let closed = if is_closed(io) { " (closed)" } else { "" };
    match &io.kind {
        IoKind::Socket(st) => {
            let s = st.borrow();
            if s.pipe.is_some() {
                format!("#<IO:pipe{closed}>")
            } else if s.unix {
                format!(
                    "#<UNIXSocket {}{closed}>",
                    s.path.clone().unwrap_or_default()
                )
            } else {
                format!(
                    "#<TCPSocket {}{closed}>",
                    s.peer.map(|a| a.to_string()).unwrap_or_default()
                )
            }
        }
        IoKind::Listener(st) => {
            let s = st.borrow();
            if s.unix {
                format!(
                    "#<UNIXServer {}{closed}>",
                    s.path.clone().unwrap_or_default()
                )
            } else {
                let addr = match &s.listener {
                    Some(Listener::Tcp(l)) => l.local_addr().map(|a| a.to_string()).ok(),
                    _ => None,
                };
                format!("#<TCPServer {}{closed}>", addr.unwrap_or_default())
            }
        }
        IoKind::Udp(st) => format!(
            "#<UDPSocket {}{closed}>",
            st.borrow()
                .socket
                .as_ref()
                .and_then(|s| s.local_addr().ok())
                .map(|a| a.to_string())
                .unwrap_or_default()
        ),
        IoKind::Tls(st) => {
            let s = st.borrow();
            let name = s.server_name().map(|n| n + " ").unwrap_or_default();
            format!(
                "#<TLSSocket {name}{}{closed}>",
                s.sock.peer.map(|a| a.to_string()).unwrap_or_default()
            )
        }
        _ => interp.class_name(&Value::Io(io.clone())),
    }
}

#[cfg(test)]
mod tests {
    use super::find_newline;

    /// A reader's buffer: the bytes not yet taken and how many were
    /// ever appended, as a `Readable` keeps them.
    struct Buffer {
        bytes: Vec<u8>,
        appended: u64,
    }

    impl Buffer {
        fn fill(&mut self, chunk: &[u8]) {
            self.bytes.extend_from_slice(chunk);
            self.appended += chunk.len() as u64;
        }
    }

    /// #1135: a line arriving in many fills is searched once, each byte
    /// looked at once, not the whole buffer again after every fill.
    #[test]
    fn a_long_line_is_searched_once() {
        let mut buf = Buffer {
            bytes: Vec::new(),
            appended: 0,
        };
        let mut searched = 0;
        let mut looked = 0;
        let fills = 4096;
        for _ in 0..fills {
            buf.fill(&[b'x'; 100]);
            let (found, n) = find_newline(&buf.bytes, buf.appended, &mut searched);
            assert_eq!(found, None);
            looked += n;
        }
        buf.fill(b"yz\nrest");
        let (found, n) = find_newline(&buf.bytes, buf.appended, &mut searched);
        looked += n;
        assert_eq!(found, Some(fills * 100 + 2));
        // Every byte up to the newline once (the whole-buffer search
        // looked at about fills² × 50).
        assert_eq!(looked, fills * 100 + 3);
    }

    /// Another reader taking bytes from the front while this one waits
    /// moves the buffer's start: the search goes on from where it was,
    /// or from the new start when that is past it.
    #[test]
    fn bytes_taken_from_the_front_meanwhile_are_followed() {
        let mut buf = Buffer {
            bytes: Vec::new(),
            appended: 0,
        };
        let mut searched = 0;
        buf.fill(b"abcdef");
        assert_eq!(
            find_newline(&buf.bytes, buf.appended, &mut searched),
            (None, 6)
        );
        // Two bytes taken by another reader, then more arrive.
        buf.bytes.drain(..2);
        buf.fill(b"gh\nij");
        assert_eq!(
            find_newline(&buf.bytes, buf.appended, &mut searched),
            (Some(6), 3)
        );
        // Everything searched taken, and a line that came after.
        buf.bytes.drain(..7);
        buf.fill(b"k\n");
        assert_eq!(buf.bytes, b"ijk\n");
        let mut searched_before = 6;
        assert_eq!(
            find_newline(&buf.bytes, buf.appended, &mut searched_before),
            (Some(3), 4)
        );
    }

    /// A fresh search (a new `gets`) starts at the front.
    #[test]
    fn a_new_search_starts_at_the_front() {
        let buf = Buffer {
            bytes: b"one\ntwo\n".to_vec(),
            appended: 108,
        };
        let mut searched = 0;
        assert_eq!(
            find_newline(&buf.bytes, buf.appended, &mut searched),
            (Some(3), 4)
        );
    }
}
