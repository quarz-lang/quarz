//! IO, File, Dir and Process.
//!
//! Nothing here stops the other tasks: work that may wait for the disk,
//! the terminal or another process runs on a helper thread through
//! `Interp::block_on`, and only the calling task waits. That is every
//! whole-file, directory and metadata operation and every child process.
//! Open files and standard input are buffered: a read the buffer can
//! answer (a line it holds, `n` bytes it has) and a write that fits in it
//! are done in place; filling or flushing the buffer, `seek` and `close`
//! go to a helper thread, with the buffered state shared under a lock
//! (see `buffered`). Sockets (see `net.rs`) are non-blocking and wait on
//! the reactor.

use crate::rc::Rc;
use std::io::{BufRead, BufReader, Read, Seek, Write};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, OnceLock};

use crate::interp::{Args, EvalResult, Flow, Interp, NativeFn};
use crate::value::*;

use super::net;
use super::{block, string};

pub fn register(m: &mut super::Registry<NativeFn>) {
    native!(m, "Process.argv", |i, _, _| {
        Ok(Value::array(
            i.program.argv.iter().map(|s| Value::str(s)).collect(),
        ))
    });
    native!(m, "Process.env", |_, _, _| {
        let map: ValueMap = std::env::vars()
            .map(|(k, v)| (Value::string(k), Value::string(v)))
            .collect();
        Ok(Value::Hash(Rc::new(crate::value::HashData::from(map))))
    });
    native!(m, "Process.pid", |_i, _, _| {
        // (No process id on wasm, where std's `process::id` panics:
        // refused, as the target's other missing facilities are; the
        // maintainer's decision on #1705.)
        #[cfg(target_family = "wasm")]
        return Err(_i.raise(
            _i.program.exc.not_implemented,
            "Process.pid is not supported on this target (wasm)",
        ));
        #[cfg(not(target_family = "wasm"))]
        Ok(Value::Int(std::process::id() as i64))
    });
    native!(m, "Process.stdin", |_, _, _| Ok(io(IoKind::Stdin)));
    native!(m, "Process.stdout", |_, _, _| Ok(io(IoKind::Stdout)));
    native!(m, "Process.stderr", |_, _, _| Ok(io(IoKind::Stderr)));
    native!(m, "Process.clock", |_, _, _| {
        Ok(Value::Float(super::clock_start().elapsed().as_secs_f64()))
    });
    native!(m, "Process.run", |i, _, a| {
        // (No processes on wasm: refused as `Process.spawn` is there,
        // rather than as a failed spawn's `SystemCallError`, #1718.)
        if cfg!(target_family = "wasm") {
            return Err(processes_unsupported(i));
        }
        if a.pos.is_empty() {
            return Err(i.err_arg("Process.run needs a command"));
        }
        let mut parts = Vec::with_capacity(a.pos.len());
        for p in &a.pos {
            parts.push(string(i, p, "command")?.to_string());
        }
        let mut command = std::process::Command::new(&parts[0]);
        command.args(&parts[1..]);
        run_command(i, command, &parts[0])
    });
    native!(m, "Process.sh", |i, _, a| {
        if cfg!(target_family = "wasm") {
            return Err(processes_unsupported(i));
        }
        let script = string(i, a.arg(0), "script")?;
        let mut command = std::process::Command::new("sh");
        command.arg("-c").arg(script);
        run_command(i, command, "sh")
    });
    // (Its `status` field, by the slot the lowering ships
    // (`Interp::field_index`): a `data` type, which no subclass overrides,
    // and whose field the reader is, #1333.)
    native!(m, "Process::Output#success?", |i, r, _| {
        let Value::Object(o) = r else {
            unreachable!("internal error: a `Process::Output` that is not an object")
        };
        let at = i
            .field_index(o.class, "status")
            .expect("internal error: `Process::Output` has no field `status`");
        let status = i.logical_get(o, at);
        Ok(Value::Bool(matches!(status, Value::Int(0))))
    });

    // IO
    native!(m, "IO#puts", io_puts);
    native!(m, "IO#print", io_print);
    native!(m, "IO#printf", |i, r, a| {
        let fmt = string(i, a.arg(0), "format string")?;
        let text = super::core::format_values(i, fmt, &a.pos[1..])?;
        io_write(i, r, &text)?;
        Ok(Value::Nil)
    });
    native!(m, "IO#write", |i, r, a| {
        // One write for all the arguments: on a shared socket, another
        // task's write does not come between them.
        let mut bytes = Vec::new();
        for v in &a.pos {
            bytes.extend(net::payload(i, v)?);
        }
        io_write_bytes(i, r, &bytes)?;
        Ok(Value::Int(bytes.len() as i64))
    });
    native!(m, "IO#<<", |i, r, a| {
        let bytes = net::payload(i, a.arg(0))?;
        io_write_bytes(i, r, &bytes)?;
        Ok(r.clone())
    });
    native!(m, "IO#gets", |i, r, a| io_gets(
        i,
        r,
        true,
        line_limit(i, &a)?
    ));
    native!(m, "IO#gets?", |i, r, a| io_gets(
        i,
        r,
        false,
        line_limit(i, &a)?
    ));
    native!(m, "IO#readline", |i, r, a| io_gets(
        i,
        r,
        true,
        line_limit(i, &a)?
    ));
    native!(m, "IO#readlines", |i, r, a| {
        let limit = line_limit(i, &a)?;
        let mut lines = Vec::new();
        loop {
            match io_gets(i, r, false, limit)? {
                Value::Nil => break,
                line => lines.push(line),
            }
        }
        Ok(Value::array(lines))
    });
    native!(m, "IO#read", |i, r, a| {
        let text = io_read(i, r, a.pos.first())?;
        match text {
            Some(text) => Ok(Value::string(text)),
            None if a.pos.is_empty() => Ok(Value::str("")),
            None => Err(i.raise(i.program.exc.eof_error, "end of file reached")),
        }
    });
    native!(m, "IO#read?", |i, r, a| {
        Ok(match io_read(i, r, a.pos.first())? {
            Some(text) => Value::string(text),
            None => Value::Nil,
        })
    });
    native!(m, "IO#getc", |i, r, _| {
        let mut buf = [0u8; 4];
        let first = match read_byte(i, r)? {
            Some(b) => b,
            None => return Ok(Value::Nil),
        };
        buf[0] = first;
        let width = match first {
            0x00..=0x7f => 1,
            0xc0..=0xdf => 2,
            0xe0..=0xef => 3,
            _ => 4,
        };
        for slot in buf.iter_mut().take(width).skip(1) {
            match read_byte(i, r)? {
                Some(b) => *slot = b,
                None => break,
            }
        }
        Ok(Value::string(
            String::from_utf8_lossy(&buf[..width]).into_owned(),
        ))
    });
    native!(m, "IO#each_line", |i, r, a| {
        let b = block(i, &a)?;
        let limit = line_limit(i, &a)?;
        let rb = i.repeated_block(&b);
        loop {
            match io_gets(i, r, false, limit)? {
                Value::Nil => return Ok(Value::Nil),
                line => {
                    rb.call(i, smallvec::SmallVec::from([line]))?;
                }
            }
        }
    });
    native!(m, "IO#flush", |i, r, _| {
        match &io_of(i, r)?.kind {
            IoKind::File(f) => {
                let io = f.borrow().io.clone();
                buffered(
                    i,
                    &io,
                    |_| None,
                    |io| match io.writer.as_mut() {
                        Some(w) => w.flush(),
                        None => Ok(()),
                    },
                )?
                .map_err(|e| os_error(i, e, "flush"))?;
            }
            IoKind::Stdout | IoKind::Stderr | IoKind::Stdin => i.flush(),
            IoKind::Tls(st) => super::tls_io::flush(i, st)?,
            _ => {}
        }
        Ok(Value::Nil)
    });
    native!(m, "IO#close", |i, r, _| {
        match &io_of(i, r)?.kind {
            IoKind::File(f) => file_close(i, f)?,
            IoKind::Socket(_) | IoKind::Listener(_) | IoKind::Udp(_) | IoKind::Tls(_) => {
                net::close(i, r)?
            }
            _ => {}
        }
        Ok(Value::Nil)
    });
    native!(m, "IO#closed?", |i, r, _| {
        Ok(Value::Bool(net::is_closed(io_of(i, r)?)))
    });
    native!(m, "IO#eof?", |i, r, _| {
        Ok(Value::Bool(match &io_of(i, r)?.kind {
            IoKind::File(f) => {
                let (io, readable) = {
                    let f = f.borrow();
                    (f.io.clone(), f.readable && !f.closed)
                };
                if !readable {
                    true
                } else {
                    buffered(
                        i,
                        &io,
                        |io| reader_of(io).and_then(at_eof_buffered),
                        |io| match reader_for_read(io)? {
                            Some(r) => r.fill_buf().map(|b| b.is_empty()),
                            None => Ok(true),
                        },
                    )?
                    .map_err(|e| os_error(i, e, "eof?"))?
                }
            }
            IoKind::Stdin => {
                i.flush();
                buffered(i, stdin_state(), at_eof_buffered, |r| {
                    r.fill_buf().map(|b| b.is_empty())
                })?
                .unwrap_or(true)
            }
            IoKind::Socket(st) => net::socket_eof(i, st)?,
            IoKind::Tls(st) => net::socket_eof(i, st)?,
            _ => false,
        }))
    });
    native!(m, "IO#wait_readable", |i, r, a| {
        let deadline = match a.kw(i, "timeout").or(a.pos.first()) {
            None | Some(Value::Nil) => None,
            Some(Value::Duration(ns)) => {
                let d = std::time::Duration::from_nanos((*ns).max(0) as u64);
                // A deadline past what an Instant holds is no deadline.
                std::time::Instant::now().checked_add(d)
            }
            Some(_) => return Err(i.err_type("timeout must be a Duration or nil")),
        };
        let io = io_of(i, r)?;
        if net::is_closed(io) {
            return Err(net::closed_stream(i));
        }
        Ok(Value::Bool(match &io.kind {
            IoKind::Socket(st) => net::socket_wait_readable(i, st, deadline)?,
            IoKind::Tls(st) => net::socket_wait_readable(i, st, deadline)?,
            // A regular file never makes a read wait (a FIFO or a device
            // file may: its reads run on a helper thread, not the reactor).
            IoKind::File(_) => true,
            _ => {
                return Err(i.err_type(
                    "wait_readable waits on a connected socket or a TLS socket (true at once for a file)",
                ))
            }
        }))
    });
    native!(m, "IO#rewind", |i, r, _| {
        match &io_of(i, r)?.kind {
            IoKind::File(f) => {
                let io = f.borrow().io.clone();
                buffered(
                    i,
                    &io,
                    |_| None,
                    |io| -> std::io::Result<()> {
                        // The writer first: seeking it writes what it
                        // holds where the program wrote it, before the
                        // reader moves the shared offset.
                        if let Some(writer) = io.writer.as_mut() {
                            writer.seek(std::io::SeekFrom::Start(0))?;
                        }
                        if let Some(reader) = io.reader.as_mut() {
                            reader.seek(std::io::SeekFrom::Start(0))?;
                        }
                        Ok(())
                    },
                )?
                .map_err(|e| os_error(i, e, "rewind"))?;
            }
            IoKind::Socket(st) if st.borrow().pipe.is_some() => {
                return Err(i.raise(i.program.exc.io_error, "cannot rewind a pipe"))
            }
            IoKind::Socket(_) | IoKind::Listener(_) | IoKind::Udp(_) | IoKind::Tls(_) => {
                return Err(i.raise(i.program.exc.io_error, "cannot rewind a socket"))
            }
            _ => {}
        }
        Ok(Value::Nil)
    });
    native!(m, "IO#tty?", |i, r, _| {
        use std::io::IsTerminal;
        Ok(Value::Bool(match &io_of(i, r)?.kind {
            IoKind::Stdin => std::io::stdin().is_terminal(),
            IoKind::Stdout => std::io::stdout().is_terminal(),
            IoKind::Stderr => std::io::stderr().is_terminal(),
            _ => false,
        }))
    });
    native!(m, "IO#path", |i, r, _| {
        let io = io_of(i, r)?;
        Ok(match &io.kind {
            IoKind::File(f) => Value::str(&f.borrow().path),
            _ => match net::socket_path(io) {
                Some(p) => Value::string(p),
                None => Value::Nil,
            },
        })
    });
    native!(m, "IO#to_s", |i, r, _| Ok(Value::string(i.inspect(r)?)));
    native!(m, "IO#inspect", |i, r, _| Ok(Value::string(i.inspect(r)?)));

    // File
    native!(m, "File.open", file_open);
    native!(m, "File.read", |i, _, a| {
        let p = string(i, a.arg(0), "path")?;
        let path = p.to_string();
        i.block_on(move || std::fs::read_to_string(&path))?
            .map(Value::string)
            .map_err(|e| os_error(i, e, p))
    });
    native!(m, "File.read_bytes", |i, _, a| {
        let p = string(i, a.arg(0), "path")?;
        let path = p.to_string();
        i.block_on(move || std::fs::read(&path))?
            .map(Value::bytes)
            .map_err(|e| os_error(i, e, p))
    });
    native!(m, "File.read_secret", |i, _, a| {
        // quarz#1015: straight into a buffer of the file's size (within
        // READ_SECRET_MAX), every buffer replaced on the way cleared.
        let p = string(i, a.arg(0), "path")?;
        let path = p.to_string();
        let chomp = matches!(a.kw(i, "chomp"), Some(Value::Bool(true)));
        match i.block_on(move || read_secret_file(&path, chomp, &mut |_| {}))? {
            Ok(Some(buf)) => Ok(super::bytes::secret(buf)),
            Ok(None) => Err(i.raise(
                i.program.exc.io_error,
                &format!("{p}: larger than 1 MiB, the most File.read_secret reads"),
            )),
            Err(e) => Err(os_error(i, e, p)),
        }
    });
    native!(m, "File.write", |i, _, a| {
        let p = string(i, a.arg(0), "path")?;
        let content = content_bytes(i, a.arg(1))?;
        let len = content.len();
        let path = p.to_string();
        // `perm:` for a file it creates (#1159); an existing file keeps
        // its mode, as `std::fs::write` (O_CREAT|O_TRUNC) leaves it.
        let mut options = std::fs::OpenOptions::new();
        options.write(true).create(true).truncate(true);
        if let Some(bits) = file_perm(i, &a, "perm")? {
            set_create_mode(i, &mut options, bits)?;
        }
        i.block_on(move || options.open(&path)?.write_all(&content))?
            .map(|_| Value::Int(len as i64))
            .map_err(|e| os_error(i, e, p))
    });
    native!(m, "File.chmod", |i, _, a| {
        let p = string(i, a.arg(0), "path")?;
        let bits = perm_bits(i, a.arg(1), "mode")?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let perms = std::fs::Permissions::from_mode(bits);
            on_disk(i, p, move |p| std::fs::set_permissions(p, perms))?
                .map_err(|e| os_error(i, e, p))?;
            Ok(Value::Int(0))
        }
        #[cfg(not(unix))]
        {
            let _ = (p, bits);
            Err(i.raise(
                i.program.exc.not_implemented,
                if cfg!(target_family = "wasm") {
                    "File.chmod is not supported on this target (wasm)"
                } else {
                    "File.chmod is not supported on this platform"
                },
            ))
        }
    });
    native!(m, "File.append", |i, _, a| {
        let p = string(i, a.arg(0), "path")?;
        let content = content_bytes(i, a.arg(1))?;
        let len = content.len();
        let path = p.to_string();
        i.block_on(move || {
            let mut f = std::fs::OpenOptions::new()
                .append(true)
                .create(true)
                .open(&path)?;
            f.write_all(&content)
        })?
        .map(|_| Value::Int(len as i64))
        .map_err(|e| os_error(i, e, p))
    });
    native!(m, "File.exist?", |i, _, a| {
        path_test(i, &a, |p| Path::new(p).exists())
    });
    native!(m, "File.file?", |i, _, a| {
        path_test(i, &a, |p| Path::new(p).is_file())
    });
    native!(m, "File.directory?", |i, _, a| {
        path_test(i, &a, |p| Path::new(p).is_dir())
    });
    native!(m, "File.symlink?", |i, _, a| {
        path_test(i, &a, |p| {
            std::fs::symlink_metadata(p)
                .map(|m| m.file_type().is_symlink())
                .unwrap_or(false)
        })
    });
    native!(m, "File.readable?", |i, _, a| {
        path_test(i, &a, |p| std::fs::File::open(p).is_ok())
    });
    native!(m, "File.writable?", |i, _, a| {
        path_test(i, &a, |p| {
            std::fs::OpenOptions::new().append(true).open(p).is_ok()
                || std::fs::metadata(p).is_ok_and(|m| m.is_dir() && !m.permissions().readonly())
        })
    });
    native!(m, "File.executable?", |i, _, a| {
        path_test(i, &a, |p| {
            std::fs::metadata(p).is_ok_and(|m| {
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    m.is_file() && m.permissions().mode() & 0o111 != 0
                }
                #[cfg(not(unix))]
                {
                    m.is_file()
                }
            })
        })
    });
    native!(m, "File.size", |i, _, a| {
        let p = string(i, a.arg(0), "path")?;
        on_disk(i, p, |p| std::fs::metadata(p))?
            .map(|m| Value::Int(m.len() as i64))
            .map_err(|e| os_error(i, e, p))
    });
    native!(m, "File.mtime", |i, _, a| {
        let p = string(i, a.arg(0), "path")?;
        let modified = on_disk(i, p, |p| std::fs::metadata(p).and_then(|m| m.modified()))?
            .map_err(|e| os_error(i, e, p))?;
        let ns = match modified.duration_since(std::time::UNIX_EPOCH) {
            Ok(d) => d.as_nanos() as i64,
            Err(e) => -(e.duration().as_nanos() as i64),
        };
        Ok(super::time::at_local(i, ns))
    });
    native!(m, "File.delete", |i, _, a| {
        for p in &a.pos {
            let p = string(i, p, "path")?;
            on_disk(i, p, |p| std::fs::remove_file(p))?.map_err(|e| os_error(i, e, p))?;
        }
        Ok(Value::Int(a.pos.len() as i64))
    });
    native!(m, "File.rename", |i, _, a| {
        let from = string(i, a.arg(0), "from")?;
        let to = string(i, a.arg(1), "to")?;
        let (f, t) = (from.to_string(), to.to_string());
        i.block_on(move || std::fs::rename(&f, &t))?
            .map_err(|e| os_error(i, e, from))?;
        Ok(Value::Int(0))
    });
    native!(m, "File.copy", |i, _, a| {
        let from = string(i, a.arg(0), "from")?;
        let to = string(i, a.arg(1), "to")?;
        let (f, t) = (from.to_string(), to.to_string());
        i.block_on(move || std::fs::copy(&f, &t))?
            .map(|n| Value::Int(n as i64))
            .map_err(|e| os_error(i, e, from))
    });
    native!(m, "File.readlines", |i, _, a| {
        let p = string(i, a.arg(0), "path")?;
        let chomp = a.arg(1).is_truthy() || a.kw(i, "chomp").is_some_and(|v| v.is_truthy());
        let path = p.to_string();
        let s = i
            .block_on(move || std::fs::read_to_string(&path))?
            .map_err(|e| os_error(i, e, p))?;
        Ok(Value::array(
            s.split_inclusive('\n')
                .map(|line| if chomp { chomp_line(line) } else { line })
                .map(Value::str)
                .collect(),
        ))
    });
    native!(m, "File.each_line", file_each_line);
    native!(m, "File.foreach", file_each_line);
    native!(m, "File.basename", |i, _, a| {
        let p = string(i, a.arg(0), "path")?;
        let name = file_name(p);
        let name = match a.pos.get(1) {
            Some(suffix) => {
                let suffix = string(i, suffix, "suffix")?;
                if suffix == ".*" {
                    match name.rfind('.') {
                        Some(0) | None => name.to_string(),
                        Some(at) => name[..at].to_string(),
                    }
                } else {
                    name.strip_suffix(suffix).unwrap_or(name).to_string()
                }
            }
            None => name.to_string(),
        };
        Ok(Value::string(name))
    });
    native!(m, "File.dirname", |i, _, a| {
        Ok(Value::str(dir_name(string(i, a.arg(0), "path")?)))
    });
    native!(m, "File.extname", |i, _, a| {
        let p = string(i, a.arg(0), "path")?;
        let name = file_name(p);
        Ok(Value::string(match name.rfind('.') {
            Some(0) | None => String::new(),
            Some(at) if at == name.len() - 1 => String::new(),
            Some(at) => name[at..].to_string(),
        }))
    });
    native!(m, "File.split", |i, _, a| {
        let p = string(i, a.arg(0), "path")?;
        Ok(Value::array(vec![
            Value::str(dir_name(p)),
            Value::str(file_name(p)),
        ]))
    });
    native!(m, "File.join", |i, _, a| {
        let mut out = String::new();
        for p in &a.pos {
            let part = string(i, p, "part")?;
            if out.is_empty() {
                out.push_str(part);
            } else {
                let trimmed = part.trim_start_matches('/');
                if !out.ends_with('/') {
                    out.push('/');
                }
                out.push_str(trimmed);
            }
        }
        Ok(Value::string(out))
    });
    native!(m, "File.expand_path", |i, _, a| {
        let p = string(i, a.arg(0), "path")?;
        let base: Option<PathBuf> = match a.pos.get(1) {
            Some(Value::Nil) | None => None,
            Some(b) => Some(PathBuf::from(string(i, b, "directory")?)),
        };
        Ok(Value::string(expand_path(p, base)))
    });
    native!(m, "File.absolute_path", |i, _, a| {
        let p = string(i, a.arg(0), "path")?;
        Ok(Value::string(expand_path(p, None)))
    });

    // Dir
    native!(m, "Dir.pwd", |i, _, _| current_dir(i));
    native!(m, "Dir.getwd", |i, _, _| current_dir(i));
    native!(m, "Dir.home", |i, _, _| {
        std::env::var("HOME").map(Value::string).map_err(|_| {
            i.raise(
                i.program.exc.argument_error,
                "couldn't find HOME environment",
            )
        })
    });
    native!(m, "Dir.tmpdir", |_i, _, _| {
        // (No temporary directory on wasm, where std's `temp_dir` panics:
        // refused, as the target's other missing facilities are; the
        // maintainer's decision on #1707.)
        #[cfg(target_family = "wasm")]
        return Err(_i.raise(
            _i.program.exc.not_implemented,
            "Dir.tmpdir is not supported on this target (wasm)",
        ));
        #[cfg(not(target_family = "wasm"))]
        Ok(Value::string(
            std::env::temp_dir().to_string_lossy().into_owned(),
        ))
    });
    native!(m, "Dir.chdir", |i, _, a| {
        let target = match a.pos.first() {
            Some(p) => string(i, p, "path")?.to_string(),
            None => std::env::var("HOME").unwrap_or_else(|_| "/".to_string()),
        };
        let Some(b) = &a.block else {
            std::env::set_current_dir(&target).map_err(|e| os_error(i, e, &target))?;
            return Ok(Value::Int(0));
        };
        let previous = std::env::current_dir().map_err(|e| os_error(i, e, "."))?;
        std::env::set_current_dir(&target).map_err(|e| os_error(i, e, &target))?;
        let result = i.call_block(b, smallvec::SmallVec::from([Value::string(target)]));
        let _ = std::env::set_current_dir(previous);
        result
    });
    native!(m, "Dir.exist?", |i, _, a| {
        path_test(i, &a, |p| Path::new(p).is_dir())
    });
    native!(m, "Dir.empty?", |i, _, a| {
        path_test(i, &a, |p| {
            std::fs::read_dir(p)
                .map(|mut d| d.next().is_none())
                .unwrap_or(false)
        })
    });
    native!(m, "Dir.mkdir", |i, _, a| {
        let p = string(i, a.arg(0), "path")?;
        let builder = dir_builder(i, &a, false)?;
        on_disk(i, p, move |p| builder.create(p))?.map_err(|e| os_error(i, e, p))?;
        Ok(Value::Int(0))
    });
    native!(m, "Dir.mkdir_p", |i, _, a| {
        let p = string(i, a.arg(0), "path")?;
        // (`perm:` goes to every directory it creates, #1159.)
        let builder = dir_builder(i, &a, true)?;
        on_disk(i, p, move |p| builder.create(p))?.map_err(|e| os_error(i, e, p))?;
        Ok(Value::Int(0))
    });
    native!(m, "Dir.rmdir", |i, _, a| {
        let p = string(i, a.arg(0), "path")?;
        on_disk(i, p, |p| std::fs::remove_dir(p))?.map_err(|e| os_error(i, e, p))?;
        Ok(Value::Int(0))
    });
    native!(m, "Dir.rm_rf", |i, _, a| {
        let p = string(i, a.arg(0), "path")?;
        match on_disk(i, p, |p| std::fs::remove_dir_all(p))? {
            Ok(()) => Ok(Value::Int(0)),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(Value::Int(0)),
            Err(e) => Err(os_error(i, e, p)),
        }
    });
    native!(m, "Dir.children", |i, _, a| {
        let p = string(i, a.arg(0), "path")?;
        Ok(Value::array(
            dir_children(i, p)?.into_iter().map(Value::string).collect(),
        ))
    });
    native!(m, "Dir.entries", |i, _, a| {
        let p = string(i, a.arg(0), "path")?;
        let mut names = vec![".".to_string(), "..".to_string()];
        names.extend(dir_children(i, p)?);
        Ok(Value::array(names.into_iter().map(Value::string).collect()))
    });
    native!(m, "Dir.each_child", |i, _, a| {
        let b = block(i, &a)?;
        let p = string(i, a.arg(0), "path")?;
        let rb = i.repeated_block(&b);
        for name in dir_children(i, p)? {
            rb.call(i, smallvec::SmallVec::from([Value::string(name)]))?;
        }
        Ok(Value::Nil)
    });
    native!(m, "Dir.glob", |i, _, a| {
        let mut patterns = Vec::new();
        match a.arg(0) {
            Value::Array(items) => {
                for p in items.iter() {
                    patterns.push(string(i, &p, "pattern")?.to_string());
                }
            }
            other => patterns.push(string(i, other, "pattern")?.to_string()),
        }
        let base = match a.pos.get(1) {
            Some(Value::Nil) | None => a
                .kw(i, "base")
                .map(|b| string(i, b, "base"))
                .transpose()?
                .map(|s| s.to_string()),
            Some(b) => Some(string(i, b, "base")?.to_string()),
        };
        // The directory walk runs on a helper thread.
        let found = i.block_on(move || -> Result<Vec<String>, String> {
            let mut out = Vec::new();
            for pattern in patterns {
                for expanded in expand_braces(&pattern) {
                    glob_walk(base.as_deref(), &expanded, &mut out)?;
                }
            }
            out.sort();
            out.dedup();
            Ok(out)
        })?;
        let out = found.map_err(|e| i.err_arg(&e))?;
        Ok(Value::array(out.into_iter().map(Value::string).collect()))
    });
}

// ----- helpers ---------------------------------------------------------------------

pub(super) fn io(kind: IoKind) -> Value {
    Value::Io(Rc::new_shared(IoVal { kind }))
}

pub(crate) fn io_of<'a>(interp: &Interp, v: &'a Value) -> Result<&'a Rc<IoVal>, Flow> {
    match v {
        Value::Io(io) => Ok(io),
        _ => Err(interp.err_type("expected an IO")),
    }
}

/// An operating-system failure as a `SystemCallError`.
/// The most `File.read_secret` reads: 1 MiB, as `Crypto.random_secret`.
const READ_SECRET_MAX: usize = 1 << 20;

/// The bytes of the file at `path`, read into a buffer of its size as
/// `fstat` gives it, then, for a file that grows or is not regular (a
/// FIFO), into larger ones up to [READ_SECRET_MAX], each one replaced
/// cleared first and handed to `replaced` (the tests' view); a file that
/// shrank is copied into one of its final size, the larger cleared;
/// with `chomp`, without one trailing line ending (`\n` or `\r\n`),
/// the same way (a buffer of the shorter size, the longer one cleared).
/// `Ok(None)` for one past the bound (every buffer cleared).
fn read_secret_file(
    path: &str,
    chomp: bool,
    replaced: &mut dyn FnMut(&[u8]),
) -> std::io::Result<Option<Vec<u8>>> {
    let mut f = std::fs::File::open(path)?;
    let hint = f.metadata()?.len().min(READ_SECRET_MAX as u64) as usize;
    read_secret_from(&mut f, hint, READ_SECRET_MAX, chomp, replaced)
}

/// [read_secret_file]'s reading, over any reader (`hint` the size
/// expected, `max` the bound, `chomp` as there).
fn read_secret_from(
    r: &mut dyn Read,
    hint: usize,
    max: usize,
    chomp: bool,
    replaced: &mut dyn FnMut(&[u8]),
) -> std::io::Result<Option<Vec<u8>>> {
    // One byte more than expected, so that the end is seen in the buffer
    // without a second one when the size was right.
    let mut buf = vec![0u8; (hint + 1).min(max + 1)];
    let mut n = 0;
    loop {
        if n == buf.len() {
            if buf.len() > max {
                clear_bytes(&mut buf);
                replaced(&buf);
                return Ok(None);
            }
            let mut larger = vec![0u8; (buf.len() * 2).clamp(64, max + 1)];
            larger[..n].copy_from_slice(&buf[..n]);
            clear_bytes(&mut buf);
            replaced(&buf);
            buf = larger;
        }
        match r.read(&mut buf[n..]) {
            Ok(0) => break,
            Ok(k) => n += k,
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            Err(e) => {
                clear_bytes(&mut buf);
                replaced(&buf);
                return Err(e);
            }
        }
    }
    if n > max {
        clear_bytes(&mut buf);
        replaced(&buf);
        return Ok(None);
    }
    // One trailing line ending left out with `chomp`.
    if chomp && n > 0 && buf[n - 1] == b'\n' {
        n -= if n > 1 && buf[n - 2] == b'\r' { 2 } else { 1 };
    }
    if n < buf.len() {
        let exact = buf[..n].to_vec();
        clear_bytes(&mut buf);
        replaced(&buf);
        buf = exact;
    }
    Ok(Some(buf))
}

pub(super) fn os_error(interp: &Interp, e: std::io::Error, what: &str) -> Flow {
    interp.raise(
        interp.program.exc.system_call_error,
        &format!("{what}: {e}"),
    )
}

/// What `Process.run` and `Process.sh` raise on wasm, as the target's
/// process stubs do (`natives/wasm/process.rs`).
fn processes_unsupported(i: &crate::interp::Interp) -> crate::interp::Flow {
    i.raise(
        i.program.exc.not_implemented,
        "processes are not supported on this target (wasm)",
    )
}

/// A file mode (`perm:`, `File.chmod`'s `mode`): 0 to 0o7777 (#1159).
fn perm_bits(interp: &Interp, v: &Value, what: &str) -> Result<u32, Flow> {
    let n = super::int(interp, v, what)?;
    u32::try_from(n)
        .ok()
        .filter(|b| *b <= 0o7777)
        .ok_or_else(|| interp.err_arg(&format!("{what}: not a file mode (0 to 0o7777): {n}")))
}

/// The `perm:` keyword of a call, when given (and not nil).
fn file_perm(interp: &Interp, args: &Args, name: &str) -> Result<Option<u32>, Flow> {
    match args.kw(interp, name) {
        None | Some(Value::Nil) => Ok(None),
        Some(v) => perm_bits(interp, v, name).map(Some),
    }
}

/// The mode a file `options` creates gets (the umask applies, as for
/// `open(2)`); off Unix, `NotImplementedError`.
fn set_create_mode(
    interp: &Interp,
    options: &mut std::fs::OpenOptions,
    bits: u32,
) -> Result<(), Flow> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        let _ = interp;
        options.mode(bits);
        Ok(())
    }
    #[cfg(not(unix))]
    {
        let _ = (options, bits);
        Err(interp.raise(
            interp.program.exc.not_implemented,
            if cfg!(target_family = "wasm") {
                "perm: is not supported on this target (wasm)"
            } else {
                "perm: is not supported on this platform"
            },
        ))
    }
}

/// `Dir.mkdir`'s (or with `recursive`, `mkdir_p`'s) builder, with `perm:`
/// when given (the umask applies).
fn dir_builder(interp: &Interp, args: &Args, recursive: bool) -> Result<std::fs::DirBuilder, Flow> {
    let mut builder = std::fs::DirBuilder::new();
    builder.recursive(recursive);
    if let Some(bits) = file_perm(interp, args, "perm")? {
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(bits);
        }
        #[cfg(not(unix))]
        {
            let _ = bits;
            return Err(interp.raise(
                interp.program.exc.not_implemented,
                if cfg!(target_family = "wasm") {
                    "perm: is not supported on this target (wasm)"
                } else {
                    "perm: is not supported on this platform"
                },
            ));
        }
    }
    Ok(builder)
}

fn content_bytes(interp: &Interp, v: &Value) -> Result<Vec<u8>, Flow> {
    Ok(match v {
        Value::Bytes(b) => b.to_vec(),
        v => string(interp, v, "content")?.as_bytes().to_vec(),
    })
}

fn chomp_line(line: &str) -> &str {
    line.strip_suffix("\r\n")
        .or_else(|| line.strip_suffix('\n'))
        .unwrap_or(line)
}

fn file_name(path: &str) -> &str {
    let trimmed = path.trim_end_matches('/');
    if trimmed.is_empty() {
        return if path.is_empty() { "" } else { "/" };
    }
    trimmed.rsplit('/').next().unwrap_or(trimmed)
}

fn dir_name(path: &str) -> &str {
    let trimmed = path.trim_end_matches('/');
    if trimmed.is_empty() {
        return if path.is_empty() { "." } else { "/" };
    }
    match trimmed.rfind('/') {
        None => ".",
        Some(0) => "/",
        Some(at) => trimmed[..at].trim_end_matches('/'),
    }
}

/// `File.expand_path`: absolute, with `~`, `.` and `..` resolved
/// lexically (the path need not exist).
fn expand_path(path: &str, base: Option<PathBuf>) -> String {
    let home = std::env::var("HOME").unwrap_or_else(|_| "/".to_string());
    let expanded: PathBuf = if path == "~" {
        PathBuf::from(&home)
    } else if let Some(rest) = path.strip_prefix("~/") {
        Path::new(&home).join(rest)
    } else {
        PathBuf::from(path)
    };
    let absolute = if expanded.is_absolute() {
        expanded
    } else {
        let base = match base {
            Some(b) => PathBuf::from(expand_path(&b.to_string_lossy(), None)),
            None => std::env::current_dir().unwrap_or_else(|_| PathBuf::from("/")),
        };
        base.join(expanded)
    };
    let mut parts: Vec<String> = Vec::new();
    for component in absolute.components() {
        use std::path::Component;
        match component {
            Component::RootDir | Component::Prefix(_) => {}
            Component::CurDir => {}
            Component::ParentDir => {
                parts.pop();
            }
            Component::Normal(s) => parts.push(s.to_string_lossy().into_owned()),
        }
    }
    format!("/{}", parts.join("/"))
}

fn current_dir(interp: &Interp) -> EvalResult {
    std::env::current_dir()
        .map(|p| Value::string(p.to_string_lossy().into_owned()))
        .map_err(|e| os_error(interp, e, "."))
}

fn dir_children(interp: &Interp, path: &str) -> Result<Vec<String>, Flow> {
    let names = on_disk(interp, path, |path| -> std::io::Result<Vec<String>> {
        let mut names = Vec::new();
        for entry in std::fs::read_dir(path)? {
            names.push(entry?.file_name().to_string_lossy().into_owned());
        }
        names.sort();
        Ok(names)
    })?;
    names.map_err(|e| os_error(interp, e, path))
}

/// One pattern's matches (`Dir.glob`), into `out`: walked from `base`
/// (taken as written, a path, not a pattern) or the current directory for
/// a relative pattern, from `/` for an absolute one; relative to where the
/// walk starts for a relative pattern. As Ruby's `Dir.glob`: `**` (a
/// whole segment followed by others) matches zero or more directories,
/// not entering a symbolic link to one nor a name starting with a dot; a
/// wildcard (`*`, `?`, `[...]`) matches a leading dot only when the
/// pattern's segment starts with one; a link a segment names (written,
/// or matched) is followed. A `**` ending the pattern lists the
/// directories below, recursively; a pattern ending in `/` matches
/// directories only.
fn glob_walk(base: Option<&str>, pattern: &str, out: &mut Vec<String>) -> Result<(), String> {
    let absolute = pattern.starts_with('/');
    let start = if absolute {
        PathBuf::from("/")
    } else {
        match base {
            Some(b) if !b.is_empty() => PathBuf::from(b),
            _ => PathBuf::from("."),
        }
    };
    let dirs_only = pattern.ends_with('/');
    let mut segs: Vec<&str> = pattern.split('/').filter(|s| !s.is_empty()).collect();
    // (`**/**` is `**`: walked once.)
    segs.dedup_by(|a, b| *a == "**" && *b == "**");
    if segs.is_empty() {
        if absolute {
            out.push("/".to_string());
        }
        return Ok(());
    }
    // (A trailing `**`: the directories below, as `**/`.)
    let trailing = *segs.last().unwrap() == "**";
    if trailing {
        segs.pop();
    }
    let mut compiled = Vec::with_capacity(segs.len());
    for seg in &segs {
        compiled.push(GlobSeg::of(seg)?);
    }
    let shown = if absolute {
        "/".to_string()
    } else {
        String::new()
    };
    glob_segments(&start, &shown, &compiled, trailing, dirs_only, out);
    Ok(())
}

/// A pattern's segment.
enum GlobSeg {
    /// `**`.
    Any,
    /// Without a wildcard: a name taken as written (escapes removed).
    Name(String),
    /// With one, and whether it starts with a dot (written, or escaped).
    Pattern(Vec<GlobTok>, bool),
}

/// A piece of a segment with a wildcard, matched as Ruby's `fnmatch`.
enum GlobTok {
    /// A character, written or escaped.
    Char(char),
    /// `?`.
    One,
    /// `*`.
    Star,
    /// `[...]`: whether it negates (`[!...]`), and its ranges (a single
    /// character is a range of one).
    Class(bool, Vec<(char, char)>),
}

impl GlobSeg {
    /// A `\` makes the character after it literal (one ending the
    /// segment is dropped), in a `[...]` class too, as Ruby's.
    fn of(seg: &str) -> Result<GlobSeg, String> {
        if seg == "**" {
            return Ok(GlobSeg::Any);
        }
        let chars: Vec<char> = seg.chars().collect();
        let mut toks = Vec::new();
        let mut magic = false;
        let mut k = 0;
        while k < chars.len() {
            match chars[k] {
                '\\' => {
                    if let Some(&c) = chars.get(k + 1) {
                        toks.push(GlobTok::Char(c));
                    }
                    k += 2;
                }
                '*' if chars.get(k + 1) == Some(&'*') => {
                    return Err(format!(
                        "invalid glob pattern: `**` must be a whole segment: {seg}"
                    ));
                }
                '*' => {
                    magic = true;
                    toks.push(GlobTok::Star);
                    k += 1;
                }
                '?' => {
                    magic = true;
                    toks.push(GlobTok::One);
                    k += 1;
                }
                '[' => {
                    magic = true;
                    // (One not closed matches nothing, as Ruby's.)
                    let Some((class, len)) = glob_class(&chars[k..]) else {
                        toks.push(GlobTok::Class(false, Vec::new()));
                        k = chars.len();
                        continue;
                    };
                    toks.push(class);
                    k += len;
                }
                c => {
                    toks.push(GlobTok::Char(c));
                    k += 1;
                }
            }
        }
        let dotted = matches!(toks.first(), Some(GlobTok::Char('.')));
        if !magic {
            let name = toks
                .iter()
                .map(|t| match t {
                    GlobTok::Char(c) => *c,
                    _ => unreachable!(),
                })
                .collect();
            return Ok(GlobSeg::Name(name));
        }
        Ok(GlobSeg::Pattern(toks, dotted))
    }
}

/// The `[...]` class starting `chars`, as Ruby's: a `!` or `^` first
/// negates, a `]` closes it even first (`[]` matches nothing, `[!]` any character),
/// a `\` makes the character after it a member, `a-z` is a range (a `-`
/// first or last is a member). The class and the number of characters
/// it took; none when it is not closed.
fn glob_class(chars: &[char]) -> Option<(GlobTok, usize)> {
    let mut k = 1;
    let negated = matches!(chars.get(k), Some('!' | '^'));
    if negated {
        k += 1;
    }
    let mut ranges = Vec::new();
    let take = |k: &mut usize| -> Option<char> {
        let c = *chars.get(*k)?;
        if c == '\\' {
            let e = *chars.get(*k + 1)?;
            *k += 2;
            Some(e)
        } else {
            *k += 1;
            Some(c)
        }
    };
    loop {
        if *chars.get(k)? == ']' {
            return Some((GlobTok::Class(negated, ranges), k + 1));
        }
        let first = take(&mut k)?;
        if chars.get(k) == Some(&'-') && chars.get(k + 1).is_some_and(|&n| n != ']') {
            k += 1;
            let last = take(&mut k)?;
            ranges.push((first, last));
        } else {
            ranges.push((first, first));
        }
    }
}

/// Whether `name` matches `toks`: a wildcard or a class never matches a
/// dot starting the name (only a `.` written, or escaped, does).
fn glob_match(toks: &[GlobTok], name: &[char]) -> bool {
    let one = |t: &GlobTok, k: usize, c: char| -> bool {
        match t {
            GlobTok::Char(x) => *x == c,
            _ if k == 0 && c == '.' => false,
            GlobTok::One => true,
            GlobTok::Class(negated, ranges) => {
                // (As Ruby's: a reversed range still matches its ends.)
                ranges
                    .iter()
                    .any(|&(a, b)| c == a || c == b || a <= c && c <= b)
                    != *negated
            }
            GlobTok::Star => unreachable!(),
        }
    };
    // (Backtracking to the last `*` only: linear in the name per star.)
    let (mut t, mut n) = (0, 0);
    let mut star: Option<(usize, usize)> = None;
    while n < name.len() {
        match toks.get(t) {
            Some(GlobTok::Star) if !(n == 0 && name[0] == '.') => {
                star = Some((t, n));
                t += 1;
                continue;
            }
            Some(tok) if !matches!(tok, GlobTok::Star) && one(tok, n, name[n]) => {
                t += 1;
                n += 1;
                continue;
            }
            _ => {}
        }
        match star {
            Some((st, sn)) => {
                t = st + 1;
                n = sn + 1;
                star = Some((st, sn + 1));
            }
            None => return false,
        }
    }
    toks[t..].iter().all(|t| matches!(t, GlobTok::Star))
}

/// `dir/name`, shown as `shown` joined with `name`.
fn glob_join(shown: &str, name: &str) -> String {
    if shown.is_empty() {
        name.to_string()
    } else if shown.ends_with('/') {
        format!("{shown}{name}")
    } else {
        format!("{shown}/{name}")
    }
}

/// Whether `path` is a directory, following a link.
fn glob_is_dir(path: &Path) -> bool {
    std::fs::metadata(path).is_ok_and(|m| m.is_dir())
}

/// The names in directory `dir` (none when it cannot be read).
fn glob_names(dir: &Path) -> Vec<String> {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return Vec::new();
    };
    entries
        .flatten()
        .filter_map(|e| e.file_name().into_string().ok())
        .collect()
}

/// Match `segs` from directory `dir` (shown as `shown`).
fn glob_segments(
    dir: &Path,
    shown: &str,
    segs: &[GlobSeg],
    trailing: bool,
    dirs_only: bool,
    out: &mut Vec<String>,
) {
    let Some((seg, rest)) = segs.split_first() else {
        // (Matched: with a trailing `**`, the directories below instead.)
        if trailing {
            glob_dirs_below(dir, shown, out);
        } else if !shown.is_empty() && (!dirs_only || glob_is_dir(dir)) {
            out.push(shown.trim_end_matches('/').to_string());
        }
        return;
    };
    match seg {
        GlobSeg::Any => {
            // Zero directories, or one more (not a link, not hidden).
            glob_segments(dir, shown, rest, trailing, dirs_only, out);
            for name in glob_names(dir) {
                if name.starts_with('.') {
                    continue;
                }
                let path = dir.join(&name);
                if std::fs::symlink_metadata(&path).is_ok_and(|m| m.is_dir()) {
                    glob_segments(
                        &path,
                        &glob_join(shown, &name),
                        segs,
                        trailing,
                        dirs_only,
                        out,
                    );
                }
            }
        }
        GlobSeg::Name(name) => {
            let path = dir.join(name);
            let exists = std::fs::symlink_metadata(&path).is_ok();
            if exists && (rest.is_empty() && !trailing || glob_is_dir(&path)) {
                glob_segments(
                    &path,
                    &glob_join(shown, name),
                    rest,
                    trailing,
                    dirs_only,
                    out,
                );
            }
        }
        GlobSeg::Pattern(toks, dotted) => {
            let mut names = glob_names(dir);
            // (`.` too, as Ruby's since 3.1, for a segment starting with a
            // dot; never `..`.)
            if *dotted {
                names.push(".".to_string());
            }
            names.sort();
            for name in names {
                if !glob_match(toks, &name.chars().collect::<Vec<_>>()) {
                    continue;
                }
                let path = dir.join(&name);
                if rest.is_empty() && !trailing || glob_is_dir(&path) {
                    glob_segments(
                        &path,
                        &glob_join(shown, &name),
                        rest,
                        trailing,
                        dirs_only,
                        out,
                    );
                }
            }
        }
    }
}

/// The directories below `dir`, recursively (a trailing `**`): not
/// entering a link nor a hidden name.
fn glob_dirs_below(dir: &Path, shown: &str, out: &mut Vec<String>) {
    for name in glob_names(dir) {
        if name.starts_with('.') {
            continue;
        }
        let path = dir.join(&name);
        if std::fs::symlink_metadata(&path).is_ok_and(|m| m.is_dir()) {
            let s = glob_join(shown, &name);
            out.push(s.clone());
            glob_dirs_below(&path, &s, out);
        }
    }
}

/// `{a,b}` alternatives in a glob pattern, expanded (braces nested in an
/// alternative too), from a work list: a pattern with thousands of braces
/// must not overflow the helper thread's stack. A `\` makes the
/// character after it literal (kept, for matching); a pattern with a `{`
/// that is not closed gives nothing, as Ruby's.
fn expand_braces(pattern: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut work = vec![pattern.to_string()];
    while let Some(pattern) = work.pop() {
        match first_braces(&pattern) {
            Braces::None => out.push(pattern),
            Braces::Unclosed => {}
            Braces::At(open, close) => {
                let (head, rest) = (&pattern[..open], &pattern[close + 1..]);
                let inner = &pattern[open + 1..close];
                // Split on top-level commas.
                let mut alternatives = Vec::new();
                let mut depth = 0;
                let mut start = 0;
                let mut chars = inner.char_indices();
                while let Some((k, c)) = chars.next() {
                    match c {
                        '\\' => {
                            chars.next();
                        }
                        '{' => depth += 1,
                        '}' => depth -= 1,
                        ',' if depth == 0 => {
                            alternatives.push(&inner[start..k]);
                            start = k + 1;
                        }
                        _ => {}
                    }
                }
                alternatives.push(&inner[start..]);
                // (Pushed last first: expanded in order.)
                for alt in alternatives.into_iter().rev() {
                    work.push(format!("{head}{alt}{rest}"));
                }
            }
        }
    }
    out
}

/// Where a pattern's first braces are.
enum Braces {
    /// No `{` (but escaped ones).
    None,
    /// The first `{` and its matching `}`, by nesting depth.
    At(usize, usize),
    /// The first `{` is not closed.
    Unclosed,
}

fn first_braces(pattern: &str) -> Braces {
    let mut open = None;
    let mut depth = 0;
    let mut chars = pattern.char_indices();
    while let Some((k, c)) = chars.next() {
        match c {
            '\\' => {
                chars.next();
            }
            '{' => {
                if open.is_none() {
                    open = Some(k);
                }
                depth += 1;
            }
            '}' if open.is_some() => {
                depth -= 1;
                if depth == 0 {
                    return Braces::At(open.unwrap(), k);
                }
            }
            _ => {}
        }
    }
    if open.is_some() {
        Braces::Unclosed
    } else {
        Braces::None
    }
}

fn run_command(interp: &Interp, mut command: std::process::Command, name: &str) -> EvalResult {
    interp.flush();
    let output = interp
        .block_on(move || command.output())?
        .map_err(|e| os_error(interp, e, name))?;
    let status = output.status.code().unwrap_or(-1);
    let class = interp
        .program
        .world
        .class(interp.program.rt.process)
        .members
        .get("Output")
        .copied()
        .ok_or_else(|| interp.err_type("Process::Output is not defined"))?;
    // A `data` with no initializer of its own: fill the fields directly.
    let value = interp.construct(class, None, smallvec::SmallVec::from([]), Vec::new(), None)?;
    if let Value::Object(obj) = &value {
        obj.set_field(0, Value::Int(status as i64));
        obj.set_field(
            1,
            Value::string(String::from_utf8_lossy(&output.stdout).into_owned()),
        );
        obj.set_field(
            2,
            Value::string(String::from_utf8_lossy(&output.stderr).into_owned()),
        );
    }
    Ok(value)
}

/// A file-system call on `path`, on a helper thread (it may wait for the
/// disk; the other tasks run).
fn on_disk<T: Send + 'static>(
    interp: &Interp,
    path: &str,
    op: impl FnOnce(&str) -> T + Send + 'static,
) -> Result<T, Flow> {
    let path = path.to_string();
    interp.block_on(move || op(&path))
}

/// `File.exist?` and friends: a test of the path in the first argument.
fn path_test(
    interp: &Interp,
    args: &Args,
    test: impl FnOnce(&str) -> bool + Send + 'static,
) -> EvalResult {
    let p = string(interp, args.arg(0), "path")?;
    Ok(Value::Bool(on_disk(interp, p, test)?))
}

fn file_open(interp: &Interp, _: &Value, args: Args) -> EvalResult {
    let path = string(interp, args.arg(0), "path")?;
    let mode = match args.pos.get(1) {
        Some(m) => string(interp, m, "mode")?.to_string(),
        None => "r".to_string(),
    };
    let mut options = std::fs::OpenOptions::new();
    let perm = file_perm(interp, &args, "perm")?;
    let (read, write) = match mode.trim_end_matches('b') {
        "r" => {
            options.read(true);
            (true, false)
        }
        "r+" => {
            options.read(true).write(true);
            (true, true)
        }
        "w" => {
            options.write(true).create(true).truncate(true);
            (false, true)
        }
        "w+" => {
            options.read(true).write(true).create(true).truncate(true);
            (true, true)
        }
        // Created, or refused when the file exists (O_EXCL, #1159).
        "wx" => {
            options.write(true).create_new(true);
            (false, true)
        }
        "w+x" => {
            options.read(true).write(true).create_new(true);
            (true, true)
        }
        "a" => {
            options.append(true).create(true);
            (false, true)
        }
        "a+" => {
            options.read(true).append(true).create(true);
            (true, true)
        }
        other => return Err(interp.err_arg(&format!("invalid access mode {other}"))),
    };
    if let Some(bits) = perm {
        // ("r" and "r+" never create the file.)
        let base = mode.trim_end_matches('b');
        if base.starts_with('r') {
            return Err(interp.err_arg(&format!(
                "perm: given with mode {base}, which creates no file"
            )));
        }
        set_create_mode(interp, &mut options, bits)?;
    }
    let p = path.to_string();
    let opened = interp
        .block_on(move || -> std::io::Result<FileIo> {
            let file = options.open(&p)?;
            Ok(FileIo {
                reader: if read {
                    Some(BufReader::new(file.try_clone()?))
                } else {
                    None
                },
                writer: if write {
                    Some(std::io::BufWriter::new(file))
                } else {
                    None
                },
            })
        })?
        .map_err(|e| os_error(interp, e, path))?;
    let handle = FileHandle {
        path: path.to_string(),
        io: Arc::new(Mutex::new(opened)),
        readable: read,
        writable: write,
        closed: false,
    };
    let value = io(IoKind::File(IoCell::new(handle)));
    let Some(b) = &args.block else {
        return Ok(value);
    };
    let result = interp.call_block(b, smallvec::SmallVec::from([value.clone()]));
    if let IoKind::File(f) = &io_of(interp, &value)?.kind {
        let closed = file_close(interp, f);
        if result.is_ok() {
            closed?;
        }
    }
    result
}

/// Flush and release an open file (on a helper thread). The handle is
/// closed at once, whatever the outcome.
fn file_close(interp: &Interp, f: &IoCell<FileHandle>) -> Result<(), Flow> {
    let io = {
        let mut f = f.borrow_mut();
        if f.closed {
            return Ok(());
        }
        f.closed = true;
        f.io.clone()
    };
    buffered(
        interp,
        &io,
        |_| None,
        |io| {
            let r = match io.writer.take() {
                Some(mut w) => w.flush(),
                None => Ok(()),
            };
            io.reader = None;
            r
        },
    )?
    .map_err(|e| os_error(interp, e, "close"))
}

// ----- buffered reads and writes ----------------------------------------------------

/// Run an operation on buffered state shared with helper threads: `fast`
/// here, when it can answer from the buffer without a system call, else
/// `slow` on a helper thread holding the lock (the calling task waits,
/// the others run). The lock also keeps the operations of several tasks
/// on one handle whole; one still in progress on a helper thread (its
/// task cancelled) finishes before the next runs.
fn buffered<S: Send + 'static, T: Send + 'static>(
    interp: &Interp,
    state: &Arc<Mutex<S>>,
    fast: impl FnOnce(&mut S) -> Option<T>,
    slow: impl FnOnce(&mut S) -> T + Send + 'static,
) -> Result<T, Flow> {
    if let Ok(mut guard) = state.try_lock() {
        if let Some(v) = fast(&mut guard) {
            return Ok(v);
        }
    }
    let state = state.clone();
    interp.block_on(move || {
        let mut guard = state.lock().unwrap_or_else(|e| e.into_inner());
        slow(&mut guard)
    })
}

/// Standard input, buffered here (shared by every read of it, like the
/// stream itself).
fn stdin_state() -> &'static Arc<Mutex<BufReader<std::io::Stdin>>> {
    static STDIN: OnceLock<Arc<Mutex<BufReader<std::io::Stdin>>>> = OnceLock::new();
    STDIN.get_or_init(|| {
        Arc::new(Mutex::new(BufReader::with_capacity(
            64 * 1024,
            std::io::stdin(),
        )))
    })
}

fn reader_of(io: &mut FileIo) -> Option<&mut BufReader<std::fs::File>> {
    // Unwritten data first (`reader_for_read`, on the slow path).
    if io.writer.as_ref().is_some_and(|w| !w.buffer().is_empty()) {
        return None;
    }
    io.reader.as_mut()
}

/// The reader, after writing what the writer holds (`"r+"`): the read
/// then comes after the write, as the program wrote them.
fn reader_for_read(io: &mut FileIo) -> std::io::Result<Option<&mut BufReader<std::fs::File>>> {
    if let Some(w) = io.writer.as_mut() {
        if !w.buffer().is_empty() {
            w.flush()?;
        }
    }
    Ok(io.reader.as_mut())
}

/// A whole line the buffer holds, taken from it.
fn line_buffered<R: Read>(r: &mut BufReader<R>) -> Option<std::io::Result<Vec<u8>>> {
    let buf = r.buffer();
    let end = buf.iter().position(|b| *b == b'\n')? + 1;
    let line = buf[..end].to_vec();
    r.consume(end);
    Some(Ok(line))
}

fn line_slow<R: Read>(r: &mut BufReader<R>) -> std::io::Result<Vec<u8>> {
    let mut line = Vec::new();
    r.read_until(b'\n', &mut line)?;
    Ok(line)
}

/// `line_buffered` with a bound (#1135): the line when the buffer holds
/// it within `limit` bytes before its newline, `None` inside when it holds
/// `limit + 1` bytes without one (taken), and nothing when it cannot tell.
fn line_buffered_limited<R: Read>(
    r: &mut BufReader<R>,
    limit: usize,
) -> Option<std::io::Result<Option<Vec<u8>>>> {
    let buf = r.buffer();
    let window = &buf[..buf.len().min(limit.saturating_add(1))];
    if let Some(i) = window.iter().position(|b| *b == b'\n') {
        let line = buf[..=i].to_vec();
        r.consume(i + 1);
        return Some(Ok(Some(line)));
    }
    if window.len() == limit.saturating_add(1) {
        r.consume(window.len());
        return Some(Ok(None));
    }
    None
}

/// `line_slow` with a bound (#1135): reads at most `limit + 1` bytes; a
/// line (its newline included) when one ends within `limit` bytes, or at
/// the end of the stream; `None` once `limit + 1` bytes held no newline,
/// the reader left after them.
fn line_limited<R: Read>(r: &mut BufReader<R>, limit: usize) -> std::io::Result<Option<Vec<u8>>> {
    let mut line = Vec::new();
    let cap = limit.saturating_add(1);
    loop {
        let buf = r.fill_buf()?;
        if buf.is_empty() {
            return Ok(Some(line));
        }
        let window = &buf[..buf.len().min(cap - line.len())];
        if let Some(i) = window.iter().position(|b| *b == b'\n') {
            line.extend_from_slice(&window[..=i]);
            r.consume(i + 1);
            return Ok(Some(line));
        }
        let n = window.len();
        line.extend_from_slice(window);
        r.consume(n);
        if line.len() == cap {
            return Ok(None);
        }
    }
}

/// `limit` bytes, when the buffer holds them.
fn bytes_buffered<R: Read>(
    r: &mut BufReader<R>,
    limit: Option<usize>,
) -> Option<std::io::Result<Vec<u8>>> {
    let n = limit?;
    let buf = r.buffer();
    if buf.len() < n {
        return None;
    }
    let out = buf[..n].to_vec();
    r.consume(n);
    Some(Ok(out))
}

fn bytes_slow<R: Read>(r: &mut BufReader<R>, limit: Option<usize>) -> std::io::Result<Vec<u8>> {
    let mut buf = Vec::new();
    read_up_to(r, &mut buf, limit)?;
    Ok(buf)
}

/// Not at the end, when the buffer holds something.
fn at_eof_buffered<R: Read>(r: &mut BufReader<R>) -> Option<std::io::Result<bool>> {
    (!r.buffer().is_empty()).then_some(Ok(false))
}

/// A line from standard input, `None` at its end.
pub(super) fn stdin_line(interp: &Interp) -> Result<Option<String>, Flow> {
    interp.flush();
    let line = buffered(interp, stdin_state(), line_buffered, line_slow)?
        .map_err(|e| interp.raise(interp.program.exc.io_error, &e.to_string()))?;
    Ok((!line.is_empty()).then(|| String::from_utf8_lossy(&line).into_owned()))
}

fn file_each_line(interp: &Interp, _: &Value, args: Args) -> EvalResult {
    let b = block(interp, &args)?;
    let path = string(interp, args.arg(0), "path")?;
    let p = path.to_string();
    let text = interp
        .block_on(move || std::fs::read_to_string(&p))?
        .map_err(|e| os_error(interp, e, path))?;
    let rb = interp.repeated_block(&b);
    for line in text.split_inclusive('\n') {
        rb.call(interp, smallvec::SmallVec::from([Value::str(line)]))?;
    }
    Ok(Value::Nil)
}

fn io_write(interp: &Interp, recv: &Value, s: &str) -> Result<(), Flow> {
    io_write_bytes(interp, recv, s.as_bytes())
}

fn io_write_bytes(interp: &Interp, recv: &Value, bytes: &[u8]) -> Result<(), Flow> {
    match &io_of(interp, recv)?.kind {
        IoKind::Stdout => interp.write_out_bytes(bytes),
        IoKind::Stderr => {
            interp.flush();
            let _ = std::io::stderr().write_all(bytes);
        }
        IoKind::Stdin => {
            return Err(interp.raise(interp.program.exc.io_error, "not opened for writing"))
        }
        IoKind::File(f) => {
            let io = {
                let f = f.borrow();
                if f.closed {
                    return Err(interp.raise(interp.program.exc.io_error, "closed stream"));
                }
                if !f.writable {
                    return Err(interp.raise(interp.program.exc.io_error, "not opened for writing"));
                }
                f.io.clone()
            };
            // What fits in the buffer is copied there; the rest goes out
            // on a helper thread. After a read (`"r+"`), the reader has
            // read ahead of where the program is: the write goes to the
            // read position, so the reader's buffer is dropped and the
            // shared offset moved back first.
            let owned = bytes.to_vec();
            buffered(
                interp,
                &io,
                |io| {
                    if io.reader.as_ref().is_some_and(|r| !r.buffer().is_empty()) {
                        return None;
                    }
                    let w = io.writer.as_mut()?;
                    (w.capacity() - w.buffer().len() >= bytes.len()).then(|| w.write_all(bytes))
                },
                move |io| {
                    if let Some(r) = io.reader.as_mut() {
                        if !r.buffer().is_empty() {
                            // To the read position: seeking drops the buffer
                            // and moves the shared offset there.
                            use std::io::Seek;
                            let at = r.stream_position()?;
                            r.seek(std::io::SeekFrom::Start(at))?;
                        }
                    }
                    match io.writer.as_mut() {
                        Some(w) => w.write_all(&owned),
                        None => Ok(()),
                    }
                },
            )?
            .map_err(|e| os_error(interp, e, "write"))?;
        }
        IoKind::Socket(st) => net::socket_write(interp, st, bytes)?,
        IoKind::Tls(st) => super::tls_io::write(interp, st, bytes)?,
        IoKind::Listener(_) | IoKind::Udp(_) | IoKind::Child(_) => {
            return Err(interp.raise(interp.program.exc.io_error, "not opened for writing"))
        }
    }
    Ok(())
}

/// The bound on a line a read was given (`limit:`, #1135).
#[derive(Clone, Copy)]
enum LineLimit {
    /// None given: the stream's own (`net::SOCKET_LINE_LIMIT` on a socket
    /// or a TLS stream, none on a pipe, a file or standard input).
    Default,
    /// `limit: n`, or `limit: nil` for none.
    Given(Option<usize>),
}

/// A line read's `limit:` keyword: absent, a size, or nil.
fn line_limit(interp: &Interp, args: &crate::interp::Args) -> Result<LineLimit, Flow> {
    Ok(match args.kw(interp, "limit") {
        None => LineLimit::Default,
        Some(Value::Nil) => LineLimit::Given(None),
        Some(v) => {
            let n = super::int(interp, v, "limit")?;
            let n =
                usize::try_from(n).map_err(|_| interp.err_arg(&format!("negative limit: {n}")))?;
            LineLimit::Given(Some(n))
        }
    })
}

/// One line (with its newline), `nil` at the end of the stream, or an
/// `EOFError` when `raise_on_eof`; `IO::LineTooLong` past `limit`.
fn io_gets(interp: &Interp, recv: &Value, raise_on_eof: bool, limit: LineLimit) -> EvalResult {
    // A file's and standard input's bound, given only: their reader
    // cannot leave a long line unread, so past `n` bytes it reads `n + 1`
    // and stops after them (#1135, decided 2026-11-24).
    let given = match limit {
        LineLimit::Given(Some(n)) => Some(n),
        _ => None,
    };
    let line = match &io_of(interp, recv)?.kind {
        IoKind::Stdin => match given {
            None => return super::core_gets(interp, raise_on_eof),
            Some(n) => {
                interp.flush();
                let r = buffered(
                    interp,
                    stdin_state(),
                    |r| line_buffered_limited(r, n),
                    move |r| line_limited(r, n),
                )?
                .map_err(|e| interp.raise(interp.program.exc.io_error, &e.to_string()))?;
                let buf = r.ok_or_else(|| net::line_too_long(interp, n))?;
                (!buf.is_empty()).then(|| String::from_utf8_lossy(&buf).into_owned())
            }
        },
        IoKind::File(f) if given.is_some() => {
            let n = given.unwrap_or(0);
            let io = readable_io(interp, f)?;
            let r = buffered(
                interp,
                &io,
                |io| reader_of(io).and_then(|r| line_buffered_limited(r, n)),
                move |io| match reader_for_read(io)? {
                    Some(r) => line_limited(r, n),
                    None => Ok(Some(Vec::new())),
                },
            )?
            .map_err(|e| os_error(interp, e, "read"))?;
            let buf = r.ok_or_else(|| net::line_too_long(interp, n))?;
            (!buf.is_empty()).then(|| String::from_utf8_lossy(&buf).into_owned())
        }
        IoKind::File(f) => {
            let io = readable_io(interp, f)?;
            let buf = buffered(
                interp,
                &io,
                |io| reader_of(io).and_then(line_buffered),
                |io| match reader_for_read(io)? {
                    Some(r) => line_slow(r),
                    None => Ok(Vec::new()),
                },
            )?
            .map_err(|e| os_error(interp, e, "read"))?;
            (!buf.is_empty()).then(|| String::from_utf8_lossy(&buf).into_owned())
        }
        IoKind::Socket(st) => {
            // A pipe (a child process's output) has no bound by default.
            let limit = match limit {
                LineLimit::Given(n) => n,
                LineLimit::Default if st.borrow().pipe.is_some() => None,
                LineLimit::Default => Some(net::SOCKET_LINE_LIMIT),
            };
            net::socket_gets(interp, st, limit)?
        }
        IoKind::Tls(st) => {
            let limit = match limit {
                LineLimit::Given(n) => n,
                LineLimit::Default => Some(net::SOCKET_LINE_LIMIT),
            };
            net::socket_gets(interp, st, limit)?
        }
        _ => return Err(interp.raise(interp.program.exc.io_error, "not opened for reading")),
    };
    match line {
        Some(line) => Ok(Value::string(line)),
        None if raise_on_eof => {
            Err(interp.raise(interp.program.exc.eof_error, "end of file reached"))
        }
        None => Ok(Value::Nil),
    }
}

/// The rest of the stream (or up to `limit` bytes); `None` at the end.
fn io_read(interp: &Interp, recv: &Value, limit: Option<&Value>) -> Result<Option<String>, Flow> {
    let limit = match limit {
        Some(v) => Some(super::int(interp, v, "length")?.max(0) as usize),
        None => None,
    };
    let buf = read_raw(interp, recv, limit)?;
    if buf.is_empty() && limit.is_some_and(|n| n > 0) {
        return Ok(None);
    }
    Ok(Some(String::from_utf8_lossy(&buf).into_owned()))
}

/// Up to `limit` bytes (all when `None`) from a stream of any kind.
fn read_raw(interp: &Interp, recv: &Value, limit: Option<usize>) -> Result<Vec<u8>, Flow> {
    Ok(match &io_of(interp, recv)?.kind {
        IoKind::Stdin => {
            interp.flush();
            buffered(
                interp,
                stdin_state(),
                |r| bytes_buffered(r, limit),
                move |r| bytes_slow(r, limit),
            )?
            .map_err(|e| os_error(interp, e, "read"))?
        }
        IoKind::File(f) => {
            let io = readable_io(interp, f)?;
            buffered(
                interp,
                &io,
                |io| reader_of(io).and_then(|r| bytes_buffered(r, limit)),
                move |io| match reader_for_read(io)? {
                    Some(r) => bytes_slow(r, limit),
                    None => Ok(Vec::new()),
                },
            )?
            .map_err(|e| os_error(interp, e, "read"))?
        }
        IoKind::Socket(st) => net::socket_read(interp, st, limit)?,
        IoKind::Tls(st) => net::socket_read(interp, st, limit)?,
        _ => return Err(interp.raise(interp.program.exc.io_error, "not opened for reading")),
    })
}

/// The shared state of a file open for reading.
fn readable_io(interp: &Interp, f: &IoCell<FileHandle>) -> Result<Arc<Mutex<FileIo>>, Flow> {
    let f = f.borrow();
    if f.closed {
        return Err(interp.raise(interp.program.exc.io_error, "closed stream"));
    }
    if !f.readable {
        return Err(interp.raise(interp.program.exc.io_error, "not opened for reading"));
    }
    Ok(f.io.clone())
}

fn read_up_to(
    reader: &mut impl Read,
    buf: &mut Vec<u8>,
    limit: Option<usize>,
) -> std::io::Result<()> {
    match limit {
        // Growing as it reads, not `n` up front: a limit far beyond
        // what is there (a count from input) is never asked of the
        // allocator at once (#1141).
        Some(n) => {
            reader.take(n as u64).read_to_end(buf)?;
        }
        None => {
            reader.read_to_end(buf)?;
        }
    }
    Ok(())
}

/// `readpartial` on a file or standard input: up to `max` bytes, `None`
/// at the end.
pub(super) fn read_limited(
    interp: &Interp,
    recv: &Value,
    max: usize,
) -> Result<Option<String>, Flow> {
    let buf = read_raw(interp, recv, Some(max))?;
    if buf.is_empty() && max > 0 {
        return Ok(None);
    }
    Ok(Some(String::from_utf8_lossy(&buf).into_owned()))
}

fn read_byte(interp: &Interp, recv: &Value) -> Result<Option<u8>, Flow> {
    let buf = read_raw(interp, recv, Some(1))?;
    Ok(buf.first().copied())
}

fn io_puts(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    let mut out = String::new();
    super::core::puts_to(interp, &args.pos, &mut out)?;
    io_write(interp, recv, &out)?;
    Ok(Value::Nil)
}

fn io_print(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    let mut out = String::new();
    for a in &args.pos {
        out.push_str(&interp.to_s(a)?);
    }
    io_write(interp, recv, &out)?;
    Ok(Value::Nil)
}

#[cfg(test)]
mod read_secret_tests {
    use super::read_secret_from;

    /// A reader giving `data` in chunks of `chunk` bytes.
    struct Chunks<'a> {
        data: &'a [u8],
        chunk: usize,
    }

    impl std::io::Read for Chunks<'_> {
        fn read(&mut self, out: &mut [u8]) -> std::io::Result<usize> {
            let k = self.chunk.min(out.len()).min(self.data.len());
            out[..k].copy_from_slice(&self.data[..k]);
            self.data = &self.data[k..];
            Ok(k)
        }
    }

    /// The buffers replaced, each checked cleared when handed over.
    fn read(data: &[u8], hint: usize, max: usize) -> (Option<Vec<u8>>, usize) {
        read_chomped(data, hint, max, false)
    }

    fn read_chomped(data: &[u8], hint: usize, max: usize, chomp: bool) -> (Option<Vec<u8>>, usize) {
        let mut seen = 0;
        let mut r = Chunks { data, chunk: 7 };
        let out = read_secret_from(&mut r, hint, max, chomp, &mut |b| {
            assert!(
                b.iter().all(|x| *x == 0),
                "a replaced buffer was not cleared"
            );
            seen += 1;
        })
        .unwrap();
        (out, seen)
    }

    #[test]
    fn the_size_given_reads_into_one_buffer() {
        let data = b"s3cret\n";
        let (out, replaced) = read(data, data.len(), 1 << 20);
        assert_eq!(out.as_deref(), Some(&data[..]));
        // Exactly the size: one buffer of size + 1, copied to its size.
        assert_eq!(replaced, 1);
    }

    #[test]
    fn a_growing_or_unsized_source_clears_each_buffer_replaced() {
        let data: Vec<u8> = (0..1000u32).map(|x| x as u8).collect();
        let (out, replaced) = read(&data, 0, 1 << 20);
        assert_eq!(out.as_deref(), Some(&data[..]));
        assert!(replaced >= 4, "{replaced}");
    }

    #[test]
    fn a_shrunk_source_is_copied_to_its_size() {
        let (out, replaced) = read(b"abc", 100, 1 << 20);
        assert_eq!(out.as_deref(), Some(&b"abc"[..]));
        assert_eq!(replaced, 1);
    }

    /// `chomp`: one `\n` or `\r\n` left out, into a buffer of the
    /// shorter size, the longer one cleared (and seen replaced).
    #[test]
    fn chomp_leaves_one_line_ending_out() {
        for (data, want) in [
            (&b"pw\n"[..], &b"pw"[..]),
            (b"pw\r\n", b"pw"),
            (b"pw", b"pw"),
            (b"\n", b""),
            (b"pw\n\n", b"pw\n"),
            (b"pw\r", b"pw\r"),
            (b"", b""),
        ] {
            let (out, replaced) = read_chomped(data, data.len(), 1 << 20, true);
            assert_eq!(out.as_deref(), Some(want), "{data:?}");
            assert_eq!(replaced, 1, "{data:?}");
        }
        assert_eq!(
            read_chomped(b"pw\n", 3, 1 << 20, false).0.as_deref(),
            Some(&b"pw\n"[..])
        );
    }

    #[test]
    fn past_the_bound_is_none_and_cleared() {
        let data = vec![1u8; 200];
        assert_eq!(read(&data, 0, 100).0, None);
        assert_eq!(read(&data, 100, 100).0, None);
        assert_eq!(read(&data[..100], 100, 100).0.map(|v| v.len()), Some(100));
    }
}
