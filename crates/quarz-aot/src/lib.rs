//! Ahead-of-time compilation of QIR to native executables.
//!
//! The generator (`gen`) is written against `builder::Builder`, which
//! `llvm` implements: LLVM IR compiled by clang, with typed entries that
//! push no activation and backtraces from the native stack.

use std::path::{Path, PathBuf};
use std::process::Command;

use quarz_ir::Module;

/// Each source file's group, for `quarz build`'s partitions (#786): the
/// files of one group (the application, a cog, the standard library)
/// share a key, and the keys order the groups; a file without one is in
/// the standard library's (`u64::MAX`). Empty, every function is in one
/// group.
pub type FileGroups = std::collections::HashMap<u32, u64>;

mod builder;
pub mod clash;
mod gen;
mod llvm;
pub mod objcache;
mod unbox;

// ----- building executables ----------------------------------------------------------

/// What `quarz build` makes a program for (#1680): an executable of the
/// host, or a WebAssembly module for WASI preview 1 (`--target
/// wasm32-wasip1`): a command, which wasmtime runs, or with `--js` a
/// reactor and the JS glue that drives it (`<out>.mjs`, for Node and
/// workerd; experimental, its interface not settled until #1681).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Platform {
    #[default]
    Host,
    Wasm32Wasip1,
    Wasm32Wasip1Js,
}

impl Platform {
    /// The platform `quarz build --target <name>` names.
    pub fn parse(name: &str) -> Result<Platform, String> {
        match name {
            "wasm32-wasip1" => Ok(Platform::Wasm32Wasip1),
            _ => Err(format!(
                "unknown target `{name}`: `quarz build` builds for the host, or for `wasm32-wasip1`"
            )),
        }
    }

    /// The platform with the JS glue (`--js`): only for wasm32-wasip1.
    pub fn with_js(self) -> Result<Platform, String> {
        match self {
            Platform::Host => Err("`--js` needs `--target wasm32-wasip1`".to_string()),
            _ => Ok(Platform::Wasm32Wasip1Js),
        }
    }

    pub fn is_wasm(self) -> bool {
        self != Platform::Host
    }

    /// A reactor the glue drives, rather than a command (`--js`).
    pub fn is_reactor(self) -> bool {
        self == Platform::Wasm32Wasip1Js
    }
}

/// The runtime static library compiled programs link against: `$QUARZ_RT_LIB`
/// or `libquarz_vm.a` next to the running executable or in a directory
/// up to four levels above it: Cargo's profile directory (`target/debug`)
/// for a test binary, which Cargo puts in `target/debug/deps` up to Rust
/// 1.99 and in `target/debug/build/<package>/<hash>/out` from 1.100.
pub fn find_runtime_lib() -> Result<PathBuf, String> {
    find_runtime_lib_for(Platform::Host)
}

/// The runtime library for `platform`. For wasm32-wasip1 (#1680):
/// `$QUARZ_WASM_RT_LIB` (an error when it names no file), or Cargo's
/// build of it for that target beside the host's
/// (`target/wasm32-wasip1/{release,debug}/libquarz_vm.a`, the newer of
/// the two: the other may be stale). With `--js`, the runtime that
/// switches tasks through JSPI (#1682): `$QUARZ_WASM_JSPI_RT_LIB`, or
/// `libquarz_vm_jspi.a` there (the `quarz-vm-jspi` package).
pub fn find_runtime_lib_for(platform: Platform) -> Result<PathBuf, String> {
    if platform.is_wasm() {
        let (var, file, package) = if platform.is_reactor() {
            (
                "QUARZ_WASM_JSPI_RT_LIB",
                "libquarz_vm_jspi.a",
                "quarz-vm-jspi",
            )
        } else {
            ("QUARZ_WASM_RT_LIB", "libquarz_vm.a", "quarz-vm")
        };
        if let Some(p) = std::env::var_os(var) {
            let p = PathBuf::from(p);
            if p.exists() {
                return Ok(p);
            }
            return Err(format!("{var} names no file: {}", p.display()));
        }
        let exe = std::env::current_exe().map_err(|e| e.to_string())?;
        let mut dir = exe.parent();
        for _ in 0..6 {
            if let Some(d) = dir {
                // (The newer of the two builds: the other may be stale.)
                let newest = ["release", "debug"]
                    .iter()
                    .map(|profile| d.join("wasm32-wasip1").join(profile).join(file))
                    .filter_map(|c| Some((std::fs::metadata(&c).ok()?.modified().ok()?, c)))
                    .max_by_key(|(t, _)| *t);
                if let Some((_, lib)) = newest {
                    return Ok(lib);
                }
                dir = d.parent();
            }
        }
        let features = if platform.is_reactor() {
            ""
        } else {
            " --no-default-features"
        };
        return Err(format!("cannot find the runtime for wasm32-wasip1{} (build it with `cargo build --release -p {package} --target wasm32-wasip1{features} --features crypto`, or set {var})", if platform.is_reactor() { " --js" } else { "" }));
    }
    if let Ok(p) = std::env::var("QUARZ_RT_LIB") {
        let p = PathBuf::from(p);
        if p.exists() {
            return Ok(p);
        }
    }
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let mut dir = exe.parent();
    for _ in 0..5 {
        if let Some(d) = dir {
            let candidate = d.join("libquarz_vm.a");
            if candidate.exists() {
                return Ok(candidate);
            }
            dir = d.parent();
        }
    }
    Err("cannot find libquarz_vm.a (build it with `cargo build` or set QUARZ_RT_LIB)".to_string())
}

/// Whether `QUARZ_BUILD_TIMINGS=1` asks `quarz build` for its stages'
/// times (#785).
pub fn timings() -> bool {
    std::env::var_os("QUARZ_BUILD_TIMINGS").is_some_and(|v| v == "1")
}

/// Under `QUARZ_BUILD_TIMINGS=1`, one line on standard error for a stage
/// of `quarz build` that began at `start`: `quarz-build-timing
/// stage=<name> ms=<wall time> [<key>=<value> ...]`, for scripts to read
/// (docs/05). Nothing otherwise.
pub fn report(stage: &str, start: std::time::Instant, extra: &[(&str, String)]) {
    if !timings() {
        return;
    }
    let mut line = format!(
        "quarz-build-timing stage={stage} ms={:.3}",
        start.elapsed().as_secs_f64() * 1000.0
    );
    for (k, v) in extra {
        line.push_str(&format!(" {k}={v}"));
    }
    eprintln!("{line}");
}

/// Link the object files (the program's partitions, in order) with the
/// runtime into the executable `output`, dropping the runtime's code the
/// program cannot reach (the runtime is one codegen unit, each function in
/// a section of its own). The names partitions call each other's functions
/// by are equated with the functions' own by `--defsym`, in a response
/// file in `dir` (#1182): the one form GNU ld, gold, lld and mold all
/// document (GNU ld and lld are tested; gold and mold are taken from
/// their documentation). The names are `llvm::localize`'s (letters,
/// digits and `_`), so the file needs no quoting.
fn link(
    compiled: &llvm::Compiled,
    dir: &Path,
    output: &Path,
    archives: &[Archive],
) -> Result<(), String> {
    let runtime = find_runtime_lib()?;
    let start = std::time::Instant::now();
    // The cogs' archives under names that carry the cog (`lib<cog>.a`,
    // links in the build's directory), so that what the linker still
    // says of one names it, not a key of the store.
    let named_dir = dir.join("cogs");
    let mut named = Vec::new();
    if !archives.is_empty() {
        std::fs::create_dir_all(&named_dir).map_err(|e| format!("{}: {e}", named_dir.display()))?;
    }
    for a in archives {
        let link = named_dir.join(format!("lib{}.a", a.cog));
        let _ = std::fs::remove_file(&link);
        symlink(&a.path, &link).map_err(|e| format!("{}: {e}", link.display()))?;
        named.push(link);
    }
    let mut cc = Command::new("cc");
    // The runtime before the cogs' archives: its definitions (std, the
    // allocator, the personality routine) are the ones taken, and a cog's
    // identical members are not pulled.
    cc.arg("-o")
        .arg(output)
        .args(&compiled.objects)
        .arg(&runtime)
        .args(&named);
    if !compiled.map.is_empty() {
        let mut rsp = String::new();
        for (from, to) in &compiled.map {
            rsp.push_str(&format!("-Wl,--defsym={from}={to}\n"));
        }
        let path = dir.join("names.rsp");
        std::fs::write(&path, rsp).map_err(|e| format!("{}: {e}", path.display()))?;
        let mut arg = std::ffi::OsString::from("@");
        arg.push(&path);
        cc.arg(arg);
    }
    let status = cc
        .arg("-Wl,--gc-sections")
        // The unwinder (backtraces walk the native stack with it) linked
        // in: one shared library fewer to load at start-up.
        .arg("-static-libgcc")
        .args(["-lpthread", "-ldl", "-lm", "-lrt", "-lutil"])
        .status()
        .map_err(|e| format!("cannot run cc: {e}"))?;
    if !status.success() {
        if !compiled.map.is_empty() {
            return Err(format!(
                "linking failed ({status})\n\
                 quarz: the partitions call each other through names the linker equates \
                 (`--defsym`, {} of them); a linker that refuses them builds one partition \
                 with QUARZ_BUILD_PARTITION_BYTES=1000000000",
                compiled.map.len()
            ));
        }
        return Err(format!("linking failed ({status})"));
    }
    report("link", start, &[("names", compiled.map.len().to_string())]);
    let start = std::time::Instant::now();
    strip(
        output,
        &compiled.typed_names,
        std::env::var_os("QUARZ_NO_STRIP").is_none(),
    )?;
    report("strip", start, &[]);
    Ok(())
}

/// Link the object (one: wasm-ld equates no names, so a wasm build is
/// one partition) with the runtime for wasm32-wasip1 into the module
/// `output` (#1680), then give it Asyncify, which the runtime's tasks
/// need (`quarz_vm::coro`), by `wasm-opt`. A reactor (`--js`) links the
/// runtime that switches tasks through JSPI instead (#1682): no Asyncify
/// pass, and the export the glue runs a task's entry through.
///
/// - The link is wasi-sdk's clang (`llvm::wasi_clang`), with Binaryen off
///   `PATH`: clang runs `wasm-opt` itself when it finds one, which would
///   strip the names Asyncify's lists match. `--fatal-warnings`: wasm-ld
///   only warns of a call whose declaration does not match its
///   definition, and makes a stub that traps (probed on #1680).
/// - Asyncify's lists are `tools/wasm-run.sh`'s, and a list naming a
///   function the module does not have is an error, not wasm-opt's
///   warning, where a task can suspend (the module imports
///   `asyncify.start_unwind`): it would be built without what the runtime
///   needs.
///   The optimizations run after Asyncify, in the same run, and the
///   debug information is stripped last (`QUARZ_NO_STRIP` keeps it, with
///   the names: wasm-opt's `-g`).
fn link_wasm(
    compiled: &llvm::Compiled,
    dir: &Path,
    output: &Path,
    reactor: bool,
) -> Result<(), String> {
    if !compiled.map.is_empty() {
        return Err(
            "internal error: a wasm build is one partition (wasm-ld equates no names)".to_string(),
        );
    }
    let runtime = find_runtime_lib_for(if reactor {
        Platform::Wasm32Wasip1Js
    } else {
        Platform::Wasm32Wasip1
    })?;
    check_switch(&runtime, reactor)?;
    let start = std::time::Instant::now();
    let (clang, _) = llvm::wasi_clang()?;
    let linked = dir.join("linked.wasm");
    let path: Vec<PathBuf> = std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default())
        .filter(|d| !d.join("wasm-opt").exists())
        .collect();
    let path = std::env::join_paths(path).map_err(|e| e.to_string())?;
    let mut link = Command::new(&clang);
    if reactor {
        // (The glue calls `_initialize`, then these; `quarz_start` is the
        // generator's, the others the runtime's.)
        link.arg("-mexec-model=reactor");
        for export in [
            "quarz_start",
            "quarz_run",
            "quarz_complete",
            "quarz_event",
            "quarz_cancel_event",
            "quarz_top_level_failed",
            "quarz_flush_output",
            "quarz_jspi_entry",
        ] {
            link.arg(format!("-Wl,--export={export}"));
        }
    }
    let status = link
        .env("PATH", path)
        .arg(format!("--target={}", llvm::WASM_TRIPLE))
        .arg("-o")
        .arg(&linked)
        .args(&compiled.objects)
        .arg(&runtime)
        .arg("-Wl,--gc-sections")
        .arg("-Wl,--fatal-warnings")
        // (The main task's stack, as Rust's own wasm32-wasip1 binaries.)
        .arg(format!("-Wl,-z,stack-size={WASM_STACK}"))
        .status()
        .map_err(|e| format!("cannot run {clang}: {e}"))?;
    if !status.success() {
        return Err(format!("linking failed ({status})"));
    }
    report("link", start, &[]);
    let linked_bytes = std::fs::read(&linked).map_err(|e| format!("{}: {e}", linked.display()))?;
    let has = |name: &[u8]| linked_bytes.windows(name.len()).any(|w| w == name);
    let start = std::time::Instant::now();
    let wasm_opt = std::env::var("QUARZ_WASM_OPT").unwrap_or_else(|_| "wasm-opt".to_string());
    let mut cmd = Command::new(&wasm_opt);
    cmd.arg(&linked).arg("-o").arg(output).args(WASM_FEATURES);
    if !reactor {
        cmd.arg("--asyncify");
        for a in ASYNCIFY_ARGS {
            cmd.arg(format!("--pass-arg={a}"));
        }
    }
    match llvm::opt_level()? {
        "-O0" => {}
        o => {
            cmd.arg(o);
        }
    }
    if std::env::var_os("QUARZ_NO_STRIP").is_none() {
        cmd.arg("--strip-debug").arg("--strip-producers");
    } else {
        // (wasm-opt writes the names only with `-g`.)
        cmd.arg("-g");
    }
    let out = cmd
        .output()
        .map_err(|e| format!("cannot run {wasm_opt} (Binaryen's): {e}"))?;
    let stderr = String::from_utf8_lossy(&out.stderr);
    if !out.status.success() {
        return Err(format!("{wasm_opt} failed ({}): {stderr}", out.status));
    }
    // (A program that never suspends a task loses `quarz_coro_suspend` to
    // `--gc-sections`, and with it the import that starts an unwind: the
    // list may then name it in vain. Where that import is kept, a task can
    // suspend, and every name must match.)
    let suspends = has(b"start_unwind");
    if let Some(line) = stderr
        .lines()
        .find(|l| suspends && l.contains("non-existing function name"))
    {
        let _ = std::fs::remove_file(output);
        return Err(format!(
            "internal error: Asyncify's lists do not match the module ({line})"
        ));
    }
    report(if reactor { "wasm-opt" } else { "asyncify" }, start, &[]);
    if reactor {
        write_glue(output)?;
    }
    Ok(())
}

/// Check that the runtime `lib` switches tasks the way the module needs:
/// through JSPI for a reactor (`--js`), whose runtime defines
/// `quarz_jspi_entry`, and with Asyncify otherwise. A library built the
/// other way (a wasm build of the workspace, which unifies quarz-vm's
/// `jspi` feature in; the other file named by a variable) would fail to
/// link, trap at the first switch or not load: said here instead.
fn check_switch(lib: &Path, reactor: bool) -> Result<(), String> {
    let bytes = std::fs::read(lib).map_err(|e| format!("{}: {e}", lib.display()))?;
    let jspi = bytes
        .windows(b"quarz_jspi_entry".len())
        .any(|w| w == b"quarz_jspi_entry");
    if jspi == reactor {
        return Ok(());
    }
    let (has, needs) = if jspi {
        (
            "JSPI",
            "a module for WASI hosts needs Asyncify's (quarz-vm)",
        )
    } else {
        ("Asyncify", "a --js module needs JSPI's (quarz-vm-jspi)")
    };
    Err(format!(
        "{}: this runtime switches tasks with {has}; {needs}. Build quarz-vm and quarz-vm-jspi for wasm32-wasip1 in separate cargo invocations",
        lib.display()
    ))
}

/// The JS glue for the reactor `wasm` (`--js`): `<wasm's stem>.mjs` beside
/// it, which imports it by its file name (as workerd's `.wasm` modules
/// are imported; Node runs it with `tools/wasm-node.mjs`'s hook, which
/// takes `.wasm` names only: so must the module's be).
fn write_glue(wasm: &Path) -> Result<(), String> {
    let name = wasm
        .file_name()
        .and_then(|n| n.to_str())
        .filter(|n| n.ends_with(".wasm") && n.len() > ".wasm".len())
        .ok_or_else(|| {
            format!(
                "{}: with `--js`, the module's name must end in `.wasm` (the glue imports it by its name)",
                wasm.display()
            )
        })?;
    // The import is a URL: the name percent-encoded (`#`, `?`, spaces and
    // the rest), and only ASCII that needs no escape in a JS string.
    let mut url = String::new();
    for b in name.bytes() {
        if b.is_ascii_alphanumeric() || b"-._~".contains(&b) {
            url.push(b as char);
        } else {
            url.push_str(&format!("%{b:02X}"));
        }
    }
    let glue = GLUE.replace("@WASM@", &url);
    std::fs::write(wasm.with_extension("mjs"), glue)
        .map_err(|e| format!("{}: {e}", wasm.with_extension("mjs").display()))
}

/// The glue's text (`glue.mjs`), the module's file name, as a URL, at
/// `@WASM@`.
const GLUE: &str = include_str!("glue.mjs");

/// The main task's stack in a wasm module, in bytes: Rust's default for
/// wasm32-wasip1.
const WASM_STACK: u32 = 1 << 20;

/// The features the runtime's module uses, for `wasm-opt` (as
/// `tools/wasm-run.sh`).
const WASM_FEATURES: [&str; 4] = [
    "--enable-bulk-memory",
    "--enable-nontrapping-float-to-int",
    "--enable-sign-ext",
    "--enable-mutable-globals",
];

/// Asyncify's arguments: the one place for them (`tools/wasm-run.sh`
/// passes the same; a test compares them). The imports never unwind;
/// `quarz_coro_suspend` does (it is what a task suspends through), and
/// `quarz_coro_switch`, which starts and resumes the unwinding, must
/// not be instrumented (`quarz_vm::coro`).
pub const ASYNCIFY_ARGS: [&str; 3] = [
    "asyncify-ignore-imports",
    "asyncify-addlist@quarz_coro_suspend",
    "asyncify-removelist@quarz_coro_switch",
];

#[cfg(unix)]
fn symlink(original: &Path, link: &Path) -> std::io::Result<()> {
    std::os::unix::fs::symlink(original, link)
}

/// (`quarz` itself built for wasm, #1679, runs programs and builds none:
/// there is no C compiler to link with there.)
#[cfg(not(unix))]
fn symlink(_original: &Path, _link: &Path) -> std::io::Result<()> {
    Err(std::io::Error::new(
        std::io::ErrorKind::Unsupported,
        "cannot link a cog's archive on this host",
    ))
}

/// Give the executable `output` what backtraces need in a section of its
/// own (`quarz_vm::native_bt::table`: the typed entries, by their names in
/// `typed_names`, and the line table), and with `strip` strip it of its
/// symbols and debug information (most of its size: the standard
/// library's), by `objcopy`, else `llvm-objcopy` (which takes the same
/// arguments). With neither, the executable stays as it is and a warning
/// says so: its backtraces show no compiled function, as the symbols'
/// names do not say which function they are (#1182).
fn strip(
    output: &Path,
    typed_names: &[(String, quarz_ir::FuncId)],
    strip: bool,
) -> Result<(), String> {
    let exe = std::fs::read(output).map_err(|e| format!("{}: {e}", output.display()))?;
    let names: std::collections::HashMap<&str, quarz_ir::FuncId> =
        typed_names.iter().map(|(n, f)| (n.as_str(), *f)).collect();
    let table = quarz_vm::native_bt::table(&exe, &|name| names.get(name).copied())?;
    let table_path = output.with_extension("quarz_bt");
    std::fs::write(&table_path, &table).map_err(|e| format!("{}: {e}", table_path.display()))?;
    let mut result = None;
    for tool in OBJCOPY {
        let mut objcopy = Command::new(tool);
        if strip {
            objcopy.arg("--strip-all");
        }
        let status = objcopy
            .arg("--add-section")
            .arg(format!(
                "{}={}",
                quarz_vm::native_bt::SECTION,
                table_path.display()
            ))
            .arg(output)
            .status();
        match status {
            Ok(s) if s.success() => result = Some(Ok(())),
            Ok(s) => result = Some(Err(format!("{tool} failed on {} ({s})", output.display()))),
            // Not there: the next.
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => result = Some(Err(format!("cannot run {tool}: {e}"))),
        }
        break;
    }
    let _ = std::fs::remove_file(&table_path);
    result.unwrap_or_else(|| {
        eprintln!(
            "quarz: warning: neither objcopy nor llvm-objcopy runs here: {} is left unstripped, and its backtraces will show no compiled function; install binutils or LLVM's llvm-objcopy",
            output.display()
        );
        Ok(())
    })
}

/// The tools `strip` tries, in order.
const OBJCOPY: [&str; 2] = ["objcopy", "llvm-objcopy"];

/// The clang processes `quarz build` runs at once (#786): `jobs` when
/// given (`quarz build -j N`), else `QUARZ_BUILD_JOBS`, else the
/// available parallelism. Zero or a value that is not a number is an
/// error. Whatever it is, the executable is the same.
pub fn build_jobs(jobs: Option<&str>) -> Result<usize, String> {
    let (what, text) = match jobs {
        Some(j) => ("-j", j.to_string()),
        None => match std::env::var("QUARZ_BUILD_JOBS") {
            Ok(v) => ("QUARZ_BUILD_JOBS", v),
            Err(_) => {
                return Ok(std::thread::available_parallelism().map_or(1, |n| n.get()));
            }
        },
    };
    match text.trim().parse::<usize>() {
        Ok(n) if n > 0 => Ok(n),
        _ => Err(format!(
            "{what} must be a number of jobs, 1 or more, not {text:?}"
        )),
    }
}

/// Compile a module and link it into the executable `output`, with the
/// jobs `build_jobs(None)` gives, no file groups and no cache of objects.
pub fn build(module: &Module, output: &Path) -> Result<(), String> {
    build_with_jobs(
        module,
        &FileGroups::default(),
        output,
        build_jobs(None)?,
        None,
        &[],
        Platform::Host,
    )
}

/// A cog's archive to link (#677): its name, how errors name it
/// (``cog `zlib` (app → zlib)``) and the file.
pub struct Archive {
    pub cog: String,
    pub who: String,
    pub path: PathBuf,
}

/// `build` by `jobs` clang processes at once, with the objects' cache in
/// `cache` (`objcache`; none: every partition is compiled). The program's
/// partitions are compiled in a directory next to `output`
/// (`<output>.quarz-build`), removed after the link, or when the build
/// fails; `QUARZ_KEEP_IR` keeps it, with each partition's IR, and says
/// where.
pub fn build_with_jobs(
    module: &Module,
    groups: &FileGroups,
    output: &Path,
    jobs: usize,
    cache: Option<&Path>,
    archives: &[Archive],
    platform: Platform,
) -> Result<(), String> {
    if platform.is_reactor() && output.extension().is_none_or(|e| e != "wasm") {
        return Err(format!(
            "{}: with `--js`, the module's name must end in `.wasm` (the glue imports it by its name)",
            output.display()
        ));
    }
    // (A cog's native code would be its archive built for the target, which
    // nothing builds yet, #1680.)
    if platform.is_wasm() {
        if let Some(cog) = module.world.native_cogs.first() {
            return Err(format!(
                "cog `{}` brings native code, which `quarz build --target wasm32-wasip1` cannot link yet (#1680)",
                cog.name
            ));
        }
    }
    // A cog's native code is linked from its archive (`archives`: each
    // native cog's, by name, in the movement's order), once `clash` found
    // no symbol two of them, or one and the runtime, define differently.
    for cog in &module.world.native_cogs {
        if !archives.iter().any(|a| a.cog == cog.name) {
            return Err(format!(
                "internal error: cog `{}` brings native code, but no archive of it was given",
                cog.name
            ));
        }
    }
    // What the program cannot run is neither compiled nor decoded at
    // start-up (`QUARZ_NO_SHAKE` keeps everything, for comparison).
    let start = std::time::Instant::now();
    let no_shake = std::env::var_os("QUARZ_NO_SHAKE").is_some();
    // (The natives' result tests, #1187, only where the program is
    // checked: built by a `quarz` that checks the facts, as the field
    // checks, `verify_field_class`.)
    let strip = !quarz_vm::verify::enabled();
    let mut owned;
    let module = if no_shake && !strip {
        module
    } else {
        owned = module.clone();
        if !no_shake {
            quarz_ir::shake::shake(&mut owned);
            // (The rows a compiled program keeps, to compare with the
            // lowered ones, `QUARZ_WITNESS_NET=rows`.)
            if std::env::var("QUARZ_WITNESS_NET").as_deref() == Ok("rows") {
                for line in owned.world.witness_row_lines("shaken") {
                    eprintln!("{line}");
                }
            }
        }
        if strip {
            owned.world.native_results = false;
            // (A cog's native keeps its test: it runs on every call, #677.)
            for m in owned.world.methods.iter_mut().filter(|m| m.ext.is_none()) {
                m.result_test = None;
                m.result_union = None;
                m.result_self = None;
            }
        }
        &owned
    };
    report("shake", start, &[]);
    let mut dir = output.as_os_str().to_owned();
    dir.push(".quarz-build");
    let dir = PathBuf::from(dir);
    // (Fresh: what an earlier build left is not linked in.)
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    // Before anything is compiled: a cog defining a symbol of the
    // runtime's with other code (`clash`).
    if !archives.is_empty() {
        let start = std::time::Instant::now();
        let runtime = clash::read(&find_runtime_lib()?)?;
        let tables = archives
            .iter()
            .map(|a| clash::read(&a.path))
            .collect::<Result<Vec<_>, _>>()?;
        let cogs: Vec<(&str, &clash::Table)> = archives
            .iter()
            .zip(&tables)
            .map(|(a, t)| (a.who.as_str(), t))
            .collect();
        clash::check(&runtime, &cogs)?;
        let shared: usize = tables.iter().map(|t| clash::shared(&runtime, t)).sum();
        report("clash", start, &[("shared", shared.to_string())]);
    }
    let built = llvm::compile(module, groups, &dir, jobs, cache, platform).and_then(|c| {
        if platform.is_wasm() {
            link_wasm(&c, &dir, output, platform.is_reactor())
        } else {
            link(&c, &dir, output, archives)
        }
    });
    if std::env::var_os("QUARZ_KEEP_IR").is_some() {
        // (Each partition's directory keeps its `.ll`.)
        for sub in std::fs::read_dir(&dir).into_iter().flatten().flatten() {
            for entry in std::fs::read_dir(sub.path())
                .into_iter()
                .flatten()
                .flatten()
            {
                if entry.path().extension().is_some_and(|e| e == "o") {
                    let _ = std::fs::remove_file(entry.path());
                }
            }
        }
        eprintln!("quarz: the IR is kept in {}", dir.display());
    } else {
        let _ = std::fs::remove_dir_all(&dir);
    }
    built
}

#[cfg(test)]
mod tests {
    /// `tools/wasm-run.sh` gives the runtime Asyncify with the arguments
    /// `quarz build --target wasm32-wasip1` gives a program
    /// (`ASYNCIFY_ARGS`).
    #[test]
    fn the_asyncify_arguments_match_the_runner() {
        let runner = std::fs::read_to_string(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../tools/wasm-run.sh"
        ))
        .expect("tools/wasm-run.sh");
        for a in super::ASYNCIFY_ARGS {
            assert!(
                runner.contains(&format!("--pass-arg={a}")),
                "tools/wasm-run.sh lacks --pass-arg={a}"
            );
        }
        assert_eq!(
            runner.matches("--pass-arg=").count(),
            super::ASYNCIFY_ARGS.len()
        );
    }
}
