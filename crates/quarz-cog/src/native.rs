//! A cog's native package (`[native] crate`, #677, docs/10): its checks,
//! the toolchain that builds it (the rustc that built `quarz`), the
//! environment cargo runs in, and the build. Where the built library is
//! kept is the caller's (`quarz_cli::native`).

use std::ffi::OsString;
use std::io::{BufRead, Read};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use crate::Error;

/// The rustc that built `quarz` (`build.rs`): its release (`1.100.0`),
/// commit hash and version line (`rustc 1.100.0 (0ef1bc386 2026-11-05)`).
/// Empty when it could not be asked.
pub struct Rustc {
    pub release: &'static str,
    pub commit: &'static str,
    pub line: &'static str,
}

const fn or_empty(s: Option<&'static str>) -> &'static str {
    match s {
        Some(s) => s,
        None => "",
    }
}

pub const QUARZ_RUSTC: Rustc = Rustc {
    release: or_empty(option_env!("QUARZ_RUSTC_RELEASE")),
    commit: or_empty(option_env!("QUARZ_RUSTC_COMMIT")),
    line: or_empty(option_env!("QUARZ_RUSTC_LINE")),
};

/// The target `quarz` was built for (`x86_64-unknown-linux-gnu`): a cog's
/// library must be for it.
pub const QUARZ_TARGET: &str = or_empty(option_env!("QUARZ_TARGET"));

/// A native package that passed `check_package`.
pub struct Package {
    /// Its directory (with its `Cargo.toml` and `Cargo.lock`).
    pub dir: PathBuf,
    /// The file cargo makes of its dynamic library (`libzlib_native.so`).
    pub library: String,
    /// The file cargo makes of its static library (`libzlib_native.a`),
    /// beside the dynamic one.
    pub archive: String,
    /// Whether its `Cargo.lock` holds a path package besides itself: one
    /// whose files no hash of the cog's covers, so that a build of it is
    /// never kept by the cog's key (`quarz_cli::native`). (A path package
    /// inside the cog's tree counts too: the rule errs towards building.)
    pub path_dependencies: bool,
}

fn read_toml(path: &Path) -> Result<toml::Table, Error> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| Error::new(format!("{}: {e}", path.display())))?;
    toml::from_str(&text).map_err(|e| Error::new(format!("{}: {}", path.display(), e.message())))
}

/// Check the native package `declared` (as the manifest writes it) at
/// `dir` before cargo runs, each failure naming `who` (``cog `zlib` (app
/// → zlib)``) and the fix: a directory with a `Cargo.toml` that is a
/// workspace of its own (cargo would otherwise look for one above it, in
/// the cog's root or the cache's directories), a library whose crate
/// types include `cdylib` and `staticlib`, and a committed `Cargo.lock`.
pub fn check_package(who: &str, declared: &str, dir: &Path) -> Result<Package, Error> {
    if !dir.is_dir() {
        return Err(Error::new(format!(
            "{who} declares `[native] crate = \"{declared}\"`, but there is no directory {}",
            dir.display()
        )));
    }
    let manifest = dir.join("Cargo.toml");
    if !manifest.is_file() {
        return Err(Error::new(format!(
            "{who}: its native package {} has no Cargo.toml",
            dir.display()
        )));
    }
    // The toolchain is quarz's (#677): rustup's proxies obey such a file
    // in the directory they run in, and one naming another toolchain could
    // only be refused.
    for file in ["rust-toolchain", "rust-toolchain.toml"] {
        if dir.join(file).exists() {
            return Err(Error::new(format!(
                "{who}: its native package holds {declared}/{file}: it is built by the rustc that built quarz, so it names no toolchain (remove the file)"
            )));
        }
    }
    let doc = read_toml(&manifest)?;
    if !doc.contains_key("workspace") {
        return Err(Error::new(format!(
            "{who}: its native package must be a workspace of its own: add an empty `[workspace]` table to {declared}/Cargo.toml (a workspace or a Cargo.lock in a parent directory is not used)"
        )));
    }
    let lib = doc.get("lib").and_then(|l| l.as_table());
    let types: Vec<String> = lib
        .and_then(|l| l.get("crate-type"))
        .and_then(|t| t.as_array())
        .map(|a| {
            a.iter()
                .filter_map(|v| v.as_str().map(str::to_string))
                .collect()
        })
        .unwrap_or_default();
    if !types.iter().any(|t| t == "cdylib") || !types.iter().any(|t| t == "staticlib") {
        let shown: Vec<String> = types.iter().map(|t| format!("\"{t}\"")).collect();
        return Err(Error::new(format!(
            "{who}: its native package's `[lib] crate-type` must include \"cdylib\" and \"staticlib\" (it is [{}])",
            shown.join(", ")
        )));
    }
    let package = doc
        .get("package")
        .and_then(|p| p.get("name"))
        .and_then(|n| n.as_str())
        .ok_or_else(|| Error::new(format!("{}: no `[package] name`", manifest.display())))?
        .to_string();
    let name = lib
        .and_then(|l| l.get("name"))
        .and_then(|n| n.as_str())
        .map(str::to_string)
        .unwrap_or_else(|| package.replace('-', "_"));
    let lock = dir.join("Cargo.lock");
    if !lock.is_file() {
        return Err(Error::new(format!(
            "{who}: its native package in {} has no Cargo.lock, which must be committed (built with `--locked`)",
            dir.display()
        )));
    }
    let path_dependencies = read_toml(&lock)?
        .get("package")
        .and_then(|p| p.as_array())
        .is_some_and(|ps| {
            ps.iter().any(|p| {
                // (A path package has no `source`: a registry's carries
                // its checksum, a git one its commit.)
                p.get("source").is_none()
                    && p.get("name").and_then(|n| n.as_str()) != Some(package.as_str())
            })
        });
    let library = if cfg!(target_os = "macos") {
        format!("lib{name}.dylib")
    } else {
        format!("lib{name}.so")
    };
    Ok(Package {
        dir: dir.to_path_buf(),
        library,
        archive: format!("lib{name}.a"),
        path_dependencies,
    })
}

/// How cargo is run: as found (`$CARGO`, else `cargo` on `PATH`), given
/// the rustc compared as its `RUSTC`, so that it builds with that one by
/// construction; or through rustup, the `toolchain` of `QUARZ_RUSTC`'s
/// release, given that toolchain's `rustc`, compared too, in the same way:
/// by its path, since cargo looks for a `rustc` on `PATH`, where another
/// may be first (#2319).
pub enum Cargo {
    Found(OsString),
    Rustup { toolchain: String, rustc: PathBuf },
}

/// The path of the rustc of rustup's installed `toolchain`.
fn rustup_rustc(toolchain: &str, dir: &Path) -> Option<PathBuf> {
    let out = question("rustup")
        .args(["which", "--toolchain", toolchain, "rustc"])
        .current_dir(dir)
        .output()
        .ok()?;
    let path = PathBuf::from(
        String::from_utf8(out.stdout)
            .ok()?
            .trim_end_matches(['\r', '\n']),
    );
    (out.status.success() && path.is_absolute()).then_some(path)
}

/// The variable, and its value, by which rustup and its proxies install
/// nothing. They would first install what is missing of a toolchain that a
/// `rust-toolchain` file names, in the directory they run in or above
/// (#2323).
const INSTALL_NOTHING: (&str, &str) = ("RUSTUP_AUTO_INSTALL", "0");

/// `program` (a rustc, a cargo or rustup), to be asked something.
fn question(program: impl AsRef<std::ffi::OsStr>) -> Command {
    let mut cmd = Command::new(program);
    cmd.env(INSTALL_NOTHING.0, INSTALL_NOTHING.1);
    cmd
}

/// The `rustc -vV` of `cmd` run in `dir` (a `rust-toolchain` file there
/// counts, as it does for cargo): its version line and commit hash, or
/// `None` when it does not run.
fn version_of(mut cmd: Command, dir: &Path) -> Option<(String, String)> {
    let out = cmd.current_dir(dir).output().ok()?;
    if !out.status.success() {
        return None;
    }
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    let line = text.lines().next()?.trim().to_string();
    let commit = text
        .lines()
        .find_map(|l| l.strip_prefix("commit-hash:"))?
        .trim()
        .to_string();
    Some((line, commit))
}

fn runs(program: &OsString) -> bool {
    question(program)
        .arg("--version")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok()
}

/// Whether the cargo found answers in `dir`: rustup's proxy does not when a
/// `rust-toolchain` file there or above names a toolchain that is missing.
fn cargo_answers(dir: &Path) -> bool {
    question(cargo_program())
        .arg("--version")
        .current_dir(dir)
        .output()
        .is_ok_and(|o| o.status.success())
}

fn cargo_program() -> OsString {
    std::env::var_os("CARGO").unwrap_or_else(|| OsString::from("cargo"))
}

/// The cargo that builds `who`'s package in `dir` with the rustc that
/// built `quarz` (decided on #677, for every command): the `cargo` found
/// when its rustc (`$RUSTC`, else `rustc`) has that commit and it answers
/// itself, else rustup's toolchain of that release; else an error saying
/// what to install.
pub fn toolchain(who: &str, dir: &Path) -> Result<Cargo, Error> {
    let want = &QUARZ_RUSTC;
    let release = want.release;
    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| OsString::from("rustc"));
    let mut cmd = question(&rustc);
    cmd.arg("-vV");
    let here = version_of(cmd, dir);
    let ours = here
        .as_ref()
        .is_some_and(|(_, commit)| !want.commit.is_empty() && commit == want.commit);
    if ours && cargo_answers(dir) {
        return Ok(Cargo::Found(rustc));
    }
    let rustup = runs(&OsString::from("rustup"));
    if rustup && !release.is_empty() && !release.contains('-') {
        let mut cmd = question("rustup");
        cmd.args(["run", release, "rustc", "-vV"]);
        // (`rustup run` installs nothing, whatever rustup's version.)
        if version_of(cmd, dir).is_none() {
            return Err(Error::new(format!(
                "{who} brings native code, which must be built by {}, the version this quarz was built with, but that toolchain is not installed: run `rustup toolchain install {release}`",
                want.line
            )));
        }
        if let Some(rustc) = rustup_rustc(release, dir) {
            let mut cmd = question(&rustc);
            cmd.arg("-vV");
            if version_of(cmd, dir).is_some_and(|(_, commit)| commit == want.commit) {
                return Ok(Cargo::Rustup {
                    toolchain: release.to_string(),
                    rustc,
                });
            }
        }
    }
    if ours {
        // (With no toolchain of rustup's to turn to, `build` says what is
        // wrong with the cargo.)
        return Ok(Cargo::Found(rustc));
    }
    match here {
        None if !rustup && !runs(&cargo_program()) => Err(Error::new(format!(
            "{who} brings native code, built with cargo, but no `cargo` was found: install Rust {release}, the version this quarz was built with (https://rustup.rs)"
        ))),
        None => Err(Error::new(format!(
            "{who} brings native code, which must be built by {}, the version this quarz was built with, but `{}` does not run",
            want.line,
            rustc.to_string_lossy()
        ))),
        Some((line, _)) => {
            let fix = if release.contains('-') {
                "put that rustc and its cargo first on PATH".to_string()
            } else {
                format!("put rustc {release} and its cargo first on PATH, or install rustup")
            };
            Err(Error::new(format!(
                "{who} brings native code, which must be built by {}, the version this quarz was built with, but `{}` is {line}: {fix}",
                want.line,
                rustc.to_string_lossy()
            )))
        }
    }
}

/// The variables cleared for cargo: the flags that would reach rustc
/// (`CARGO_ENCODED_RUSTFLAGS` is then set empty, which also overrides
/// every configuration file's `rustflags`), wrappers (a configuration's is
/// kept, docs/10), a target or a target directory of the user's, and what
/// cargo sets for a package it builds or tests (a `quarz` run from a build
/// script or a test).
const CLEARED: &[&str] = &[
    "RUSTFLAGS",
    "RUSTDOCFLAGS",
    "CARGO_ENCODED_RUSTDOCFLAGS",
    "CARGO_BUILD_RUSTFLAGS",
    "CARGO_BUILD_RUSTDOCFLAGS",
    "RUSTC_WRAPPER",
    "RUSTC_WORKSPACE_WRAPPER",
    "CARGO_BUILD_RUSTC_WRAPPER",
    "CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER",
    "CARGO_INCREMENTAL",
    "CARGO_BUILD_INCREMENTAL",
    "CARGO_BUILD_TARGET",
    "CARGO_BUILD_TARGET_DIR",
    "CARGO_BUILD_BUILD_DIR",
    "CARGO_CRATE_NAME",
    "CARGO_PRIMARY_PACKAGE",
    "CARGO_TARGET_TMPDIR",
    "OUT_DIR",
];
const CLEARED_PREFIXES: &[&str] = &["CARGO_PKG_", "CARGO_MANIFEST_", "CARGO_BIN_"];

fn cleared(name: &str) -> bool {
    CLEARED.contains(&name) || CLEARED_PREFIXES.iter().any(|p| name.starts_with(p))
}

/// `environment`'s answer.
pub struct Environment {
    /// What it covers, as text, for a build's key.
    pub text: String,
    /// Whether that is every configuration file cargo reads: false when
    /// one names others (`may_reach_others`), or is there and cannot
    /// be read (#2312; cargo then says why). A build is then not kept by a
    /// key made of `text`.
    pub complete: bool,
}

/// What of the environment changes a native build besides the package's
/// files, its toolchain and what `build` sets: every variable named
/// `CARGO_PROFILE_*`, `CARGO_BUILD_*` or `CARGO_TARGET_*` that `build`
/// neither clears nor sets (name and value), and the bytes of every
/// configuration file cargo reads for `dir` (`config_files`). Part of a
/// kept build's key, so that a profile or a linker of the user's never
/// serves a build made without it.
///
/// The files these name (`may_reach_others`) are not read, and `complete`
/// is then false. An approximation besides, erring towards a stale build
/// (`QUARZ_NO_CACHE=1` rebuilds): what a build script reads is not in the
/// key, that is the variables it likes (`CC`, `CFLAGS`,
/// `PKG_CONFIG_PATH`, any other), files outside the package, the system's
/// libraries. A kept library can be stale against those; making the key
/// cover them would mean knowing what each build script reads, which
/// nothing declares.
pub fn environment(dir: &Path) -> Environment {
    let mut vars: Vec<(String, String)> = std::env::vars_os()
        .filter_map(|(k, v)| Some((k.into_string().ok()?, v.to_string_lossy().into_owned())))
        .filter(|(k, _)| {
            (k.starts_with("CARGO_PROFILE_")
                || k.starts_with("CARGO_BUILD_")
                || k.starts_with("CARGO_TARGET_"))
                && !cleared(k)
                && k != "CARGO_TARGET_DIR"
                && k != "CARGO_PROFILE_RELEASE_PANIC"
        })
        .collect();
    vars.sort();
    let mut out = String::new();
    for (k, v) in vars {
        out.push_str(&format!("{}:{k}={}:{v}\n", k.len(), v.len()));
    }
    let mut complete = true;
    for p in config_files(dir, std::env::var_os("CARGO_HOME"), std::env::home_dir()) {
        match std::fs::read(&p) {
            Ok(bytes) => {
                complete &= !may_reach_others(&bytes);
                let name = p.display().to_string();
                out.push_str(&format!("{}:{name}\n{}:", name.len(), bytes.len()));
                out.push_str(&String::from_utf8_lossy(&bytes));
                out.push('\n');
            }
            // (cargo too skips one it does not find.)
            Err(_) => complete &= !p.exists(),
        }
    }
    Environment {
        text: out,
        complete,
    }
}

/// Where cargo, run in `dir`, looks for configuration files, there or not:
/// `.cargo/config.toml` and `.cargo/config` in `dir` and each directory
/// above it, and `config.toml` and `config` in its home (`cargo_home`,
/// `$CARGO_HOME`, else `.cargo` in the user's, `home`). `dir` is taken
/// with its symbolic links resolved, as a process finds its working
/// directory, and a relative home from there (#2312).
fn config_files(dir: &Path, cargo_home: Option<OsString>, home: Option<PathBuf>) -> Vec<PathBuf> {
    let dir = dir.canonicalize().unwrap_or_else(|_| dir.to_path_buf());
    let home = cargo_home
        .filter(|h| !h.is_empty())
        .map(PathBuf::from)
        .or_else(|| home.map(|h| h.join(".cargo")));
    dir.ancestors()
        .map(|d| d.join(".cargo"))
        .chain(home.map(|h| dir.join(h)))
        .flat_map(|d| [d.join("config.toml"), d.join("config")])
        .collect()
}

/// Whether the cargo configuration file `bytes` names other files the build
/// depends on and its key does not cover: it has an `include` (#1204) or
/// `paths`, the local packages to use in place of dependencies (#2318),
/// whatever the value (an empty list too); or is no TOML that could tell.
/// Errs towards true: towards running cargo.
///
/// (Not a `[patch]` of the configuration: what it replaces is written in
/// `Cargo.lock`, and is a path dependency there. Nor a `[source]`
/// replaced by a local directory: cargo itself does not look for an edit
/// there.)
fn may_reach_others(bytes: &[u8]) -> bool {
    std::str::from_utf8(bytes)
        .ok()
        .and_then(|text| toml::from_str::<toml::Table>(text).ok())
        .is_none_or(|config| config.contains_key("include") || config.contains_key("paths"))
}

/// cargo's `--config` that puts a build's intermediate files in `target`
/// too: a configuration file's `build.build-dir` would hold those of every
/// cog's builds (#2314). Not `CARGO_BUILD_BUILD_DIR`, which a build script
/// inherits: a cargo it runs would wait for the lock of the one that runs
/// it, for ever.
///
/// `None` for a path with a brace, which cargo would take for a template's
/// variable (and one not UTF-8): a configuration's `build-dir` then stays
/// in force.
fn build_dir_setting(target: &Path) -> Option<String> {
    let path = target.to_str().filter(|p| !p.contains(['{', '}']))?;
    Some(format!(
        "build.build-dir={}",
        toml::Value::String(path.to_string())
    ))
}

/// Build `who`'s `package` with `cargo` into `target`, an absolute path
/// (cargo runs in the package's directory) (`cargo build
/// --release --locked --lib`, `--offline` when `offline`) in the
/// environment `environment` describes, the flags cleared and the panic
/// strategy unwinding. cargo's output is kept, and shown only when it
/// fails; `rebuilding` runs once, when cargo reports the first unit it
/// compiles (not one it finds fresh). The library built, in `target`.
pub fn build(
    who: &str,
    package: &Package,
    cargo: &Cargo,
    target: &Path,
    offline: bool,
    rebuilding: &mut dyn FnMut(),
) -> Result<PathBuf, Error> {
    let mut cmd = match cargo {
        Cargo::Found(rustc) => {
            let mut c = Command::new(cargo_program());
            c.env("RUSTC", rustc);
            c
        }
        Cargo::Rustup { toolchain, rustc } => {
            let mut c = Command::new("rustup");
            c.args(["run", toolchain, "cargo"]);
            c.env("RUSTC", rustc);
            c
        }
    };
    cmd.args([
        "build",
        "--release",
        "--locked",
        "--lib",
        "--message-format=json-render-diagnostics",
    ]);
    if offline {
        cmd.arg("--offline");
    }
    if let Some(setting) = build_dir_setting(target) {
        cmd.args(["--config", &setting]);
    }
    for (k, _) in std::env::vars_os() {
        if let Some(k) = k.to_str() {
            if cleared(k) {
                cmd.env_remove(k);
            }
        }
    }
    cmd.env("CARGO_ENCODED_RUSTFLAGS", "")
        .env("CARGO_PROFILE_RELEASE_PANIC", "unwind")
        .env("CARGO_TARGET_DIR", target)
        .env(INSTALL_NOTHING.0, INSTALL_NOTHING.1)
        .current_dir(&package.dir)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = match cmd.spawn() {
        Ok(c) => c,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            return Err(Error::new(format!(
                "{who} brings native code, built with cargo, but no `cargo` was found: install Rust {}, the version this quarz was built with (https://rustup.rs)",
                QUARZ_RUSTC.release
            )))
        }
        Err(e) => return Err(Error::new(format!("{who}: cannot run cargo: {e}"))),
    };
    // (stderr is read aside, so that neither pipe fills while the other
    // is read.)
    let mut stderr = child.stderr.take().expect("piped");
    let errors = std::thread::spawn(move || {
        let mut text = Vec::new();
        let _ = stderr.read_to_end(&mut text);
        text
    });
    let mut told = false;
    let mut libraries = Vec::new();
    if let Some(out) = child.stdout.take() {
        for line in std::io::BufReader::new(out).lines().map_while(Result::ok) {
            if !told
                && line.contains("\"reason\":\"compiler-artifact\"")
                && line.contains("\"fresh\":false")
            {
                told = true;
                rebuilding();
            }
            libraries.extend(built_library(&line, &package.library, target));
        }
    }
    let status = child
        .wait()
        .map_err(|e| Error::new(format!("{who}: cargo: {e}")))?;
    let errors = errors.join().unwrap_or_default();
    if !status.success() {
        eprint!("{}", String::from_utf8_lossy(&errors));
        return Err(Error::new(format!(
            "{who}: `cargo build --release --locked` failed in {}{}",
            package.dir.display(),
            if offline {
                " (offline: its crates must be in cargo's cache already)"
            } else {
                ""
            }
        )));
    }
    // (A configuration's `build.target` may name several.)
    let ours = |l: &&BuiltLibrary| l.target.as_deref().is_none_or(|t| t == QUARZ_TARGET);
    if let Some(l) = libraries.iter().find(ours) {
        return Ok(l.file.clone());
    }
    Err(Error::new(match libraries.first().and_then(|l| l.target.as_deref()) {
        Some(other) => format!(
            "{who}: cargo built its native code for {other}, which a cargo configuration's `build.target` names, but quarz runs on {QUARZ_TARGET}: remove that setting, or add \"{QUARZ_TARGET}\" to it"
        ),
        None => format!(
            "{who}: cargo built no {} in {}",
            package.library,
            target.display()
        ),
    }))
}

/// A package's library as cargo built it: the file, and the target whose
/// directory it is in, when a configuration names one (`build.target`).
#[derive(Debug, PartialEq)]
struct BuiltLibrary {
    file: PathBuf,
    target: Option<String>,
}

/// The library named `library` that `line`, one of cargo's messages, says
/// it built (or found fresh) in the target directory `dir`. Its place is
/// cargo's to say: with a target named, even the host's, it is in
/// `<target>/release` there, not in `release` (#2317).
fn built_library(line: &str, library: &str, dir: &Path) -> Option<BuiltLibrary> {
    // (Most lines are other crates'.)
    if !line.contains(library) {
        return None;
    }
    let message: serde_json::Value = serde_json::from_str(line).ok()?;
    if message["reason"] != "compiler-artifact" {
        return None;
    }
    let file = message["filenames"]
        .as_array()?
        .iter()
        .filter_map(|f| f.as_str())
        .map(PathBuf::from)
        .find(|f| f.file_name().is_some_and(|n| n == library))?;
    // (By its name: cargo may write the path to it otherwise.)
    let above = file.parent()?.parent()?.file_name()?;
    let target = (Some(above) != dir.file_name()).then(|| above.to_string_lossy().into_owned());
    Some(BuiltLibrary { file, target })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The files are those of the directory cargo runs in (#2312): the one
    /// a symbolic link names, not those above the link; a relative
    /// `CARGO_HOME` from there; the user's home without one.
    #[cfg(unix)]
    #[test]
    fn configuration_files_are_looked_for_where_cargo_does() {
        let tmp = std::env::temp_dir().join(format!("quarz-config-files-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(tmp.join("real/package")).unwrap();
        std::fs::create_dir_all(tmp.join("other")).unwrap();
        std::os::unix::fs::symlink(tmp.join("real"), tmp.join("other/link")).unwrap();
        let files = |cargo_home: Option<&str>, home: Option<&str>| {
            config_files(
                &tmp.join("other/link/package"),
                cargo_home.map(OsString::from),
                home.map(PathBuf::from),
            )
        };
        let real = tmp.canonicalize().unwrap().join("real");
        let none = files(None, None);
        assert_eq!(none[0], real.join("package/.cargo/config.toml"));
        assert_eq!(none[1], real.join("package/.cargo/config"));
        assert_eq!(none[2], real.join(".cargo/config.toml"));
        assert!(
            !none.iter().any(|f| f.starts_with(tmp.join("other"))),
            "{none:?}"
        );
        // (The home's two come last.)
        let last = |fs: Vec<PathBuf>| fs[none.len()..].to_vec();
        let two = |d: PathBuf| vec![d.join("config.toml"), d.join("config")];
        assert_eq!(
            last(files(Some("ch"), Some("/home/u"))),
            two(real.join("package/ch"))
        );
        assert_eq!(last(files(Some("/ch"), None)), two(PathBuf::from("/ch")));
        for unset in [None, Some("")] {
            assert_eq!(
                last(files(unset, Some("/home/u"))),
                two(PathBuf::from("/home/u/.cargo"))
            );
        }
        let _ = std::fs::remove_dir_all(&tmp);
    }

    /// A library is taken from cargo's messages, with the target whose
    /// directory it is in.
    #[test]
    fn the_library_cargo_says_it_built() {
        let dir = Path::new("/c/raw-0123");
        let line = |reason: &str, at: &str| {
            format!(
                r#"{{"reason":"{reason}","target":{{"name":"raw"}},"filenames":["{at}/libraw.a","{at}/libraw.so"],"fresh":true}}"#
            )
        };
        let built = |line: &str| built_library(line, "libraw.so", dir);
        assert_eq!(
            built(&line("compiler-artifact", "/c/raw-0123/release")),
            Some(BuiltLibrary {
                file: PathBuf::from("/c/raw-0123/release/libraw.so"),
                target: None
            })
        );
        assert_eq!(
            built(&line("compiler-artifact", "/c/raw-0123/t-u-v/release")),
            Some(BuiltLibrary {
                file: PathBuf::from("/c/raw-0123/t-u-v/release/libraw.so"),
                target: Some("t-u-v".to_string())
            })
        );
        assert_eq!(built(&line("other", "/c/raw-0123/release")), None);
        assert_eq!(
            built_library(
                &line("compiler-artifact", "/c/raw-0123/release"),
                "libra.so",
                dir
            ),
            None
        );
        assert_eq!(built("not JSON: libraw.so"), None);
    }

    /// The setting is TOML whatever the path, and none for one cargo would
    /// read as a template.
    #[test]
    fn the_build_directorys_setting() {
        for path in ["/a/b", "/a b/c", "/a\"b\\c'd", "/é"] {
            let setting = build_dir_setting(Path::new(path)).unwrap();
            let read: toml::Table = toml::from_str(&setting).unwrap();
            assert_eq!(read["build"]["build-dir"].as_str(), Some(path));
        }
        for path in ["/a/{b}/c", "/a{", "/a}"] {
            assert_eq!(build_dir_setting(Path::new(path)), None);
        }
    }

    /// Only a top-level `include` or `paths` counts, whatever its value (cargo refuses
    /// some); a file that cannot be read as TOML is taken to have one.
    #[test]
    fn a_configuration_that_may_reach_others() {
        for text in [
            "include = [\"extra.toml\"]\n",
            "include = \"extra.toml\"\n",
            "include = [{ path = \"extra.toml\", optional = true }]\n",
            "[[include]]\npath = \"extra.toml\"\n",
            "\"include\" = []\n",
            "paths = [\"/a\"]\n",
            "include = [\n",
        ] {
            assert!(may_reach_others(text.as_bytes()), "{text}");
        }
        assert!(may_reach_others(b"\xff"));
        for text in [
            "",
            "# include = [\"extra.toml\"]\n",
            "[env]\ninclude = \"x\"\npaths = \"y\"\n",
            "[profile.release]\nopt-level = 1\n",
        ] {
            assert!(!may_reach_others(text.as_bytes()), "{text}");
        }
    }
}
