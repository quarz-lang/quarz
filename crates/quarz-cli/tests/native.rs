//! A cog's native code (#677, docs/10, docs/15). Fixtures:
//! - `tests/native/demo`, an application whose `Cog.toml` declares
//!   `[native] crate = "native"`: a local cog, built by `quarz` itself
//!   with cargo in the cache directory (`QUARZ_CACHE_DIR`, under
//!   `target/` for `cargo test`), from a copy of the fixture in a
//!   temporary directory: a run leaves nothing in the source tree. Its
//!   package's only dependency is `quarz-ext`, by path: no network.
//! - `tests/native/zlib`, the proof cog on `miniz_oxide` and `crc32fast`
//!   (crates.io: downloaded once, then from cargo's cache), fetched from a
//!   git repository the test makes.
//! - a cog written here whose package has no dependency at all, which
//!   implements the ABI by hand: a fetched cog the lock pins, kept by its
//!   key.
//!
//! **The rule for the packages these tests build:** each depends only on
//! path packages (`quarz-ext`, and packages a test writes, a C library
//! compiled by a build script that runs `cc` and `ar` itself), so that
//! its lock is made and its build runs with no registry: on a cold cargo
//! cache, offline, in any order and in any shard. The one exception is
//! the proof cog `zlib`, whose point is crates from crates.io: its lock is
//! committed and its build is not offline, so cargo fetches its crates
//! (in any order, on a cold cache) and it needs the network once there.
//! A git dependency on a `file://` repository a test makes (`quarz-ext`
//! as a cog outside this repository has it, by git) needs no network
//! either, but a fetch: such a test is never run with
//! `CARGO_NET_OFFLINE`, which forbids even a local one.

use std::path::{Path, PathBuf};
use std::process::Command;

/// The fixture `name`'s files, in the source tree.
fn fixture_src(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/native")
        .join(name)
}

/// `from` copied to `to`, but `target/`.
fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for e in std::fs::read_dir(from).unwrap().flatten() {
        let p = e.path();
        if e.file_name() == "target" {
            continue;
        }
        if p.is_dir() {
            copy_dir(&p, &to.join(e.file_name()));
        } else {
            std::fs::copy(&p, to.join(e.file_name())).unwrap();
        }
    }
}

/// `quarz-ext`'s directory, absolute.
fn quarz_ext() -> PathBuf {
    std::fs::canonicalize(Path::new(env!("CARGO_MANIFEST_DIR")).join("../quarz-ext")).unwrap()
}

/// A native package's `Cargo.toml` depending on `quarz-ext` by its
/// absolute path, with `deps` besides.
fn package_manifest(name: &str, deps: &str) -> String {
    format!(
        "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[lib]\ncrate-type = [\"cdylib\", \"staticlib\"]\n\n[dependencies]\nquarz-ext = {{ path = {:?} }}\n{deps}\n[workspace]\n",
        quarz_ext()
    )
}

/// A fresh copy of the demo fixture, with `src` overriding files of
/// `src/` (name, text), its native package's `Cargo.toml` written.
fn fixture(name: &str, src: &[(&str, &str)]) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("quarz-native-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    copy_dir(&fixture_src("demo"), &dir);
    std::fs::write(
        dir.join("native/Cargo.toml"),
        package_manifest("demo-native", ""),
    )
    .unwrap();
    for (file, text) in src {
        std::fs::write(dir.join("src").join(file), text).unwrap();
    }
    dir
}

/// `quarz args` in `dir` with `envs`: (status, stdout, stderr).
fn quarz(dir: &Path, args: &[&str], envs: &[(&str, &str)]) -> (bool, String, String) {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_quarz"));
    cmd.args(args).current_dir(dir).env("QUARZ_THREADS", "1");
    // (The caller's would hide that quarz sets it, #2323.)
    cmd.env_remove("RUSTUP_AUTO_INSTALL");
    for (k, v) in envs {
        cmd.env(k, v);
    }
    let out = cmd.output().unwrap();
    (
        out.status.success(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

/// `git args` in `dir`, with an author.
fn git(dir: &Path, args: &[&str]) {
    let ok = Command::new("git")
        .args(args)
        .current_dir(dir)
        .env("GIT_AUTHOR_NAME", "t")
        .env("GIT_AUTHOR_EMAIL", "t@example.com")
        .env("GIT_COMMITTER_NAME", "t")
        .env("GIT_COMMITTER_EMAIL", "t@example.com")
        .status()
        .unwrap()
        .success();
    assert!(ok, "git {args:?} in {}", dir.display());
}

/// `dir` made a git repository, its files committed and tagged `v0.1.0`.
fn commit_tagged(dir: &Path) {
    git(dir, &["init", "-q", "-b", "main"]);
    git(dir, &["add", "-A"]);
    git(dir, &["commit", "-q", "-m", "cog"]);
    git(dir, &["tag", "v0.1.0"]);
}

/// An application `app` in `dir/app` depending on the cog repository
/// `repo` as `Dep` (tag `v0.1.0`), its main file `main`.
fn app_on(dir: &Path, key: &str, repo: &Path, main: &str) -> PathBuf {
    app_on_all(dir, &[(key, repo)], main)
}

/// `app_on` with several dependencies (key, repository).
fn app_on_all(dir: &Path, deps: &[(&str, &Path)], main: &str) -> PathBuf {
    let app = dir.join("app");
    std::fs::create_dir_all(app.join("src")).unwrap();
    std::fs::write(
        app.join("Cog.toml"),
        format!(
            "[cog]\nname = \"app\"\nversion = \"0.1.0\"\n\n[dependencies]\n{}",
            deps.iter()
                .map(|(key, repo)| format!(
                    "{key} = {{ git = \"file://{}\", tag = \"v0.1.0\" }}\n",
                    repo.display()
                ))
                .collect::<String>()
        ),
    )
    .unwrap();
    std::fs::write(app.join("src/main.qz"), main).unwrap();
    app
}

/// The environment of a run on its own caches: cogs fetched into
/// `dir/cogs`, builds kept in `dir/cache`.
fn own_caches(dir: &Path) -> Vec<(&'static str, String)> {
    vec![
        ("QUARZ_CACHE", dir.join("cogs").display().to_string()),
        ("QUARZ_CACHE_DIR", dir.join("cache").display().to_string()),
    ]
}

fn as_refs<'a>(envs: &'a [(&'static str, String)]) -> Vec<(&'static str, &'a str)> {
    envs.iter().map(|(k, v)| (*k, v.as_str())).collect()
}

/// A cog `raw` whose native package has no dependency but `deps` (none:
/// no `quarz-ext` either) and implements the ABI by hand: `Raw::Calc.answer`
/// returns `value` (a Rust expression). Its `Cargo.lock` is made here
/// (offline: a path dependency at most), and the repository tagged.
fn raw_cog(repo: &Path, value: &str, deps: &str) {
    raw_cog_named(repo, "raw", value, deps, "");
}

/// `raw_cog`, named `name` (its module `name` capitalized), declaring
/// `extra` besides `answer` in its class (natives its package does not
/// define, to test the check).
fn raw_cog_named(repo: &Path, name: &str, value: &str, deps: &str, extra: &str) {
    let module = {
        let mut c = name.chars();
        c.next().unwrap().to_uppercase().collect::<String>() + c.as_str()
    };
    let key = format!("{module}::Calc.answer");
    let init = format!("qz_cog_init_{}", name.replace('_', "__").replace('-', "_h"));
    let _ = std::fs::remove_dir_all(repo);
    std::fs::create_dir_all(repo.join("src")).unwrap();
    std::fs::create_dir_all(repo.join("native/src")).unwrap();
    std::fs::write(
        repo.join("Cog.toml"),
        format!("[cog]\nname = \"{name}\"\nversion = \"0.1.0\"\n\n[native]\ncrate = \"native\"\n"),
    )
    .unwrap();
    std::fs::write(
        repo.join(format!("src/{name}.qz")),
        format!("class Calc\n  native def self.answer -> Int\n{extra}end\n"),
    )
    .unwrap();
    std::fs::write(
        repo.join("native/Cargo.toml"),
        format!("[package]\nname = \"{name}-native\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[lib]\ncrate-type = [\"cdylib\", \"staticlib\"]\n\n[dependencies]\n{deps}\n[workspace]\n"),
    )
    .unwrap();
    std::fs::write(
        repo.join("native/src/lib.rs"),
        format!(
            r#"//! The ABI 1.0 by hand (docs/15): the prefix of `QzApi` up to
//! `int_new`, one method.
use std::sync::atomic::{{AtomicPtr, Ordering}};

type Entry = unsafe extern "C" fn(*mut u8, u64, *const u64, usize, u64, *mut u64) -> i32;

#[repr(C)]
pub struct Api {{
    abi_major: u32,
    abi_minor: u32,
    size: usize,
    kind: usize,
    nil: usize,
    bool_new: usize,
    bool_get: usize,
    int_new: unsafe extern "C" fn(*mut u8, i64) -> u64,
}}

#[repr(C)]
pub struct Method {{
    key: *const u8,
    key_len: usize,
    entry: Entry,
}}

#[repr(C)]
pub struct Module {{
    abi_major: u32,
    abi_minor: u32,
    methods: *const Method,
    n_methods: usize,
    method_size: usize,
}}

struct Shared<T>(T);
unsafe impl<T> Sync for Shared<T> {{}}

static API: AtomicPtr<Api> = AtomicPtr::new(std::ptr::null_mut());

unsafe extern "C" fn answer(cx: *mut u8, _: u64, _: *const u64, _: usize, _: u64, out: *mut u64) -> i32 {{
    let api = &*API.load(Ordering::Acquire);
    *out = (api.int_new)(cx, {value});
    0
}}

static KEY: &[u8] = b"{key}";
static METHODS: Shared<[Method; 1]> = Shared([Method {{ key: b"{key}".as_ptr(), key_len: {key_len}, entry: answer }}]);
static MODULE: Shared<Module> = Shared(Module {{
    abi_major: 1,
    abi_minor: 0,
    methods: &METHODS.0 as *const [Method; 1] as *const Method,
    n_methods: 1,
    method_size: std::mem::size_of::<Method>(),
}});

/// # Safety
/// Called by quarz with its API.
#[no_mangle]
pub unsafe extern "C" fn {init}(api: *const Api) -> *const Module {{
    let _ = KEY;
    API.store(api as *mut Api, Ordering::Release);
    &MODULE.0
}}
"#,
            key_len = key.len(),
            init = init,
        ),
    )
    .unwrap();
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
    let ok = Command::new(cargo)
        .args(["generate-lockfile", "--offline", "--quiet"])
        .current_dir(repo.join("native"))
        .status()
        .unwrap()
        .success();
    assert!(ok, "cargo generate-lockfile");
    commit_tagged(repo);
}

/// The fixture's program runs its natives: each of the ABI's functions,
/// keyword-only defaults filled in, an exception raised by class, a panic
/// as `NativePanic`, a lent array not changed, a class that needs its
/// `initialize` refused, another call's handle refused, a native object
/// a small callee held released before its caller's handler (#1247).
#[test]
fn a_cogs_native_methods_run() {
    let dir = fixture("run", &[]);
    let (ok, out, err) = quarz(&dir, &["run"], &[]);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(ok, "{err}");
    let want = "\
42
\"nil\"
\"int\"
\"float\"
\"string\"
\"symbol\"
\"array\"
\"hash\"
\"other\"
\"olléh\"
294
b\"\\x00\\x00\\x00\\x07\"
[0, 1, 4, 9, 16]
10
{1 => \"a\", 2 => \"b\"}
:abc
3.0
4.5
nil
ArgumentError
\"bad input\"
DemoError
\"from native code\"
\"a native method cannot raise `FancyError`: not an exception class made from a message alone (it is abstract or generic, or one of its classes up to the built-in ones declares an `initialize` or a field, docs/15)\"
\"a native method cannot raise `AbstractError`: not an exception class made from a message alone (it is abstract or generic, or one of its classes up to the built-in ones declares an `initialize` or a field, docs/15)\"
\"a native method cannot raise `GenericError`: not an exception class made from a message alone (it is abstract or generic, or one of its classes up to the built-in ones declares an `initialize` or a field, docs/15)\"
NativePanic
\"the demo panics\"
\"a native method pushed to an array it did not make: values are immutable (docs/15)\"
\"QUIET\"
5
\"a native method used a handle that is not one of its call's (docs/15)\"
\"hi|a long string, longer than any kept inline in its value\"
5320
\"40 ok\"
\"80 texts, the last v79\"
3.0
{0 => 0, 1 => 10, 2 => 20}
10
true
{0 => 0, 1 => 10, 2 => 20, 5 => 50}
33
[0.0, 0.5, 1.0]
1.0
true
[0.0, 1.0, 2.0]
2
true
[2, 2]
12
42
30
105
\"from the block\"
321
3
5
6
7
7
#<Counter>
7
\"a native method made an object of `Counter`, which its declaration does not return (docs/15)\"
\"a native method expected an object of Counter, got Pool\"
1
1
\"int\"
\"string\"
\"counter 40\"
\"plain\"
\"nil\"
[false, false, true, false, false]
true
false
\"#<Counter>\"
\"#<Counter>\"
true
true
false
true
1
2
true
0
2
[40, 2]
42
\"k is #<Counter>, at 40\"
14
7
42
true
false
5
7
10
5
1
7
Counter
8
9
32
\"cannot dup Counter: a native class's data is its cog's, with no copy of it (docs/15)\"
0
1
0
4
0
1
[:field, 1]
[:variant, 1]
[:closure, 1]
[:array, 1]
[:object, 1]
9223372036854775808
true
:done
";
    assert_eq!(out, want);
}

/// A wrong native package, checked before cargo runs: each error names
/// the cog and the fix.
#[test]
fn a_wrong_native_package_is_refused() {
    // (name, what spoils the package, the error wanted)
    type Case<'a> = (&'a str, &'a dyn Fn(&Path), &'a str);
    let cases: [Case; 7] = [
        (
            "no-dir",
            &|d| {
                let m = std::fs::read_to_string(d.join("Cog.toml")).unwrap();
                std::fs::write(d.join("Cog.toml"), m.replace("crate = \"native\"", "crate = \"nope\"")).unwrap();
            },
            "cog `demo` declares `[native] crate = \"nope\"`, but there is no directory ",
        ),
        (
            "no-manifest",
            &|d| std::fs::remove_file(d.join("native/Cargo.toml")).unwrap(),
            "has no Cargo.toml",
        ),
        (
            "crate-type",
            &|d| {
                let m = std::fs::read_to_string(d.join("native/Cargo.toml")).unwrap();
                std::fs::write(d.join("native/Cargo.toml"), m.replace("[\"cdylib\", \"staticlib\"]", "[\"cdylib\"]")).unwrap();
            },
            "cog `demo`: its native package's `[lib] crate-type` must include \"cdylib\" and \"staticlib\" (it is [\"cdylib\"])",
        ),
        (
            "workspace",
            &|d| {
                let m = std::fs::read_to_string(d.join("native/Cargo.toml")).unwrap();
                std::fs::write(d.join("native/Cargo.toml"), m.replace("[workspace]\n", "")).unwrap();
            },
            "cog `demo`: its native package must be a workspace of its own: add an empty `[workspace]` table to native/Cargo.toml",
        ),
        (
            "no-lock",
            &|d| std::fs::remove_file(d.join("native/Cargo.lock")).unwrap(),
            "has no Cargo.lock, which must be committed (built with `--locked`)",
        ),
        (
            "toolchain-file",
            &|d| std::fs::write(d.join("native/rust-toolchain.toml"), "[toolchain]\nchannel = \"1.80.0\"\n").unwrap(),
            "cog `demo`: its native package holds native/rust-toolchain.toml: it is built by the rustc that built quarz, so it names no toolchain (remove the file)",
        ),
        (
            "in-src",
            &|d| {
                let m = std::fs::read_to_string(d.join("Cog.toml")).unwrap();
                std::fs::write(d.join("Cog.toml"), m.replace("crate = \"native\"", "crate = \"src/native\"")).unwrap();
            },
            "demo: `[native] crate = \"src/native\"` must name a directory outside `src/`, which holds the cog's Quarz files",
        ),
    ];
    for (name, spoil, want) in cases {
        let dir = fixture(name, &[]);
        spoil(&dir);
        let (ok, out, err) = quarz(&dir, &["run"], &[]);
        let _ = std::fs::remove_dir_all(&dir);
        assert!(!ok, "{name}");
        assert_eq!(out, "", "{name}");
        assert!(err.contains(want), "{name}: {err}");
    }
}

/// The toolchain: the rustc that built `quarz`, else an error saying what
/// to install. Stubs stand for the programs: no cargo at all; another
/// rustc without rustup; a rustc that does not run; the right one with a
/// cargo that fails; rustup without that toolchain. None is asked in a way that lets rustup install one (#2323).
#[test]
fn a_native_build_needs_quarzs_rustc() {
    let dir = fixture("toolchain", &[]);
    let bin = dir.join("stub-bin");
    std::fs::create_dir_all(&bin).unwrap();
    let empty = dir.join("empty-bin");
    std::fs::create_dir_all(&empty).unwrap();
    let script = |name: &str, body: &str| {
        let p = bin.join(name);
        let ask = "[ \"$RUSTUP_AUTO_INSTALL\" = 0 ] || echo \"$0 $*\" >> \"$ASKED\"";
        std::fs::write(&p, format!("#!/bin/sh\n{ask}\n{body}\n")).unwrap();
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&p, std::fs::Permissions::from_mode(0o755)).unwrap();
        p
    };
    let rustc = script(
        "rustc",
        "printf 'rustc 1.0.0 (deadbeef0 2015-05-15)\\nbinary: rustc\\ncommit-hash: deadbeef00\\nrelease: 1.0.0\\n'",
    );
    let empty_path = empty.display().to_string();
    let bin_path = bin.display().to_string();
    // (What was asked in a way that lets rustup install a toolchain, #2323.)
    let asked = dir.join("asked");
    let asked_path = asked.display().to_string();
    let missing = dir.join("no-such-program").display().to_string();
    // No cargo, no rustc, no rustup.
    let (ok, _, err) = quarz(
        &dir,
        &["run"],
        &[
            ("PATH", &empty_path),
            ("CARGO", &missing),
            ("RUSTC", &missing),
        ],
    );
    assert!(!ok);
    assert!(
        err.contains("quarz: cog `demo` brings native code, built with cargo, but no `cargo` was found: install Rust "),
        "{err}"
    );
    // Another rustc, no rustup.
    let (ok, _, err) = quarz(
        &dir,
        &["run"],
        &[
            ("PATH", &bin_path),
            ("ASKED", &asked_path),
            ("CARGO", &missing),
            ("RUSTC", rustc.to_str().unwrap()),
        ],
    );
    assert!(!ok);
    assert!(
        err.contains("brings native code, which must be built by rustc ")
            && err.contains(", the version this quarz was built with, but `")
            && err.contains("` is rustc 1.0.0 (deadbeef0 2015-05-15): put rustc ")
            && err.contains(" and its cargo first on PATH, or install rustup"),
        "{err}"
    );
    // A rustc that does not run, and a cargo that does.
    let cargo = script("cargo", "exit 0");
    let (ok, _, err) = quarz(
        &dir,
        &["run"],
        &[
            ("PATH", &empty_path),
            ("ASKED", &asked_path),
            ("CARGO", &cargo.display().to_string()),
            ("RUSTC", &missing),
        ],
    );
    assert!(!ok);
    assert!(err.contains("` does not run"), "{err}");
    // The right rustc and a cargo that fails: cargo's failure, not a word
    // about the rustc.
    let sysroot = Command::new("rustc")
        .args(["--print", "sysroot"])
        .output()
        .unwrap();
    let right = Path::new(String::from_utf8(sysroot.stdout).unwrap().trim()).join("bin/rustc");
    let failing = script("failing-cargo", "echo 'this cargo fails' >&2\nexit 1");
    let (ok, _, err) = quarz(
        &dir,
        &["run"],
        &[
            ("PATH", &empty_path),
            ("ASKED", &asked_path),
            ("CARGO", &failing.display().to_string()),
            ("RUSTC", right.to_str().unwrap()),
        ],
    );
    assert!(!ok);
    assert!(
        err.contains("this cargo fails") && err.contains("`cargo build --release --locked` failed"),
        "{err}"
    );
    // rustup, without that toolchain.
    script(
        "rustup",
        "if [ \"$1\" = --version ]; then echo 'rustup 1.0.0'; exit 0; fi\nexit 1",
    );
    let (ok, _, err) = quarz(
        &dir,
        &["run"],
        &[
            ("PATH", &bin_path),
            ("ASKED", &asked_path),
            ("CARGO", &missing),
            ("RUSTC", rustc.to_str().unwrap()),
        ],
    );
    let asked = std::fs::read_to_string(&asked).unwrap_or_default();
    let _ = std::fs::remove_dir_all(&dir);
    assert!(!ok);
    assert!(
        err.contains(", the version this quarz was built with, but that toolchain is not installed: run `rustup toolchain install "),
        "{err}"
    );
    assert_eq!(asked, "");
}

/// A git repository in `dir` holding `quarz-ext` and `quarz-ext-macros`
/// as this checkout has them, under a root that gives the workspace's
/// `[workspace.package]` (which their manifests inherit), tagged `v1`:
/// what a cog outside this repository depends on (decided on #677: by
/// git, on this repository).
fn quarz_ext_repo(dir: &Path) -> PathBuf {
    let repo = dir.join("quarz-ext-repo");
    let crates = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    copy_dir(&crates.join("quarz-ext"), &repo.join("quarz-ext"));
    copy_dir(
        &crates.join("quarz-ext-macros"),
        &repo.join("quarz-ext-macros"),
    );
    let root = std::fs::read_to_string(crates.join("../Cargo.toml")).unwrap();
    let at = root
        .find("[workspace.package]")
        .expect("the workspace's package table");
    let end = root[at + 1..]
        .find("\n[")
        .map_or(root.len(), |e| at + 1 + e);
    std::fs::write(
        repo.join("Cargo.toml"),
        format!(
            "[workspace]\nmembers = [\"quarz-ext\", \"quarz-ext-macros\"]\nresolver = \"2\"\n\n{}\n",
            &root[at..end]
        ),
    )
    .unwrap();
    git(&repo, &["init", "-q", "-b", "main"]);
    git(&repo, &["add", "-A"]);
    git(&repo, &["commit", "-q", "-m", "quarz-ext"]);
    git(&repo, &["tag", "v1"]);
    repo
}

/// A fetched cog whose package depends on `quarz-ext` by git, as a cog
/// outside this repository does: locked by its commit (`git+file://…#`),
/// so no path package and the cog's build is kept by its key, run and
/// then found kept with no cargo at all; and built into an executable.
#[test]
fn a_cog_on_quarz_ext_by_git_is_kept_by_its_key() {
    let dir = std::env::temp_dir().join(format!("quarz-native-extgit-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let ext = quarz_ext_repo(&dir);
    let cog = dir.join("gext");
    std::fs::create_dir_all(cog.join("src")).unwrap();
    std::fs::create_dir_all(cog.join("native/src")).unwrap();
    std::fs::write(
        cog.join("Cog.toml"),
        "[cog]\nname = \"gext\"\nversion = \"0.1.0\"\n\n[native]\ncrate = \"native\"\n",
    )
    .unwrap();
    std::fs::write(
        cog.join("src/gext.qz"),
        "class Calc\n  native def self.add(a: Int, b: Int) -> Int\nend\n",
    )
    .unwrap();
    std::fs::write(
        cog.join("native/Cargo.toml"),
        format!(
            "[package]\nname = \"gext-native\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[lib]\ncrate-type = [\"cdylib\", \"staticlib\"]\n\n[dependencies]\nquarz-ext = {{ git = \"file://{}\", tag = \"v1\" }}\n\n[workspace]\n",
            ext.display()
        ),
    )
    .unwrap();
    std::fs::write(
        cog.join("native/src/lib.rs"),
        "use quarz_ext::{Call, Result, Value};\n\nfn add<'c>(cx: &Call<'c>, _: Value<'c>, a: &[Value<'c>]) -> Result<Value<'c>> {\n    Ok(cx.int(cx.get_int(a[0])? + cx.get_int(a[1])?))\n}\n\nquarz_ext::module! {\n    cog: \"gext\",\n    \"Gext::Calc.add\" => add,\n}\n",
    )
    .unwrap();
    // (A local fetch: no `--offline`, which forbids it.)
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
    let ok = Command::new(&cargo)
        .args(["generate-lockfile", "--quiet"])
        .current_dir(cog.join("native"))
        .status()
        .unwrap()
        .success();
    assert!(ok, "cargo generate-lockfile");
    let lock = std::fs::read_to_string(cog.join("native/Cargo.lock")).unwrap();
    assert!(lock.contains("source = \"git+file://"), "{lock}");
    commit_tagged(&cog);
    let app = app_on(&dir, "Gext", &cog, "p Gext::Calc.add(40, 2)\n");
    let envs = own_caches(&dir);
    let (ok, out, err) = quarz(&app, &["run"], &as_refs(&envs));
    assert!(ok, "{err}");
    assert_eq!(out, "42\n");
    assert!(
        err.contains("quarz: building the native code of cog gext (app → gext) with cargo"),
        "{err}"
    );
    let missing = dir.join("no-such-program").display().to_string();
    let mut no_cargo = envs.clone();
    no_cargo.push(("CARGO", missing.clone()));
    no_cargo.push(("RUSTC", missing));
    let (ok, out, err) = quarz(&app, &["run"], &as_refs(&no_cargo));
    assert!(ok, "{err}");
    assert_eq!(out, "42\n");
    assert!(!err.contains("building"), "{err}");
    let exe = dir.join("app-bin");
    let (ok, _, err) = quarz(
        &app,
        &["build", "-o", exe.to_str().unwrap()],
        &as_refs(&envs),
    );
    assert!(ok, "{err}");
    let (ok, out, err) = run_exe(&exe);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(ok, "{err}");
    assert_eq!(out, "42\n");
}

/// A fetched cog's native code: its package installed with its tree
/// (and hashed), the lock recording `native = true`, its build kept by its
/// key: a second run builds nothing (no cargo needed), a profile of the
/// user's is a miss; a lock disagreeing with the cog's manifest refused.
#[test]
fn a_fetched_cogs_native_build_is_kept_by_its_key() {
    let dir = std::env::temp_dir().join(format!("quarz-native-fetched-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    raw_cog(&dir.join("raw"), "42", "");
    let app = app_on(&dir, "Raw", &dir.join("raw"), "p Raw::Calc.answer\n");
    let envs = own_caches(&dir);
    let building = "quarz: building the native code of cog raw (app → raw) with cargo";
    let (ok, out, err) = quarz(&app, &["run"], &as_refs(&envs));
    assert!(ok, "{err}");
    assert_eq!(out, "42\n");
    assert!(err.contains(building), "{err}");
    let lock = std::fs::read_to_string(app.join("Cog.lock")).unwrap();
    assert!(lock.contains("native = true"), "{lock}");
    // Kept: no cargo runs (none could).
    let missing = dir.join("no-such-program").display().to_string();
    let mut no_cargo = envs.clone();
    no_cargo.push(("CARGO", missing.clone()));
    no_cargo.push(("RUSTC", missing));
    let (ok, out, err) = quarz(&app, &["run"], &as_refs(&no_cargo));
    assert!(ok, "{err}");
    assert_eq!(out, "42\n");
    assert!(!err.contains("building"), "{err}");
    // A profile of the user's: another key.
    let mut profiled = envs.clone();
    profiled.push(("CARGO_PROFILE_RELEASE_OPT_LEVEL", "1".to_string()));
    let (ok, out, err) = quarz(&app, &["run"], &as_refs(&profiled));
    assert!(ok, "{err}");
    assert_eq!(out, "42\n");
    assert!(err.contains(building), "{err}");
    // A lock that says otherwise.
    std::fs::write(app.join("Cog.lock"), lock.replace("native = true\n", "")).unwrap();
    let (ok, _, err) = quarz(&app, &["run"], &as_refs(&envs));
    let _ = std::fs::remove_dir_all(&dir);
    assert!(!ok);
    assert!(
        err.contains("Cog.lock says `raw` 0.1.0 brings no native code, but its Cog.toml declares `[native]`: run `quarz cog update`"),
        "{err}"
    );
}

/// A fetched cog whose package depends on a path outside its tree: built
/// by cargo on every run, never kept by the cog's key, so that an edit of
/// that dependency is seen.
#[test]
fn a_path_dependency_makes_a_fetched_cog_local() {
    let dir = std::env::temp_dir().join(format!("quarz-native-pathdep-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let helper = dir.join("helper");
    std::fs::create_dir_all(helper.join("src")).unwrap();
    std::fs::write(
        helper.join("Cargo.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    std::fs::write(helper.join("src/lib.rs"), "pub fn value() -> i64 { 7 }\n").unwrap();
    raw_cog(
        &dir.join("raw"),
        "helper::value()",
        &format!("helper = {{ path = {:?} }}\n", helper),
    );
    let app = app_on(&dir, "Raw", &dir.join("raw"), "p Raw::Calc.answer\n");
    let envs = own_caches(&dir);
    let (ok, out, err) = quarz(&app, &["run"], &as_refs(&envs));
    assert!(ok, "{err}");
    assert_eq!(out, "7\n");
    std::fs::write(helper.join("src/lib.rs"), "pub fn value() -> i64 { 8 }\n").unwrap();
    let (ok, out, err) = quarz(&app, &["run"], &as_refs(&envs));
    let _ = std::fs::remove_dir_all(&dir);
    assert!(ok, "{err}");
    assert_eq!(out, "8\n");
    assert!(
        err.contains("quarz: building the native code of cog raw (app → raw) with cargo"),
        "{err}"
    );
}

/// A cargo configuration with an `include` (#1204): a fetched cog is
/// built by cargo on every run, so that an edit of the included file is
/// seen; without the `include` it is kept by its key again.
#[test]
fn a_cargo_configurations_include_makes_a_fetched_cog_local() {
    let dir = std::env::temp_dir().join(format!("quarz-native-include-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    raw_cog(
        &dir.join("raw"),
        "if cfg!(debug_assertions) { 1 } else { 2 }",
        "",
    );
    let app = app_on(&dir, "Raw", &dir.join("raw"), "p Raw::Calc.answer\n");
    let home = dir.join("cargo-home");
    std::fs::create_dir_all(&home).unwrap();
    let assertions = |on: bool| {
        let text = format!("[profile.release]\ndebug-assertions = {on}\n");
        std::fs::write(home.join("extra.toml"), text).unwrap();
    };
    assertions(true);
    std::fs::write(home.join("config.toml"), "include = [\"extra.toml\"]\n").unwrap();
    let mut envs = own_caches(&dir);
    envs.push(("CARGO_HOME", home.display().to_string()));
    let building = "quarz: building the native code of cog raw (app → raw) with cargo";
    let (ok, out, err) = quarz(&app, &["run"], &as_refs(&envs));
    assert!(ok, "{err}");
    assert_eq!(out, "1\n");
    assert!(err.contains(building), "{err}");
    // Nothing changed: cargo runs, and finds its build fresh.
    let (ok, out, err) = quarz(&app, &["run"], &as_refs(&envs));
    assert!(ok, "{err}");
    assert_eq!(out, "1\n");
    assert!(!err.contains("building"), "{err}");
    // The included file changed, and not the one that includes it.
    assertions(false);
    let (ok, out, err) = quarz(&app, &["run"], &as_refs(&envs));
    assert!(ok, "{err}");
    assert_eq!(out, "2\n");
    assert!(err.contains(building), "{err}");
    // No `include`: built once more, then kept (no cargo could run).
    std::fs::write(home.join("config.toml"), "").unwrap();
    let (ok, out, err) = quarz(&app, &["run"], &as_refs(&envs));
    assert!(ok, "{err}");
    assert_eq!(out, "2\n");
    assert!(err.contains(building), "{err}");
    let missing = dir.join("no-such-program").display().to_string();
    envs.push(("CARGO", missing.clone()));
    envs.push(("RUSTC", missing));
    let (ok, out, err) = quarz(&app, &["run"], &as_refs(&envs));
    let _ = std::fs::remove_dir_all(&dir);
    assert!(ok, "{err}");
    assert_eq!(out, "2\n");
    assert!(!err.contains("building"), "{err}");
}

/// What the key covers is not left to cargo when a build is not kept by it:
/// an `[env]` value that the build script reads without declaring it, in a
/// cargo configuration starting with `config`, for a package with the
/// dependencies `deps` (made for the test's directory).
fn an_env_value_is_seen(name: &str, deps: impl Fn(&Path) -> String, config: &str) {
    let dir = std::env::temp_dir().join(format!("quarz-native-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let raw = dir.join("raw");
    raw_cog(&raw, "env!(\"GOT\").parse().unwrap()", &deps(&dir));
    std::fs::write(
        raw.join("native/build.rs"),
        "fn main() {\n    println!(\"cargo:rustc-env=GOT={}\", std::env::var(\"ANSWER\").unwrap());\n}\n",
    )
    .unwrap();
    git(&raw, &["add", "-A"]);
    git(&raw, &["commit", "-q", "-m", "a build script"]);
    git(&raw, &["tag", "-f", "v0.1.0"]);
    let app = app_on(&dir, "Raw", &raw, "p Raw::Calc.answer\n");
    let home = dir.join("cargo-home");
    std::fs::create_dir_all(&home).unwrap();
    std::fs::write(home.join("extra.toml"), "").unwrap();
    let mut envs = own_caches(&dir);
    envs.push(("CARGO_HOME", home.display().to_string()));
    // (The first again at the end: its own build, not the last one's.)
    for answer in ["1", "2", "1"] {
        std::fs::write(
            home.join("config.toml"),
            format!("{config}[env]\nANSWER = \"{answer}\"\n"),
        )
        .unwrap();
        let (ok, out, err) = quarz(&app, &["run"], &as_refs(&envs));
        assert!(ok, "{err}");
        assert_eq!(out, format!("{answer}\n"));
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A package `helper` in `dir`, and the line that depends on it by path.
fn path_dependency(dir: &Path) -> String {
    let helper = dir.join("helper");
    std::fs::create_dir_all(helper.join("src")).unwrap();
    std::fs::write(
        helper.join("Cargo.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    std::fs::write(helper.join("src/lib.rs"), "").unwrap();
    format!("helper = {{ path = {helper:?} }}\n")
}

/// Under an `include` (#1204), in the file that includes.
#[test]
fn an_edit_of_a_configuration_that_includes_is_seen() {
    an_env_value_is_seen("incenv", |_| String::new(), "include = [\"extra.toml\"]\n");
}

/// With a path dependency (#2313).
#[test]
fn an_edit_of_a_configuration_is_seen_with_a_path_dependency() {
    an_env_value_is_seen("pathenv", path_dependency, "");
}

/// A build script that runs cargo itself, in a target directory of its own:
/// the inner cargo does not take the outer one's build directory, whose
/// lock it would wait for without end (#2315). (The script gives it a
/// minute.)
#[test]
fn a_build_script_can_run_cargo() {
    let dir = std::env::temp_dir().join(format!("quarz-native-nested-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let raw = dir.join("raw");
    raw_cog(&raw, "42", "");
    std::fs::write(
        raw.join("native/build.rs"),
        r#"use std::{env, fs, path::Path, process::Command, time::{Duration, Instant}};

fn main() {
    let out = env::var("OUT_DIR").unwrap();
    let inner = Path::new(&out).join("inner");
    fs::create_dir_all(inner.join("src")).unwrap();
    let manifest = "[package]\nname = \"inner\"\nversion = \"0.1.0\"\n\n[workspace]\n";
    fs::write(inner.join("Cargo.toml"), manifest).unwrap();
    fs::write(inner.join("src/lib.rs"), "").unwrap();
    let mut cargo = Command::new(env::var("CARGO").unwrap())
        .args(["build", "--release", "--offline", "--target-dir"])
        .arg(inner.join("target"))
        .current_dir(&inner)
        .spawn()
        .unwrap();
    let start = Instant::now();
    let status = loop {
        if let Some(s) = cargo.try_wait().unwrap() {
            break s;
        }
        if start.elapsed() > Duration::from_secs(60) {
            cargo.kill().unwrap();
            panic!("the inner cargo waits");
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    assert!(status.success());
}
"#,
    )
    .unwrap();
    git(&raw, &["add", "-A"]);
    git(&raw, &["commit", "-q", "-m", "a build script"]);
    git(&raw, &["tag", "-f", "v0.1.0"]);
    let app = app_on(&dir, "Raw", &raw, "p Raw::Calc.answer\n");
    let (ok, out, err) = quarz(&app, &["run"], &as_refs(&own_caches(&dir)));
    let _ = std::fs::remove_dir_all(&dir);
    assert!(ok, "{err}");
    assert_eq!(out, "42\n");
}

/// A cache directory whose path holds braces, which cargo reads as a
/// template in a `build-dir` (#2315).
#[test]
fn a_native_cog_is_built_in_a_cache_whose_path_holds_braces() {
    let dir = std::env::temp_dir().join(format!("quarz-native-braces-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let raw = dir.join("raw");
    raw_cog(&raw, "42", "");
    let app = app_on(&dir, "Raw", &raw, "p Raw::Calc.answer\n");
    let mut envs = own_caches(&dir);
    envs.push((
        "QUARZ_CACHE_DIR",
        dir.join("br{a}ce/cache").display().to_string(),
    ));
    let (ok, out, err) = quarz(&app, &["run"], &as_refs(&envs));
    let _ = std::fs::remove_dir_all(&dir);
    assert!(ok, "{err}");
    assert_eq!(out, "42\n");
}

/// A relative cache directory, or temporary one without the cache, is
/// quarz's, from the directory it runs in (#2316): the build is found
/// there, run and linked, and nothing is written in the cog's tree, which
/// the next command finds as the lock has it.
#[test]
fn a_native_cog_is_built_in_a_relative_directory() {
    let dir = std::env::temp_dir().join(format!("quarz-native-relcache-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let raw = dir.join("raw");
    raw_cog(&raw, "42", "");
    let app = app_on(&dir, "Raw", &raw, "p Raw::Calc.answer\n");
    std::fs::create_dir_all(app.join("reltmp")).unwrap();
    let mut cached = own_caches(&dir);
    cached.push(("QUARZ_CACHE_DIR", "relcache".to_string()));
    let mut uncached = own_caches(&dir);
    uncached.push(("QUARZ_NO_CACHE", "1".to_string()));
    uncached.push(("TMPDIR", "reltmp".to_string()));
    let exe = dir.join("app-bin");
    for envs in [&cached, &uncached] {
        for _ in 0..2 {
            let (ok, out, err) = quarz(&app, &["run"], &as_refs(envs));
            assert!(ok, "{err}");
            assert_eq!(out, "42\n");
        }
        let args = ["build", "-o", exe.to_str().unwrap()];
        let (ok, _, err) = quarz(&app, &args, &as_refs(envs));
        assert!(ok, "{err}");
        let (ok, out, err) = run_exe(&exe);
        assert!(ok, "{err}");
        assert_eq!(out, "42\n");
        std::fs::remove_file(&exe).unwrap();
    }
    assert!(app.join("relcache/native").is_dir());
    let _ = std::fs::remove_dir_all(&dir);
}

/// A configuration's `build.target` naming the host (#2317): cargo puts the
/// library in that target's directory; run and built, and the build kept.
#[test]
fn a_native_cog_is_built_under_a_configured_target() {
    let dir = std::env::temp_dir().join(format!("quarz-native-target-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let raw = dir.join("raw");
    raw_cog(&raw, "42", "");
    let app = app_on(&dir, "Raw", &raw, "p Raw::Calc.answer\n");
    let home = dir.join("cargo-home");
    std::fs::create_dir_all(&home).unwrap();
    std::fs::write(
        home.join("config.toml"),
        format!(
            "[build]\ntarget = \"{}\"\n",
            quarz_cog::native::QUARZ_TARGET
        ),
    )
    .unwrap();
    let mut envs = own_caches(&dir);
    envs.push(("CARGO_HOME", home.display().to_string()));
    let (ok, out, err) = quarz(&app, &["run"], &as_refs(&envs));
    assert!(ok, "{err}");
    assert_eq!(out, "42\n");
    let exe = dir.join("app-bin");
    let (ok, _, err) = quarz(
        &app,
        &["build", "-o", exe.to_str().unwrap()],
        &as_refs(&envs),
    );
    assert!(ok, "{err}");
    assert!(!err.contains("building the native code"), "{err}");
    let (ok, out, err) = run_exe(&exe);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(ok, "{err}");
    assert_eq!(out, "42\n");
}

/// A configuration's `build.target` naming another target only (#2317): an
/// error that says so. (cargo is a script giving the message it gives then:
/// the test's machine need have no other target. It fails when
/// rustup could install something, #2323.)
#[test]
fn a_native_cog_built_for_another_target_is_refused() {
    use std::env::consts::{DLL_PREFIX, DLL_SUFFIX};
    use std::os::unix::fs::PermissionsExt;
    let dir = std::env::temp_dir().join(format!("quarz-native-foreign-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let raw = dir.join("raw");
    raw_cog(&raw, "42", "");
    let app = app_on(&dir, "Raw", &raw, "p Raw::Calc.answer\n");
    let cargo = dir.join("stub-cargo");
    std::fs::write(
        &cargo,
        format!("#!/bin/sh\n[ \"$RUSTUP_AUTO_INSTALL\" = 0 ] || exit 1\nprintf '{{\"reason\":\"compiler-artifact\",\"filenames\":[\"%s/some-other-target/release/{DLL_PREFIX}raw_native{DLL_SUFFIX}\"],\"fresh\":false}}\\n' \"$CARGO_TARGET_DIR\"\n"),
    )
    .unwrap();
    std::fs::set_permissions(&cargo, std::fs::Permissions::from_mode(0o755)).unwrap();
    let mut envs = own_caches(&dir);
    envs.push(("CARGO", cargo.display().to_string()));
    let (ok, _, err) = quarz(&app, &["run"], &as_refs(&envs));
    let _ = std::fs::remove_dir_all(&dir);
    assert!(!ok);
    assert!(
        err.contains(&format!(
            "cargo built its native code for some-other-target, which a cargo configuration's `build.target` names, but quarz runs on {0}: remove that setting, or add \"{0}\" to it",
            quarz_cog::native::QUARZ_TARGET
        )),
        "{err}"
    );
}

/// A package used in place of a dependency by a configuration's `paths`
/// (#2318): cargo builds on every run, so that an edit of it is seen.
#[test]
fn an_edit_under_a_configurations_paths_is_seen() {
    let dir = std::env::temp_dir().join(format!("quarz-native-paths-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let helper = |at: &Path, value: i64| {
        std::fs::create_dir_all(at.join("src")).unwrap();
        std::fs::write(
            at.join("Cargo.toml"),
            "[package]\nname = \"helper\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        )
        .unwrap();
        std::fs::write(
            at.join("src/lib.rs"),
            format!("pub fn value() -> i64 {{ {value} }}\n"),
        )
        .unwrap();
    };
    helper(&dir.join("helper"), 4);
    commit_tagged(&dir.join("helper"));
    let raw = dir.join("raw");
    raw_cog(&raw, "helper::value()", "");
    // (Its lock again, by git now: a local fetch, so no `--offline`.)
    let manifest = raw.join("native/Cargo.toml");
    let text = std::fs::read_to_string(&manifest).unwrap();
    let dependency = format!(
        "[dependencies]\nhelper = {{ git = \"file://{}\", tag = \"v0.1.0\" }}\n",
        dir.join("helper").display()
    );
    std::fs::write(&manifest, text.replace("[dependencies]\n", &dependency)).unwrap();
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
    let ok = Command::new(cargo)
        .args(["generate-lockfile", "--quiet"])
        .current_dir(raw.join("native"))
        .status()
        .unwrap()
        .success();
    assert!(ok, "cargo generate-lockfile");
    git(&raw, &["add", "-A"]);
    git(&raw, &["commit", "-q", "-m", "a git dependency"]);
    git(&raw, &["tag", "-f", "v0.1.0"]);
    let app = app_on(&dir, "Raw", &raw, "p Raw::Calc.answer\n");
    let home = dir.join("cargo-home");
    std::fs::create_dir_all(&home).unwrap();
    std::fs::write(
        home.join("config.toml"),
        format!("paths = [{:?}]\n", dir.join("local")),
    )
    .unwrap();
    let mut envs = own_caches(&dir);
    envs.push(("CARGO_HOME", home.display().to_string()));
    for value in [5, 6] {
        helper(&dir.join("local"), value);
        let (ok, out, err) = quarz(&app, &["run"], &as_refs(&envs));
        assert!(ok, "{err}");
        assert_eq!(out, format!("{value}\n"));
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// Built through rustup, a cog is built by the toolchain's rustc, which was
/// compared, not by the one refused (#2319): `$RUSTC`, or the first `rustc`
/// on `PATH`, where cargo would look; nor by a configuration's. So is it
/// when the rustc is right and the cargo found does not run, as rustup's
/// proxy where a toolchain is missing (#2323); and nothing, the build
/// included, is run in a way that lets rustup install one. (rustup is
/// a script that finds the test's own toolchain, and leaves `PATH` as it
/// is, as rustup does.)
#[test]
fn a_refused_rustc_builds_nothing_through_rustup() {
    use std::os::unix::fs::PermissionsExt;
    let dir = std::env::temp_dir().join(format!("quarz-native-rustup-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let raw = dir.join("raw");
    raw_cog(&raw, "42", "");
    let app = app_on(&dir, "Raw", &raw, "p Raw::Calc.answer\n");
    let bin = dir.join("stub-bin");
    std::fs::create_dir_all(&bin).unwrap();
    let ask = "[ \"$RUSTUP_AUTO_INSTALL\" = 0 ] || echo \"$0 $*\" >> \"$ASKED\"";
    let asked = dir.join("asked");
    let script = |name: &str, body: &str| {
        let p = bin.join(name);
        std::fs::write(&p, format!("#!/bin/sh\n{ask}\n{body}\n")).unwrap();
        std::fs::set_permissions(&p, std::fs::Permissions::from_mode(0o755)).unwrap();
        p.display().to_string()
    };
    let sysroot = Command::new("rustc")
        .args(["--print", "sysroot"])
        .output()
        .unwrap();
    let rustc = Path::new(String::from_utf8(sysroot.stdout).unwrap().trim()).join("bin/rustc");
    assert!(rustc.is_file(), "{}", rustc.display());
    // (Through a script, to see how it is asked.)
    let rustc = script(
        "toolchain-rustc",
        &format!("exec '{}' \"$@\"", rustc.display()),
    );
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
    script(
        "rustup",
        &format!(
            "case \"$1 $3\" in\n'run rustc') shift 3; exec '{rustc}' \"$@\";;\n'run cargo') shift 3; exec '{cargo}' \"$@\";;\n'which '*) echo '{rustc}';;\nesac"
        ),
    );
    // (It says its version, and builds nothing.)
    let refused = script(
        "rustc",
        "[ \"$1\" = -vV ] || exit 1\nprintf 'rustc 1.0.0 (deadbeef0 2015-05-15)\\nbinary: rustc\\ncommit-hash: deadbeef00\\nrelease: 1.0.0\\n'",
    );
    let no_answer = script("cargo", "exit 1");
    let home = dir.join("cargo-home");
    std::fs::create_dir_all(&home).unwrap();
    let path = std::env::var("PATH").unwrap();
    let wrong = format!("[build]\nrustc = {refused:?}\n");
    for (rustc, cargo, config) in [
        (&*refused, &*cargo, ""),
        ("rustc", &cargo, ""),
        ("rustc", &cargo, &wrong),
        (&rustc, &no_answer, ""),
    ] {
        std::fs::write(home.join("config.toml"), config).unwrap();
        let mut envs = own_caches(&dir);
        envs.push(("QUARZ_NO_CACHE", "1".to_string()));
        envs.push(("CARGO_HOME", home.display().to_string()));
        envs.push(("PATH", format!("{}:{path}", bin.display())));
        envs.push(("RUSTC", rustc.to_string()));
        envs.push(("CARGO", cargo.to_string()));
        envs.push(("ASKED", asked.display().to_string()));
        let (ok, out, err) = quarz(&app, &["run"], &as_refs(&envs));
        assert!(ok, "{err}");
        assert_eq!(out, "42\n");
    }
    let asked = std::fs::read_to_string(&asked).unwrap_or_default();
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(asked, "");
}

/// Without the cache, a command that fails leaves nothing in the temporary
/// directory (#2320): not the build that failed, nor another cog's made
/// before it; nor one not loaded yet when a library cannot be; nor when no
/// cargo is found.
#[test]
fn a_failed_command_without_the_cache_leaves_nothing() {
    let dir = std::env::temp_dir().join(format!("quarz-native-failed-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    // (Built and loaded in the order of their names.)
    let (early, good, late) = (dir.join("early"), dir.join("good"), dir.join("late"));
    raw_cog_named(&good, "good", "42", "", "");
    raw_cog_named(&late, "late", "no_such_function()", "", "");
    // (Built, and refused when it is loaded: it has no `init`.)
    raw_cog_named(&early, "early", "42", "", "");
    let source = early.join("native/src/lib.rs");
    let text = std::fs::read_to_string(&source).unwrap();
    std::fs::write(&source, text.replace("qz_cog_init_early", "another_name")).unwrap();
    git(&early, &["commit", "-q", "-a", "-m", "no init"]);
    git(&early, &["tag", "-f", "v0.1.0"]);
    let tmp = dir.join("tmp");
    std::fs::create_dir_all(&tmp).unwrap();
    let mut envs = own_caches(&dir);
    envs.push(("TMPDIR", tmp.display().to_string()));
    envs.push(("QUARZ_NO_CACHE", "1".to_string()));
    let missing = dir.join("no-such-program").display().to_string();
    let mut no_cargo = envs.clone();
    for name in ["CARGO", "RUSTC", "PATH"] {
        no_cargo.push((name, missing.clone()));
    }
    let both = |other: &str, repo: &Path| {
        let _ = std::fs::remove_dir_all(dir.join("app"));
        let main = format!("p Good::Calc.answer\np {other}::Calc.answer\n");
        app_on_all(&dir, &[("Good", &good), (other, repo)], &main)
    };
    let fails = |app: &Path, args: &[&str], envs: &[(&'static str, String)], why: &str| {
        let (ok, _, err) = quarz(app, args, &as_refs(envs));
        assert!(!ok, "{args:?}");
        assert!(err.contains(why), "{err}");
        let left: Vec<_> = std::fs::read_dir(&tmp)
            .unwrap()
            .flatten()
            .map(|e| e.file_name())
            .filter(|n| n.to_string_lossy().starts_with("quarz-native-"))
            .collect();
        assert!(left.is_empty(), "{args:?} left {left:?}");
    };
    let exe = dir.join("app-bin");
    let build = ["build", "-o", exe.to_str().unwrap()];
    let app = both("Early", &early);
    fails(&app, &["run"], &envs, "`early`");
    let app = both("Late", &late);
    fails(&app, &["run"], &envs, "no_such_function");
    fails(&app, &build, &envs, "no_such_function");
    fails(&app, &["run"], &no_cargo, "no `cargo` was found");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A relative `CARGO_HOME` is cargo's, from the directory it runs in, the
/// package's (#2312): an edit of its configuration is another key. And a
/// configuration file that is there but cannot be read (here a directory)
/// is left to cargo to refuse: no kept build is used.
#[test]
fn a_configuration_file_is_read_where_cargo_reads_it() {
    let dir = std::env::temp_dir().join(format!("quarz-native-relhome-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let raw = dir.join("raw");
    raw_cog(&raw, "if cfg!(debug_assertions) { 1 } else { 2 }", "");
    let app = app_on(&dir, "Raw", &raw, "p Raw::Calc.answer\n");
    let mut envs = own_caches(&dir);
    let (ok, _, err) = quarz(&app, &["cog", "vendor"], &as_refs(&envs));
    assert!(ok, "{err}");
    // (From `app/vendor/raw/native`.)
    envs.push(("CARGO_HOME", "../../../../cargo-home".to_string()));
    let config = dir.join("cargo-home/config.toml");
    std::fs::create_dir_all(dir.join("cargo-home")).unwrap();
    for (on, answer) in [(true, "1\n"), (false, "2\n")] {
        std::fs::write(
            &config,
            format!("[profile.release]\ndebug-assertions = {on}\n"),
        )
        .unwrap();
        let (ok, out, err) = quarz(&app, &["run"], &as_refs(&envs));
        assert!(ok, "{err}");
        assert_eq!(out, answer);
    }
    // A build kept without the file, and then the file unreadable.
    std::fs::remove_file(&config).unwrap();
    let (ok, _, err) = quarz(&app, &["run"], &as_refs(&envs));
    assert!(ok, "{err}");
    std::fs::create_dir(&config).unwrap();
    let (ok, out, err) = quarz(&app, &["run"], &as_refs(&envs));
    let _ = std::fs::remove_dir_all(&dir);
    assert!(!ok, "{out}");
    assert!(err.contains("config.toml"), "{err}");
}

/// Every file under `dir` given the time `t`.
fn set_times(dir: &Path, t: std::time::SystemTime) {
    for e in std::fs::read_dir(dir).unwrap() {
        let p = e.unwrap().path();
        if p.is_dir() {
            set_times(&p, t);
        } else {
            let f = std::fs::File::options().write(true).open(&p).unwrap();
            f.set_modified(t).unwrap();
        }
    }
}

/// Two versions of a cog (its package's dependencies `deps`) in `vendor/`
/// in turn, at the same path and the second with times older than the
/// first one's build, under the cargo configuration `config` (made for the
/// test's directory): each runs its own code.
fn vendored_versions_run_their_own(
    name: &str,
    deps: impl Fn(&Path) -> String,
    config: impl Fn(&Path) -> String,
) {
    let dir = std::env::temp_dir().join(format!("quarz-native-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let raw = dir.join("raw");
    raw_cog(&raw, "20", &deps(&dir));
    let source = raw.join("native/src/lib.rs");
    let text = std::fs::read_to_string(&source).unwrap();
    assert!(text.contains("(cx, 20)"), "{text}");
    std::fs::write(&source, text.replace("(cx, 20)", "(cx, 200)")).unwrap();
    git(&raw, &["add", "-A"]);
    git(&raw, &["commit", "-q", "-m", "another answer"]);
    git(&raw, &["tag", "v0.2.0"]);
    let app = app_on(&dir, "Raw", &raw, "p Raw::Calc.answer\n");
    let home = dir.join("cargo-home");
    std::fs::create_dir_all(&home).unwrap();
    std::fs::write(home.join("config.toml"), config(&dir)).unwrap();
    let mut envs = own_caches(&dir);
    envs.push(("CARGO_HOME", home.display().to_string()));
    let old = std::time::SystemTime::now() - std::time::Duration::from_secs(24 * 60 * 60);
    for (tag, answer) in [("v0.1.0", "20\n"), ("v0.2.0", "200\n")] {
        let manifest = app.join("Cog.toml");
        let text = std::fs::read_to_string(&manifest).unwrap();
        std::fs::write(
            &manifest,
            text.replace("v0.1.0\" }", &format!("{tag}\" }}")),
        )
        .unwrap();
        let (ok, _, err) = quarz(&app, &["cog", "vendor"], &as_refs(&envs));
        assert!(ok, "{err}");
        set_times(&app.join("vendor"), old);
        let (ok, out, err) = quarz(&app, &["run"], &as_refs(&envs));
        assert!(ok, "{err}");
        assert_eq!(out, answer);
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// Under an `include` (#1204): cargo builds both, in directories of their
/// own.
#[test]
fn a_vendored_cog_of_another_version_is_built_under_an_include() {
    vendored_versions_run_their_own(
        "incvendor",
        |_| String::new(),
        |dir| {
            let extra = dir.join("cargo-home/extra.toml");
            std::fs::write(extra, "").unwrap();
            "include = [\"extra.toml\"]\n".to_string()
        },
    );
}

/// With a path dependency (#2313), built by cargo as under an `include`.
#[test]
fn a_vendored_cog_of_another_version_is_built_with_a_path_dependency() {
    vendored_versions_run_their_own("pathvendor", path_dependency, |_| String::new());
}

/// Under a `build-dir` of the user's (#2314), which no build uses: cargo's
/// intermediate files of one version are not the other's.
#[test]
fn a_vendored_cog_of_another_version_is_built_under_a_build_dir() {
    vendored_versions_run_their_own(
        "builddir",
        |_| String::new(),
        |dir| format!("[build]\nbuild-dir = {:?}\n", dir.join("shared")),
    );
}

/// A cog's repository without the native package its manifest declares,
/// at the version locked: refused when it is fetched.
#[test]
fn a_fetched_cog_without_its_native_package_is_refused() {
    let dir = std::env::temp_dir().join(format!("quarz-native-nopkg-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let repo = dir.join("raw");
    std::fs::create_dir_all(repo.join("src")).unwrap();
    std::fs::write(
        repo.join("Cog.toml"),
        "[cog]\nname = \"raw\"\nversion = \"0.1.0\"\n\n[native]\ncrate = \"native\"\n",
    )
    .unwrap();
    std::fs::write(repo.join("src/raw.qz"), "class Calc\nend\n").unwrap();
    commit_tagged(&repo);
    let app = app_on(&dir, "Raw", &repo, "p 1\n");
    let envs = own_caches(&dir);
    let (ok, _, err) = quarz(&app, &["run"], &as_refs(&envs));
    let _ = std::fs::remove_dir_all(&dir);
    assert!(!ok);
    assert!(
        err.contains(
            "declares `[native] crate = \"native\"`, but its repository has no `native/` at "
        ),
        "{err}"
    );
}

/// The proof cog: compression on pure-Rust crates, fetched from a git
/// repository, its package installed with its tree; a round trip and a
/// cog's own exception.
#[test]
fn the_zlib_cog_round_trips() {
    let dir = std::env::temp_dir().join(format!("quarz-native-zlib-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let repo = dir.join("zlib");
    copy_dir(&fixture_src("zlib"), &repo);
    std::fs::write(
        repo.join("native/Cargo.toml"),
        package_manifest(
            "zlib-native",
            "miniz_oxide = \"=0.8.9\"\ncrc32fast = \"=1.5.0\"\n",
        ),
    )
    .unwrap();
    commit_tagged(&repo);
    let main = "data = \"hello hello hello hello hello hello\".to_bytes\nz = Zlib::Codec.deflate(data)\np z.size < data.size\np Zlib::Codec.inflate(z) == data\np Zlib::Codec.inflate(Zlib::Codec.deflate(data, level: 0)) == data\np Zlib::Codec.crc32(\"hello\".to_bytes)\nbegin\n  Zlib::Codec.inflate(\"not zlib\".to_bytes)\nrescue Zlib::DataError => e\n  p e.message\nend\n";
    let app = app_on(&dir, "Zlib", &repo, main);
    let envs = own_caches(&dir);
    let want = "true\ntrue\ntrue\n907060870\n\"not in the zlib format\"\n";
    let (ok, out, err) = quarz(&app, &["run"], &as_refs(&envs));
    assert!(ok, "{err}");
    assert_eq!(out, want);
    // Built: the same.
    let exe = dir.join("zlib-bin");
    let (ok, _, err) = quarz(
        &app,
        &["build", "-o", exe.to_str().unwrap()],
        &as_refs(&envs),
    );
    assert!(ok, "{err}");
    let (ok, out, err) = run_exe(&exe);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(ok, "{err}");
    assert_eq!(out, want);
}

/// `exe` run: (status, stdout, stderr).
fn run_exe(exe: &Path) -> (bool, String, String) {
    let out = Command::new(exe)
        .env("QUARZ_THREADS", "1")
        .output()
        .unwrap();
    (
        out.status.success(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

/// `quarz build` links a cog's native code (its archive, built by cargo
/// with the package's dynamic library): the program built prints what
/// `quarz run` prints, every API function, the result test, a panic and
/// a stale handle included. A program calling one native of the cog
/// (the others dropped by `shake`) is checked at start against every
/// declaration, and runs.
#[test]
fn a_built_program_runs_its_cogs_native_code() {
    let dir = fixture("built", &[]);
    let exe = dir.join("demo-bin");
    let (ok, _, err) = quarz(&dir, &["build", "-o", exe.to_str().unwrap()], &[]);
    assert!(ok, "{err}");
    let (ok, want, err) = quarz(&dir, &["run"], &[]);
    assert!(ok, "{err}");
    let (ok, out, err) = run_exe(&exe);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(ok, "{err}");
    assert_eq!(out, want);
    let dir = fixture("built-one", &[("main.qz", "p Demo.add(1, 2)\n")]);
    let exe = dir.join("demo-bin");
    let (ok, _, err) = quarz(&dir, &["build", "-o", exe.to_str().unwrap()], &[]);
    assert!(ok, "{err}");
    let (ok, out, err) = run_exe(&exe);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(ok, "{err}");
    assert_eq!(out, "3\n");
}

/// A built program checks its cogs' native code before it runs, as
/// `quarz run` does: a `native def` the cog's package does not define is
/// an error at start.
#[test]
fn a_built_program_checks_its_cogs_native_code_at_start() {
    let dir = std::env::temp_dir().join(format!("quarz-native-start-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    raw_cog_named(
        &dir.join("raw"),
        "raw",
        "42",
        "",
        "  native def self.other -> Int\n",
    );
    let app = app_on(&dir, "Raw", &dir.join("raw"), "p Raw::Calc.answer\n");
    let envs = own_caches(&dir);
    let exe = dir.join("app-bin");
    let (ok, _, err) = quarz(
        &app,
        &["build", "-o", exe.to_str().unwrap()],
        &as_refs(&envs),
    );
    assert!(ok, "{err}");
    let (ok, out, err) = run_exe(&exe);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(!ok);
    assert_eq!(out, "");
    assert!(
        err.contains("quarz: cog `raw` declares `native def` `Raw::Calc.other`, which its native library does not define"),
        "{err}"
    );
}

/// Two applications with a local cog of one name, on one cache, run
/// alternately: each runs its own native code (#1220). Their sources are
/// older than either's build, so cargo, given one target directory for
/// both, took the other's build for fresh.
#[test]
fn two_local_cogs_of_one_name_each_run_their_own() {
    let cache = std::env::temp_dir().join(format!("quarz-native-samename-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&cache);
    let main = "p Demo.add(1, 2)\n";
    let a = fixture("samename-a", &[("main.qz", main)]);
    let b = fixture("samename-b", &[("main.qz", main)]);
    let lib = b.join("native/src/lib.rs");
    let text = std::fs::read_to_string(&lib).unwrap();
    let sum = "cx.get_int(a[0])? + cx.get_int(a[1])?";
    assert!(text.contains(sum));
    std::fs::write(&lib, text.replace(sum, &format!("{sum} + 100"))).unwrap();
    let an_hour_ago = std::time::SystemTime::now() - std::time::Duration::from_secs(3600);
    for dir in [&a, &b] {
        std::fs::File::options()
            .write(true)
            .open(dir.join("native/src/lib.rs"))
            .unwrap()
            .set_modified(an_hour_ago)
            .unwrap();
    }
    let cache_dir = cache.display().to_string();
    let envs = [("QUARZ_CACHE_DIR", cache_dir.as_str())];
    let mut seen = Vec::new();
    for (dir, want) in [(&a, "3\n"), (&b, "103\n"), (&a, "3\n"), (&b, "103\n")] {
        let (ok, out, err) = quarz(dir, &["run"], &envs);
        assert!(ok, "{err}");
        seen.push((out.clone(), want));
    }
    let _ = std::fs::remove_dir_all(&a);
    let _ = std::fs::remove_dir_all(&b);
    let _ = std::fs::remove_dir_all(&cache);
    for (out, want) in seen {
        assert_eq!(out, want);
    }
}

/// A key's build is a pair, the dynamic library and the archive: a
/// command needs the one it uses. With the archive gone (removed, or
/// kept by an older quarz), `quarz build` builds again, never fails.
#[test]
fn a_kept_build_without_its_archive_is_built_again() {
    let dir = std::env::temp_dir().join(format!("quarz-native-pair-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    raw_cog(&dir.join("raw"), "42", "");
    let app = app_on(&dir, "Raw", &dir.join("raw"), "p Raw::Calc.answer\n");
    let envs = own_caches(&dir);
    let building = "quarz: building the native code of cog raw (app → raw) with cargo";
    let (ok, _, err) = quarz(&app, &["run"], &as_refs(&envs));
    assert!(ok, "{err}");
    assert!(err.contains(building), "{err}");
    let mut removed = 0;
    for shard in std::fs::read_dir(dir.join("cache/native/archive"))
        .unwrap()
        .flatten()
    {
        if let Ok(files) = std::fs::read_dir(shard.path()) {
            for f in files.flatten() {
                if f.path().extension().is_some_and(|e| e == "a") {
                    std::fs::remove_file(f.path()).unwrap();
                    removed += 1;
                }
            }
        }
    }
    assert_eq!(removed, 1);
    let exe = dir.join("app-bin");
    let (ok, _, err) = quarz(
        &app,
        &["build", "-o", exe.to_str().unwrap()],
        &as_refs(&envs),
    );
    assert!(ok, "{err}");
    assert!(err.contains(building), "{err}");
    let (ok, out, err) = run_exe(&exe);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(ok, "{err}");
    assert_eq!(out, "42\n");
}

/// A package `csys-<k>` in `dir` whose build script compiles `c` (C
/// source) with `cc` and archives it with `ar`, and whose `call(x)` calls
/// the C function `shared_c(x)` it must define.
fn c_package(dir: &Path, k: &str, c: &str) -> PathBuf {
    let csys = dir.join(format!("csys-{k}"));
    std::fs::create_dir_all(csys.join("src")).unwrap();
    std::fs::create_dir_all(csys.join("c")).unwrap();
    std::fs::write(
        csys.join("Cargo.toml"),
        format!("[package]\nname = \"csys-{k}\"\nversion = \"0.1.0\"\nedition = \"2021\"\nbuild = \"build.rs\"\n"),
    )
    .unwrap();
    std::fs::write(
        csys.join("build.rs"),
        // (`cc` and `ar` run by hand: no `cc` crate, no registry.)
        "fn main() {\n    let out = std::env::var(\"OUT_DIR\").unwrap();\n    let run = |c: &mut std::process::Command| assert!(c.status().unwrap().success());\n    run(std::process::Command::new(\"cc\").args([\"-c\", \"-fPIC\", \"-O2\", \"c/shared.c\", \"-o\"]).arg(format!(\"{out}/shared.o\")));\n    run(std::process::Command::new(\"ar\").arg(\"crs\").arg(format!(\"{out}/libshared.a\")).arg(format!(\"{out}/shared.o\")));\n    println!(\"cargo:rustc-link-search=native={out}\");\n    println!(\"cargo:rustc-link-lib=static=shared\");\n    println!(\"cargo:rerun-if-changed=c/shared.c\");\n}\n",
    )
    .unwrap();
    std::fs::write(csys.join("c/shared.c"), c).unwrap();
    std::fs::write(
        csys.join("src/lib.rs"),
        "extern \"C\" { fn shared_c(x: i32) -> i32; }\npub fn call(x: i32) -> i64 { i64::from(unsafe { shared_c(x) }) }\n",
    )
    .unwrap();
    csys
}

/// Two cogs whose packages each compile C code defining the same symbol
/// with different code (a library each brings at its own version):
/// `quarz run` loads each library on its own (`dlopen`, local), so each
/// cog runs its own code, in either order. `quarz build`, which would
/// link them into one executable (where the first definition is taken
/// silently), refuses the pair, naming both cogs and the symbol.
#[test]
fn two_cogs_with_the_same_c_symbol_each_run_their_own() {
    let dir = std::env::temp_dir().join(format!("quarz-native-csym-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for (k, factor) in [("a", 10), ("b", 20)] {
        let csys = c_package(
            &dir,
            k,
            &format!("int shared_c(int x) {{ return x * {factor}; }}\n"),
        );
        raw_cog_named(
            &dir.join(format!("raw{k}")),
            &format!("raw{k}"),
            &format!("csys_{k}::call(1)"),
            &format!("csys-{k} = {{ path = {csys:?} }}\n"),
            "",
        );
    }
    let envs = own_caches(&dir);
    for (first, second) in [("a", "b"), ("b", "a")] {
        let r1 = dir.join(format!("raw{first}"));
        let r2 = dir.join(format!("raw{second}"));
        let _ = std::fs::remove_dir_all(dir.join("app"));
        let k1 = format!("Raw{first}");
        let k2 = format!("Raw{second}");
        let app = app_on_all(
            &dir,
            &[(k1.as_str(), r1.as_path()), (k2.as_str(), r2.as_path())],
            &format!("p {k1}::Calc.answer\np {k2}::Calc.answer\n"),
        );
        let (ok, out, err) = quarz(&app, &["run"], &as_refs(&envs));
        assert!(ok, "{err}");
        let want = |k: &str| if k == "a" { "10\n" } else { "20\n" };
        assert_eq!(out, format!("{}{}", want(first), want(second)));
    }
    let exe = dir.join("app-bin");
    let (ok, _, err) = quarz(
        &dir.join("app"),
        &["build", "-o", exe.to_str().unwrap()],
        &as_refs(&envs),
    );
    let _ = std::fs::remove_dir_all(&dir);
    assert!(!ok);
    assert!(
        err.contains("both define the symbol `shared_c`, each with its own code: an executable holds one (each brings its own copy of a library: give them one version, built from the same source)")
            && err.contains("cog `rawa` (app → rawa)")
            && err.contains("cog `rawb` (app → rawb)"),
        "{err}"
    );
    assert!(!exe.exists());
}

/// Two native cogs linked into one program, beside each other: sharing a
/// crate at one version (a path package both name, the same members in
/// both archives, linked once), or each with its own version of a crate
/// (two crates to the linker, their symbols apart): both build, and each
/// cog runs its own code.
#[test]
fn two_native_cogs_are_linked_into_one_program() {
    let dir = std::env::temp_dir().join(format!("quarz-native-two-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    // One crate, one version, in both (a path package both name).
    let same = dir.join("same");
    std::fs::create_dir_all(same.join("src")).unwrap();
    std::fs::write(
        same.join("Cargo.toml"),
        "[package]\nname = \"shared-same\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    std::fs::write(
        same.join("src/lib.rs"),
        "pub fn value(x: i64) -> i64 { x * x }\n",
    )
    .unwrap();
    for (k, x) in [("a", 1), ("b", 3)] {
        raw_cog_named(
            &dir.join(format!("zip{k}")),
            &format!("zip{k}"),
            &format!("shared_same::value({x})"),
            &format!("shared-same = {{ path = {same:?} }}\n"),
            "",
        );
    }
    // One crate, two versions (path packages of one name).
    for (k, v) in [("c", 1), ("d", 2)] {
        let ver = dir.join(format!("ver{v}"));
        std::fs::create_dir_all(ver.join("src")).unwrap();
        std::fs::write(
            ver.join("Cargo.toml"),
            format!(
                "[package]\nname = \"shared-ver\"\nversion = \"0.{v}.0\"\nedition = \"2021\"\n"
            ),
        )
        .unwrap();
        std::fs::write(
            ver.join("src/lib.rs"),
            format!("pub fn value() -> i64 {{ {} }}\n", v * 100),
        )
        .unwrap();
        raw_cog_named(
            &dir.join(format!("ver{k}")),
            &format!("ver{k}"),
            "shared_ver::value()",
            &format!("shared-ver = {{ path = {ver:?} }}\n"),
            "",
        );
    }
    let repos: Vec<(String, PathBuf)> = ["Zipa", "Zipb", "Verc", "Verd"]
        .iter()
        .map(|k| (k.to_string(), dir.join(k.to_lowercase())))
        .collect();
    let deps: Vec<(&str, &Path)> = repos
        .iter()
        .map(|(k, p)| (k.as_str(), p.as_path()))
        .collect();
    let app = app_on_all(
        &dir,
        &deps,
        "p Zipa::Calc.answer\np Zipb::Calc.answer\np Verc::Calc.answer\np Verd::Calc.answer\n",
    );
    let envs = own_caches(&dir);
    let want = "1\n9\n100\n200\n";
    let (ok, out, err) = quarz(&app, &["run"], &as_refs(&envs));
    assert!(ok, "{err}");
    assert_eq!(out, want);
    let exe = dir.join("app-bin");
    let (ok, _, err) = quarz(
        &app,
        &["build", "-o", exe.to_str().unwrap()],
        &as_refs(&envs),
    );
    assert!(ok, "{err}");
    let (ok, out, err) = run_exe(&exe);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(ok, "{err}");
    assert_eq!(out, want);
}

/// `quarz build` of a cog whose C code defines `mi_version`, a strong
/// symbol of quarz's runtime (mimalloc's), with code of its own: the
/// linker would take the runtime's, silently, so the build is refused,
/// naming the cog and the symbol. A weak definition of it is the C way
/// of offering a default that another overrides: allowed.
#[test]
fn a_cog_defining_a_runtime_symbol_is_refused_by_quarz_build() {
    let dir = std::env::temp_dir().join(format!("quarz-native-clash-{}", std::process::id()));
    for (k, def, refused) in [
        ("strong", "int mi_version(void) { return 1; }\n", true),
        (
            "weak",
            "__attribute__((weak)) int mi_version(void) { return 1; }\n",
            false,
        ),
    ] {
        let _ = std::fs::remove_dir_all(&dir);
        let csys = c_package(
            &dir,
            k,
            &format!("{def}int shared_c(int x) {{ return x + mi_version(); }}\n"),
        );
        raw_cog_named(
            &dir.join("raw"),
            "raw",
            &format!("csys_{k}::call(1)"),
            &format!("csys-{k} = {{ path = {csys:?} }}\n"),
            "",
        );
        let app = app_on(&dir, "Raw", &dir.join("raw"), "p Raw::Calc.answer\n");
        let envs = own_caches(&dir);
        let exe = dir.join("app-bin");
        let (ok, _, err) = quarz(
            &app,
            &["build", "-o", exe.to_str().unwrap()],
            &as_refs(&envs),
        );
        if refused {
            assert!(!ok, "{k}");
            assert!(
                err.contains("quarz: cog `raw` (app → raw) defines the symbol `mi_version`, which quarz's runtime also defines, with other code: an executable holds one, and the cog would run the runtime's"),
                "{k}: {err}"
            );
            assert!(!exe.exists());
        } else {
            assert!(ok, "{k}: {err}");
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A cog whose crates set a `#[global_allocator]`: refused by `quarz
/// build` with its own error (quarz's runtime has its allocator).
#[test]
fn a_cog_setting_a_global_allocator_is_refused_by_quarz_build() {
    let dir = std::env::temp_dir().join(format!("quarz-native-galloc-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let galloc = dir.join("galloc");
    std::fs::create_dir_all(galloc.join("src")).unwrap();
    std::fs::write(
        galloc.join("Cargo.toml"),
        "[package]\nname = \"galloc\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    std::fs::write(
        galloc.join("src/lib.rs"),
        "use std::alloc::{GlobalAlloc, Layout, System};\npub struct A;\nunsafe impl GlobalAlloc for A {\n    unsafe fn alloc(&self, l: Layout) -> *mut u8 { System.alloc(l) }\n    unsafe fn dealloc(&self, p: *mut u8, l: Layout) { System.dealloc(p, l) }\n}\n#[global_allocator]\nstatic G: A = A;\npub fn value() -> i64 { 5 }\n",
    )
    .unwrap();
    raw_cog(
        &dir.join("raw"),
        "galloc::value()",
        &format!("galloc = {{ path = {galloc:?} }}\n"),
    );
    let app = app_on(&dir, "Raw", &dir.join("raw"), "p Raw::Calc.answer\n");
    let envs = own_caches(&dir);
    let exe = dir.join("app-bin");
    let (ok, _, err) = quarz(
        &app,
        &["build", "-o", exe.to_str().unwrap()],
        &as_refs(&envs),
    );
    let _ = std::fs::remove_dir_all(&dir);
    assert!(!ok);
    assert!(
        err.contains("quarz: cog `raw` (app → raw) sets a global allocator (`#[global_allocator]` in its crates), which a built program cannot hold: quarz's runtime has its own"),
        "{err}"
    );
}

/// A program that ends while a task waits inside a block a cog's native
/// called (ABI 1.1): it ends, its output whole, exit 0, interpreted and
/// built, on one worker and on four. The task is not resumed and not
/// unwound (docs/15): never an abort.
#[test]
fn a_program_ends_with_a_task_parked_in_a_natives_block() {
    let main = "ch = Channel[Int].new\nTask.spawn do\n  Demo.twice(1) { |v| ch.receive }\nend\nTask.sleep(10.ms)\np :main_done\n";
    let dir = fixture("parked", &[("main.qz", main)]);
    let exe = dir.join("demo-bin");
    let (ok, _, err) = quarz(&dir, &["build", "-o", exe.to_str().unwrap()], &[]);
    assert!(ok, "{err}");
    for threads in ["1", "4"] {
        let (ok, out, err) = quarz(&dir, &["run"], &[("QUARZ_THREADS", threads)]);
        assert!(ok, "run, {threads} workers: {err}");
        assert_eq!(out, ":main_done\n");
        let built = Command::new(&exe)
            .env("QUARZ_THREADS", threads)
            .output()
            .unwrap();
        assert!(
            built.status.success(),
            "built, {threads} workers: {:?}",
            built.status
        );
        assert_eq!(String::from_utf8_lossy(&built.stdout), ":main_done\n");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A cog's native classes are checked against its library's list when
/// the library is loaded, both ways, and their shareability with them.
#[test]
fn a_cogs_native_classes_are_checked_against_its_library() {
    let demo = std::fs::read_to_string(fixture_src("demo").join("src/demo.qz")).unwrap();
    let bomb = "native class Bomb\n  native def self.open -> Bomb\nend\n";
    assert!(demo.contains(bomb));
    for (name, text, want) in [
        (
            "unlisted",
            format!("{demo}\nnative class Extra\nend\n"),
            "cog `demo` declares `native class Extra`, which its native library does not list",
        ),
        (
            "undeclared",
            demo.replace(bomb, &bomb.replace("native class", "class")),
            "cog `demo`'s native library lists the class `Bomb`, which the cog does not declare `native class`",
        ),
        (
            "shareable",
            demo.replace("native class Counter\n", "native class Counter\n  include Shareable\n"),
            "cog `demo` declares `Counter` Shareable, but its native library does not mark it shareable (its data must be `Send + Sync`)",
        ),
        (
            "unshareable",
            demo.replace("native class Pool\n  include Shareable\n", "native class Pool\n"),
            "cog `demo`'s native library marks `Pool` shareable, but the cog does not declare it `Shareable`",
        ),
    ] {
        assert_ne!(text, demo, "{name}");
        let dir = fixture(
            &format!("classes-{name}"),
            &[("demo.qz", &text), ("main.qz", "p 1\n")],
        );
        let (ok, out, err) = quarz(&dir, &["run"], &[]);
        let _ = std::fs::remove_dir_all(&dir);
        assert!(!ok, "{name}: {out}");
        assert!(err.contains(want), "{name}: {err}");
    }
}

/// `module!` ties each Rust type to one class: a type listed for two is
/// refused when the cog's native code is compiled (two implementations of
/// `NativeClass`), never a run-time confusion of the two classes. Nor
/// can a cog implement `NativeClass` itself without `unsafe`: an index of
/// another type's class would have that class's drop drop it.
#[test]
fn a_rust_type_listed_for_two_native_classes_does_not_compile() {
    let listed = "\"Pool\" => Pool: shareable,";
    let evil = "\nstruct Evil;\nimpl quarz_ext::NativeClass for Evil {\n    const INDEX: u32 = 0;\n    const NAME: &'static str = \"Counter\";\n}\n";
    for (name, edit, wants) in [
        (
            "two-classes",
            Box::new(|t: &str| t.replace(listed, "\"Pool\" => Counter,"))
                as Box<dyn Fn(&str) -> String>,
            [
                "conflicting implementations of trait `NativeClass`",
                "conflicting implementations of trait `quarz_ext::NativeClass`",
            ],
        ),
        (
            "safe-impl",
            Box::new(move |t: &str| format!("{t}{evil}")),
            [
                "the trait `NativeClass` requires an `unsafe impl` declaration",
                "the trait `quarz_ext::NativeClass` requires an `unsafe impl` declaration",
            ],
        ),
    ] {
        let dir = fixture(name, &[("main.qz", "p 1\n")]);
        let lib = dir.join("native/src/lib.rs");
        let text = std::fs::read_to_string(&lib).unwrap();
        assert!(text.contains(listed));
        std::fs::write(&lib, edit(&text)).unwrap();
        let (ok, out, err) = quarz(&dir, &["run"], &[]);
        let _ = std::fs::remove_dir_all(&dir);
        assert!(!ok, "{name}: {out}");
        assert!(wants.iter().any(|w| err.contains(w)), "{name}: {err}");
    }
}

/// A `static` statement does not give a native class what its
/// declaration may not have (docs/15): a macro of another cog, applied in
/// its body, adding a field, an `initialize` or a `deinitialize`.
#[test]
fn a_static_statement_does_not_give_a_native_class_fields() {
    let dir = std::env::temp_dir().join(format!("quarz-native-macros-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let lib = dir.join("macros");
    std::fs::create_dir_all(lib.join("src")).unwrap();
    std::fs::write(
        lib.join("Cog.toml"),
        "[cog]\nname = \"macros\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    std::fs::write(
        lib.join("src/macros.qz"),
        "module Grow[T <: Object]\n  static def self.add_count -> Void\n    def_field(:count, Int, 0)\n  end\n  static def self.add_init -> Void\n    def_initialize { }\n  end\n  static def self.add_end -> Void\n    def_method(:deinitialize) { }\n  end\nend\n",
    )
    .unwrap();
    commit_tagged(&lib);
    let envs = own_caches(&dir);
    for (call, want) in [
        (
            "add_count",
            "`def_field(:count)`: native class `Gen` has no fields: its state is its native data (docs/15)",
        ),
        (
            "add_init",
            "`def_initialize`: native class `Gen` has none: its objects are made by its cog's native methods (docs/15)",
        ),
        (
            "add_end",
            "`def_method(:deinitialize)`: native class `Gen` has none: its data's end is its cog's drop of it (docs/15)",
        ),
    ] {
        let app = fixture(&format!("macros-{call}"), &[("main.qz", "p 1\n")]);
        let toml = std::fs::read_to_string(app.join("Cog.toml")).unwrap();
        std::fs::write(
            app.join("Cog.toml"),
            format!(
                "{toml}\n[dependencies]\nMacros = {{ git = \"file://{}\", tag = \"v0.1.0\" }}\n",
                lib.display()
            ),
        )
        .unwrap();
        std::fs::write(
            app.join("src/gen.qz"),
            format!("native class Gen\n  include Macros::Grow[Gen]\n  {call}\nend\n"),
        )
        .unwrap();
        let (ok, out, err) = quarz(&app, &["check"], &as_refs(&envs));
        let _ = std::fs::remove_dir_all(&app);
        assert!(!ok, "{call}: {out}");
        assert!(err.contains(want), "{call}: {err}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A library cog's native class made by its `native def self.new`, from
/// the application, interpreted and built: `new` is the class's only
/// maker there, and `shake` keeps the class's methods from it (its
/// declared result, `Self`, is the class).
#[test]
fn another_cogs_native_class_is_made_by_new() {
    let dir = std::env::temp_dir().join(format!("quarz-native-newcog-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let repo = dir.join("boxes");
    std::fs::create_dir_all(repo.join("src")).unwrap();
    std::fs::create_dir_all(repo.join("native/src")).unwrap();
    std::fs::write(
        repo.join("Cog.toml"),
        "[cog]\nname = \"boxes\"\nversion = \"0.1.0\"\n\n[native]\ncrate = \"native\"\n",
    )
    .unwrap();
    std::fs::write(
        repo.join("src/boxes.qz"),
        "native class Box\n  native def self.new(v: Int) -> Self\n  native def get -> Int\nend\n",
    )
    .unwrap();
    std::fs::write(
        repo.join("native/Cargo.toml"),
        package_manifest("boxes-native", ""),
    )
    .unwrap();
    std::fs::write(
        repo.join("native/src/lib.rs"),
        r#"use quarz_ext::{Call, Result, Value};

struct Held(i64);

fn new<'c>(cx: &Call<'c>, _: Value<'c>, a: &[Value<'c>]) -> Result<Value<'c>> {
    cx.object(Held(cx.get_int(a[0])?))
}

fn get<'c>(cx: &Call<'c>, recv: Value<'c>, _: &[Value<'c>]) -> Result<Value<'c>> {
    Ok(cx.int(cx.data::<Held>(recv)?.0))
}

quarz_ext::module! {
    cog: "boxes",
    classes: { "Boxes::Box" => Held },
    "Boxes::Box.new" => new,
    "Boxes::Box#get" => get,
}
"#,
    )
    .unwrap();
    // Its lock, committed: a fetched cog builds with `--locked`.
    let ok = Command::new("cargo")
        .args(["generate-lockfile", "--offline", "--quiet"])
        .current_dir(repo.join("native"))
        .status()
        .unwrap()
        .success();
    assert!(ok, "cargo generate-lockfile");
    commit_tagged(&repo);
    let app = app_on(&dir, "Boxes", &repo, "b = Boxes::Box.new(4)\np b.get, b\n");
    let envs = own_caches(&dir);
    let (ok, out, err) = quarz(&app, &["run"], &as_refs(&envs));
    assert!(ok, "{err}");
    assert_eq!(out, "4\n#<Boxes::Box>\n");
    let exe = dir.join("app-bin");
    let (ok, _, err) = quarz(
        &app,
        &["build", "-o", exe.to_str().unwrap()],
        &as_refs(&envs),
    );
    assert!(ok, "{err}");
    let (ok, out, err) = run_exe(&exe);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(ok, "{err}");
    assert_eq!(out, "4\n#<Boxes::Box>\n");
}

/// A native object cannot cross `Task.blocking` (its data is the cog's,
/// with no copy for the helper's program): `ArgumentError`, as for a
/// `Channel`, even of a shareable class.
#[test]
fn a_native_object_does_not_cross_task_blocking() {
    let main = "pool = Pool.open\nbegin\n  Task.blocking { pool.size }\nrescue ArgumentError => e\n  p e.message\nend\n";
    let dir = fixture("blocking", &[("main.qz", main)]);
    let (ok, out, err) = quarz(&dir, &["run"], &[]);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(ok, "{err}");
    assert!(
        out.contains("Pool") && out.contains("Task.blocking"),
        "{out}"
    );
}

/// What a cog's native returns is tested against its declared result's
/// class on every call, `QUARZ_VERIFY` or not (decided on #677), by the
/// test `QUARZ_VERIFY` runs for the standard natives: a mismatch is a
/// `TypeError` the program can rescue. A singleton method's declared
/// `Self` is tested as its class.
#[test]
fn a_cogs_native_result_is_checked() {
    let main = "begin\n  Demo.wrong\nrescue TypeError => e\n  p e.message\nend\nbegin\n  Crate.make\nrescue TypeError => e\n  p e.message\nend\n";
    let dir = fixture("verify", &[("main.qz", main)]);
    let (ok, out, err) = quarz(&dir, &["run"], &[("QUARZ_VERIFY", "0")]);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(ok, "{err}");
    assert_eq!(
        out,
        "\"native `Demo.wrong` returned a value of class String, but its declared result is Int\"\n\
         \"native `Crate.make` returned a value of class String, but its declared result is Crate\"\n"
    );
}

/// A library cog with native code (`[native]`; `check` builds nothing,
/// so its package is a placeholder), a git repository tagged `v0.1.0` in `dir/natlib`, and an
/// application depending on it in `dir/app` whose main file is `main`.
fn library_and_app(dir: &Path, lib: &str, main: &str) {
    let _ = std::fs::remove_dir_all(dir);
    let natlib = dir.join("natlib");
    std::fs::create_dir_all(natlib.join("src")).unwrap();
    std::fs::write(
        natlib.join("Cog.toml"),
        "[cog]\nname = \"natlib\"\nversion = \"0.1.0\"\n\n[native]\ncrate = \"native\"\n",
    )
    .unwrap();
    std::fs::write(natlib.join("src/natlib.qz"), lib).unwrap();
    // (A package `check` never builds, installed with the tree.)
    std::fs::create_dir_all(natlib.join("native")).unwrap();
    std::fs::write(
        natlib.join("native/Cargo.toml"),
        "[package]\nname = \"natlib-native\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    for args in [
        &["init", "-q", "-b", "main"][..],
        &["add", "-A"],
        &["commit", "-q", "-m", "natlib"],
        &["tag", "v0.1.0"],
    ] {
        let ok = Command::new("git")
            .args(args)
            .current_dir(&natlib)
            .env("GIT_AUTHOR_NAME", "t")
            .env("GIT_AUTHOR_EMAIL", "t@example.com")
            .env("GIT_COMMITTER_NAME", "t")
            .env("GIT_COMMITTER_EMAIL", "t@example.com")
            .status()
            .unwrap()
            .success();
        assert!(ok, "git {args:?}");
    }
    let app = dir.join("app");
    std::fs::create_dir_all(app.join("src")).unwrap();
    std::fs::write(
        app.join("Cog.toml"),
        format!(
            "[cog]\nname = \"app\"\nversion = \"0.1.0\"\n\n[dependencies]\nNatlib = {{ git = \"file://{}\", tag = \"v0.1.0\" }}\n",
            natlib.display()
        ),
    )
    .unwrap();
    std::fs::write(app.join("src/main.qz"), main).unwrap();
}

/// A cog's native never runs at compile time, refused by its kind: also
/// one on `String`, whose natives the compile-time runs take as pure by
/// its class's name, reached through a method of the cog's in Quarz.
#[test]
fn a_cogs_native_is_refused_at_compile_time() {
    let lib = "class Calc\n  native def self.add(a: Int, b: Int) -> Int\n  def self.loud(s: String) -> String = s.shout\nend\n\nextension String\n  native def shout -> String\nend\n";
    for (main, want) in [
        (
            "X = static(Natlib::Calc.add(1, 2))\np X\n",
            "`add` reaches `Natlib::Calc.add`, which cannot run at compile time",
        ),
        (
            "Y = static(Natlib::Calc.loud(\"a\"))\np Y\n",
            "`loud` reaches `String#shout`, which cannot run at compile time",
        ),
    ] {
        let dir = std::env::temp_dir().join(format!("quarz-native-static-{}", std::process::id()));
        library_and_app(&dir, lib, main);
        let cache = dir.join("cache");
        let (ok, _, err) = quarz(
            &dir.join("app"),
            &["check"],
            &[("QUARZ_CACHE", cache.to_str().unwrap())],
        );
        let _ = std::fs::remove_dir_all(&dir);
        assert!(!ok, "{main}");
        assert!(err.contains(want), "{main}: {err}");
    }
}

/// A method of another cog (here the application, native itself: a
/// native and one with a body) named as a cog's natives on the same class
/// is no overload of them: each is
/// bound on its own (`RtMethod::ext`, the cog's index, and its key in
/// that cog's module; a method with a body runs its body), so the two
/// share no entry.
#[test]
fn another_cogs_method_of_a_natives_name_is_its_own() {
    let lib = "class Calc\n  native def self.add(a: Int, b: Int) -> Int\nend\n\nextension String\n  native def shout -> String\n  native def whisper -> String\nend\n";
    let main = "extension String\n  native def shout(times: Int) -> String\n  def whisper(times: Int) -> String = self\nend\n\np \"a\".whisper(2)\n";
    let dir = std::env::temp_dir().join(format!("quarz-native-other-{}", std::process::id()));
    library_and_app(&dir, lib, main);
    let manifest = dir.join("app/Cog.toml");
    let text = std::fs::read_to_string(&manifest).unwrap();
    std::fs::write(&manifest, text + "\n[native]\ncrate = \"native\"\n").unwrap();
    let cache = dir.join("cache");
    let (ok, _, err) = quarz(
        &dir.join("app"),
        &["check"],
        &[("QUARZ_CACHE", cache.to_str().unwrap())],
    );
    let _ = std::fs::remove_dir_all(&dir);
    assert!(ok, "{err}");
}

/// What a cog's `native def` may not declare in ABI 1.0, refused by
/// `quarz check` (which needs no library): a `*rest`, a `**rest`, a
/// default that is not a literal, an overload; and `native def` in a cog
/// whose manifest declares no native code.
#[test]
fn a_cogs_native_def_is_checked() {
    for (decl, want) in [
        (
            "module Bad\n  native def self.f(*xs: Int) -> Int\nend\n",
            "a cog's native method takes no `*rest` or `**rest` (docs/15)",
        ),
        (
            "module Bad\n  native def self.f(**kw: Int) -> Int\nend\n",
            "a cog's native method takes no `*rest` or `**rest` (docs/15)",
        ),
        (
            "module Bad\n  native def self.f(x: Int = 1 + 1) -> Int\nend\n",
            "a cog's native method's default is a literal (nil, true, false, an Int, a Float or a Symbol): `x`'s is not (docs/15)",
        ),
        // A default's type is the parameter's (#2360).
        (
            "module Bad\n  native def self.f(x: String = 3) -> Int\nend\n",
            "default value of type Int for parameter `x` of type String",
        ),
        (
            "class Bad\n  native def f(x: Int = 1.5) -> Int\nend\n",
            "default value of type Float for parameter `x` of type Int",
        ),
        (
            "module Bad\n  native def self.f(*, x: Int = nil) -> Int\nend\n",
            "default value of type Nil for parameter `x` of type Int",
        ),
        (
            "enum Color\n  variant Red\n  variant Green\nend\nmodule Bad\n  native def self.f(x: Color? = :red) -> Int\nend\n",
            "the default of `x`: a native method's default cannot be a variant of `Color`; make the parameter required, or nilable with `nil` as its default",
        ),
        (
            "module Bad\n  native def self.f(x: Int) -> Int\n  native def self.f(x: String) -> Int\nend\n",
            "a cog's native method has no overloads: `Bad.f` is declared twice",
        ),
        // An anonymous block (#1323): only the standard natives read for it
        // (`quarz_ir::KEEPS_NO_BLOCK`) may declare one.
        (
            "module Bad\n  native def self.f(&: (Int) -> Void) -> Void\nend\n",
            "`Bad.f`: a native method cannot take an anonymous block (`&:`), which would promise its callers that the block is not kept after the call; name it (`&blk: ...`)",
        ),
        // A key a listed standard native has is no exception: a cog cannot
        // reopen the class, and an extension's native of the name is an
        // overload of the standard one; a class of the name in the cog's
        // own namespace has another key.
        (
            "extension Array[T]\n  native def each_index(&: (Int) -> Void) -> Void\nend\n",
            "a cog's native method has no overloads: `Array#each_index` is declared twice",
        ),
        (
            "module Bad\n  class Array\n    native def each(&: (Int) -> Void) -> Void\n  end\nend\n",
            "`Bad::Array#each`: a native method cannot take an anonymous block (`&:`)",
        ),
        // Named, it is one the native may keep: a method declared `&:`
        // cannot pass its own on to it, nor implement a `&:` method by it.
        (
            "module Ok\n  native def self.walk(&blk: (Int) -> Void) -> Void\nend\ndef fwd(&: (Int) -> Void) -> Void = Ok.walk(&)\n",
            "the method's block (`&`) cannot be passed to `walk`, which may keep it",
        ),
        (
            "class Box\n  include Enumerable[Int]\n  native def each(&blk: (Int) -> Void) -> Void\nend\n",
            "`each` cannot keep its block (`&blk`): `Enumerable#each`, which it overrides, only yields to it (`&:`), and callers rely on that",
        ),
        (
            "module Ok\n  native def self.walk(&blk: (Int) -> Void) -> Void\nend\nclass Box\n  include Enumerable[Int]\n  def each(&: (Int) -> Void)\n    Ok.walk { |x| yield(x) }\n  end\nend\n",
            "`yield` in a closure that may run later",
        ),
    ] {
        let dir = fixture("decl", &[("bad.qz", decl)]);
        let (ok, _, err) = quarz(&dir, &["check"], &[]);
        let _ = std::fs::remove_dir_all(&dir);
        assert!(!ok, "{decl}");
        assert!(err.contains(want), "{decl}: {err}");
    }
    // Overloads through extensions (#677): one entry per key, whatever
    // the blocks or files of the cog's extensions declare it in; a
    // standard method of the class counts too.
    let twice = "a cog's native method has no overloads: `String#twice` is declared twice";
    for (files, want) in [
        (
            &[("bad.qz", "extension String\n  native def twice(x: Int) -> String\n  native def twice(x: String) -> String\nend\n")][..],
            twice,
        ),
        (
            &[("bad.qz", "extension String\n  native def twice(x: Int) -> String\nend\nextension String\n  native def twice(x: String) -> String\nend\n")],
            twice,
        ),
        (
            &[
                ("bad.qz", "extension String\n  native def twice(x: Int) -> String\nend\n"),
                ("bad2.qz", "extension String\n  native def twice(x: String) -> String\nend\n"),
            ],
            twice,
        ),
        (
            &[("bad.qz", "extension String\n  def twice(x: Int) -> String = self\nend\nextension String\n  native def twice(x: String) -> String\nend\n")],
            twice,
        ),
        (
            &[("bad.qz", "extension String\n  native def upcase(x: Int) -> Int\nend\n")],
            "a cog's native method has no overloads: `String#upcase` is declared twice",
        ),
        // What a native class may not be (docs/15).
        (
            &[("bad.qz", "native class Box\n  @x: Int\nend\n")],
            "native class `Box` declares fields: its state is its native data (docs/15)",
        ),
        (
            &[("bad.qz", "native class Box\n  def initialize\n  end\nend\n")],
            "native class `Box` declares `initialize`: its objects are made by its cog's native methods (docs/15)",
        ),
        (
            &[("bad.qz", "native class Box\n  def deinitialize -> Void\n  end\nend\n")],
            "native class `Box` declares `deinitialize`: its data's end is its cog's drop of it (docs/15)",
        ),
        (
            &[("bad.qz", "class Dupper\n  def self.d(c: Counter) -> Counter = c.dup\nend\n")],
            "cannot dup Counter: a native class's data is its cog's, with no copy of it (docs/15)",
        ),
        (
            &[("bad.qz", "abstract native class Box\nend\n")],
            "a native class cannot be abstract: its cog's native methods make its objects (docs/15)",
        ),
        (
            &[("bad.qz", "native abstract class Box\nend\n")],
            "a native class cannot be abstract: its cog's native methods make its objects (docs/15)",
        ),
        (
            &[("bad.qz", "native class Box[T]\nend\n")],
            "native class `Box` has type parameters",
        ),
        (
            &[("bad.qz", "class Base\nend\nnative class Box < Base\nend\n")],
            "native class `Box` has a superclass: it is a subclass of `Object` only",
        ),
        (
            &[("bad.qz", "class Sub < Counter\nend\n")],
            "`Sub` cannot be a subclass of `Counter`: a native class has no subclasses",
        ),
        (
            &[("bad.qz", "class Maker\n  def self.make -> Bomb = Bomb.new\nend\n")],
            "cannot instantiate `Bomb`: a native class's objects are made by its cog's native methods (it may declare `native def self.new`; docs/15)",
        ),
        (
            &[("bad.qz", "extension Counter\n  def fresh -> Self = Self.new(0)\nend\n")],
            "cannot instantiate `Counter` with `Self.new`: a native class has no `initialize`; call its `new` (`Counter.new`, docs/15)",
        ),
        (
            &[("bad.qz", "class Spawner\n  def self.go(c: Counter) -> Task[Int] = Task.spawn { c.value }\nend\n")],
            "`c` has the non-shareable type Counter and cannot be captured by a `Task.spawn` block",
        ),
        // The standard library's extensions hold keys too.
        (
            &[("bad.qz", "extension Range[T]\n  native def size -> Int\nend\n")],
            "a cog's native method has no overloads: `Range#size` is declared twice",
        ),
        (
            &[("bad.qz", "extension Array[T]\n  native def <=>(other: Int) -> Int\nend\n")],
            "a cog's native method has no overloads: `Array#<=>` is declared twice",
        ),
    ] {
        let dir = fixture("ext", files);
        let (ok, _, err) = quarz(&dir, &["check"], &[]);
        let _ = std::fs::remove_dir_all(&dir);
        assert!(!ok, "{files:?}");
        assert!(err.contains(want), "{files:?}: {err}");
    }
    let dir = fixture("not-native", &[]);
    std::fs::write(
        dir.join("Cog.toml"),
        "[cog]\nname = \"demo\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    let (ok, _, err) = quarz(&dir, &["check"], &[]);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(!ok);
    assert!(
        err.contains("`native def` is for the standard library: a method of a program or a cog is written in Quarz, with a body"),
        "{err}"
    );
    // Accepted: a named block given a literal block, and an `Enumerable`
    // whose `each` yields what a native returns (the form docs/15 gives).
    let dir = fixture(
        "decl-ok",
        &[(
            "ok.qz",
            "module Ok\n  native def self.walk(&blk: (Int) -> Void) -> Void\n  native def self.items -> Array[Int]\nend\ndef use\n  Ok.walk { |x| p x }\nend\nclass Box\n  include Enumerable[Int]\n  def each(&: (Int) -> Void)\n    Ok.items.each { |x| yield(x) }\n  end\nend\n",
        )],
    );
    let (ok, _, err) = quarz(&dir, &["check"], &[]);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(ok, "{err}");
}
