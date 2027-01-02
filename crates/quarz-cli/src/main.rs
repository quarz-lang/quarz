//! The `quarz` command.

use std::process::ExitCode;

mod cog;
mod doc;
mod expand;
mod repl;
mod test;

use quarz_syntax::{parse, tokenize, SourceFile, TokenKind};

const USAGE: &str = "\
usage: quarz <command> [args]
       quarz --version     print the version of quarz

commands:
  tokens FILE    print the tokens of FILE (for debugging the lexer)
  parse FILE     print the syntax tree of FILE (for debugging the parser)
  check [--tree | --expand] [TARGET]
                 type-check TARGET (--expand: print what its `static`
                 statements generated; --tree: print the checked tree as
                 JSON, for formal/'s tests; the format changes without notice)
  ir [TARGET]    print the QIR of TARGET (for debugging the lowering)
  build [TARGET] [-o OUT] [-j N] [--target wasm32-wasip1 [--js]]
                 compile TARGET to a native executable (default: a script
                 without .qz, or the cog's name in its directory), or to a
                 WebAssembly module for WASI (needs wasi-sdk and Binaryen);
                 --js (experimental): a module for OUT.mjs, the JS glue
                 written beside it, to run on Node 25+ or workerd (JSPI)
  run [TARGET] [ARGS...]   type-check and run TARGET (`--` before ARGS
                 when TARGET is left out)
  test [PATHS...] [OPTIONS]
                 run the tests of PATHS (`*_test.qz` files, or directories
                 of them; default: the cog's test/), `--release` compiled;
                 OPTIONS: -n NAME, -v, --list, --order=random, --seed=N,
                 --fail-fast, --parallel[=N], --timeout=D, --junit=PATH,
                 --help (all of them)
  repl           start an interactive session
  cog COMMAND    manage the cogs (packages) of the application here:
    init                      write a Cog.toml (and src/main.qz)
    add URL [--tag vX.Y.Z | --rev COMMIT] [--as KEY] [--subdir DIR] [--dev]
                              add a dependency and resolve
    update                    resolve again and rewrite Cog.lock
    fetch                     fetch and verify what Cog.lock names
    vendor                    copy the locked cogs into vendor/
    tree                      print the dependency graph
    outdated                  show newer version tags of the locked cogs
    verify                    check the fetched cogs against Cog.lock

TARGET is a script (FILE.qz), or an application: a directory with a
Cog.toml, its src/main.qz, or (left out) the one around the current
directory. With an application, --locked fails rather than write
Cog.lock, and --offline fetches nothing.
";

// `quarz` built for wasm runs under WASI hosts, which have no JSPI: its
// runtime switches tasks with Asyncify (a wasm build of the workspace
// with `quarz-vm-jspi` in it would unify quarz-vm's `jspi` feature in).
#[cfg(target_family = "wasm")]
const _: () = assert!(
    matches!(quarz_vm::coro::SWITCH.as_bytes(), b"asyncify"),
    "quarz for wasm needs quarz-vm without `jspi`: build quarz-vm-jspi in a cargo invocation of its own"
);

fn main() -> ExitCode {
    // The interpreter's frames fit the smaller Asyncify buffer (#1727:
    // measured, a quarter of the area and less).
    #[cfg(target_family = "wasm")]
    quarz_vm::coro::set_compact_frames(true);
    let args: Vec<String> = std::env::args().skip(1).collect();
    // `QUARZ_BY_NAME` (#1333's count): a value that says no mode is an
    // error, never "off".
    if let Err(why) = quarz_ir::by_name::check_env() {
        eprintln!("quarz: {why}");
        return ExitCode::from(2);
    }
    // The prelude declared and checked when `quarz` was built (build.rs);
    // `QUARZ_NO_PRELUDE_CACHE=1` checks it from its source instead.
    if std::env::var_os("QUARZ_NO_PRELUDE_CACHE").is_none_or(|v| v == "0") {
        quarz_types::set_prelude_cache(include_bytes!(concat!(env!("OUT_DIR"), "/prelude.bin")));
        quarz_lower::prelude::set_snapshot(include_bytes!(concat!(
            env!("OUT_DIR"),
            "/prelude_rt.bin"
        )));
        let states: &[(&str, &[u8])] = include!(concat!(env!("OUT_DIR"), "/std_states.rs"));
        quarz_types::set_std_cache(states.iter().map(|(k, b)| (k.to_string(), *b)).collect());
        quarz_types::cache::set_build(include_str!(concat!(env!("OUT_DIR"), "/build_id.txt")));
    }
    // A program `quarz run` or `quarz test` runs (or builds and starts)
    // finds the `quarz` running it as `QUARZ`, unless it is set (#877,
    // docs/12 §1): a test that runs `"${QUARZ:-quarz}" check` checks with
    // this binary, not one on `PATH`. (Set before any thread starts.)
    if matches!(args.first().map(String::as_str), Some("run" | "test"))
        && std::env::var_os("QUARZ").is_none()
    {
        if let Ok(exe) = std::env::current_exe() {
            std::env::set_var("QUARZ", exe);
        }
    }
    match args.first().map(String::as_str) {
        Some("tokens") => match args.get(1) {
            Some(path) => tokens(path),
            None => usage(),
        },
        Some("parse") => match args.get(1) {
            Some(path) => parse_file(path),
            None => usage(),
        },
        Some("check") => {
            let mode = match args.get(1).map(String::as_str) {
                Some("--tree") => CheckOutput::Tree,
                Some("--expand") => CheckOutput::Expand,
                _ => CheckOutput::None,
            };
            let skip = 1 + usize::from(mode != CheckOutput::None);
            match Target::parse(&args[skip..]) {
                Ok((target, rest)) if rest.is_empty() => check_file(&target, mode),
                Ok(_) => usage(),
                Err(code) => code,
            }
        }
        Some("ir") => match Target::parse(&args[1..]) {
            Ok((target, rest)) if rest.is_empty() => ir_file(&target),
            Ok(_) => usage(),
            Err(code) => code,
        },
        Some("build") => {
            let mut rest: Vec<String> = args[1..].to_vec();
            let mut out = None;
            if let Some(i) = rest.iter().position(|a| a == "-o") {
                match rest.get(i + 1) {
                    Some(o) => out = Some(std::path::PathBuf::from(o)),
                    None => return usage(),
                }
                rest.drain(i..i + 2);
            }
            // `-j N` or `-jN`: the clang processes at once (#786).
            let mut jobs_arg: Option<String> = None;
            if let Some(i) = rest.iter().position(|a| a.starts_with("-j")) {
                if rest[i] == "-j" {
                    match rest.get(i + 1) {
                        Some(j) => jobs_arg = Some(j.clone()),
                        None => return usage(),
                    }
                    rest.drain(i..i + 2);
                } else {
                    jobs_arg = Some(rest[i][2..].to_string());
                    rest.remove(i);
                }
            }
            // `--target wasm32-wasip1`: a WebAssembly module (#1680).
            let mut platform = quarz_aot::Platform::Host;
            if let Some(i) = rest.iter().position(|a| a == "--target") {
                let Some(name) = rest.get(i + 1) else {
                    return usage();
                };
                match quarz_aot::Platform::parse(name) {
                    Ok(p) => platform = p,
                    Err(e) => {
                        eprintln!("quarz: {e}");
                        return ExitCode::FAILURE;
                    }
                }
                rest.drain(i..i + 2);
            }
            // `--js`: a reactor and its JS glue (#1680, experimental).
            if let Some(i) = rest.iter().position(|a| a == "--js") {
                rest.remove(i);
                match platform.with_js() {
                    Ok(p) => platform = p,
                    Err(e) => {
                        eprintln!("quarz: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            }
            let jobs = match quarz_aot::build_jobs(jobs_arg.as_deref()) {
                Ok(j) => j,
                Err(e) => {
                    eprintln!("quarz: {e}");
                    return ExitCode::FAILURE;
                }
            };
            match Target::parse(&rest) {
                Ok((target, extra)) if extra.is_empty() => {
                    // (The glue imports the module by its name, which
                    // workerd wants ending in `.wasm`.)
                    let out = out.unwrap_or_else(|| match platform.is_reactor() {
                        true => target.default_output().with_extension("wasm"),
                        false => target.default_output(),
                    });
                    build_file(&target, &out, jobs, platform)
                }
                Ok(_) => usage(),
                Err(code) => code,
            }
        }
        Some("repl") => match args.get(1) {
            None => repl::repl(),
            // (Not ignored: a file given would seem loaded, #1982.)
            Some(extra) => {
                eprintln!("quarz: `quarz repl` takes no arguments, but was given `{extra}`");
                ExitCode::from(2)
            }
        },
        Some("run") => match Target::parse(&args[1..]) {
            Ok((target, argv)) => run_file(&target, argv),
            Err(code) => code,
        },
        Some("cog") => cog::command(&args[1..]),
        Some("test") => test::command(&args[1..]),
        Some("doc") => doc::command(&args[1..]),
        Some("--version") => {
            match quarz_cog::GIT_SHA {
                Some(sha) => println!("quarz {} ({})", env!("CARGO_PKG_VERSION"), &sha[..12]),
                None => println!("quarz {}", env!("CARGO_PKG_VERSION")),
            }
            ExitCode::SUCCESS
        }
        Some("-h" | "--help" | "help") => {
            print!("{USAGE}");
            ExitCode::SUCCESS
        }
        _ => usage(),
    }
}

fn usage() -> ExitCode {
    eprint!("{USAGE}");
    ExitCode::from(2)
}

fn read_source(path: &str) -> Result<SourceFile, ExitCode> {
    match std::fs::read_to_string(path) {
        Ok(text) => Ok(SourceFile::new(path, text)),
        Err(err) => {
            eprintln!("quarz: {path}: {err}");
            Err(ExitCode::FAILURE)
        }
    }
}

fn parse_file(path: &str) -> ExitCode {
    let file = match read_source(path) {
        Ok(file) => file,
        Err(code) => return code,
    };
    let parsed = parse(&file.text);
    print!("{}", quarz_syntax::sexp::program_to_sexp(&parsed.program));
    let mut failed = false;
    for diag in &parsed.diagnostics {
        eprint!("{}", diag.render(&file));
        failed |= diag.is_error();
    }
    if failed {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

/// What `run`, `check`, `build` and `ir` work on: a script, or the
/// application of a movement.
enum Target {
    Script(String),
    App {
        root: std::path::PathBuf,
        opts: quarz_cog::Options,
    },
}

impl Target {
    /// The target and the arguments after it: `--locked` and `--offline`
    /// first, then a script, a directory with a Cog.toml or an
    /// application's src/main.qz, or nothing (or `--`) for the application
    /// around the current directory.
    fn parse(args: &[String]) -> Result<(Target, Vec<String>), ExitCode> {
        let mut opts = quarz_cog::Options {
            verbose: true,
            ..Default::default()
        };
        let mut i = 0;
        while let Some(a) = args.get(i) {
            match a.as_str() {
                "--locked" => opts.locked = true,
                "--offline" => opts.offline = true,
                _ => break,
            }
            i += 1;
        }
        let app = |root: std::path::PathBuf, opts| Target::App { root, opts };
        match args.get(i).map(String::as_str) {
            None | Some("--") => {
                let here = std::env::current_dir().unwrap_or_default();
                match quarz_cog::find_root(&here) {
                    Some(root) => Ok((
                        app(root, opts),
                        args.get(i + 1..).unwrap_or_default().to_vec(),
                    )),
                    None => {
                        eprintln!("quarz: no Cog.toml here or above; give a file to run");
                        Err(ExitCode::from(2))
                    }
                }
            }
            Some(path) => {
                let p = std::path::Path::new(path);
                let rest = args[i + 1..].to_vec();
                if p.is_dir() {
                    if p.join(quarz_cog::manifest::MANIFEST).is_file() {
                        let root = std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
                        return Ok((app(root, opts), rest));
                    }
                    eprintln!("quarz: {path} has no Cog.toml");
                    return Err(ExitCode::FAILURE);
                }
                // An application's main file.
                if let Some(root) = std::fs::canonicalize(p).ok().and_then(|f| {
                    Some(f.parent()?.parent()?.to_path_buf()).filter(|r| {
                        r.join(quarz_cog::manifest::MANIFEST).is_file()
                            && r.join("src").join("main.qz") == f
                    })
                }) {
                    return Ok((app(root, opts), rest));
                }
                Ok((Target::Script(path.to_string()), rest))
            }
        }
    }

    fn default_output(&self) -> std::path::PathBuf {
        match self {
            Target::Script(path) => std::path::Path::new(path).with_extension(""),
            Target::App { root, .. } => {
                let name = quarz_cog::manifest::Manifest::read(root)
                    .map(|m| m.cog.name)
                    .unwrap_or_else(|_| "app".to_string());
                root.join(name)
            }
        }
    }
}

/// Whether `quarz check` checks the cog at `root` as a library (a cog
/// without `src/main.qz`).
fn is_library(root: &std::path::Path) -> bool {
    !root.join("src").join("main.qz").is_file()
}

/// The index of a cog checked as a library: after the root of its own
/// that imports it.
const LIBRARY_COG: u32 = 1;

/// Load the target and everything it requires, then type-check. Returns
/// the checked program and the source files by index (0 = the prelude) if
/// there were no errors. With `library`, a cog without `src/main.qz` is
/// checked as a library (as `quarz test` loads it), not refused as an
/// application with nothing to run.
fn load_and_check(
    target: &Target,
    library: bool,
) -> Option<(
    quarz_types::Checked,
    Vec<SourceFile>,
    quarz_lower::Lowerer,
    quarz_cli::Natives,
)> {
    load_and_check_timed(target, library, false)
}

/// `load_and_check`, reporting its stages' times under
/// `QUARZ_BUILD_TIMINGS=1` when `timed` (`quarz build`, #785): reading and
/// parsing, checking (with the cache's hits and misses), and the runtime
/// tables with the witness net (`declare`).
fn load_and_check_timed(
    target: &Target,
    library: bool,
    timed: bool,
) -> Option<(
    quarz_types::Checked,
    Vec<SourceFile>,
    quarz_lower::Lowerer,
    quarz_cli::Natives,
)> {
    let report = |stage: &str, start: std::time::Instant, extra: &[(&str, String)]| {
        if timed {
            quarz_aot::report(stage, start, extra);
        }
    };
    let start = std::time::Instant::now();
    let prelude_file = SourceFile::new("<prelude>", quarz_types::PRELUDE_SOURCE);
    let prelude = quarz_types::parse_prelude();
    let mut failed = false;
    for diag in &prelude.diagnostics {
        eprint!("{}", diag.render(&prelude_file));
        failed |= diag.is_error();
    }
    let mut natives = quarz_cli::Natives::default();
    let (units, cogs, diagnostics) = match target {
        Target::Script(path) => {
            let (units, diagnostics) = quarz_types::load(std::path::Path::new(path));
            (units, Vec::new(), diagnostics)
        }
        Target::App { root, opts } => {
            let movement = match quarz_cog::open(root, opts) {
                Ok(m) => m,
                Err(e) => {
                    eprintln!("quarz: {e}");
                    return None;
                }
            };
            // Not the cogs only dev-dependencies reach (`quarz test`'s).
            let cogs = &movement.cogs[..movement.dev_from];
            natives = quarz_cli::Natives::of(cogs, opts);
            let is_library = library && is_library(root);
            // A library is cog `LIBRARY_COG`, under a root of its own that
            // imports it (and its dependencies, for their keys' sake), as
            // `quarz test` has it.
            let shift = u32::from(is_library);
            let spec = |i: usize, c: &quarz_cog::CogEntry| quarz_types::CogSpec {
                name: c.name.clone(),
                version: c.version.clone(),
                module: (i > 0 || is_library).then(|| c.module.clone()),
                module_name: c.module.clone(),
                src: c.dir.join("src"),
                imports: c
                    .imports
                    .iter()
                    .map(|(k, j)| (k.clone(), *j as u32 + shift))
                    .collect(),
                native: c.native.is_some(),
            };
            let mut specs: Vec<quarz_types::CogSpec> = Vec::new();
            if is_library {
                let lib = &cogs[0];
                // An application that lost its main file passes `check`
                // this way while `run` fails: say why.
                eprintln!("quarz: checked `{}` as a library: no src/main.qz", lib.name);
                let mut imports = vec![(lib.module.clone(), LIBRARY_COG)];
                for (k, j) in &lib.imports {
                    if !imports.iter().any(|(m, _)| m == k) {
                        imports.push((k.clone(), *j as u32 + shift));
                    }
                }
                specs.push(quarz_types::CogSpec {
                    name: format!("{}-check", lib.name),
                    version: lib.version.clone(),
                    module: None,
                    module_name: lib.module.clone(),
                    // No src/: the root has no files.
                    src: std::path::PathBuf::new(),
                    imports,
                    native: false,
                });
            }
            specs.extend(cogs.iter().enumerate().map(|(i, c)| spec(i, c)));
            if is_library {
                quarz_types::load_library(&specs)
            } else {
                quarz_types::load_movement(&specs)
            }
        }
    };
    for (file, diag) in &diagnostics {
        eprint!("{}", diag.render(file));
        failed |= diag.is_error();
    }
    if failed {
        return None;
    }
    report("parse", start, &[]);
    let start = std::time::Instant::now();
    let cache_before = quarz_types::cache::stats();
    let sources: Vec<SourceFile> = units.iter().map(|u| u.source.clone()).collect();
    let to_check: Vec<quarz_types::Unit> = units.into_iter().map(quarz_types::Unit::from).collect();
    let mut files = vec![prelude_file.clone()];
    files.extend(sources.iter().cloned());
    // The class bodies' `static` statements run during the check (docs/14).
    // (A standard-library set made at first use: read back or made, #1097.)
    let mut runner = quarz_cli::std_set::runner_for(&prelude.program, &to_check, files.clone());
    let (checked, mut diagnostics) =
        quarz_types::check_movement_with(&prelude.program, &to_check, &cogs, &mut runner);
    let checked = checked.filter(|c| {
        let errors = quarz_cli::static_run::compile_time_only_calls(c, &files, &mut runner);
        let ok = errors.is_empty();
        diagnostics.extend(errors);
        ok
    });
    let cache_after = quarz_types::cache::stats();
    report(
        "check",
        start,
        &[
            ("cache_hits", (cache_after.0 - cache_before.0).to_string()),
            ("cache_misses", (cache_after.1 - cache_before.1).to_string()),
        ],
    );
    let start = std::time::Instant::now();
    // The runtime's tables and the safety net over their rows, once
    // (`Lowerer::declare`): a refused row refuses the program; the lowering
    // takes the tables.
    let mut lowerer = runner.into_lowerer();
    let checked = checked.filter(|c| {
        let errors = lowerer.declare(&c.world, &c.output, &|d| quarz_cli::own_in_app(&c.world, d));
        let ok = errors.is_empty();
        diagnostics.extend(errors);
        ok
    });
    report("declare", start, &[]);
    for (file_index, diag) in &diagnostics {
        let file_at = |i: u32| {
            if i == 0 {
                Some(&prelude_file)
            } else {
                sources.get(i as usize - 1)
            }
        };
        eprint!(
            "{}",
            diag.render_with(file_at(*file_index).expect("a diagnostic's file"), &file_at)
        );
    }
    checked.map(|c| (c, files, lowerer, natives))
}

fn run_file(target: &Target, argv: Vec<String>) -> ExitCode {
    let Some((checked, files, lowerer, natives)) = load_and_check(target, false) else {
        return ExitCode::FAILURE;
    };
    let code = quarz_cli::run_with(checked, &files, lowerer, argv, &natives);
    ExitCode::from(code.clamp(0, 255) as u8)
}

fn ir_file(target: &Target) -> ExitCode {
    let Some((checked, files, lowerer, _)) = load_and_check(target, false) else {
        return ExitCode::FAILURE;
    };
    let mut module = quarz_cli::lower_with(&checked, &files, lowerer);
    // `QUARZ_IR_SHAKE=1`: what `quarz build` keeps of it (`shake`): the
    // tests that compare two ways of lowering a program (#1097).
    if std::env::var_os("QUARZ_IR_SHAKE").is_some_and(|v| v != "0") {
        quarz_ir::shake::shake(&mut module);
    }
    print!("{}", quarz_ir::dump::dump_module(&module));
    ExitCode::SUCCESS
}

fn build_file(
    target: &Target,
    out: &std::path::Path,
    jobs: usize,
    platform: quarz_aot::Platform,
) -> ExitCode {
    // (`total`, last: the whole build's wall time, against which the
    // stages' sum shows what no stage holds, #785.)
    let start = std::time::Instant::now();
    let Some((checked, files, lowerer, natives)) = load_and_check_timed(target, false, true) else {
        return ExitCode::FAILURE;
    };
    let built = quarz_cli::build_with_jobs(checked, &files, lowerer, out, jobs, &natives, platform);
    quarz_aot::report("total", start, &[]);
    match built {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("quarz: {e}");
            ExitCode::FAILURE
        }
    }
}

/// What `quarz check` prints of a program that checks.
#[derive(Clone, Copy, PartialEq, Eq)]
enum CheckOutput {
    None,
    /// `--tree`: the checked program as JSON, for the Lean model's tests.
    Tree,
    /// `--expand`: what the `static` statements generated (docs/14 §5).
    Expand,
}

/// `quarz check [--tree | --expand]`: the output on standard output.
fn check_file(target: &Target, mode: CheckOutput) -> ExitCode {
    // For the cog's author: its tag and its manifest's version.
    if let Target::App { root, .. } = target {
        if let Some(warning) = quarz_cog::author_version_warning(root) {
            eprintln!("quarz: {warning}");
        }
    }
    match load_and_check(target, true) {
        Some((checked, sources, lowerer, _)) => {
            // (#1576's warning comes from the lowering: a program with a
            // conversion the checker found on a builder that never leaves
            // its local is lowered, as `run` would, to print it here too.)
            // (Only for a site in the program's own files: std and the
            // cogs are kept free of it, and lowering for theirs would make
            // nearly every check lower the whole program.)
            // (#1576's warning: the functions holding a site in the
            // program's own files are lowered to decide it, nothing else;
            // std and the cogs are kept free of it.)
            // (A library's own files are a cog's, `LIBRARY_COG`, #2343.)
            let library = matches!(target, Target::App { root, .. } if is_library(root));
            let own = |file: u32| match checked.world.file_groups.get(&file) {
                Some(quarz_types::UnitGroup::App) => true,
                Some(quarz_types::UnitGroup::Cog(i)) => library && *i == LIBRARY_COG,
                _ => false,
            };
            if checked.output.drain_sites.values().any(|s| own(s.file)) {
                let warnings =
                    quarz_lower::drain_warnings_checked(lowerer, &checked, &sources, &own);
                let module = quarz_ir::Module {
                    warnings,
                    ..Default::default()
                };
                quarz_cli::print_lowering_warnings(&module, &sources);
            }
            match mode {
                CheckOutput::Tree => println!("{}", quarz_cli::tree::tree(&checked)),
                CheckOutput::Expand => print!("{}", expand::expand(&checked.world, &sources)),
                CheckOutput::None => {}
            }
            ExitCode::SUCCESS
        }
        None => ExitCode::FAILURE,
    }
}

fn tokens(path: &str) -> ExitCode {
    let file = match read_source(path) {
        Ok(file) => file,
        Err(code) => return code,
    };
    let lexed = tokenize(&file.text);

    for tok in &lexed.tokens {
        let lc = file.line_col(tok.span.start);
        let space = if tok.space_before { " " } else { "" };
        println!("{:>4}:{:<3} {}{}", lc.line, lc.col, space, tok.kind);
        if matches!(tok.kind, TokenKind::Eof) {
            break;
        }
    }
    if let Some(offset) = lexed.data_offset {
        println!("__END__ data: {} bytes", file.text.len() - offset);
    }

    let mut failed = false;
    for diag in &lexed.diagnostics {
        eprint!("{}", diag.render(&file));
        failed |= diag.is_error();
    }
    if failed {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}
