//! Helpers shared by the interpreter tests.

use quarz_syntax::{parse, parse_with_bases, SourceFile};
use quarz_types::load::unit_base;
use quarz_types::PRELUDE_SOURCE;

/// Type-check and run a program, returning the exit code and its standard
/// output. Panics on compile errors.
pub fn run(src: &str, argv: &[&str]) -> (i32, String) {
    let (checked, files) = check(src);
    let argv = argv.iter().map(|s| s.to_string()).collect();
    quarz_cli::run_capturing(checked, &files, argv)
}

/// Type-check and lower a program. Panics on compile errors.
#[allow(dead_code)]
pub fn lower(src: &str) -> quarz_ir::Module {
    let (checked, files) = check(src);
    quarz_cli::lower(&checked, &files)
}

/// `lower`, with R0's recorded witness of module method `module#name`
/// for class `class` dropped from the checker's world first: the witness
/// record's rule 4 then finds none (the extension has no method of the
/// name), so the record, the witness and override rows, and devirt's
/// reading of them all say none, and the run time reaches the abstract
/// method (#630's arm). No program the checker accepts reaches it since
/// the safety net's error stage and R0's recorded witnesses (#632, #557),
/// so its tests make the world so.
#[allow(dead_code)]
pub fn lower_with_no_witness(src: &str, class: &str, module: &str, name: &str) -> quarz_ir::Module {
    let (mut checked, files) = check(src);
    {
        let w = &mut checked.world;
        let cid = w
            .classes
            .iter()
            .position(|c| c.name == class)
            .expect("the class");
        let mid = w
            .methods
            .iter()
            .position(|x| x.name == name && w.classes[x.owner as usize].name == module)
            .expect("the method");
        w.ext_impls
            .retain(|e| !(e.0 as usize == cid && e.1 as usize == mid));
    }
    quarz_cli::lower(&checked, &files)
}

/// `lower`, with every call of method `method` in function `func` made
/// the kind `kind` gives for its name (#1333): `CallKind::Dead`, a call
/// the checker's records show is never reached, or `CallKind::Missing`,
/// one with no method recorded. No accepted program reaches either, so
/// the trap is tested on a program lowered and then changed so. The
/// module is the inliner's output: `func` and `method` are ones it keeps
/// (`<main>`, a native).
#[allow(dead_code)]
pub fn lower_with_unmade_call(
    src: &str,
    func: &str,
    method: &str,
    kind: fn(String) -> quarz_ir::CallKind,
) -> quarz_ir::Module {
    let mut module = lower(src);
    let world = module.world.clone();
    let f = module
        .functions
        .iter_mut()
        .find(|f| f.name == func)
        .expect("the function");
    let mut made = 0;
    for inst in f.blocks.iter_mut().flat_map(|b| b.insts.iter_mut()) {
        if let quarz_ir::Inst::Call { kind: k, .. } = inst {
            if let quarz_ir::CallKind::Method(m) | quarz_ir::CallKind::Function(m) = k {
                if world.methods[*m as usize].name == method {
                    *k = kind(method.to_string());
                    made += 1;
                }
            }
        }
    }
    assert!(made > 0, "a call of `{method}` in {func}");
    module
}

/// Type-check a program, with the sources to lower it from. Panics on
/// compile errors.
fn check(src: &str) -> (quarz_types::Checked, Vec<SourceFile>) {
    let prelude = parse(PRELUDE_SOURCE);
    // The program's spans and node ids must not collide with the prelude's.
    let base = unit_base(0);
    let parsed = parse_with_bases(src, base, base);
    let file = SourceFile::with_base("test", src, base);
    let errors: Vec<String> = parsed
        .diagnostics
        .iter()
        .filter(|d| d.is_error())
        .map(|d| d.render(&file))
        .collect();
    assert!(errors.is_empty(), "parse errors:\n{}", errors.join("\n"));
    let (checked, diags) = quarz_types::check(&prelude.program, &parsed.program);
    let errors: Vec<String> = diags
        .iter()
        .filter(|(_, d)| d.is_error())
        .map(|(_, d)| d.render(&file))
        .collect();
    assert!(errors.is_empty(), "check errors:\n{}", errors.join("\n"));
    let prelude_file = SourceFile::new("<prelude>", PRELUDE_SOURCE);
    (checked.unwrap(), vec![prelude_file, file])
}

/// What the checker recorded for `src` (which must check).
#[allow(dead_code)]
pub fn checked_output(src: &str) -> quarz_types::check::Output {
    check(src).0.output
}

/// Load a file (and what it requires), check and run it.
#[allow(dead_code)]
pub fn run_path(path: &std::path::Path, argv: &[&str]) -> (i32, String) {
    let prelude = parse(PRELUDE_SOURCE);
    let (units, diags) = quarz_types::load(path);
    let errors: Vec<String> = diags
        .iter()
        .filter(|(_, d)| d.is_error())
        .map(|(f, d)| d.render(f))
        .collect();
    assert!(errors.is_empty(), "load errors:\n{}", errors.join("\n"));
    let sources: Vec<SourceFile> = units.iter().map(|u| u.source.clone()).collect();
    let to_check: Vec<quarz_types::Unit> = units.into_iter().map(quarz_types::Unit::from).collect();
    let (checked, diags) = quarz_types::check_units(&prelude.program, &to_check);
    let errors: Vec<String> = diags
        .iter()
        .filter(|(_, d)| d.is_error())
        .map(|(f, d)| {
            d.render_with(&sources[(*f as usize).saturating_sub(1)], &|i| {
                sources.get((i as usize).checked_sub(1)?)
            })
        })
        .collect();
    assert!(errors.is_empty(), "check errors:\n{}", errors.join("\n"));
    let argv = argv.iter().map(|s| s.to_string()).collect();
    let mut files = vec![SourceFile::new("<prelude>", PRELUDE_SOURCE)];
    files.extend(sources);
    quarz_cli::run_capturing(checked.unwrap(), &files, argv)
}

/// Run and assert the output.
#[allow(dead_code)]
pub fn expect(src: &str, expected: &str) {
    let (code, out) = run(src, &[]);
    assert_eq!(code, 0, "exit code for {src:?}, output: {out:?}");
    assert_eq!(out, expected, "output for {src:?}");
}

/// Type-check a program and return its diagnostics (errors and
/// warnings), rendered.
#[allow(dead_code)]
pub fn diagnostics(src: &str) -> Vec<String> {
    let prelude = parse(PRELUDE_SOURCE);
    let base = unit_base(0);
    let parsed = parse_with_bases(src, base, base);
    let file = SourceFile::with_base("test", src, base);
    let mut out: Vec<String> = parsed.diagnostics.iter().map(|d| d.render(&file)).collect();
    let (_, diags) = quarz_types::check(&prelude.program, &parsed.program);
    out.extend(diags.iter().map(|(_, d)| d.render(&file)));
    out
}

/// Run `job` on each of `items` on a pool of up to four threads (a test
/// binary's tests run beside one another), and give what each returned,
/// in order, or every failure, sorted (so their order does not depend on
/// the scheduling). A panic in `job` is a failure, with its message.
#[allow(dead_code)]
pub fn pool<T: Sync>(
    items: &[T],
    job: impl Fn(&T) -> Result<usize, String> + Sync,
) -> Result<Vec<usize>, Vec<String>> {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Mutex;
    let workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .clamp(1, 4);
    let next = AtomicUsize::new(0);
    let results = Mutex::new(vec![0; items.len()]);
    let failures = Mutex::new(Vec::new());
    std::thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::SeqCst);
                let Some(item) = items.get(i) else {
                    break;
                };
                let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| job(item)))
                    .unwrap_or_else(|p| Err(format!("panicked: {}", panic_text(&p))));
                match outcome {
                    Ok(n) => results.lock().unwrap()[i] = n,
                    Err(e) => failures.lock().unwrap().push(e),
                }
            });
        }
    });
    let mut failures = failures.into_inner().unwrap();
    if failures.is_empty() {
        return Ok(results.into_inner().unwrap());
    }
    failures.sort();
    Err(failures)
}

/// A panic's message, as `panic!` and `assert!` give it.
#[allow(dead_code)]
pub fn panic_text(payload: &Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = payload.downcast_ref::<&str>() {
        s.to_string()
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s.clone()
    } else {
        "(not a string)".to_string()
    }
}
