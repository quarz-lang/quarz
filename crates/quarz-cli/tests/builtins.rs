//! The built-in classes: each fixture under `tests/fixtures/builtins`, and
//! each one directly under `tests/fixtures` with a `.out` file, runs on the
//! VM and must print the contents of its `.out` file.

mod common;

use std::fs;
use std::path::{Path, PathBuf};

fn fixtures() -> Vec<PathBuf> {
    fixtures_in("tests/fixtures/builtins")
}

/// The `.qz` files directly in `dir` (relative to the crate), sorted.
fn fixtures_in(dir: &str) -> Vec<PathBuf> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join(dir);
    let mut paths: Vec<PathBuf> = fs::read_dir(&dir)
        .expect("fixtures directory")
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "qz"))
        .collect();
    paths.sort();
    assert!(!paths.is_empty(), "no fixtures in {}", dir.display());
    paths
}

/// Fixtures run alone, after the others and on the test's own thread:
/// they touch what is shared by the whole process (a signal's handler,
/// the working directory), which a program running beside them on the
/// pool would share, or bound their own time from above (`blocking.qz`'s
/// two sleeps finishing within 0.5 s), which programs beside them would
/// slow. `the_serial_fixtures_are_the_process_wide_ones` keeps the first
/// kind complete.
const SERIAL: &[&str] = &[
    "builtins/blocking.qz",
    "builtins/io.qz",
    "builtins/signal.qz",
];

/// What a fixture writes to touch the whole process (a signal handler or
/// a signal sent, the working directory, the process image), and so must
/// be in `SERIAL`. (`ENV` is a snapshot no program writes.)
const PROCESS_WIDE: &[&str] = &[
    "Signal.",
    "\"kill",
    "Process.kill",
    "Process.exec",
    "Dir.chdir",
];

/// The slowest fixtures (#1799: about 80 s each in a debug build, the
/// others well under one), started first so the pool's tail is short.
const SLOW_FIRST: &[&str] = &[
    "inline_yield_handlers.qz",
    "inline_yield_handler_shapes.qz",
    "builtins/generic_plain_pairs.qz",
    "stack_block.qz",
];

/// A fixture's path under `tests/fixtures`, as the lists above name it.
fn name(path: &Path) -> String {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    path.strip_prefix(&root)
        .unwrap_or(path)
        .to_string_lossy()
        .into_owned()
}

/// `path` run, exiting with `status` and printing its `.out` file.
fn check_fixture(path: &Path, status: i32) -> Result<usize, String> {
    let expected = fs::read_to_string(path.with_extension("out"))
        .map_err(|e| format!("{}: {e}", path.with_extension("out").display()))?;
    let (code, out) = std::panic::catch_unwind(|| common::run_path(path, &[]))
        .map_err(|p| format!("{}: {}", name(path), common::panic_text(&p)))?;
    if code != status {
        return Err(format!("{} exited with {code}:\n{out}", name(path)));
    }
    if out != expected {
        return Err(format!(
            "output of {}:\n--- expected\n{expected}--- got\n{out}",
            name(path)
        ));
    }
    Ok(1)
}

/// Each of `paths` checked: on a pool (#1799), the slowest first, then
/// the `SERIAL` ones one after another; every failure reported together,
/// sorted by the fixture's name.
fn check_fixtures(paths: Vec<PathBuf>, status: impl Fn(&Path) -> i32 + Sync) {
    let (serial, mut pooled): (Vec<PathBuf>, Vec<PathBuf>) = paths
        .into_iter()
        .partition(|p| SERIAL.contains(&name(p).as_str()));
    pooled.sort_by_key(|p| (!SLOW_FIRST.contains(&name(p).as_str()), p.clone()));
    let mut failures = common::pool(&pooled, |p| check_fixture(p, status(p)))
        .err()
        .unwrap_or_default();
    for p in &serial {
        if let Err(e) = check_fixture(p, status(p)) {
            failures.push(e);
        }
    }
    failures.sort();
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn builtins_print_their_expected_output() {
    check_fixtures(fixtures(), |_| 0);
}

/// The fixtures directly under `tests/fixtures` (language behavior outside
/// the built-in classes: `exit`, flows through `rescue`, `raise K`), each
/// with its `.out`, and exiting with 0 (control_flow.qz with 3: it ends
/// with `exit 3`).
#[test]
fn top_level_fixtures_print_their_expected_output() {
    let paths = fixtures_in("tests/fixtures");
    assert!(paths.len() >= 4, "{paths:?}");
    check_fixtures(
        paths,
        |p| if p.ends_with("control_flow.qz") { 3 } else { 0 },
    );
}

/// Every fixture that touches the whole process is in `SERIAL`, and every
/// name in `SERIAL` and `SLOW_FIRST` is a fixture.
#[test]
fn the_serial_fixtures_are_the_process_wide_ones() {
    let all: Vec<PathBuf> = fixtures()
        .into_iter()
        .chain(fixtures_in("tests/fixtures"))
        .collect();
    let names: Vec<String> = all.iter().map(|p| name(p)).collect();
    for n in SERIAL.iter().chain(SLOW_FIRST) {
        assert!(names.iter().any(|m| m == n), "{n} is not a fixture");
    }
    for p in &all {
        let src = fs::read_to_string(p).unwrap();
        let code: String = src
            .lines()
            .filter(|l| !l.trim_start().starts_with('#'))
            .collect::<Vec<_>>()
            .join("\n");
        if let Some(w) = PROCESS_WIDE.iter().find(|w| code.contains(**w)) {
            assert!(
                SERIAL.contains(&name(p).as_str()),
                "{} writes `{w}`, which touches the whole process: add it to SERIAL",
                name(p)
            );
        }
    }
}

/// A program whose objects are released as its top level ends finalizes
/// them itself: none is left queued on the thread for the next program
/// there, which would look its class up in its own, smaller, world.
#[test]
fn the_next_program_on_a_thread_finalizes_nothing_of_the_last() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/builtins");
    let (_, out) = common::run_path(&dir.join("deinitialize_copies.qz"), &[]);
    assert!(out.ends_with("copy\nrelease\n"), "{out}");
    common::expect("p 1", "1\n");
}

/// Nor the cyclic garbage it left uncollected: a later collection on the
/// thread would finalize it by the next program's classes.
#[test]
fn the_next_program_on_a_thread_collects_nothing_of_the_last() {
    let (_, out) = common::run(
        "class Node\n  var @peer: Node? = nil\n  def link(n: Node) -> Void\n    @peer = n\n    nil\n  end\n  \
         def deinitialize -> Void\n    puts \"node\"\n  end\nend\n\
         def pair -> Void\n  a = Node.new\n  b = Node.new\n  a.link(b)\n  b.link(a)\n  nil\nend\n\
         3.times { pair }\nputs \"first\"\n",
        &[],
    );
    assert_eq!(out, "first\n");
    // A class of its own at the same id, which the first program's
    // objects must not be finalized as.
    common::expect(
        "class Other\n  var @peer: Other? = nil\n  def deinitialize -> Void\n    puts \"other\"\n  end\nend\n\
         class Cell\n  var @next: Cell? = nil\nend\n\
         30000.times { Cell.new }\nputs \"second\"\n",
        "second\n",
    );
}

/// A `Task.blocking` helper keeps the interpreter of the program it last
/// ran: another program's image, even one allocated where the first's
/// was, gets one of its own.
#[test]
fn task_blocking_runs_each_programs_own_code() {
    for _ in 0..10 {
        for s in ["A", "B"] {
            common::expect(
                &format!("def a -> String = \"{s}\"\nputs Task.blocking {{ a }}\n"),
                &format!("{s}\n"),
            );
        }
    }
}

/// Many programs run in turn on one thread (as the build tests run the
/// fixtures): each starts the cycle collector afresh, so what earlier
/// programs left live is not walked by its collections, which would make
/// them less frequent (#502): after fixtures that leave live candidates
/// (a fixed few, which touch nothing process-wide: the other tests run
/// fixtures in this process at the same time), a program that makes no
/// candidate leaves none listed.
#[test]
fn the_cycle_collector_starts_afresh_for_each_program_on_a_thread() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/builtins");
    for name in [
        "const_init.qz",
        "collections.qz",
        "case_self.qz",
        "bytes_search.qz",
        "cycles.qz",
    ] {
        let _ = common::run_path(&dir.join(name), &[]);
    }
    let after = quarz_vm::cycles::candidates();
    let (_, out) = common::run("p 1\n", &[]);
    assert_eq!(out, "1\n");
    let left = quarz_vm::cycles::candidates();
    assert_eq!(left, 0, "{after} after the fixtures");
}

/// A native written once (#1035) answers a call that comes with a block
/// or a keyword as its old generic form did, which read only the
/// positional arguments: the generic form hands them to the twin whatever
/// comes with them, and never reaches the twin's "declined" error.
#[test]
fn one_definition_generic_forms_ignore_block_and_keywords() {
    use quarz_vm::interp::{ArgList, Args};
    use quarz_vm::value::Value;
    quarz_vm::Interp::install_interpreter();
    let interp = quarz_vm::Interp::new(common::lower("puts 1\n"), Vec::new());
    let plain = quarz_vm::natives::all().plain.map();
    let s = Value::str("héllo");
    let other = Value::str("abc");
    let arr = Value::array(vec![Value::Int(1), Value::Int(2)]);
    let hash = Value::Hash(quarz_vm::rc::Rc::new(Default::default()));
    let bytes = Value::Bytes(quarz_vm::rc::Rc::from(&b"abc"[..]));
    let cases: Vec<(&str, &Value, Vec<Value>)> = vec![
        ("String#size", &s, vec![]),
        ("String#length", &s, vec![]),
        ("String#bytesize", &s, vec![]),
        ("String#empty?", &s, vec![]),
        ("String#==", &s, vec![other.clone()]),
        ("String#<", &s, vec![other.clone()]),
        ("String#<=", &s, vec![other.clone()]),
        ("String#>", &s, vec![other.clone()]),
        ("String#>=", &s, vec![other.clone()]),
        ("String#include?", &s, vec![Value::str("ll")]),
        ("String#upcase", &s, vec![]),
        ("String#downcase", &s, vec![]),
        ("String#+", &s, vec![other.clone()]),
        ("String#to_s", &s, vec![]),
        ("Array#size", &arr, vec![]),
        ("Array#length", &arr, vec![]),
        ("Array#empty?", &arr, vec![]),
        ("Hash#size", &hash, vec![]),
        ("Hash#length", &hash, vec![]),
        ("Hash#empty?", &hash, vec![]),
        ("Bytes#size", &bytes, vec![]),
        ("Bytes#length", &bytes, vec![]),
        ("Bytes#bytesize", &bytes, vec![]),
        ("Bytes#empty?", &bytes, vec![]),
        ("Bytes#==", &bytes, vec![bytes.clone()]),
        ("Bytes#end_with?", &bytes, vec![bytes.clone()]),
        ("Bytes#include?", &bytes, vec![bytes.clone()]),
    ];
    for (key, recv, args) in cases {
        let f = plain[key];
        let call = |kw: Vec<_>, block: Option<Value>| {
            f(
                &interp,
                recv,
                Args {
                    pos: ArgList::Borrowed(&args),
                    kw,
                    block,
                },
            )
            .unwrap_or_else(|_| panic!("`{key}` raised"))
        };
        let plain_answer = call(Vec::new(), None);
        let with_extras = call(
            vec![(interp.intern("extra"), Value::Int(1))],
            Some(Value::Nil),
        );
        assert_eq!(
            plain_answer, with_extras,
            "`{key}` with a block and a keyword"
        );
    }
}

/// What wiping a `Bytes::Secret` leaves: its one buffer, kept until the
/// last release, holds zeros only for every reference to it, through the
/// copy `Task.blocking` gives its helper thread (`transfer`, the same
/// buffer shared), and for the buffer `Bytes::Secret.join` makes.
/// (These were `std/test/bytes_secret_test.qz`'s checks through
/// `__cleared?`, a method of the standard library's own that programs may
/// not call, #1224. `File.read_secret`'s secret is made by the constructor
/// `Bytes::Secret.of`'s is, `natives::bytes::secret`, so this covers its
/// wipe; it reads in a task, which this test has none of, and what it
/// reads stays tested there.)
#[test]
fn wiping_a_secret_zeroes_its_one_buffer() {
    use quarz_vm::interp::{ArgList, Args};
    use quarz_vm::value::{SecretVal, Value};
    quarz_vm::Interp::install_interpreter();
    let interp = quarz_vm::Interp::new(common::lower("puts 1\n"), Vec::new());
    let plain = quarz_vm::natives::all().plain.map();
    let call = |key: &str, recv: &Value, args: Vec<Value>| -> Value {
        plain[key](
            &interp,
            recv,
            Args {
                pos: ArgList::Borrowed(&args),
                kw: Vec::new(),
                block: None,
            },
        )
        .unwrap_or_else(|_| panic!("`{key}` raised"))
    };
    let cleared = |v: &Value| match v {
        Value::Secret(s) => match &**s {
            SecretVal::Bytes(b) => b.wiped() && b.all_zero(),
            _ => false,
        },
        _ => panic!("not a secret"),
    };
    let of = |bytes: &[u8]| {
        call(
            "Bytes::Secret.of",
            &Value::Nil,
            vec![Value::bytes(bytes.to_vec())],
        )
    };
    // Every reference: one buffer.
    let s = of(b"hunter2");
    let other = s.clone();
    assert!(!cleared(&s));
    call("Bytes::Secret#wipe", &s, Vec::new());
    assert!(cleared(&other));
    // Through `Task.blocking`'s copy: the same buffer.
    let s = of(b"hunter2");
    let copy = quarz_vm::transfer::import(
        &interp,
        quarz_vm::transfer::export(&interp, s.clone()).unwrap_or_else(|_| panic!("exported")),
    );
    call("Bytes::Secret#wipe", &copy, Vec::new());
    assert!(cleared(&s));
    // `join`'s own buffer.
    let key = of(b"wJalr");
    let parts = Value::array(vec![Value::str("AWS4"), key.clone()]);
    let joined = call("Bytes::Secret.join", &Value::Nil, vec![parts]);
    call("Bytes::Secret#wipe", &joined, Vec::new());
    assert!(cleared(&joined));
    assert!(!cleared(&key));
}

/// The by-reference twins not allowed at compile time
/// (`natives::IMPURE_FAST`) decline while a compile-time run's time limit
/// is set, so that the generic native's wrapper refuses them, and answer
/// without one (#1215). Each takes an `Atom` receiver.
#[test]
fn impure_twins_decline_at_compile_time() {
    use quarz_vm::value::Value;
    quarz_vm::Interp::install_interpreter();
    let interp = quarz_vm::Interp::new(common::lower("puts 1\n"), Vec::new());
    let fast = quarz_vm::natives::all().fast.map();
    let atom = Value::Atom(quarz_vm::rc::Rc::new(std::sync::Mutex::new(Value::Int(7))));
    for key in quarz_vm::natives::IMPURE_FAST {
        let twin = fast[key];
        let got = twin(&interp, &atom, &[]);
        assert!(
            matches!(got, Some(Value::Int(7))),
            "{key} without a deadline"
        );
        interp.deadline.set(Some(
            std::time::Instant::now() + std::time::Duration::from_secs(60),
        ));
        assert!(
            twin(&interp, &atom, &[]).is_none(),
            "{key} under a deadline"
        );
        interp.deadline.set(None);
    }
}

/// #1339: overloads of one name served by one native (one `native_key`)
/// are told apart by the native from the values' classes at run time, so
/// for every pair of them some positional parameter's types must be of
/// classes no value is of both (`Int`/`Range`, `String`/`Regexp`). A pair
/// told apart only statically (`String#%(args: Array[Object])` against
/// `%(arg: Object)`) gets a native of its own through
/// `quarz_ir::OVERLOAD_KEYS`; one the native tells apart from what the
/// values hold is listed in `quarz_ir::OVERLOADS_TOLD_BY_VALUES` with its
/// reason. This test fails for one in neither.
#[test]
fn overloads_sharing_a_native_are_told_apart_by_class() {
    use quarz_syntax::ast::ParamKind;
    use quarz_types::Type;
    let prelude = quarz_syntax::parse(quarz_types::PRELUDE_SOURCE).program;
    let all_std: Vec<&str> = quarz_types::STD_MODULES.iter().map(|(n, _)| *n).collect();
    let (state, _) = quarz_types::std_state(&prelude, &all_std);
    let world = &state.world;
    // (A class test tells two types apart when each is a class and
    // neither class is the other's: not `Object`, a module, a parameter
    // or a union, which a value of either class may be.)
    let class_of = |t: &Type| match t {
        Type::Class(c, _) if world.class(*c).kind != quarz_types::ClassKind::Module => Some(*c),
        Type::Tuple(_) => Some(world.builtin.array),
        _ => None,
    };
    let apart = |a: &Type, b: &Type| match (class_of(a), class_of(b)) {
        (Some(x), Some(y)) => {
            x != world.builtin.object
                && y != world.builtin.object
                && !world.class_is_a(x, y)
                && !world.class_is_a(y, x)
        }
        _ => false,
    };
    let positional = |m: &quarz_types::MethodInfo| -> Vec<Type> {
        (m.params.iter())
            .filter(|p| p.kind == ParamKind::Positional)
            .map(|p| p.ty.clone())
            .collect()
    };
    let natives: Vec<&quarz_types::MethodInfo> =
        world.methods.iter().filter(|m| m.is_native).collect();
    let mut confused = Vec::new();
    for (i, a) in natives.iter().enumerate() {
        for b in &natives[i + 1..] {
            if a.owner != b.owner || a.name != b.name || a.native_key(world) != b.native_key(world)
            {
                continue;
            }
            let (pa, pb) = (positional(a), positional(b));
            if pa.len() != pb.len() || pa == pb {
                continue;
            }
            // (A block or a keyword the native sees tells them apart; a
            // native listed as reading the values' contents, too.)
            let keywords = |m: &quarz_types::MethodInfo| -> Vec<String> {
                let mut ks: Vec<String> = (m.params.iter())
                    .filter(|p| p.kind == ParamKind::KeywordOnly && p.default.is_none())
                    .map(|p| p.name.clone())
                    .collect();
                ks.sort();
                ks
            };
            if a.block.is_some() != b.block.is_some()
                || keywords(a) != keywords(b)
                || quarz_ir::OVERLOADS_TOLD_BY_VALUES.contains(&a.native_key(world).as_str())
            {
                continue;
            }
            if !pa.iter().zip(&pb).any(|(x, y)| apart(x, y)) {
                confused.push(format!(
                    "{} ({}) / ({})",
                    a.native_key(world),
                    pa.iter()
                        .map(|t| world.type_name(t))
                        .collect::<Vec<_>>()
                        .join(", "),
                    pb.iter()
                        .map(|t| world.type_name(t))
                        .collect::<Vec<_>>()
                        .join(", ")
                ));
            }
        }
    }
    confused.sort();
    confused.dedup();
    assert!(
        confused.is_empty(),
        "overloads served by one native that no run-time class test tells apart: give one a native of its own in `quarz_ir::OVERLOAD_KEYS` (#1339): {confused:#?}"
    );
}

/// #1299: the checker trusts a native declared with an anonymous block
/// (`&:`) not to keep it (`MethodInfo::may_keep_block`). Every such
/// native of the prelude and the standard library, as the checker
/// declares them (overrides, extensions and every modifier included),
/// was read for it and is listed in `quarz_ir::KEEPS_NO_BLOCK`; every
/// key listed there is such a native, registered; and
/// `BLOCK_ONLY_DURING_CALL` is a subset. (Since #1323 the declarer also
/// refuses `&:` on an unlisted native, so every program fails first on
/// the prelude or the module; this test is the one that lists them all.)
#[test]
fn every_native_declared_with_an_anonymous_block_was_read_for_it() {
    let prelude = quarz_syntax::parse(quarz_types::PRELUDE_SOURCE).program;
    let all_std: Vec<&str> = quarz_types::STD_MODULES.iter().map(|(n, _)| *n).collect();
    let (state, _) = quarz_types::std_state(&prelude, &all_std);
    let world = &state.world;
    let mut declared: Vec<String> = world
        .methods
        .iter()
        .filter(|m| m.is_native && m.block.as_ref().is_some_and(|(n, _)| n == "&"))
        .map(|m| m.native_key(world))
        .collect();
    declared.sort();
    declared.dedup();
    let unread: Vec<&String> = declared
        .iter()
        .filter(|k| !quarz_ir::KEEPS_NO_BLOCK.contains(&k.as_str()))
        .collect();
    assert!(
        unread.is_empty(),
        "a native declared with an anonymous block (`&:`) is trusted to keep no reference to it: read its code for every road (a store, a task, a lazy value, an error, what it hands the block to) and list it in `quarz_ir::KEEPS_NO_BLOCK`, or name its block (`&blk`) if it keeps it: {unread:?}"
    );
    let registered: Vec<&str> = quarz_vm::natives::symbols()
        .iter()
        .flat_map(|m| m.keys().copied())
        .collect();
    for k in quarz_ir::KEEPS_NO_BLOCK {
        assert!(registered.contains(k), "{k} in KEEPS_NO_BLOCK is no native");
        assert!(
            declared.iter().any(|d| d == k),
            "{k} in KEEPS_NO_BLOCK is not declared with an anonymous block"
        );
    }
    for k in quarz_ir::BLOCK_ONLY_DURING_CALL {
        assert!(
            quarz_ir::KEEPS_NO_BLOCK.contains(k),
            "{k} is in BLOCK_ONLY_DURING_CALL but not in KEEPS_NO_BLOCK"
        );
    }
}

/// Each native of `quarz_ir::live::NE_NEGATES_EQ` answers `Value::eq`'s
/// answer for a receiver of its class, and `Object#!=` (`obj_ne`) there is
/// its negation (#795): what lets the lowering rewrite `x != y` into that
/// `==` and a `Not`. Over both forms of a string (inline and counted),
/// byte strings (the same one and an equal one), and other-typed
/// arguments and nil.
#[test]
fn ne_negates_eq() {
    use quarz_vm::interp::{ArgList, Args};
    use quarz_vm::value::Value;
    quarz_vm::Interp::install_interpreter();
    let interp = quarz_vm::Interp::new(common::lower("puts 1\n"), Vec::new());
    let plain = quarz_vm::natives::all().plain.map();
    let obj_ne = plain["Object#!="];
    let long = "a string longer than fourteen bytes";
    let bytes = |s: &str| Value::Bytes(quarz_vm::rc::Rc::from(s.as_bytes()));
    let same_bytes = bytes("abc");
    let strings = vec![
        Value::str(""),
        Value::str("abc"),
        Value::str("abd"),
        Value::str("é"),
        Value::str(long),
        Value::Str(quarz_vm::rc::Rc::from("abc")),
        Value::Str(quarz_vm::rc::Rc::from(long)),
    ];
    let others = vec![Value::Int(1), Value::Nil, Value::Bool(true), bytes("abc")];
    let byte_strings = vec![same_bytes.clone(), bytes("abc"), bytes("abd"), bytes("")];
    let byte_others = vec![Value::str("abc"), Value::Int(1), Value::Nil];
    for key in quarz_ir::live::NE_NEGATES_EQ {
        let (recvs, args): (&[Value], Vec<Value>) = match key {
            "String#==" => (&strings, strings.iter().chain(&others).cloned().collect()),
            "Bytes#==" => (
                &byte_strings,
                byte_strings.iter().chain(&byte_others).cloned().collect(),
            ),
            _ => panic!("`{key}` is listed but not covered by this test"),
        };
        let eq = plain[key];
        for r in recvs {
            for a in &args {
                let call = |f: quarz_vm::interp::NativeFn| {
                    let pos = [a.clone()];
                    f(
                        &interp,
                        r,
                        Args {
                            pos: ArgList::Borrowed(&pos),
                            kw: Vec::new(),
                            block: None,
                        },
                    )
                    .unwrap_or_else(|_| panic!("`{key}` raised"))
                };
                let native = call(eq);
                assert_eq!(
                    native,
                    Value::Bool(r == a),
                    "`{key}` against `Value::eq`: {r:?}, {a:?}"
                );
                assert_eq!(
                    call(obj_ne),
                    Value::Bool(r != a),
                    "`Object#!=`: {r:?}, {a:?}"
                );
            }
        }
    }
}

/// `JSON.generate` and `quarz_ir::JSON_STD_CLASSES` agree (#1333): a value
/// of each class the table lists is of that class and is written
/// (`Itself`) or refused (`Refused`) as the table says, so that the rule the
/// checker reads (`World::json_written_as`) and the generator cannot drift
/// apart. (Under `QUARZ_VERIFY`, the generator also checks every value it
/// writes or refuses that is not an object against the table.) A class
/// without a sample here says why; a new entry needs one or a reason.
#[test]
fn json_generate_follows_its_table_of_std_classes() {
    let samples: &[(&str, &str)] = &[
        ("Nil", "nil"),
        ("Bool", "true"),
        ("Int", "1"),
        ("Integer", "10.to_integer ** 30"),
        ("Float", "1.5"),
        ("String", "\"s\""),
        ("Symbol", ":s"),
        ("Array", "[1]"),
        ("Hash", "{\"a\" => 1}"),
        ("Set", "Set[1]"),
        ("Range", "1..2"),
        ("Regexp", "/x/"),
        ("Type", "Int"),
        ("Duration", "1.second"),
        ("Bytes", "\"x\".to_bytes"),
        ("Time", "Time.now"),
        ("MatchData", "\"ab\".match(/a/).as(MatchData)"),
        (
            "Bytes::MatchData",
            "\"ab\".to_bytes.match(/a/).as(Bytes::MatchData)",
        ),
        ("Proc", "-> { 1 }"),
        ("Array::Builder", "Array::Builder[Int].new"),
        ("Hash::Builder", "Hash::Builder[String, Int].new"),
        ("Set::Builder", "Set::Builder[Int].new"),
        ("String::Builder", "String::Builder.new"),
        ("Bytes::Builder", "Bytes::Builder.new"),
        ("Channel", "Channel[Int].new(1)"),
        ("Task", "Task.spawn { 1 }"),
        ("Atom", "Atom.new(1)"),
        ("Enumerator", "[1].each"),
        ("IO", "STDOUT"),
        ("Random", "Random.new(1)"),
        ("Bytes::Secret", "Bytes::Secret.of(\"k\".to_bytes)"),
        ("TCPServer", "TCPServer.new(\"127.0.0.1\", 0)"),
        ("UDPSocket", "UDPSocket.new"),
        ("Date", "Date.new(2026, 1, 1)"),
        ("Decimal", "Decimal.parse(\"1.50\")"),
        ("JSON::Value", "JSON.parse(\"[1]\")"),
    ];
    // (No value is made here: a cog's class, a task scope or selector
    // (only inside their blocks), a `File` (a file is an `IO`), a child
    // process, the other sockets and the keys (a peer, a path or a key's
    // generation each).)
    let unsampled = [
        "Cog",
        "Task::Scope",
        "Channel::Selector",
        "File",
        "Process::Child",
        "TCPSocket",
        "UNIXSocket",
        "UNIXServer",
        "TLSSocket",
        "Crypto::RSA::PrivateKey",
        "Crypto::AES::GCM",
    ];
    for (_, name, ..) in quarz_ir::JSON_STD_CLASSES {
        assert!(
            samples.iter().any(|(n, _)| n == name) || unsampled.contains(name),
            "`{name}` in JSON_STD_CLASSES has no sample value here, nor a reason"
        );
    }
    let mut src = String::from(
        "require \"json\"\nrequire \"decimal\"\nrequire \"socket\"\nvals: Array[Object] = [\n",
    );
    for (_, e) in samples {
        src.push_str(&format!("  {e},\n"));
    }
    src.push_str(
        "]\nvals.each do |v|\n  r = begin\n    JSON.generate(v)\n    \"written\"\n  rescue JSON::GeneratorError\n    \"refused\"\n  end\n  c = v.class.name\n  c = \"JSON::Value\" if c.start_with?(\"JSON::Value::\")\n  puts \"#{c} #{r}\"\nend\n",
    );
    let dir = std::env::temp_dir().join(format!("quarz-json-table-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("t.qz"), &src).unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .args(["run", "t.qz"])
        .current_dir(&dir)
        .env("QUARZ_NO_CACHE", "1")
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "{}\n{stdout}",
        String::from_utf8_lossy(&out.stderr)
    );
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines.len(), samples.len(), "{stdout}");
    for ((name, _), line) in samples.iter().zip(lines) {
        let (_, _, write, _) = quarz_ir::JSON_STD_CLASSES
            .iter()
            .find(|e| e.1 == *name)
            .unwrap_or_else(|| panic!("`{name}` is not in JSON_STD_CLASSES"));
        let expected = match write {
            quarz_ir::JsonWrite::Refused => "refused",
            _ => "written",
        };
        assert_eq!(line, format!("{name} {expected}"), "{stdout}");
    }
}

/// #1342: no class whose values the runtime holds itself
/// (`quarz_ir::JSON_STD_CLASSES`' `Itself` and `Refused` entries) makes a
/// plain object with an argument-less `new`: it is refused at compile time
/// (`World::built_by_runtime`, an abstract class, a missing argument), or
/// its native `self.new` makes a real value. A plain object would reach
/// `JSON.generate`, whose check under `QUARZ_VERIFY` stops the program
/// (`verify_std_class`).
#[test]
fn no_runtime_held_class_makes_a_plain_object_with_new() {
    let dir = std::env::temp_dir().join(format!("quarz-new-table-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (_, name, write, _) in quarz_ir::JSON_STD_CLASSES {
        if !matches!(
            write,
            quarz_ir::JsonWrite::Itself | quarz_ir::JsonWrite::Refused
        ) {
            continue;
        }
        let src = format!(
            "require \"json\"\nrequire \"socket\"\nrequire \"tls\"\nrequire \"crypto\"\nbegin\n  JSON.generate({name}.new)\nrescue JSON::GeneratorError\nend\n"
        );
        std::fs::write(dir.join("t.qz"), &src).unwrap();
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
            .args(["run", "t.qz"])
            .current_dir(&dir)
            .env("QUARZ_NO_CACHE", "1")
            .env("QUARZ_VERIFY", "1")
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            !err.contains("QIR fact violated"),
            "`{name}.new` made a plain object:\n{err}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}
