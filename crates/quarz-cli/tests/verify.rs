//! `QUARZ_VERIFY`: the interpreter checks the facts compiled code trusts.
//! A program the checker accepts never violates one, so each test lowers
//! one and changes its QIR to lie, runs it in a child process (a violation
//! stops the process) and expects the report.

mod common;

use std::process::Command;

use quarz_ir::{Inst, Module};

/// Run `module` in a child of this test binary, which re-enters the test
/// named `name` with `QUARZ_VERIFY_CHILD` set and runs it there: the
/// child's exit code and standard error.
fn in_child(name: &str, module: impl FnOnce() -> Module) -> (Option<i32>, String) {
    in_child_with(name, "1", module)
}

/// `in_child`, with `QUARZ_VERIFY` set to `verify`.
fn in_child_with(
    name: &str,
    verify: &str,
    module: impl FnOnce() -> Module,
) -> (Option<i32>, String) {
    in_child_env(name, Some(verify), module)
}

/// `in_child`, with `QUARZ_VERIFY` set to `verify`, or removed from the
/// child's environment for `None` (`cargo test` sets it for this binary).
fn in_child_env(
    name: &str,
    verify: Option<&str>,
    module: impl FnOnce() -> Module,
) -> (Option<i32>, String) {
    if std::env::var("QUARZ_VERIFY_CHILD").as_deref() == Ok(name) {
        let code = quarz_cli::run_module(module(), Vec::new());
        std::process::exit(code);
    }
    let mut cmd = Command::new(std::env::current_exe().unwrap());
    cmd.args([name, "--exact", "--nocapture", "--test-threads=1"])
        .env("QUARZ_VERIFY_CHILD", name);
    match verify {
        Some(v) => cmd.env("QUARZ_VERIFY", v),
        None => cmd.env_remove("QUARZ_VERIFY"),
    };
    let out = cmd.output().expect("run the test binary");
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn class_id(module: &Module, name: &str) -> u32 {
    module
        .world
        .classes
        .iter()
        .position(|c| c.name == name)
        .unwrap_or_else(|| panic!("no class {name}")) as u32
}

/// Every instruction of every function, to change.
fn insts(module: &mut Module) -> impl Iterator<Item = &mut Inst> {
    module
        .functions
        .iter_mut()
        .flat_map(|f| f.blocks.iter_mut())
        .flat_map(|b| b.insts.iter_mut())
}

#[test]
fn an_array_word_read_out_of_range_stops_the_program() {
    let (code, err) = in_child("an_array_word_read_out_of_range_stops_the_program", || {
        let mut module = common::lower("xs = [1, 2, 3]\ns = 0\nxs.each { |x| s += x }\np s\n");
        // The loop reads the element at the array's length instead.
        let main = module.units.last().unwrap().body as usize;
        let f = &mut module.functions[main];
        let len = f
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .find_map(|i| match i {
                Inst::Len { dst, .. } => Some(*dst),
                _ => None,
            })
            .expect("the loop's length");
        let mut changed = false;
        for inst in f.blocks.iter_mut().flat_map(|b| b.insts.iter_mut()) {
            if let Inst::ArrayGetWord { index, .. } = inst {
                *index = len;
                changed = true;
            }
        }
        assert!(changed, "no ArrayGetWord");
        module
    });
    assert_eq!(code, Some(101), "{err}");
    assert!(
        err.contains("QIR fact violated: ArrayGetWord index 3 out of range (len 3)"),
        "{err}"
    );
}

#[test]
fn a_counted_value_in_a_register_heap_possible_leaves_out_stops_the_program() {
    // #536 step 9: compiled code never releases a register outside
    // `live::heap_possible`. A comparison's result is a `Bool` by the
    // checker's types, so `heap_possible` leaves its register out; here
    // a comparison is added of objects whose `<` returns an array (a
    // broken promise), so a counted value lands there. (A rewrite storing a
    // counted value through an instruction `heap_possible` marks, a call
    // or a constant that is not a number, marks the register itself, so
    // only such a broken type fact reaches the check.)
    let (code, err) = in_child(
        "a_counted_value_in_a_register_heap_possible_leaves_out_stops_the_program",
        || {
            let mut module = common::lower(
                "class X\n  def <(o: X) -> Array[Int] = [1, 2]\nend\np(X.new < X.new)\n",
            );
            // After the first `X.new`, a comparison of that object with
            // itself, into a register of its own that nothing else writes
            // (`X#<` itself is inlined at the program's call, and
            // register sharing may give a register to an object too).
            let x = class_id(&module, "X");
            // (`X#<`, by id: a `BinOp` always names its method, #1333.)
            let lt = (module.world.methods.iter())
                .position(|m| m.owner == x && m.name == "<")
                .expect("X#<") as u32;
            let main = module.units.last().unwrap().body as usize;
            let f = &mut module.functions[main];
            let fresh = f.nregs;
            let mut changed = false;
            'blocks: for b in &mut f.blocks {
                for i in 0..b.insts.len() {
                    if let Inst::Call {
                        dst,
                        kind: quarz_ir::CallKind::Construct { class, .. },
                        ..
                    } = &b.insts[i]
                    {
                        if *class == x {
                            let obj = *dst;
                            b.insts.insert(
                                i + 1,
                                Inst::BinOp {
                                    dst: fresh,
                                    op: quarz_ir::FastOp::Lt,
                                    lhs: obj,
                                    rhs: obj,
                                    method: lt,
                                },
                            );
                            let line = b.lines[i];
                            b.lines.insert(i + 1, line);
                            changed = true;
                            break 'blocks;
                        }
                    }
                }
            }
            f.nregs += 1;
            assert!(changed, "no construction of X");
            module
        },
    );
    assert_eq!(code, Some(101), "{err}");
    assert!(
        err.contains("QIR fact violated: BinOp in ")
            && err.contains("wrote an Array to r")
            && err.contains("which `live::heap_possible` says holds no counted value"),
        "{err}"
    );
}

/// `module` with native `key`'s declared result changed to `ty`, shown
/// as `shown`: the native, honest, now returns what its declaration (as
/// shipped) does not admit (#1187).
fn with_native_result(mut module: Module, key: &str, ty: quarz_ir::RtType, shown: &str) -> Module {
    let m = module
        .world
        .methods
        .iter_mut()
        .find(|m| m.native_key.as_deref() == Some(key))
        .unwrap_or_else(|| panic!("no native {key}"));
    m.result_test = Some(ty);
    m.result_union = None;
    m.ret = Some(shown.to_string());
    module
}

/// The program of the native result tests: `String#size` (an `Int`) and
/// `Hash#[]?` (nil for a missing key).
const NATIVES: &str = "h = {\"a\" => 1}\np \"ab\".size, h[\"b\"]?\n";

/// #1187: what a native returns is checked against its declared result
/// (`RtMethod::result_test`) under `QUARZ_VERIFY`: a value of another
/// class stops the program, naming the native.
#[test]
fn a_native_returning_another_class_stops_the_program() {
    let name = "a_native_returning_another_class_stops_the_program";
    let (code, err) = in_child(name, || {
        let module = common::lower(NATIVES);
        let s = class_id(&module, "String");
        with_native_result(module, "String#size", quarz_ir::RtType::Class(s), "String")
    });
    assert_eq!(code, Some(101), "{err}");
    assert!(
        err.contains("QIR fact violated: native `String#size` returned a value of class Int, but its declared result is String"),
        "{err}"
    );
}

/// #1187: nil from a native whose declared result does not admit it.
#[test]
fn a_native_returning_nil_for_a_class_stops_the_program() {
    let name = "a_native_returning_nil_for_a_class_stops_the_program";
    let (code, err) = in_child(name, || {
        let module = common::lower(NATIVES);
        let s = class_id(&module, "String");
        with_native_result(module, "Hash#[]?", quarz_ir::RtType::Class(s), "String")
    });
    assert_eq!(code, Some(101), "{err}");
    assert!(
        err.contains("QIR fact violated: native `Hash#[]?` returned a value of class Nil, but its declared result is String"),
        "{err}"
    );
}

/// #1187: a value outside a declared union stops the program; one inside
/// it does not.
#[test]
fn a_native_result_outside_its_union_stops_the_program() {
    let name = "a_native_result_outside_its_union_stops_the_program";
    let (code, err) = in_child(name, || {
        let module = common::lower(NATIVES);
        let (s, f) = (class_id(&module, "String"), class_id(&module, "Float"));
        use quarz_ir::RtType::{Class, Union};
        with_native_result(
            module,
            "String#size",
            Union(vec![Class(s), Class(f)]),
            "String | Float",
        )
    });
    assert_eq!(code, Some(101), "{err}");
    assert!(
        err.contains("QIR fact violated: native `String#size` returned a value of class Int, but its declared result is String | Float"),
        "{err}"
    );
}

/// #1187: a value inside the declared union passes.
#[test]
fn a_native_result_inside_its_union_runs() {
    let name = "a_native_result_inside_its_union_runs";
    let (code, err) = in_child(name, || {
        let module = common::lower(NATIVES);
        let (s, i) = (class_id(&module, "String"), class_id(&module, "Int"));
        use quarz_ir::RtType::{Class, Union};
        with_native_result(
            module,
            "String#size",
            Union(vec![Class(s), Class(i)]),
            "String | Int",
        )
    });
    assert_eq!(code, Some(0), "{err}");
    assert!(!err.contains("QIR fact violated"), "{err}");
}

/// #1190: a native declared `-> Self` is checked against the receiver's
/// class, not its owner: `String#size` shipped as returning `Self` (its
/// owner-based test admitting anything) stops the program on its `Int`.
#[test]
fn a_native_result_of_self_is_tested_as_the_receivers_class() {
    let name = "a_native_result_of_self_is_tested_as_the_receivers_class";
    let (code, err) = in_child(name, || {
        let module = common::lower(NATIVES);
        let mut module = with_native_result(module, "String#size", quarz_ir::RtType::Any, "Self");
        let m = module
            .world
            .methods
            .iter_mut()
            .find(|m| m.native_key.as_deref() == Some("String#size"))
            .unwrap();
        m.result_self = Some(quarz_ir::RtType::Nothing);
        module
    });
    assert_eq!(code, Some(101), "{err}");
    assert!(
        err.contains("QIR fact violated: native `String#size` returned a value of class Int, but its declared result is Self, with `Self` the receiver's class String"),
        "{err}"
    );
}

/// #1190: `Object#dup` (`-> Self`) on an object of a subclass returns
/// one of the receiver's class, which the check, exact now, admits.
#[test]
fn a_native_result_of_self_of_the_receivers_class_runs() {
    let name = "a_native_result_of_self_of_the_receivers_class_runs";
    let (code, err) = in_child(name, || {
        let module = common::lower("class A\nend\nclass B < A\nend\np B.new.dup.class\n");
        let m = module
            .world
            .methods
            .iter()
            .find(|m| m.native_key.as_deref() == Some("Object#dup"))
            .expect("Object#dup");
        assert_eq!(m.result_self, Some(quarz_ir::RtType::Nothing));
        module
    });
    assert_eq!(code, Some(0), "{err}");
    assert!(!err.contains("QIR fact violated"), "{err}");
}

#[test]
fn a_field_read_on_another_class_stops_the_program() {
    let (code, err) = in_child("a_field_read_on_another_class_stops_the_program", || {
        let mut module = common::lower(
            "class A\n  var @x: Int\n  def initialize(@x: Int) end\n  def x -> Int = @x\nend\n\
             class B\n  var @y: Int\n  def initialize(@y: Int) end\nend\n\
             p A.new(1).x\np B.new(2)\n",
        );
        // Reads of A's field claim it is B's.
        let (a, b) = (class_id(&module, "A"), class_id(&module, "B"));
        let mut changed = false;
        for inst in insts(&mut module) {
            if let Inst::FieldGet { class, .. } = inst {
                if *class == a {
                    *class = b;
                    changed = true;
                }
            }
        }
        assert!(changed, "no FieldGet of A");
        module
    });
    assert_eq!(code, Some(101), "{err}");
    assert!(
        err.contains("QIR fact violated: FieldGet of B on a A"),
        "{err}"
    );
}

/// The program of `a_field_read_on_another_class_stops_the_program`: reads
/// of `A`'s field claiming it is `B`'s.
fn field_read_on_another_class() -> Module {
    let mut module = common::lower(
        "class A\n  var @x: Int\n  def initialize(@x: Int) end\n  def x -> Int = @x\nend\n\
         class B\n  var @y: Int\n  def initialize(@y: Int) end\nend\n\
         p A.new(1).x\np B.new(2)\n",
    );
    let (a, b) = (class_id(&module, "A"), class_id(&module, "B"));
    for inst in insts(&mut module) {
        if let Inst::FieldGet { class, .. } = inst {
            if *class == a {
                *class = b;
            }
        }
    }
    module
}

/// With `QUARZ_VERIFY` unset, a debug build checks the facts as with `1`
/// (#536 step 10), a release build does not; `0` turns the checks off.
#[test]
fn a_debug_build_checks_the_facts_by_default() {
    let (code, err) = in_child_env(
        "a_debug_build_checks_the_facts_by_default",
        None,
        field_read_on_another_class,
    );
    if cfg!(debug_assertions) {
        assert_eq!(code, Some(101), "{err}");
        assert!(
            err.contains("QIR fact violated: FieldGet of B on a A"),
            "{err}"
        );
    } else {
        assert_eq!(code, Some(0), "{err}");
        assert!(!err.contains("QIR fact violated"), "{err}");
    }
}

#[test]
fn verify_zero_turns_the_checks_off() {
    let (code, err) = in_child_env(
        "verify_zero_turns_the_checks_off",
        Some("0"),
        field_read_on_another_class,
    );
    assert_eq!(code, Some(0), "{err}");
    assert!(!err.contains("QIR fact violated"), "{err}");
}

#[test]
fn an_int_operator_on_a_float_stops_the_program() {
    let (code, err) = in_child("an_int_operator_on_a_float_stops_the_program", || {
        let mut module =
            common::lower("def f(a: Float, b: Float) -> Float = a + b\np f(1.5, 2.0)\n");
        // `Float#+` claimed to be `Int#+`.
        let int_plus = module
            .world
            .methods
            .iter()
            .position(|m| m.owner == module.world.builtin.int && m.name == "+")
            .expect("Int#+") as u32;
        let float = module.world.builtin.float;
        let methods = module.world.methods.clone();
        let mut changed = false;
        for inst in insts(&mut module) {
            if let Inst::BinOp { method: m, .. } = inst {
                if methods[*m as usize].owner == float {
                    *m = int_plus;
                    changed = true;
                }
            }
        }
        assert!(changed, "no Float BinOp");
        module
    });
    assert_eq!(code, Some(101), "{err}");
    assert!(
        err.contains("QIR fact violated: BinOp Int#+ on a Float"),
        "{err}"
    );
}

// ----- The checker of the QIR the passes leave (quarz_lower::verify) -----

use quarz_lower::verify::{verify, Stage};

/// A program with a word loop, a handler, a call and constants: it
/// passes the checks, and each test breaks one thing in its `<main>`.
const SAMPLE: &str =
    "def f(n: Int) -> Int\n  begin\n    10 / n\n  rescue ZeroDivisionError\n    0\n  end\nend\n\
    def g(n: Int) -> Int\n  begin\n    n + 1\n  ensure\n    p n\n  end\nend\n\
    xs = [1, 2, 3]\ns = 0\nxs.each { |x| s += x }\nys = xs.map { |x| x * 2 }\n\
    p f(s), f(0), g(1), ys\n";

/// The violations of `<main>` after `stage` once `change` broke it.
fn broken(stage: Stage, change: impl FnOnce(&mut quarz_ir::Function)) -> Vec<String> {
    let mut module = common::lower(SAMPLE);
    let main = module.units.last().unwrap().body as usize;
    let n = module.functions.len();
    assert!(verify(&module.functions[main], &module.world, n, Stage::Moves).is_empty());
    change(&mut module.functions[main]);
    verify(&module.functions[main], &module.world, n, stage)
        .into_iter()
        .map(|v| v.what)
        .collect()
}

/// The functions of the lowered sample pass, after the last pass.
#[test]
fn lowered_functions_pass_the_checks() {
    let module = common::lower(SAMPLE);
    let n = module.functions.len();
    for f in &module.functions {
        let found = verify(f, &module.world, n, Stage::Moves);
        assert!(found.is_empty(), "{}: {found:?}", f.name);
    }
}

/// The copy of a shareable procedure that uses neither its creator's
/// `self` nor its method block drops them (`Function::unused`, #706): a
/// read of either there is found.
#[test]
fn a_read_of_what_a_blocks_copy_drops_is_found() {
    const SRC: &str = "class C\n  var @n: Int = 0\n  def make(&blk: shareable (Int) -> Int) -> shareable () -> Int = -> { [1].map { |x| x + 1 }.sum }\nend\np C.new.make { |x| x }.call\n";
    let found = |inst: fn(u32) -> Inst| -> String {
        let mut module = common::lower(SRC);
        let by_name = |name: &str| {
            (module.functions.iter())
                .position(|f| f.name == name)
                .unwrap_or_else(|| panic!("no {name}"))
        };
        let lambda = by_name("lambda in C#make");
        let unused = module.functions[lambda].unused;
        assert!(unused.self_val && unused.method_block, "{unused:?}");
        // As lowered, it passes.
        quarz_lower::verify::check(&module.functions, &module.world, Stage::Moves);
        // A read into a register of its own.
        let f = &mut module.functions[lambda];
        let dst = f.nregs;
        f.nregs += 1;
        f.blocks[0].insts.insert(0, inst(dst));
        let line = f.blocks[0].lines.first().copied().unwrap_or(0);
        f.blocks[0].lines.insert(0, line);
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            quarz_lower::verify::check(&module.functions, &module.world, Stage::Moves)
        }));
        let err = r.expect_err("the read is found");
        // With the verifier off, as in a release `quarz`, the read is
        // found all the same (#793).
        let alone = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            quarz_lower::verify::check_from_with(
                &module.functions,
                0,
                &module.world,
                Stage::Moves,
                false,
            )
        }));
        let alone = alone.expect_err("found by the check of every build");
        let text = |e: Box<dyn std::any::Any + Send>| {
            (e.downcast_ref::<String>().cloned()).unwrap_or_default()
        };
        let (err, alone) = (text(err), text(alone));
        assert_eq!(err, alone);
        err
    };
    let err = found(|dst| Inst::SelfRef { dst });
    assert!(
        err.contains("reads `self`, which the copy of this block drops"),
        "{err}"
    );
    let err = found(|dst| Inst::BlockParam { dst });
    assert!(err.contains("reads the method's block"), "{err}");
    // (Off, the verifier's other checks do not run: a register out of
    // range, which it reports when on, passes.)
    let mut module = common::lower(SRC);
    let f = &mut module.functions[0];
    let dst = f.nregs + 7;
    f.blocks[0].insts.insert(0, Inst::SelfRef { dst });
    let line = f.blocks[0].lines.first().copied().unwrap_or(0);
    f.blocks[0].lines.insert(0, line);
    quarz_lower::verify::check_from_with(&module.functions, 0, &module.world, Stage::Moves, false);
    let on = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        quarz_lower::verify::check_from_with(
            &module.functions,
            0,
            &module.world,
            Stage::Moves,
            true,
        )
    }));
    assert!(on.is_err(), "the verifier, on, refuses the register");
}

/// #1285: a method whose frame `demote` dropped reads no frame of its
/// own: one access left, whatever instruction carries it, is found.
#[test]
fn a_frame_read_left_in_a_demoted_method_is_found() {
    const SRC: &str = "class W\n  var @n: Int = 0\n  def add(k: Int) -> Void\n    @n += k\n    nil\n  end\n  def n -> Int = @n\n  def bare(&: () -> Void) -> Void = yield\nend\ndef helper(w: W, a: Int) -> Void\n  w.bare { w.add(a) }\nend\nw = W.new\nhelper(w, 2)\np w.n\n";
    let mut module = common::lower(SRC);
    let fi = (module.functions.iter())
        .position(|f| f.name == "main#helper")
        .expect("helper");
    // Demoted, as lowered, and passing.
    assert_eq!(module.functions[fi].frame_size, 0);
    assert!(module.functions[fi].frame_facts().uses.is_empty());
    quarz_lower::verify::check(&module.functions, &module.world, Stage::Moves);
    let f = &mut module.functions[fi];
    let dst = f.nregs;
    f.nregs += 1;
    let at = f.blocks[0].insts.len();
    f.blocks[0].insts.push(Inst::FrameGet {
        dst,
        depth: 0,
        slot: 0,
        plain: false,
    });
    let line = f.blocks[0].lines.last().copied().unwrap_or(0);
    f.blocks[0].lines.push(line);
    assert_eq!(f.blocks[0].insts.len(), at + 1);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        quarz_lower::verify::check(&module.functions, &module.world, Stage::Moves)
    }));
    let err = r.expect_err("the read is found");
    let err = (err.downcast_ref::<String>().cloned()).unwrap_or_default();
    assert!(
        err.contains("frame slot 0 of a method without a frame"),
        "{err}"
    );
}

/// #939: a construction's result is never a register its handler reads
/// (compiled code builds the object there before `initialize` runs): a
/// lowered program passes, and one whose construction writes the
/// variable the handler path reads is found.
#[test]
fn a_construction_into_a_register_its_handler_reads_is_found() {
    const SRC: &str = "class Pt\n  @x: Int\n  def initialize(x: Int)\n    raise ArgumentError, \"neg\" if x < 0\n    @x = x\n  end\n  def x -> Int = @x\nend\ndef f(n: Int) -> Int\n  p = Pt.new(1)\n  begin\n    p = Pt.new(n)\n  rescue ArgumentError\n  end\n  p.x\nend\np f(-1)\n";
    let mut module = common::lower(SRC);
    let n = module.functions.len();
    let fi = (module.functions.iter())
        .position(|f| f.name == "main#f")
        .expect("f");
    assert!(verify(&module.functions[fi], &module.world, n, Stage::Moves).is_empty());
    // The construction in the `begin` writes the variable itself.
    let f = &mut module.functions[fi];
    let (bi, ii) = (f.blocks.iter().enumerate())
        .filter(|(_, b)| b.handler.is_some())
        .find_map(|(bi, b)| {
            b.insts
                .iter()
                .position(|i| {
                    matches!(
                        i,
                        Inst::Call {
                            kind: quarz_ir::CallKind::Construct { .. },
                            ..
                        }
                    )
                })
                .map(|ii| (bi, ii))
        })
        .expect("a construction under a handler");
    let var = f.blocks[bi].insts[ii + 1..]
        .iter()
        .find_map(|i| match i {
            Inst::Take { dst, .. } | Inst::Move { dst, .. } => Some(*dst),
            _ => None,
        })
        .expect("the move into the variable");
    let Inst::Call { dst, .. } = &mut f.blocks[bi].insts[ii] else {
        unreachable!()
    };
    *dst = var;
    let found: Vec<String> = verify(&module.functions[fi], &module.world, n, Stage::Lowered)
        .into_iter()
        .map(|v| v.what)
        .collect();
    assert!(
        found
            .iter()
            .any(|w| w.contains("a construction's result") && w.contains("is read by its handler")),
        "{found:?}"
    );
}

fn first_inst(f: &mut quarz_ir::Function, pick: impl Fn(&Inst) -> bool) -> &mut Inst {
    f.blocks
        .iter_mut()
        .flat_map(|b| b.insts.iter_mut())
        .find(|i| pick(i))
        .expect("the instruction")
}

#[test]
fn a_word_read_of_another_register_is_found() {
    let found = broken(Stage::Moves, |f| {
        let Inst::ArrayGetWord { arr, index, .. } =
            first_inst(f, |i| matches!(i, Inst::ArrayGetWord { .. }))
        else {
            unreachable!()
        };
        // The index register instead of the words.
        *arr = *index;
    });
    assert!(
        found.iter().any(|w| w.starts_with("ArrayGetWord reads")),
        "{found:?}"
    );
}

#[test]
fn a_register_past_the_function_is_found() {
    let found = broken(Stage::Moves, |f| {
        let n = f.nregs;
        let Inst::LoadConst { dst, .. } = first_inst(f, |i| matches!(i, Inst::LoadConst { .. }))
        else {
            unreachable!()
        };
        *dst = n;
    });
    assert!(found.iter().any(|w| w.contains("past the")), "{found:?}");
}

#[test]
fn a_clear_past_the_registers_is_found() {
    let found = broken(Stage::Moves, |f| {
        let n = f.nregs;
        f.blocks[0]
            .insts
            .push(Inst::ClearRegs { from: 0, to: n + 1 });
        f.blocks[0].lines.push(0);
    });
    assert!(
        found.iter().any(|w| w.starts_with("ClearRegs")),
        "{found:?}"
    );
}

#[test]
fn a_jump_out_of_the_function_is_found() {
    let found = broken(Stage::Moves, |f| {
        let n = f.blocks.len() as u32;
        let b = f
            .blocks
            .iter_mut()
            .find(|b| matches!(b.term, quarz_ir::Term::Jump(_)))
            .unwrap();
        b.term = quarz_ir::Term::Jump(n);
    });
    assert!(
        found.iter().any(|w| w.starts_with("jump to block")),
        "{found:?}"
    );
}

#[test]
fn lines_out_of_step_with_instructions_are_found() {
    let found = broken(Stage::Moves, |f| f.blocks[0].lines.push(0));
    assert!(found.iter().any(|w| w.contains("lines for")), "{found:?}");
}

#[test]
fn a_constant_out_of_range_is_found() {
    let found = broken(Stage::Moves, |f| {
        let n = f.consts.len() as u32;
        let Inst::LoadConst { idx, .. } = first_inst(f, |i| matches!(i, Inst::LoadConst { .. }))
        else {
            unreachable!()
        };
        *idx = n;
    });
    assert!(found.iter().any(|w| w.starts_with("constant")), "{found:?}");
}

/// Moves exist only once `mark_moves` ran: the final QIR checked as if
/// after an earlier pass has them too early.
#[test]
fn moves_before_mark_moves_are_found() {
    let found = broken(Stage::Copyprop, |_| {});
    assert!(
        found
            .iter()
            .any(|w| w == "Take before mark_moves" || w.starts_with("moved operands")),
        "{found:?}"
    );
}

#[test]
fn a_catch_outside_its_handler_is_found() {
    let mut module = common::lower(SAMPLE);
    let n = module.functions.len();
    let f = module
        .functions
        .iter_mut()
        .find(|f| f.name == "main#f")
        .expect("f");
    let (bi, ii) = f
        .blocks
        .iter()
        .enumerate()
        .find_map(|(bi, b)| {
            b.insts
                .iter()
                .position(|i| matches!(i, Inst::CatchException { .. }))
                .map(|ii| (bi, ii))
        })
        .expect("a CatchException");
    let inst = f.blocks[bi].insts.remove(ii);
    let line = f.blocks[bi].lines.remove(ii);
    f.blocks[0].insts.insert(0, inst);
    f.blocks[0].lines.insert(0, line);
    let found: Vec<String> = verify(f, &module.world, n, Stage::Moves)
        .into_iter()
        .map(|v| v.what)
        .collect();
    assert!(
        found
            .iter()
            .any(|w| w == "CatchException outside a rescue handler"),
        "{found:?}"
    );
}

/// The violations of the function named `name` once `change` broke it.
fn broken_fn(name: &str, change: impl FnOnce(&mut quarz_ir::Function)) -> Vec<String> {
    let mut module = common::lower(SAMPLE);
    let n = module.functions.len();
    let f = module
        .functions
        .iter_mut()
        .find(|f| f.name == name)
        .unwrap_or_else(|| panic!("no {name}"));
    change(f);
    verify(f, &module.world, n, Stage::Moves)
        .into_iter()
        .map(|v| v.what)
        .collect()
}

#[test]
fn a_word_append_to_another_array_is_found() {
    let found = broken(Stage::Moves, |f| {
        let words = f
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .find_map(|i| match i {
                Inst::ArrayWords { dst, .. } => Some(*dst),
                _ => None,
            })
            .expect("the read words");
        let Inst::ArrayPushWord { arr, .. } =
            first_inst(f, |i| matches!(i, Inst::ArrayPushWord { .. }))
        else {
            unreachable!()
        };
        // The array read as words, not the one being built.
        *arr = words;
    });
    assert!(
        found.iter().any(|w| w.starts_with("ArrayPushWord on")),
        "{found:?}"
    );
}

/// What the checks say of a word read in a handler, `r1` being read:
/// block 0 makes the words there (and in `r7`) and goes to block 1, which holds
/// `covered` and `term` under the handler (block 2) of `kind` that reads
/// them.
fn word_read_in_a_handler(
    kind: quarz_ir::HandlerKind,
    covered: Vec<Inst>,
    term: quarz_ir::Term,
) -> Vec<String> {
    let words = |dst| Inst::ArrayWords {
        dst,
        arr: 0,
        float: false,
    };
    let read = Inst::ArrayGetWord {
        dst: 3,
        arr: 1,
        index: 2,
        float: false,
    };
    let handler = quarz_ir::Handler { block: 2, kind };
    let (caught, leave) = match kind {
        quarz_ir::HandlerKind::Ensure => (Inst::CatchAny { dst: 4 }, quarz_ir::Term::Resume(4)),
        quarz_ir::HandlerKind::Rescue => {
            (Inst::CatchException { dst: 4 }, quarz_ir::Term::Raise(4))
        }
    };
    let f = blocks(vec![
        (vec![words(1), words(7)], quarz_ir::Term::Jump(1), None),
        (covered, term, Some(handler)),
        (vec![caught, read], leave, None),
        (vec![], quarz_ir::Term::Return(5), None),
    ]);
    let module = common::lower(SAMPLE);
    verify(&f, &module.world, module.functions.len(), Stage::Moves)
        .into_iter()
        .map(|v| v.what)
        .filter(|w| w.starts_with("ArrayGetWord reads"))
        .collect()
}

/// #1992: what a covered block wrote enters its handler from where the
/// block may leave with a flow, and only from there.
#[test]
fn a_write_enters_a_handler_only_where_something_raises() {
    use quarz_ir::{HandlerKind, Term};
    let clear = || Inst::ClearRegs { from: 1, to: 2 };
    // (Raises nothing, as making them anew might.)
    let words = || Inst::Move { dst: 1, src: 7 };
    // (May raise, and writes its `dst`.)
    let index = |dst| Inst::ArrayIndex {
        dst,
        arr: 0,
        index: 2,
        word: None,
        plain: false,
    };
    let under = |kind, covered, term| !word_read_in_a_handler(kind, covered, term).is_empty();
    let found = |covered, term| under(HandlerKind::Ensure, covered, term);
    // Refused: something raises with the wrong value there.
    assert!(found(vec![clear(), index(6)], Term::Jump(3)));
    assert!(found(vec![clear(), index(6), words()], Term::Jump(3)));
    assert!(found(vec![clear()], Term::Raise(5)));
    assert!(found(vec![clear()], Term::Resume(5)));
    assert!(found(vec![clear()], Term::ReturnOut(5)));
    assert!(found(vec![clear()], Term::BreakOut(5)));
    assert!(found(vec![clear()], Term::Unreachable));
    // The raising instruction's own write, made or not when it raises.
    assert!(found(vec![index(1)], Term::Jump(3)));
    // Accepted: nothing raises while the clear is in force, though
    // something does before it or once the words are made again.
    assert!(!found(vec![clear()], Term::Return(5)));
    assert!(!found(vec![clear()], Term::Jump(3)));
    assert!(!found(vec![index(6), clear()], Term::Return(5)));
    assert!(!found(vec![index(6), clear(), words()], Term::Raise(5)));
    // #2353: a `break` or `return` out of a block passes a rescue by; an
    // exception enters it.
    let rescue = HandlerKind::Rescue;
    assert!(!under(rescue, vec![clear()], Term::ReturnOut(5)));
    assert!(!under(rescue, vec![clear()], Term::BreakOut(5)));
    assert!(under(rescue, vec![clear(), index(6)], Term::ReturnOut(5)));
    assert!(under(rescue, vec![clear()], Term::Raise(5)));
    assert!(under(rescue, vec![clear()], Term::Resume(5)));
    assert!(under(rescue, vec![clear()], Term::Unreachable));
}

/// #1992: what a covered block was entered with reaches the handler
/// when something raises before the block's first write.
#[test]
fn what_entered_a_covered_block_reaches_its_handler() {
    use quarz_ir::Term;
    let write = || Inst::Move { dst: 7, src: 1 };
    let index = Inst::ArrayIndex {
        dst: 6,
        arr: 0,
        index: 2,
        word: None,
        plain: false,
    };
    let handler = quarz_ir::Handler {
        block: 1,
        kind: quarz_ir::HandlerKind::Ensure,
    };
    // `r7` is nil on entry to the function.
    let found = |covered| {
        let f = blocks(vec![
            (covered, Term::Raise(5), Some(handler)),
            (
                vec![
                    Inst::CatchAny { dst: 4 },
                    Inst::ArrayGetWord {
                        dst: 3,
                        arr: 7,
                        index: 2,
                        float: false,
                    },
                ],
                Term::Resume(4),
                None,
            ),
        ]);
        let module = common::lower(SAMPLE);
        verify(&f, &module.world, module.functions.len(), Stage::Moves)
            .iter()
            .any(|v| v.what.contains("nil on entry (r7 not written"))
    };
    assert!(found(vec![index.clone(), write()]));
    assert!(!found(vec![
        Inst::ClassRef { dst: 6, class: 0 },
        write(),
        index
    ]));
}

/// #1992: a `return` out of a `rescue` inside two blocks lowered in
/// place clears the inner loop's words, with nothing after it that
/// raises.
#[test]
fn a_return_out_of_a_rescue_in_nested_blocks_passes() {
    let module = common::lower(
        r#"
def f(xs: Array[Int], s: Int) -> Int
  xs.each do |i|
    xs.each do |j|
      begin
        return s if s % 7 == 3
      rescue ArgumentError
      end
    end
  end
  s
end
p f([1, 2], 3)
p f([1, 2], 4)
"#,
    );
    let f = (module.functions.iter())
        .find(|f| f.name == "main#f")
        .expect("main#f");
    // (The shape the test is of: the words read, under a handler.)
    assert!(
        (f.blocks.iter().flat_map(|b| &b.insts)).any(|i| matches!(i, Inst::ArrayGetWord { .. }))
    );
    assert!(f.blocks.iter().any(|b| b.handler.is_some()));
    let found = verify(f, &module.world, module.functions.len(), Stage::Moves);
    assert!(
        found.is_empty(),
        "{:?}",
        found.iter().map(|v| &v.what).collect::<Vec<_>>()
    );
}

/// #1237, #1992: a literal block that reaches a call over a handler's
/// edge, through a copy: found where something enters the handler.
#[test]
fn a_literal_block_reaching_a_handler_is_found() {
    use quarz_ir::Term;
    let index = Inst::ArrayIndex {
        dst: 6,
        arr: 0,
        index: 2,
        word: None,
        plain: false,
    };
    let found = |covered: Vec<Inst>| {
        let make = Inst::MakeBlock {
            dst: 1,
            func: 0,
            destructure: None,
            is_lambda: false,
        };
        let call = Inst::Call {
            dst: 3,
            kind: quarz_ir::CallKind::Raise,
            recv: None,
            args: Vec::new(),
            splat: false,
            kw: Vec::new(),
            kw_splat: None,
            block: Some(7),
            own_block: false,
            moved: 0,
            kw_moved: 0,
            recv_classes: None,
            recv_class_objects: None,
            on_self: false,
        };
        let handler = quarz_ir::Handler {
            block: 2,
            kind: quarz_ir::HandlerKind::Ensure,
        };
        let f = blocks(vec![
            (vec![make], Term::Jump(1), None),
            (covered, Term::Return(5), Some(handler)),
            (
                vec![
                    Inst::CatchAny { dst: 4 },
                    Inst::Move { dst: 7, src: 1 },
                    call,
                ],
                Term::Resume(4),
                None,
            ),
        ]);
        let module = common::lower(SAMPLE);
        verify(&f, &module.world, module.functions.len(), Stage::Moves)
            .iter()
            .any(|v| v.what.starts_with("a literal block without own_block"))
    };
    assert!(found(vec![index]));
    assert!(!found(vec![Inst::SelfRef { dst: 6 }]));
}

/// #1237: a call given a literal block says that the block is its own.
#[test]
fn a_literal_block_without_own_block_is_found() {
    let module = common::lower(
        "def h(&blk: () -> Int) -> Int = blk.call\n\
         def straight -> Int = h { 1 }\n\
         def rescued(n: Int) -> Int\n  begin\n    10 / n\n  rescue\n    h { n }\n  end\nend\n\
         p straight, rescued(0)\n",
    );
    for name in ["main#straight", "main#rescued"] {
        let mut f = (module.functions.iter())
            .find(|f| f.name == name)
            .unwrap_or_else(|| panic!("no {name}"))
            .clone();
        let call = first_inst(&mut f, |i| {
            matches!(
                i,
                Inst::Call {
                    own_block: true,
                    ..
                }
            )
        });
        let Inst::Call { own_block, .. } = call else {
            unreachable!()
        };
        *own_block = false;
        let found = verify(&f, &module.world, module.functions.len(), Stage::Moves);
        assert!(
            (found.iter()).any(|v| v.what.starts_with("a literal block without own_block")),
            "{name}: {:?}",
            found.iter().map(|v| &v.what).collect::<Vec<_>>()
        );
    }
}

/// #1992: a block passed on in a handler that nothing enters, its region
/// raising nothing: no definition of it reaches the call, which is not a
/// literal block's for that. (`dead`: the `ensure`'s copy for a normal
/// end that the body never has.)
#[test]
fn a_block_passed_on_in_a_handler_nothing_enters_passes() {
    // (Lowering checks each function after each pass.)
    let module = common::lower(
        r#"
def rescued(x: Int, &blk: (Int) -> Int) -> Int
  begin
    x
  rescue
    [1].map(&blk).size
  end
end
def ensured(xs: Array[Int], &blk: (Int) -> Int) -> Array[Int]
  begin
    ok = true
  ensure
    xs = xs.map(&blk) if ok
  end
  xs
end
def dead(xs: Array[Int], &blk: (Int) -> Int) -> Int
  begin
    return 1
  ensure
    xs.map(&blk)
  end
end
p rescued(1) { |x| x + 1 }
p ensured([1]) { |x| x + 1 }
p dead([1]) { |x| x + 1 }
"#,
    );
    for name in ["main#rescued", "main#ensured", "main#dead"] {
        let f = (module.functions.iter())
            .find(|f| f.name == name)
            .unwrap_or_else(|| panic!("no {name}"));
        let found = verify(f, &module.world, module.functions.len(), Stage::Moves);
        let what: Vec<&String> = found.iter().map(|v| &v.what).collect();
        assert!(found.is_empty(), "{name}: {what:?}");
    }
}

#[test]
fn an_update_of_a_borrowed_element_is_found() {
    let found = broken(Stage::Moves, |f| {
        let b = &mut f.blocks[0];
        b.insts.push(Inst::ArrayGetReg {
            dst: 0,
            arr: 1,
            index: 2,
            borrow: true,
            objects: false,
            plain: false,
        });
        b.insts.push(Inst::ArrayPush { arr: 0, src: 2 });
        b.lines.extend([0, 0]);
    });
    assert!(
        found.iter().any(|w| w.contains("a borrowed element")),
        "{found:?}"
    );
}

#[test]
fn a_resume_of_something_not_caught_is_found() {
    let found = broken_fn("main#g", |f| {
        let b = f
            .blocks
            .iter()
            .position(|b| matches!(b.term, quarz_ir::Term::Resume(_)))
            .expect("a Resume");
        // Continues the parameter instead of the caught flow.
        f.blocks[b].term = quarz_ir::Term::Resume(0);
    });
    assert!(
        found.iter().any(|w| w.starts_with("Resume of")),
        "{found:?}"
    );
}

#[test]
fn a_block_that_is_its_own_handler_is_found() {
    let found = broken_fn("main#f", |f| {
        let b = f.blocks.iter().position(|b| b.handler.is_some()).unwrap();
        f.blocks[b].handler.as_mut().unwrap().block = b as u32;
    });
    assert!(
        found.iter().any(|w| w == "the block is its own handler"),
        "{found:?}"
    );
}

#[test]
fn a_parameter_past_the_method_is_found() {
    let found = broken_fn("main#f", |f| {
        let Inst::Arg { index, .. } = first_inst(f, |i| matches!(i, Inst::Arg { .. })) else {
            unreachable!()
        };
        *index = 5;
    });
    assert!(found.iter().any(|w| w == "parameter 5 of 1"), "{found:?}");
}

// ----- Moves (C) -----

/// Where `pick` first matches in `f`: (block, instruction).
fn find(f: &quarz_ir::Function, pick: impl Fn(&Inst) -> bool) -> (usize, usize) {
    f.blocks
        .iter()
        .enumerate()
        .find_map(|(bi, b)| b.insts.iter().position(&pick).map(|ii| (bi, ii)))
        .expect("the instruction")
}

#[test]
fn a_read_after_a_take_is_found() {
    let found = broken(Stage::Moves, |f| {
        let (bi, ii) = find(f, |i| matches!(i, Inst::Take { .. }));
        let Inst::Take { src, .. } = f.blocks[bi].insts[ii] else {
            unreachable!()
        };
        // Its source read again just after.
        f.blocks[bi]
            .insts
            .insert(ii + 1, Inst::IsNil { dst: src, src });
        f.blocks[bi].lines.insert(ii + 1, 0);
    });
    assert!(
        found.iter().any(|w| w.contains("moved out or released")),
        "{found:?}"
    );
}

#[test]
fn a_read_after_a_release_is_found() {
    // (A call after the last read keeps the end of `c`'s scope.)
    let mut module =
        common::lower("class C\nend\ndef h -> Void\n  c = C.new\n  p c\n  p 1\nend\nh\n");
    let n = module.functions.len();
    let f = module
        .functions
        .iter_mut()
        .find(|f| f.name == "main#h")
        .unwrap();
    let (bi, ii) = find(f, |i| matches!(i, Inst::Release { .. }));
    let Inst::Release { src } = f.blocks[bi].insts[ii] else {
        unreachable!()
    };
    f.blocks[bi]
        .insts
        .insert(ii + 1, Inst::IsNil { dst: src, src });
    f.blocks[bi].lines.insert(ii + 1, 0);
    let found: Vec<String> = verify(f, &module.world, n, Stage::Moves)
        .into_iter()
        .map(|v| v.what)
        .collect();
    assert!(
        found.iter().any(|w| w.contains("moved out or released")),
        "{found:?}"
    );
}

#[test]
fn an_operand_moved_and_read_again_is_found() {
    let found = broken(Stage::Moves, |f| {
        let (bi, ii) = find(
            f,
            |i| matches!(i, Inst::Call { args, .. } if !args.is_empty()),
        );
        let Inst::Call { args, moved, .. } = &mut f.blocks[bi].insts[ii] else {
            unreachable!()
        };
        // The first argument moved, and read once more after the call.
        *moved |= 1;
        let a = args[0];
        f.blocks[bi]
            .insts
            .insert(ii + 1, Inst::IsNil { dst: a, src: a });
        f.blocks[bi].lines.insert(ii + 1, 0);
    });
    assert!(
        found.iter().any(|w| w.contains("moved out or released")),
        "{found:?}"
    );
}

#[test]
fn a_take_into_itself_is_found() {
    let found = broken(Stage::Moves, |f| {
        let Inst::Take { dst, src } = first_inst(f, |i| matches!(i, Inst::Take { .. })) else {
            unreachable!()
        };
        *dst = *src;
    });
    assert!(found.iter().any(|w| w.contains("into itself")), "{found:?}");
}

// ----- Borrows (D) and register sharing (E) -----

#[test]
fn a_write_of_a_borrowed_element_register_is_found() {
    let mut module = common::lower(
        "class P\n  @v: Int\n  def initialize(@v: Int) end\n  def v -> Int = @v\nend\n\
         def s(ps: Array[P]) -> Int\n  t = 0\n  ps.each { |q| t += q.v }\n  t\nend\n\
         p s([P.new(1), P.new(2)])\n",
    );
    let n = module.functions.len();
    let f = module
        .functions
        .iter_mut()
        .find(|f| f.name == "main#s")
        .unwrap();
    let (bi, ii) = find(f, |i| matches!(i, Inst::ArrayGetReg { borrow: true, .. }));
    let Inst::ArrayGetReg { dst, .. } = f.blocks[bi].insts[ii] else {
        unreachable!()
    };
    // (Checked up to register sharing, see `verify::Checker::borrows`:
    // the final QIR's moves are too early there, and not the point.)
    let world = &module.world;
    let borrow_found = |f: &quarz_ir::Function| -> Vec<String> {
        verify(f, world, n, Stage::Regshare)
            .into_iter()
            .map(|v| v.what)
            .filter(|w| w.contains("borrow"))
            .collect()
    };
    assert!(borrow_found(f).is_empty());
    f.blocks[bi]
        .insts
        .insert(ii + 1, Inst::LoadConst { dst, idx: 0 });
    f.blocks[bi].lines.insert(ii + 1, 0);
    let found = borrow_found(f);
    assert!(
        found
            .iter()
            .any(|w| w.contains("a borrowed element's register")),
        "{found:?}"
    );
}

/// The lowered sample, its `<main>`'s index and the identity map of its
/// registers.
fn regshare_sample() -> (quarz_ir::Module, usize, Vec<u32>) {
    let module = common::lower(SAMPLE);
    let main = module.units.last().unwrap().body as usize;
    let map: Vec<u32> = (0..module.functions[main].nregs).collect();
    (module, main, map)
}

fn regshare_found(
    old: &quarz_ir::Function,
    new: &quarz_ir::Function,
    map: &[u32],
    world: &quarz_ir::RtWorld,
) -> Vec<String> {
    quarz_lower::verify::regshare(old, new, map, world)
        .into_iter()
        .map(|v| v.what)
        .collect()
}

#[test]
fn sharing_a_counted_and_a_number_register_is_found() {
    let (module, main, mut map) = regshare_sample();
    let f = &module.functions[main];
    let heap = quarz_ir::live::heap_possible(f, &module.world.methods);
    let mentioned = |r: u32| {
        f.blocks
            .iter()
            .flat_map(|b| &b.insts)
            .any(|i| i.defs().contains(&r) || i.uses().contains(&r))
    };
    let counted = (0..f.nregs)
        .find(|r| heap[*r as usize] && mentioned(*r))
        .unwrap();
    let number = (0..f.nregs)
        .find(|r| !heap[*r as usize] && mentioned(*r))
        .unwrap();
    map[number as usize] = counted;
    let new = quarz_lower::verify::renumber(f, &map);
    let found = regshare_found(f, &new, &map, &module.world);
    assert!(
        found
            .iter()
            .any(|w| w.contains("a counted and a non-counted")),
        "{found:?}"
    );
}

#[test]
fn a_result_sharing_an_operand_is_found() {
    let (module, main, mut map) = regshare_sample();
    let f = &module.functions[main];
    let (dst, lhs) = f
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .find_map(|i| match i {
            Inst::BinOp { dst, lhs, .. } if dst != lhs => Some((*dst, *lhs)),
            _ => None,
        })
        .unwrap();
    map[dst as usize] = lhs;
    let new = quarz_lower::verify::renumber(f, &map);
    let found = regshare_found(f, &new, &map, &module.world);
    assert!(
        found.iter().any(|w| w.contains("shares with its operand")),
        "{found:?}"
    );
}

#[test]
fn a_clear_left_out_is_found() {
    let (module, main, map) = regshare_sample();
    let f = &module.functions[main];
    let heap = quarz_ir::live::heap_possible(f, &module.world.methods);
    let mut new = f.clone();
    let (bi, ii) = find(
        &new,
        |i| matches!(i, Inst::ClearRegs { from, to } if (*from..*to).any(|r| heap[r as usize])),
    );
    new.blocks[bi].insts.remove(ii);
    new.blocks[bi].lines.remove(ii);
    let found = regshare_found(f, &new, &map, &module.world);
    assert!(
        found.iter().any(|w| w.contains("no longer clears")),
        "{found:?}"
    );
}

#[test]
fn two_live_registers_sharing_are_found() {
    let (module, main, mut map) = regshare_sample();
    let f = &module.functions[main];
    let heap = quarz_ir::live::heap_possible(f, &module.world.methods);
    let live = quarz_ir::live::liveness(f);
    // Two registers of one kind live at once.
    let points = (0..f.blocks.len()).flat_map(|b| (0..live.points(b)).map(move |i| (b, i)));
    let (a, b) = points
        .map(|(b, i)| live.at(b, i))
        .find_map(|at| {
            let regs: Vec<u32> = (0..f.nregs).filter(|r| at.has(*r)).collect();
            regs.iter().find_map(|a| {
                regs.iter()
                    .find(|b| a < *b && heap[*a as usize] == heap[**b as usize])
                    .map(|b| (*a, *b))
            })
        })
        .unwrap();
    map[b as usize] = a;
    let new = quarz_lower::verify::renumber(f, &map);
    let found = regshare_found(f, &new, &map, &module.world);
    assert!(
        found
            .iter()
            .any(|w| w.contains(&format!("r{a} and r{b}, both live"))),
        "{found:?}"
    );
}

#[test]
fn a_release_redirected_to_another_variable_is_found() {
    let (module, main, _) = regshare_sample();
    let f = &module.functions[main];
    assert!(quarz_lower::verify::copyprop_round(f, f, &[]).is_empty());
    let (bi, ii) = find(f, |i| matches!(i, Inst::Release { .. }));
    let Inst::Release { src } = f.blocks[bi].insts[ii] else {
        unreachable!()
    };
    let other = (0..f.nregs).find(|r| *r != src).unwrap();
    let mut new = f.clone();
    new.blocks[bi].insts[ii] = Inst::Release { src: other };
    let found = round_found(f, &new, &[]);
    assert!(
        found.iter().any(|w| w.contains(&format!(
            "a read of r{src} redirected to r{other} that no deleted copy explains"
        ))),
        "{found:?}"
    );
}

#[test]
fn a_release_removed_without_its_copy_is_found() {
    let (module, main, _) = regshare_sample();
    let f = &module.functions[main];
    let (bi, ii) = find(f, |i| matches!(i, Inst::Release { .. }));
    let mut new = f.clone();
    new.blocks[bi].insts.remove(ii);
    new.blocks[bi].lines.remove(ii);
    let found = round_found(f, &new, &[(bi, ii)]);
    assert!(
        found
            .iter()
            .any(|w| w.contains("a release deleted that no deleted copy explains")),
        "{found:?}"
    );
}

// ----- Copy propagation, one round at a time (#1816, #1820) -----

/// #1971: a register written in a handler over a variable that lives on
/// there, up to the clear that ends it.
#[test]
fn a_write_over_a_variable_that_lives_on_in_a_handler_is_found() {
    let caught = Inst::CatchAny { dst: 3 };
    let clear = Inst::ClearRegs { from: 1, to: 2 };
    let f = one_block(
        vec![
            caught,
            Inst::Move { dst: 4, src: 1 },
            Inst::SelfRef { dst: 5 },
            clear,
            Inst::SelfRef { dst: 6 },
        ],
        6,
    );
    // (`r1` is held from the start to the clear.)
    let held = vec![vec![(1, 3)]];
    let found = |shares: Option<usize>| {
        let mut map: Vec<u32> = (0..f.nregs).collect();
        if let Some(r) = shares {
            map[r] = 1;
        }
        !quarz_lower::verify::kept_in_handlers(&f, &map, &held).is_empty()
    };
    assert!(!found(None));
    assert!(found(Some(3)), "the catch");
    assert!(found(Some(5)), "a write in the handler");
    // A copy of it holds the same value; after the clear nothing is held.
    assert!(!found(Some(4)));
    assert!(!found(Some(6)));
}

/// #2039: where an `ensure` body copied for a jump starts, nothing the
/// covered code made may still hold a value but what is kept: a write
/// that one path does not clear is found, one cleared on every path is
/// not, nor one on a path that does not reach the body.
#[test]
fn a_value_left_where_a_copied_ensure_body_starts_is_found() {
    use quarz_ir::Term::{Branch, Jump, Return};
    let write = |r| Inst::SelfRef { dst: r };
    let clear = Inst::ClearRegs { from: 2, to: 5 };
    let branch = Branch {
        cond: 1,
        then: 1,
        els: 2,
    };
    // Block 3 is the body's entry, for the registers 2..5 but r4, kept.
    let found = |b1: Vec<Inst>, b2: Vec<Inst>, b2_to: u32| {
        let mut f = blocks(vec![
            (vec![write(1), write(2), write(4)], branch.clone(), None),
            (b1, Jump(3), None),
            (b2, Jump(b2_to), None),
            (vec![], Return(1), None),
            (vec![], Return(1), None),
        ]);
        f.ensure_entries = vec![quarz_ir::EnsureEntry {
            block: 3,
            from: 2,
            to: 5,
            keep: vec![4],
        }];
        let heap = vec![true; f.nregs as usize];
        let found = quarz_lower::verify::ensure_entries(&f, &heap);
        found.iter().map(|v| v.what.clone()).collect::<Vec<_>>()
    };
    // Cleared on both paths; r1 is out of the range.
    assert!(found(vec![clear.clone()], vec![clear.clone()], 3).is_empty());
    // One path does not clear r2 (nor r4, which is kept); one writes r3
    // after its clear.
    let left = found(vec![clear.clone()], vec![], 3);
    assert!(
        left.len() == 1 && left[0].starts_with("r2 may hold"),
        "{left:?}"
    );
    let late = found(vec![clear.clone(), write(3)], vec![clear.clone()], 3);
    assert!(
        late.len() == 1 && late[0].starts_with("r3 may hold"),
        "{late:?}"
    );
    // The path that leaves r2 and r3 written does not reach the body.
    assert!(found(vec![clear.clone()], vec![write(3)], 4).is_empty());
    // A release and a move out leave nil as a clear does.
    let ended = vec![Inst::Release { src: 2 }];
    let moved = vec![Inst::Take { dst: 1, src: 2 }];
    assert!(found(ended, moved, 3).is_empty());
}

/// #2098: where a handler's code starts, nothing the code it covers made
/// may still hold an observed value: also not what the code under a
/// `rescue` clause in between made, which reaches the outer handler past
/// that clause's own clears. A value the handler may find is not reported:
/// a variable that lives on, one it reads, one made before the region.
#[test]
fn a_value_left_where_a_handler_starts_is_found() {
    use quarz_ir::HandlerKind::{Ensure, Rescue};
    use quarz_ir::Term::{Jump, Raise, Resume, Return};
    // (May raise, and writes its `dst`.)
    let index = |dst| Inst::ArrayIndex {
        dst,
        arr: 0,
        index: 2,
        word: None,
        plain: false,
    };
    let clear = |from, to| Inst::ClearRegs { from, to };
    let module = common::lower(SAMPLE);
    let observable = vec![true; module.world.classes.len()];
    // Block 1, which makes r1 and may raise after, and r11, which it
    // holds only once nothing raises any more, is under the inner handler
    // (block 3, `inner`), which is
    // under the outer one (block 4) with block 2, where what block 1 made
    // is cleared when it ends normally; block 5 is under none.
    let function = |inner, first: Vec<Inst>, in3: Vec<Inst>, in4: Vec<Inst>| {
        let outer = Some(quarz_ir::Handler {
            block: 4,
            kind: Ensure,
        });
        let catch = match inner {
            Rescue => Inst::CatchException { dst: 6 },
            Ensure => Inst::CatchAny { dst: 6 },
        };
        let term = if inner == Rescue { Raise(6) } else { Resume(6) };
        let inner = Some(quarz_ir::Handler {
            block: 3,
            kind: inner,
        });
        blocks(vec![
            (first, Jump(1), None),
            (vec![index(1), index(11)], Jump(2), inner),
            (vec![clear(1, 2), clear(11, 12), index(5)], Jump(5), outer),
            ([vec![catch], in3].concat(), term, outer),
            (
                [vec![Inst::CatchAny { dst: 7 }], in4].concat(),
                Resume(7),
                None,
            ),
            (vec![index(8)], Return(8), None),
        ])
    };
    let found = |f: &quarz_ir::Function| {
        let found = quarz_lower::verify::handler_entries(f, &module.world, &observable);
        (found.iter())
            .map(|v| format!("b{}: {}", v.block, &v.what[..11]))
            .collect::<Vec<_>>()
    };
    let covered = quarz_lower::verify::covered_by(&function(Rescue, vec![], vec![], vec![]), 4);
    assert_eq!(covered, [false, true, true, true, false, false]);
    let inner = quarz_lower::verify::covered_by(&function(Rescue, vec![], vec![], vec![]), 3);
    assert_eq!(inner, [false, true, false, false, false, false]);
    // The outer handler clears all that its region made; r8 is written
    // on a path that does not reach it.
    let all = function(Rescue, vec![], vec![clear(1, 2)], vec![clear(1, 7)]);
    assert!(found(&all).is_empty(), "{:?}", found(&all));
    // It clears what the blocks naming it made only: r1 comes past the
    // inner clause, whose clear a flow that is no exception does not run.
    let left = found(&function(
        Rescue,
        vec![],
        vec![clear(1, 2)],
        vec![clear(5, 7)],
    ));
    assert!(left.len() == 1 && left[0] == "b4: r1 may hold", "{left:?}");
    // Under an outer `rescue` clause the same is not found: a flow that
    // is no exception does not enter a clause, and an exception ran the
    // inner clause's clear on its way.
    let mut clause = function(Rescue, vec![], vec![clear(1, 2)], vec![clear(5, 7)]);
    for b in &mut clause.blocks {
        if let Some(h) = b.handler.as_mut().filter(|h| h.block == 4) {
            h.kind = Rescue;
        }
    }
    clause.blocks[4].insts[0] = Inst::CatchException { dst: 7 };
    clause.blocks[4].term = Raise(7);
    assert!(found(&clause).is_empty(), "{:?}", found(&clause));
    // An inner `ensure` catches every flow: its clear is enough.
    let caught = function(Ensure, vec![], vec![clear(1, 2)], vec![clear(5, 7)]);
    assert!(found(&caught).is_empty(), "{:?}", found(&caught));
    // Without it both handlers find r1 (and neither r11, which the
    // last instruction that may raise did not write).
    let kept = found(&function(Ensure, vec![], vec![], vec![clear(5, 7)]));
    assert_eq!(kept, ["b3: r1 may hold", "b4: r1 may hold"]);
    // What code under the inner handler left when it ended normally is
    // found too, where later code under the outer handler raises.
    let mut later = function(Ensure, vec![], vec![clear(1, 2)], vec![clear(5, 7)]);
    later.blocks[2].insts.remove(0);
    later.blocks[2].lines.remove(0);
    let later = found(&later);
    assert!(
        later.len() == 1 && later[0] == "b4: r1 may hold",
        "{later:?}"
    );
    // Read by the handler: its reader answers for it.
    let read = Inst::Move { dst: 9, src: 1 };
    let reads = function(Rescue, vec![], vec![], vec![clear(5, 7), read]);
    assert!(found(&reads).is_empty(), "{:?}", found(&reads));
    // A variable of the scope the handler is in lives on.
    let mut var = function(Rescue, vec![], vec![], vec![clear(5, 7)]);
    var.scopes = vec![quarz_ir::Scope {
        from: 0,
        to: 12,
        vars: vec![1],
        lent: Vec::new(),
        renamed: Vec::new(),
    }];
    assert!(found(&var).is_empty(), "{:?}", found(&var));
    // A register of a scope around the handler's: a statement there is
    // still being evaluated.
    let mut around = function(Rescue, vec![], vec![], vec![clear(5, 7)]);
    around.scopes = vec![
        quarz_ir::Scope {
            from: 2,
            to: 12,
            vars: vec![],
            lent: Vec::new(),
            renamed: Vec::new(),
        },
        quarz_ir::Scope {
            from: 0,
            to: 2,
            vars: vec![],
            lent: Vec::new(),
            renamed: Vec::new(),
        },
    ];
    assert!(found(&around).is_empty(), "{:?}", found(&around));
    // Made before the region and not written in it: r10 is not asked
    // about, though it holds a value at the handler.
    let before = function(
        Rescue,
        vec![index(10)],
        vec![clear(1, 2)],
        vec![clear(1, 7)],
    );
    assert!(found(&before).is_empty(), "{:?}", found(&before));
}

/// #1971: a scope that names a register the function does not have, and
/// one left once `regshare` renumbered the registers.
#[test]
fn a_scope_out_of_step_with_the_registers_is_found() {
    let module = common::lower(SAMPLE);
    let found = |scope: quarz_ir::Scope, stage| {
        let mut f = one_block(vec![Inst::SelfRef { dst: 1 }], 1);
        f.scopes = vec![scope];
        verify(&f, &module.world, module.functions.len(), stage)
            .iter()
            .any(|v| v.what.contains("scope"))
    };
    let scope = |from, to, vars: &[u32]| quarz_ir::Scope {
        from,
        to,
        vars: vars.to_vec(),
        lent: Vec::new(),
        renamed: Vec::new(),
    };
    assert!(!found(scope(0, 12, &[1]), Stage::Release));
    assert!(found(scope(0, 13, &[1]), Stage::Release));
    assert!(found(scope(0, 12, &[12]), Stage::Release));
    assert!(found(scope(3, 2, &[]), Stage::Release));
    assert!(found(scope(0, 12, &[1]), Stage::Regshare));
}

/// #1971: a round that deletes a variable's copy without saying that its
/// source holds the variable now.
#[test]
fn a_round_that_loses_a_scopes_variable_is_found() {
    let set = Inst::SelfRef { dst: 1 };
    let copy = Inst::Move { dst: 2, src: 1 };
    let mut old = one_block(vec![set, copy], 2);
    old.scopes = vec![quarz_ir::Scope {
        from: 0,
        to: 12,
        vars: vec![2],
        lent: Vec::new(),
        renamed: Vec::new(),
    }];
    let (rounds, new) = quarz_lower::copyprop_rounds(&old);
    assert_eq!(rounds.len(), 1);
    assert_eq!(new.scopes[0].vars, [2, 1]);
    assert!(round_found(&old, &new, &rounds[0].1).is_empty());
    let mut wrong = new.clone();
    wrong.scopes = old.scopes.clone();
    let found = round_found(&old, &wrong, &rounds[0].1);
    assert!(found.iter().any(|w| w.contains("the scopes")), "{found:?}");
    // #2140: the source is the scope's through the removed copy alone,
    // from the place the copy stood (the block's end, here); a round
    // that says another place, or none, is found.
    assert_eq!(new.scopes[0].renamed, [(1, 0, 1)]);
    for places in [vec![], vec![(1, 0, 0)]] {
        let mut wrong = new.clone();
        wrong.scopes[0].renamed = places;
        let found = round_found(&old, &wrong, &rounds[0].1);
        assert!(found.iter().any(|w| w.contains("the scopes")), "{found:?}");
    }
}

/// What `copyprop_round` reports of `new` as `old` without `deleted`.
fn round_found(
    old: &quarz_ir::Function,
    new: &quarz_ir::Function,
    deleted: &[(usize, usize)],
) -> Vec<String> {
    quarz_lower::verify::copyprop_round(old, new, deleted)
        .into_iter()
        .map(|v| v.what)
        .collect()
}

/// A function of one block: `insts`, then `Return(ret)`.
fn one_block(insts: Vec<Inst>, ret: u32) -> quarz_ir::Function {
    blocks(vec![(insts, quarz_ir::Term::Return(ret), None)])
}

/// A function of these blocks: instructions, terminator, handler. Every
/// instruction is on line 1, so one written with an instruction removed
/// pairs with the original by its lines.
fn blocks(bs: Vec<(Vec<Inst>, quarz_ir::Term, Option<quarz_ir::Handler>)>) -> quarz_ir::Function {
    let mut f = quarz_ir::Function::new("f".into(), quarz_ir::FuncKind::TopLevel, 0);
    f.nregs = 12;
    f.blocks = bs
        .into_iter()
        .map(|(insts, term, handler)| quarz_ir::Block {
            lines: vec![1; insts.len()],
            insts,
            term,
            handler,
            ..Default::default()
        })
        .collect();
    f
}

/// Every site of `f` a round may delete: its moves between two
/// registers and its releases.
fn deletable(f: &quarz_ir::Function) -> Vec<(usize, usize)> {
    f.blocks
        .iter()
        .enumerate()
        .flat_map(|(bi, b)| {
            b.insts
                .iter()
                .enumerate()
                .filter_map(move |(ii, i)| match i {
                    Inst::Move { dst, src } if dst != src => Some((bi, ii)),
                    Inst::Release { .. } => Some((bi, ii)),
                    _ => None,
                })
        })
        .collect()
}

/// `wrong` is reported as one round from `old`, whatever sites it says
/// it deleted: no explanation is accepted. For some witness the report
/// is not a structural one: `wrong` is `old` with sites deleted and reads
/// renamed, refused for what it does.
fn reported_for_every_witness(old: &quarz_ir::Function, wrong: &quarz_ir::Function) {
    reported_with(old, wrong, true)
}

/// The same, with `fit` saying whether `wrong` must fit `old`'s
/// structure for some witness.
fn reported_with(old: &quarz_ir::Function, wrong: &quarz_ir::Function, fit: bool) {
    let sites = deletable(old);
    assert!(sites.len() < 16);
    let mut fits = false;
    for mask in 0u32..(1 << sites.len()) {
        let x: Vec<(usize, usize)> = (0..sites.len())
            .filter(|k| mask & (1 << k) != 0)
            .map(|k| sites[k])
            .collect();
        let found = round_found(old, wrong, &x);
        assert!(!found.is_empty(), "accepted with {x:?}");
        fits |= !found.iter().any(|w| {
            w.contains("is not as it was")
                || w.contains("instructions kept")
                || w.contains("changed")
                || w.contains("only copies between two registers and releases are")
        });
    }
    assert!(fits || !fit, "refused only for its structure");
}

/// The real rounds from `old`, each accepted against its input; the
/// inputs of the rounds and the last function.
fn real_rounds(old: &quarz_ir::Function) -> (Vec<quarz_ir::Function>, quarz_ir::Function) {
    let (rounds, last) = quarz_lower::copyprop_rounds(old);
    let mut inputs: Vec<quarz_ir::Function> = rounds.iter().map(|(f, _)| f.clone()).collect();
    for (k, (input, deleted)) in rounds.iter().enumerate() {
        let output = inputs.get(k + 1).unwrap_or(&last);
        let found = round_found(input, output, deleted);
        assert!(found.is_empty(), "round {}: {found:?}", k + 1);
    }
    inputs.push(last.clone());
    (inputs, last)
}

/// `wrong` is reported from `old` and from every function the real
/// rounds go through on the way (a wrong rewrite has a refused step on
/// every chain; these are the chains the pass takes). From `old`, it is
/// refused for what it does; from a later function, perhaps for its
/// structure.
fn reported_on_the_way(old: &quarz_ir::Function, wrong: &quarz_ir::Function) {
    let (inputs, _) = real_rounds(old);
    reported_for_every_witness(old, wrong);
    for f in &inputs {
        if f.blocks[0].insts != wrong.blocks[0].insts || f.blocks[0].term != wrong.blocks[0].term {
            reported_with(f, wrong, false);
        }
    }
}

use Inst::{Arg, IsNil, Move, Release, SelfRef};

/// `self` in r1, read besides (as the inlined call's receiver was), an
/// argument in r5 and another in r9.
fn prefix() -> Vec<Inst> {
    vec![
        SelfRef { dst: 1 },
        IsNil { dst: 2, src: 1 },
        Arg { dst: 5, index: 0 },
        Arg { dst: 9, index: 1 },
    ]
}

fn with_prefix(rest: Vec<Inst>, ret: u32) -> quarz_ir::Function {
    let mut insts = prefix();
    insts.extend(rest);
    one_block(insts, ret)
}

/// The variable of an inlined `x = dup; x = self; x` (#1816): `r5` the
/// copy `dup` made, `r1` `self`.
fn dup_then_self(ret: u32) -> quarz_ir::Function {
    with_prefix(
        vec![
            Move { dst: 6, src: 5 },
            Move { dst: 7, src: 1 },
            Release { src: 6 },
            Move { dst: 6, src: 7 },
            Move { dst: 8, src: 6 },
            Release { src: 6 },
        ],
        ret,
    )
}

/// #1816: its program lowers with the verifier on, which checks each
/// round (the old check reported the release of `r5` as one of the
/// wrong register).
#[test]
fn a_variable_assigned_dup_then_self_lowers() {
    let module = common::lower(
        "class A\n  def initialize; end\n  def cp -> A\n    x = dup\n    x = self\n    x\n  end\nend\nputs A.new.cp.nil?\n",
    );
    assert!(!module.functions.is_empty());
}

/// #1816's shape by the real rounds, each accepted: the first removes
/// the copies into `r6` (its release going to `r5`, read nowhere else)
/// and `r7`, leaving `Move 6 <- 1`, which a later round sees as it is.
#[test]
fn dup_then_self_is_accepted_round_by_round() {
    let (inputs, _) = real_rounds(&dup_then_self(8));
    assert!(inputs.len() >= 2, "{}", inputs.len());
    assert_eq!(
        inputs[1].blocks[0].insts[4..],
        [
            Release { src: 5 },
            Move { dst: 6, src: 1 },
            Move { dst: 8, src: 6 },
            Release { src: 6 }
        ]
    );
}

/// Section 6 of the plan: `Move d <- s; Move s <- x; use d`, the second
/// move dead. The first round deletes it; the second then deletes the
/// copy, `d`'s read going to `s`, which a check against the first
/// function would refuse (`s` is written between there).
#[test]
fn a_copy_freed_by_an_earlier_round_is_accepted() {
    let (_, last) = real_rounds(&with_prefix(
        vec![
            Move { dst: 6, src: 5 },
            Move { dst: 5, src: 9 },
            IsNil { dst: 3, src: 6 },
        ],
        3,
    ));
    assert_eq!(last.blocks[0].insts[4..], [IsNil { dst: 3, src: 5 }]);
}

/// C3: `Move m <- s; Move d <- m; Move m <- 9; Release d`: whatever the
/// rounds make of it, each is accepted.
#[test]
fn a_chain_whose_link_is_rewritten_is_accepted_round_by_round() {
    real_rounds(&with_prefix(
        vec![
            Move { dst: 6, src: 5 },
            Move { dst: 7, src: 6 },
            Move { dst: 6, src: 9 },
            Release { src: 7 },
        ],
        5,
    ));
}

/// #1821's planted pair: `r5` returned, so read after the release
/// redirected to it.
#[test]
fn a_release_redirected_to_a_source_read_after_is_found() {
    let wrong = with_prefix(
        vec![
            Release { src: 5 },
            Move { dst: 6, src: 1 },
            Move { dst: 8, src: 6 },
            Release { src: 6 },
        ],
        5,
    );
    reported_on_the_way(&dup_then_self(5), &wrong);
}

/// #1821's reader's pair: `r6` is written again before the release, so
/// the release ends `self`'s copy, not `r5`'s.
#[test]
fn a_release_of_an_overwritten_copys_source_is_found() {
    let old = with_prefix(
        vec![
            Move { dst: 6, src: 5 },
            Move { dst: 7, src: 1 },
            Move { dst: 6, src: 7 },
            Move { dst: 8, src: 6 },
            Release { src: 6 },
        ],
        8,
    );
    let wrong = with_prefix(
        vec![
            Move { dst: 6, src: 1 },
            Move { dst: 8, src: 6 },
            Release { src: 5 },
        ],
        8,
    );
    reported_on_the_way(&old, &wrong);
}

/// P2 of #1821's reader: the first copy released before `r6` is written
/// again; the second release is not `r5`'s.
#[test]
fn a_second_release_moved_to_the_first_copys_source_is_found() {
    let old = with_prefix(
        vec![
            Move { dst: 6, src: 5 },
            Release { src: 6 },
            Move { dst: 7, src: 1 },
            Move { dst: 6, src: 7 },
            Move { dst: 8, src: 6 },
            Release { src: 6 },
        ],
        8,
    );
    let wrong = with_prefix(
        vec![
            Release { src: 6 },
            Move { dst: 6, src: 1 },
            Move { dst: 8, src: 6 },
            Release { src: 5 },
        ],
        8,
    );
    reported_on_the_way(&old, &wrong);
}

/// P7: no move into `r6` kept, its release moved to the overwritten
/// copy's source.
#[test]
fn a_release_moved_past_a_second_copy_is_found() {
    let old = with_prefix(
        vec![
            Move { dst: 6, src: 5 },
            Move { dst: 6, src: 9 },
            Move { dst: 8, src: 6 },
            Release { src: 6 },
        ],
        8,
    );
    let wrong = with_prefix(vec![Move { dst: 8, src: 9 }, Release { src: 5 }], 8);
    reported_on_the_way(&old, &wrong);
}

/// C1: the source written again before the release.
#[test]
fn a_release_moved_to_a_source_written_since_is_found() {
    let old = with_prefix(
        vec![
            Move { dst: 6, src: 5 },
            Move { dst: 5, src: 9 },
            Release { src: 6 },
        ],
        1,
    );
    let wrong = with_prefix(vec![Move { dst: 5, src: 9 }, Release { src: 5 }], 1);
    reported_on_the_way(&old, &wrong);
}

/// C2: the copy's register written by another instruction before the
/// release.
#[test]
fn a_release_past_another_write_of_the_copy_is_found() {
    let old = with_prefix(
        vec![
            Move { dst: 6, src: 5 },
            IsNil { dst: 6, src: 9 },
            Release { src: 6 },
        ],
        1,
    );
    let wrong = with_prefix(vec![IsNil { dst: 6, src: 9 }, Release { src: 5 }], 1);
    reported_on_the_way(&old, &wrong);
}

/// The double release: the copy's release moved to a source released
/// again after it.
#[test]
fn a_release_moved_to_a_source_released_again_is_found() {
    let old = with_prefix(
        vec![
            Move { dst: 6, src: 5 },
            Release { src: 6 },
            IsNil { dst: 3, src: 9 },
            Release { src: 5 },
        ],
        3,
    );
    let wrong = with_prefix(
        vec![
            Release { src: 5 },
            IsNil { dst: 3, src: 9 },
            Release { src: 5 },
        ],
        3,
    );
    reported_on_the_way(&old, &wrong);
}

/// #1820's two rewrites: a kept move's source holding another value.
#[test]
fn a_kept_move_from_a_register_holding_another_value_is_found() {
    let old = with_prefix(
        vec![
            Move { dst: 6, src: 5 },
            Move { dst: 7, src: 1 },
            Release { src: 6 },
            Move { dst: 1, src: 9 },
            Move { dst: 6, src: 7 },
            Move { dst: 8, src: 6 },
            Release { src: 6 },
        ],
        8,
    );
    // `r6` gets `r9`'s value where it had `self`'s.
    let wrong = with_prefix(
        vec![
            Release { src: 5 },
            Move { dst: 1, src: 9 },
            Move { dst: 6, src: 1 },
            Move { dst: 8, src: 6 },
            Release { src: 6 },
        ],
        8,
    );
    reported_on_the_way(&old, &wrong);
    // The other chain's source put where the second copy was.
    let wrong = with_prefix(
        vec![
            Move { dst: 1, src: 9 },
            Move { dst: 6, src: 5 },
            Move { dst: 8, src: 6 },
            Release { src: 6 },
        ],
        8,
    );
    reported_on_the_way(&old, &wrong);
}

/// #1824: the array an `ArrayPushWord` appends to is changed in place,
/// as an `ArrayPush`'s is, so its copy stays: the pass makes no round of
/// it, and a round that pushes onto the copy's source is refused.
#[test]
fn a_copy_an_array_push_word_appends_to_is_kept() {
    let push = |arr| Inst::ArrayPushWord {
        arr,
        src: 9,
        float: false,
    };
    let old = with_prefix(vec![Move { dst: 6, src: 5 }, push(6)], 6);
    let (rounds, last) = quarz_lower::copyprop_rounds(&old);
    assert!(rounds.is_empty(), "{} rounds", rounds.len());
    assert_eq!(last.blocks[0].insts, old.blocks[0].insts);
    reported_for_every_witness(&old, &with_prefix(vec![push(5)], 6));
}

/// #1946's shape: a pass's variable `r6` copies `r5` (a parameter,
/// released at the exit, so read after everything here) in a region
/// whose handler (block 3) releases and clears it on entry, as the pass's
/// end does. `branch` replaces the region's terminator (with blocks 4
/// and 5 appended), `handler` the handler's instructions before its
/// release of `r6`, and `handler_to` where the handler goes.
fn pass_under_handler(
    branch: Option<(Vec<Inst>, quarz_ir::Term)>,
    handler: Vec<Inst>,
    handler_to: u32,
    src_released: bool,
) -> quarz_ir::Function {
    use quarz_ir::Term::{Branch, Jump, Return};
    let rescue = Some(quarz_ir::Handler {
        block: 3,
        kind: quarz_ir::HandlerKind::Rescue,
    });
    let pass_end = vec![Release { src: 6 }, Inst::ClearRegs { from: 6, to: 7 }];
    let mut region = vec![Move { dst: 6, src: 5 }, IsNil { dst: 2, src: 6 }];
    let region_term = if branch.is_some() {
        Branch {
            cond: 2,
            then: 4,
            els: 5,
        }
    } else {
        region.extend(pass_end.clone());
        Jump(2)
    };
    let exit = if src_released {
        vec![Release { src: 5 }]
    } else {
        vec![]
    };
    let mut handler_insts = vec![Inst::CatchException { dst: 8 }];
    handler_insts.extend(handler);
    handler_insts.extend(pass_end.clone());
    let mut bs = vec![
        (
            vec![Arg { dst: 5, index: 0 }, Arg { dst: 9, index: 1 }],
            Jump(1),
            None,
        ),
        (region, region_term, rescue),
        (exit, Return(2), None),
        (handler_insts, Jump(handler_to), None),
    ];
    if let Some((insts, term)) = branch {
        bs.push((insts, term, rescue));
        bs.push((pass_end, Jump(2), rescue));
    }
    blocks(bs)
}

/// Whether `f` still copies `r5` into `r6`.
fn copies_5_into_6(f: &quarz_ir::Function) -> bool {
    f.blocks
        .iter()
        .flat_map(|b| &b.insts)
        .any(|i| *i == Move { dst: 6, src: 5 })
}

/// `old` without its copy of `r5` into `r6` and every `Release` of `r6`,
/// the copy's other reads going to `r5`: the rewrite the rule allows.
fn without_copy_5_into_6(old: &quarz_ir::Function) -> quarz_ir::Function {
    let mut f = old.clone();
    for b in &mut f.blocks {
        let keep: Vec<bool> = b
            .insts
            .iter()
            .map(|i| *i != Move { dst: 6, src: 5 } && *i != Release { src: 6 })
            .collect();
        let mut k = keep.iter();
        b.insts.retain(|_| *k.next().unwrap());
        let mut k = keep.iter();
        b.lines.retain(|_| *k.next().unwrap());
        for i in &mut b.insts {
            if !matches!(i, Inst::ClearRegs { .. }) {
                i.map_uses(&mut |r| if r == 6 { 5 } else { r });
            }
        }
    }
    f
}

/// #1946 (1): a copy of a live source, released at the pass's end and at
/// the handler's entry, goes with both releases, round by round accepted.
/// Kept, the handler's release would make the copy stay: deleting the
/// copy without it is reported.
#[test]
fn a_handlers_release_of_a_live_sources_copy_goes_with_it() {
    let old = pass_under_handler(None, vec![], 2, true);
    let (_, last) = real_rounds(&old);
    assert!(!copies_5_into_6(&last), "{last:?}");
    assert_eq!(
        format!("{:?}", last.blocks),
        format!("{:?}", without_copy_5_into_6(&old).blocks)
    );
    let mut wrong = without_copy_5_into_6(&old);
    wrong.blocks[3].insts.insert(1, Release { src: 6 });
    wrong.blocks[3].lines.insert(1, 1);
    reported_for_every_witness(&old, &wrong);
}

/// B1 of #1974's review: the same with a block in the handler's region
/// that nothing enters (an `each` lowered in place leaves one, ending in
/// `Unreachable`). No path runs it, so the walk passes it by and the copy
/// still goes; the round is accepted.
#[test]
fn a_covered_block_nothing_enters_does_not_keep_the_copy() {
    let mut old = pass_under_handler(None, vec![], 2, true);
    let rescue = old.blocks[1].handler;
    old.blocks.push(quarz_ir::Block {
        lines: vec![1],
        insts: vec![IsNil { dst: 3, src: 9 }],
        term: quarz_ir::Term::Unreachable,
        handler: rescue,
        ..Default::default()
    });
    let (_, last) = real_rounds(&old);
    assert!(!copies_5_into_6(&last), "{last:?}");
    assert_eq!(
        format!("{:?}", last.blocks),
        format!("{:?}", without_copy_5_into_6(&old).blocks)
    );
}

/// #1946 (2): a copy of a temporary (its source read by nothing after the
/// handler's release): releasing the copy there may end the value, so
/// the copy stays, and deleting it is reported. In the second shape the
/// source is read after the pass's end, but not after the handler,
/// which leaves by a block of its own: only the handler's release
/// keeps the copy.
#[test]
fn a_handlers_release_of_a_temporarys_copy_keeps_it() {
    let mut only_handler = pass_under_handler(None, vec![], 4, true);
    only_handler.blocks.push(quarz_ir::Block {
        term: quarz_ir::Term::Return(2),
        ..Default::default()
    });
    for old in [pass_under_handler(None, vec![], 2, false), only_handler] {
        let (_, last) = real_rounds(&old);
        assert!(copies_5_into_6(&last), "{last:?}");
        reported_for_every_witness(&old, &without_copy_5_into_6(&old));
    }
}

/// #1946 (3): the source reassigned in the region, on a path that only
/// leaves by an exception, while the copy holds: at the handler the copy
/// is the value's last holder, so it stays, and deleting it is reported.
#[test]
fn a_source_reassigned_before_a_raise_keeps_the_copy() {
    let old = pass_under_handler(
        Some((vec![IsNil { dst: 5, src: 9 }], quarz_ir::Term::Raise(9))),
        vec![],
        2,
        true,
    );
    let (_, last) = real_rounds(&old);
    assert!(copies_5_into_6(&last), "{last:?}");
    reported_for_every_witness(&old, &without_copy_5_into_6(&old));
}

/// #1946 (4): the source released before the handler's release of the
/// copy, in the handler, or in the region on a path that raises: the
/// copy stays, and deleting it is reported.
#[test]
fn a_source_released_before_the_handler_keeps_the_copy() {
    for old in [
        pass_under_handler(None, vec![Release { src: 5 }], 2, true),
        pass_under_handler(
            Some((vec![Release { src: 5 }], quarz_ir::Term::Raise(9))),
            vec![],
            2,
            true,
        ),
    ] {
        let (_, last) = real_rounds(&old);
        assert!(copies_5_into_6(&last), "{last:?}");
        reported_for_every_witness(&old, &without_copy_5_into_6(&old));
    }
}

/// #1946 (5): `retry`: the handler goes back into the region, where the
/// copy is made again; the copy and both releases go, round by round
/// accepted.
#[test]
fn a_retried_regions_copy_goes_with_the_handlers_release() {
    let old = pass_under_handler(None, vec![], 1, true);
    let (_, last) = real_rounds(&old);
    assert!(!copies_5_into_6(&last), "{last:?}");
    assert_eq!(
        format!("{:?}", last.blocks),
        format!("{:?}", without_copy_5_into_6(&old).blocks)
    );
}

/// #1946 (3b): the source cleared (`ClearRegs`) on a path that raises:
/// the copy stays, and deleting it is reported.
#[test]
fn a_source_cleared_before_a_raise_keeps_the_copy() {
    let old = pass_under_handler(
        Some((
            vec![Inst::ClearRegs { from: 5, to: 6 }],
            quarz_ir::Term::Raise(9),
        )),
        vec![],
        2,
        true,
    );
    let (_, last) = real_rounds(&old);
    assert!(copies_5_into_6(&last), "{last:?}");
    reported_for_every_witness(&old, &without_copy_5_into_6(&old));
}

/// #1946 (4b): a second-level handler: the region's `rescue` (block 3)
/// reassigns the source and raises again, into an `ensure` (block 4)
/// that releases the copy and goes on to the source's release. The copy
/// is the value's last holder there: it stays, and deleting it is
/// reported.
#[test]
fn a_release_in_an_outer_handler_after_the_source_changed_keeps_the_copy() {
    use quarz_ir::Term::{Jump, Raise, Return};
    let rescue = Some(quarz_ir::Handler {
        block: 3,
        kind: quarz_ir::HandlerKind::Rescue,
    });
    let ensure = Some(quarz_ir::Handler {
        block: 4,
        kind: quarz_ir::HandlerKind::Ensure,
    });
    let old = blocks(vec![
        (
            vec![Arg { dst: 5, index: 0 }, Arg { dst: 9, index: 1 }],
            Jump(1),
            None,
        ),
        (
            vec![
                Move { dst: 6, src: 5 },
                IsNil { dst: 2, src: 6 },
                Release { src: 6 },
                Inst::ClearRegs { from: 6, to: 7 },
            ],
            Jump(2),
            rescue,
        ),
        (vec![Release { src: 5 }], Return(2), None),
        (
            vec![Inst::CatchException { dst: 8 }, IsNil { dst: 5, src: 9 }],
            Raise(8),
            ensure,
        ),
        (
            vec![
                Inst::CatchAny { dst: 10 },
                Release { src: 6 },
                Inst::ClearRegs { from: 6, to: 7 },
            ],
            Jump(2),
            None,
        ),
    ]);
    let (_, last) = real_rounds(&old);
    assert!(copies_5_into_6(&last), "{last:?}");
    reported_for_every_witness(&old, &without_copy_5_into_6(&old));
}

/// #1946 (6): another write of the copy's register reaching the handler
/// (on a path that raises): its release may end that other value, so the
/// copy stays, and deleting it is reported.
#[test]
fn another_write_of_the_copy_reaching_the_handler_keeps_it() {
    let old = pass_under_handler(
        Some((vec![IsNil { dst: 6, src: 9 }], quarz_ir::Term::Raise(9))),
        vec![],
        2,
        true,
    );
    let (_, last) = real_rounds(&old);
    assert!(copies_5_into_6(&last), "{last:?}");
    reported_for_every_witness(&old, &without_copy_5_into_6(&old));
}

/// The structure each round keeps, one change at a time (quarz-lean's
/// round one of #1823).
#[test]
fn a_rounds_structure_is_compared() {
    use quarz_ir::Term;
    let structural = |old: &quarz_ir::Function,
                      new: &quarz_ir::Function,
                      deleted: &[(usize, usize)],
                      what: &str| {
        let found = round_found(old, new, deleted);
        assert!(found.iter().any(|w| w.contains(what)), "{what}: {found:?}");
    };
    let old = with_prefix(vec![Move { dst: 6, src: 5 }, IsNil { dst: 3, src: 6 }], 3);
    let right = with_prefix(vec![IsNil { dst: 3, src: 5 }], 3);
    assert!(round_found(&old, &right, &[(0, 4)]).is_empty());
    // A renamed write: the copy's write renamed with its read.
    let probe = with_prefix(vec![Move { dst: 6, src: 5 }, IsNil { dst: 6, src: 6 }], 6);
    let wrong = with_prefix(vec![IsNil { dst: 5, src: 5 }], 6);
    structural(
        &probe,
        &wrong,
        &[(0, 4)],
        "is not as it was but for its reads",
    );
    // A kept instruction's line.
    let mut wrong = right.clone();
    wrong.blocks[0].lines[4] = 2;
    structural(
        &old,
        &wrong,
        &[(0, 4)],
        "is not as it was but for its reads",
    );
    // Fewer lines than instructions (the tail would go unpaired).
    let mut wrong = right.clone();
    wrong.blocks[0].lines.pop();
    structural(&old, &wrong, &[(0, 4)], "lines are not one per instruction");
    // The handler, the terminator's line, the terminator.
    let mut wrong = right.clone();
    wrong.blocks[0].handler = Some(quarz_ir::Handler {
        block: 0,
        kind: quarz_ir::HandlerKind::Rescue,
    });
    structural(
        &old,
        &wrong,
        &[(0, 4)],
        "handler or terminator line changed",
    );
    let mut wrong = right.clone();
    wrong.blocks[0].term_line = 7;
    structural(
        &old,
        &wrong,
        &[(0, 4)],
        "handler or terminator line changed",
    );
    let mut wrong = right.clone();
    wrong.blocks[0].term = Term::Jump(0);
    structural(&old, &wrong, &[(0, 4)], "the terminator is not as it was");
    // The function's own fields.
    let mut wrong = right.clone();
    wrong.nregs += 1;
    structural(
        &old,
        &wrong,
        &[(0, 4)],
        "the function's fields or its blocks changed",
    );
    let mut wrong = right.clone();
    wrong.arity = 3;
    structural(
        &old,
        &wrong,
        &[(0, 4)],
        "the function's fields or its blocks changed",
    );
    let mut wrong = right.clone();
    wrong.frame_size = 9;
    structural(
        &old,
        &wrong,
        &[(0, 4)],
        "the function's fields or its blocks changed",
    );
    let mut wrong = right.clone();
    wrong.name = "g".into();
    structural(
        &old,
        &wrong,
        &[(0, 4)],
        "the function's fields or its blocks changed",
    );
    // Two deleted moves into one register.
    let old2 = with_prefix(
        vec![
            Move { dst: 6, src: 5 },
            Move { dst: 6, src: 9 },
            IsNil { dst: 3, src: 6 },
        ],
        3,
    );
    let wrong = with_prefix(vec![IsNil { dst: 3, src: 9 }], 3);
    structural(
        &old2,
        &wrong,
        &[(0, 4), (0, 5)],
        "two deleted moves write one register",
    );
    // A move of a register to itself is no copy to delete.
    let old3 = with_prefix(vec![Move { dst: 5, src: 5 }, IsNil { dst: 3, src: 5 }], 3);
    let wrong = with_prefix(vec![IsNil { dst: 3, src: 5 }], 3);
    structural(
        &old3,
        &wrong,
        &[(0, 4)],
        "only copies between two registers and releases are",
    );
}

/// A release the copy's removal must drop (the source is read after it,
/// so it may not release the source), kept instead.
#[test]
fn a_release_kept_where_it_must_go_is_found() {
    let old = with_prefix(
        vec![
            Move { dst: 6, src: 5 },
            Release { src: 6 },
            IsNil { dst: 3, src: 5 },
        ],
        3,
    );
    let wrong = with_prefix(vec![Release { src: 6 }, IsNil { dst: 3, src: 5 }], 3);
    reported_for_every_witness(&old, &wrong);
}

/// One wrong round per rule the pairs above leave out.
#[test]
fn each_rule_of_a_round_is_asked() {
    use quarz_ir::Term;
    // A read of a deleted copy left as it was.
    let old = with_prefix(vec![Move { dst: 6, src: 5 }, IsNil { dst: 3, src: 6 }], 3);
    let wrong = with_prefix(vec![IsNil { dst: 3, src: 6 }], 3);
    reported_for_every_witness(&old, &wrong);
    // A redirected `ArrayPush` receiver (it changes what it reads).
    let old = with_prefix(
        vec![Move { dst: 6, src: 5 }, Inst::ArrayPush { arr: 6, src: 9 }],
        5,
    );
    let wrong = with_prefix(vec![Inst::ArrayPush { arr: 5, src: 9 }], 5);
    reported_for_every_witness(&old, &wrong);
    // In a loop: the read at the head has the same definitions of `r5`
    // as the copy, but `r5` is written again after the copy (sroa.rs's
    // `Holds`).
    let loop_of = |b1: Vec<Inst>| {
        blocks(vec![
            (prefix(), Term::Jump(1), None),
            (
                b1,
                Term::Branch {
                    cond: 9,
                    then: 1,
                    els: 2,
                },
                None,
            ),
            (vec![], Term::Return(3), None),
        ])
    };
    let old = loop_of(vec![
        IsNil { dst: 3, src: 6 },
        Move { dst: 6, src: 5 },
        Arg { dst: 5, index: 2 },
    ]);
    let wrong = loop_of(vec![IsNil { dst: 3, src: 5 }, Arg { dst: 5, index: 2 }]);
    reported_for_every_witness(&old, &wrong);
    // A terminator's read left as it was.
    let old = with_prefix(vec![Move { dst: 6, src: 5 }], 6);
    let wrong = with_prefix(vec![], 6);
    reported_for_every_witness(&old, &wrong);
    // A read in a handler, which may see anything.
    let in_handler = |b0: Vec<Inst>, read: u32| {
        let h = quarz_ir::Handler {
            block: 1,
            kind: quarz_ir::HandlerKind::Rescue,
        };
        let mut insts = prefix();
        insts.extend(b0);
        blocks(vec![
            (insts, Term::Return(1), Some(h)),
            (vec![IsNil { dst: 3, src: read }], Term::Return(3), None),
        ])
    };
    reported_for_every_witness(
        &in_handler(vec![Move { dst: 6, src: 5 }], 6),
        &in_handler(vec![], 5),
    );
    // The same, the handler still reading the copy's register, which
    // no longer holds it.
    reported_for_every_witness(
        &in_handler(vec![Move { dst: 6, src: 5 }], 6),
        &in_handler(vec![], 6),
    );
    // At a join, `r5` has another definition (on a path not through the
    // copy) than at the copy, nothing written since the copy on the path
    // through it.
    let join = |b2: Vec<Inst>, read: u32| {
        blocks(vec![
            (
                prefix(),
                Term::Branch {
                    cond: 9,
                    then: 1,
                    els: 2,
                },
                None,
            ),
            (vec![Arg { dst: 5, index: 2 }], Term::Jump(3), None),
            (b2, Term::Jump(3), None),
            (vec![IsNil { dst: 3, src: read }], Term::Return(3), None),
        ])
    };
    reported_for_every_witness(&join(vec![Move { dst: 6, src: 5 }], 6), &join(vec![], 5));
    // A release dropped while its source is dead after it (`r5` read
    // twice, so the release may not move to it).
    let old = with_prefix(
        vec![
            IsNil { dst: 3, src: 5 },
            Move { dst: 6, src: 5 },
            Release { src: 6 },
        ],
        3,
    );
    let wrong = with_prefix(vec![IsNil { dst: 3, src: 5 }], 3);
    reported_for_every_witness(&old, &wrong);
    // Two links of a chain deleted in one round: right, but not a round.
    let old = with_prefix(
        vec![
            Move { dst: 6, src: 5 },
            Move { dst: 7, src: 6 },
            IsNil { dst: 3, src: 7 },
        ],
        3,
    );
    let wrong = with_prefix(vec![IsNil { dst: 3, src: 5 }], 3);
    let found = round_found(&old, &wrong, &[(0, 4), (0, 5)]);
    assert!(
        found
            .iter()
            .any(|w| w.contains("which a deleted move writes")),
        "{found:?}"
    );
    // A deleted instruction that is neither a move nor a release.
    let old = with_prefix(vec![IsNil { dst: 3, src: 5 }], 5);
    let found = round_found(&old, &with_prefix(vec![], 5), &[(0, 4)]);
    assert!(
        found
            .iter()
            .any(|w| w.contains("only copies between two registers and releases are")),
        "{found:?}"
    );
    // A release deleted with no deleted copy into its register.
    let old = with_prefix(vec![Release { src: 5 }], 9);
    let found = round_found(&old, &with_prefix(vec![], 9), &[(0, 4)]);
    assert!(
        found
            .iter()
            .any(|w| w.contains("a release deleted that no deleted copy explains")),
        "{found:?}"
    );
}

/// A loop: `r5` and `r9` the arguments, then `pass` run while `r9`
/// holds, then `after`, returning `r9`.
fn copy_in_a_loop(pass: Vec<Inst>, after: Vec<Inst>) -> quarz_ir::Function {
    use quarz_ir::Term::{Branch, Jump, Return};
    blocks(vec![
        (
            vec![Arg { dst: 5, index: 0 }, Arg { dst: 9, index: 1 }],
            Jump(1),
            None,
        ),
        (
            pass,
            Branch {
                cond: 9,
                then: 1,
                els: 2,
            },
            None,
        ),
        (after, Return(9), None),
    ])
}

/// Whether some function's instruction is `inst`.
fn has(f: &quarz_ir::Function, inst: &Inst) -> bool {
    f.blocks.iter().flat_map(|b| &b.insts).any(|i| i == inst)
}

/// #1976: the only read of the source after the copy's release is the
/// copy itself, in the next pass. Deleted with the copy, it justifies
/// nothing: the copy stays, and deleting it is reported.
#[test]
fn a_loops_copy_read_later_only_by_itself_is_kept() {
    let old = copy_in_a_loop(vec![Move { dst: 6, src: 5 }, Release { src: 6 }], vec![]);
    let (_, last) = real_rounds(&old);
    assert!(has(&last, &Move { dst: 6, src: 5 }), "{:?}", last.blocks);
    reported_for_every_witness(&old, &copy_in_a_loop(vec![], vec![]));
}

/// #1976: two copies of one source in a loop, each the other's only
/// later read. Deleting both is reported; deleting one leaves the other's
/// copy, a read the round keeps.
#[test]
fn two_copies_justifying_each_other_are_not_both_deleted() {
    let pass = vec![
        Move { dst: 6, src: 5 },
        Release { src: 6 },
        Move { dst: 7, src: 5 },
        Release { src: 7 },
    ];
    let old = copy_in_a_loop(pass.clone(), vec![]);
    let (_, last) = real_rounds(&old);
    assert!(
        has(&last, &Move { dst: 6, src: 5 }) || has(&last, &Move { dst: 7, src: 5 }),
        "{:?}",
        last.blocks
    );
    reported_for_every_witness(&old, &copy_in_a_loop(vec![], vec![]));
    let one = copy_in_a_loop(pass[2..].to_vec(), vec![]);
    assert!(round_found(&old, &one, &[(1, 0), (1, 1)]).is_empty());
}

/// `f` without the instructions at `sites`.
fn without(f: &quarz_ir::Function, sites: &[(usize, usize)]) -> quarz_ir::Function {
    let mut g = f.clone();
    let mut sorted = sites.to_vec();
    sorted.sort_unstable();
    for &(bi, ii) in sorted.iter().rev() {
        g.blocks[bi].insts.remove(ii);
        g.blocks[bi].lines.remove(ii);
    }
    g
}

/// A loop copying `r5` into `r6` and releasing it, then copying `r5`
/// into `r7`, which nothing reads, on each of two branches.
fn copy_then_dead_copies_in_a_loop() -> quarz_ir::Function {
    use quarz_ir::Term::{Branch, Jump, Return};
    blocks(vec![
        (
            vec![Arg { dst: 5, index: 0 }, Arg { dst: 9, index: 1 }],
            Jump(1),
            None,
        ),
        (
            vec![Move { dst: 6, src: 5 }, Release { src: 6 }],
            Branch {
                cond: 9,
                then: 2,
                els: 3,
            },
            None,
        ),
        (vec![Move { dst: 7, src: 5 }], Jump(4), None),
        (vec![Move { dst: 7, src: 5 }], Jump(4), None),
        (
            vec![],
            Branch {
                cond: 9,
                then: 1,
                els: 5,
            },
            None,
        ),
        (vec![], Return(9), None),
    ])
}

/// H1 of #1977's review: the later reads of the source are two copies
/// into one register nothing reads. A round deletes one of them and a
/// later round the other, redirecting nothing: they justify nothing, and
/// the loop's copy stays.
#[test]
fn copies_nothing_reads_do_not_justify_a_release() {
    let old = copy_then_dead_copies_in_a_loop();
    let (_, last) = real_rounds(&old);
    assert!(has(&last, &Move { dst: 6, src: 5 }), "{:?}", last.blocks);
    reported_for_every_witness(&old, &without(&old, &[(1, 0), (1, 1)]));
}

/// The same with a chain on each branch: `r5` into `r7`, read only by a
/// copy into `r8`, which nothing reads. The copy into `r7` is dead only
/// once the one into `r8` is taken out (`without_dead_moves`' second
/// step): it justifies nothing either.
#[test]
fn a_chain_of_copies_nothing_reads_does_not_justify_a_release() {
    let mut old = copy_then_dead_copies_in_a_loop();
    for bi in [2, 3] {
        old.blocks[bi].insts.push(Move { dst: 8, src: 7 });
        old.blocks[bi].lines.push(1);
    }
    let (_, last) = real_rounds(&old);
    assert!(has(&last, &Move { dst: 6, src: 5 }), "{:?}", last.blocks);
    reported_for_every_witness(&old, &without(&old, &[(1, 0), (1, 1)]));
}

/// The same over two rounds: the first deletes the loop's copy with one
/// dead copy, the second the other dead copy. The first is reported; the
/// second alone is a round the rule allows.
#[test]
fn a_release_justified_by_a_copy_a_later_round_deletes_is_found() {
    let old = copy_then_dead_copies_in_a_loop();
    let mid = without(&old, &[(1, 0), (1, 1), (2, 0)]);
    assert!(!round_found(&old, &mid, &[(1, 0), (1, 1), (2, 0)]).is_empty());
    let last = without(&mid, &[(3, 0)]);
    assert!(round_found(&mid, &last, &[(3, 0)]).is_empty());
}

/// A loop's copy whose source is read after the loop by an instruction
/// the round keeps: it goes with its release.
#[test]
fn a_loops_copy_with_a_kept_later_read_goes() {
    let old = copy_in_a_loop(
        vec![Move { dst: 6, src: 5 }, Release { src: 6 }],
        vec![Release { src: 5 }],
    );
    let (_, last) = real_rounds(&old);
    assert!(!has(&last, &Move { dst: 6, src: 5 }), "{:?}", last.blocks);
}

/// A loop's copy whose read the round redirects to the source: the
/// redirected read, kept, is the later read in the next pass.
#[test]
fn a_loops_copy_whose_redirected_read_comes_later_goes() {
    let old = copy_in_a_loop(
        vec![
            Move { dst: 6, src: 5 },
            IsNil { dst: 3, src: 6 },
            Release { src: 6 },
        ],
        vec![],
    );
    let (_, last) = real_rounds(&old);
    assert!(!has(&last, &Move { dst: 6, src: 5 }), "{:?}", last.blocks);
    assert!(has(&last, &IsNil { dst: 3, src: 5 }), "{:?}", last.blocks);
}

// ----- The moved shadow (QUARZ_VERIFY=moves) -----

#[test]
fn a_run_reading_a_moved_register_stops() {
    let name = "a_run_reading_a_moved_register_stops";
    let (code, err) = in_child_with(name, "moves", || {
        let mut module = common::lower("def f(s: String) -> String = s + \"!\"\np f(\"a\" * 2)\n");
        let main = module.units.last().unwrap().body as usize;
        let f = &mut module.functions[main];
        let (bi, ii) = find(
            f,
            |i| matches!(i, Inst::Call { moved, .. } if *moved & !quarz_ir::MOVED_RECV != 0),
        );
        let Inst::Call { args, moved, .. } = &f.blocks[bi].insts[ii] else {
            unreachable!()
        };
        // The operand the call moved, read again after it.
        let r = args[moved.trailing_zeros() as usize];
        f.blocks[bi]
            .insts
            .insert(ii + 1, Inst::IsNil { dst: r, src: r });
        f.blocks[bi].lines.insert(ii + 1, 0);
        module
    });
    assert_eq!(code, Some(101), "{err}");
    assert!(err.contains("QIR fact violated: IsNil reads r"), "{err}");
}

#[test]
fn a_read_of_a_capture_task_blocking_moved_stops() {
    // `live::blocking_takes` moves a capture only when the caller reads it
    // no more (#478): told to move one it reads after, the run stops.
    let name = "a_read_of_a_capture_task_blocking_moved_stops";
    let (code, err) = in_child_with(name, "moves", || {
        let mut module = common::lower(
            "def g -> Int\n  big = \"x\" * 100\n  n = Task.blocking { big.size }\n  n + big.size\nend\np g\n",
        );
        let block = module
            .functions
            .iter()
            .flat_map(|f| f.blocks.iter().flat_map(|b| &b.insts))
            .find_map(|i| match i {
                Inst::MakeBlock { func, .. } => Some(*func),
                _ => None,
            })
            .expect("the block");
        let f = &mut module.functions[block as usize];
        assert!(f.takes.is_empty(), "read after the call, yet moved");
        let (_, slot) = f.frame_facts().uses[0];
        f.takes = vec![slot];
        module
    });
    assert_eq!(code, Some(101), "{err}");
    assert!(
        err.contains("QIR fact violated: FrameGet reads frame slot"),
        "{err}"
    );
}

/// #630: an abstract method reached at run time is a check the checker
/// missed, a violation under `QUARZ_VERIFY`, otherwise a `TypeError` that
/// says so (not `NotImplementedError`). No program the checker accepts
/// reaches one (#644's net, R0's recorded witnesses, #632, #557), so the
/// arm is tested with #557's program, now accepted, its row for `K`
/// pointed at the requirement itself (`common::lower_with_no_witness`).
const ABSTRACT_REACHED: &str = "module Named\n  abstract def label -> String\nend\nmodule Gives\n  def label -> String = \"Gives\"\nend\nclass K\n  def initialize; end\nend\nmodule S2\n  extension K\n    include Gives\n    include Named\n  end\n  def self.n(k: K) -> Named = k\nend\ndef via(n: Named) -> String = n.label\nputs via(S2.n(K.new))\n";

/// #1333: a `Dead` call (one the checker's records show is never reached)
/// that is reached is an internal error, a compiler bug, whose backtrace
/// names the file and line; so is a `Missing` call (no method recorded,
/// never looked up by name). No accepted program reaches either: the call
/// is made so on the lowered program (`common::lower_with_unmade_call`).
const DEAD_REACHED: &str = "puts \"before\"\nputs \"said\".upcase\n";

#[test]
fn a_dead_call_reached_is_an_internal_error() {
    let (code, err) = in_child_with("a_dead_call_reached_is_an_internal_error", "0", || {
        common::lower_with_unmade_call(DEAD_REACHED, "<main>", "upcase", quarz_ir::CallKind::Dead)
    });
    assert_eq!(code, Some(1), "{err}");
    assert!(
        err.contains("internal error: a call the checker found unreachable (`upcase`) was reached; this is a bug in the compiler: please report it with the program")
            && err.contains("test:2:in <main>"),
        "{err}"
    );
}

#[test]
fn a_call_with_no_method_reached_is_an_internal_error() {
    let (code, err) = in_child_with(
        "a_call_with_no_method_reached_is_an_internal_error",
        "0",
        || {
            common::lower_with_unmade_call(
                DEAD_REACHED,
                "<main>",
                "upcase",
                quarz_ir::CallKind::Missing,
            )
        },
    );
    assert_eq!(code, Some(1), "{err}");
    assert!(
        err.contains("internal error: a call with no method recorded (`upcase`) was reached; this is a bug in the compiler: please report it with the program")
            && err.contains("test:2:in <main>"),
        "{err}"
    );
}

#[test]
fn an_abstract_method_reached_is_a_violation() {
    let (code, err) = in_child_with("an_abstract_method_reached_is_a_violation", "moves", || {
        common::lower_with_no_witness(ABSTRACT_REACHED, "K", "Named", "label")
    });
    assert_eq!(code, Some(101), "{err}");
    assert!(
        err.contains("QIR fact violated: abstract method `label` called on K, which no check saw implemented"),
        "{err}"
    );
}

#[test]
fn an_abstract_method_reached_without_verify_is_a_type_error() {
    let (code, err) = in_child_with(
        "an_abstract_method_reached_without_verify_is_a_type_error",
        "0",
        || common::lower_with_no_witness(ABSTRACT_REACHED, "K", "Named", "label"),
    );
    assert_eq!(code, Some(1), "{err}");
    assert!(
        err.contains(
            "TypeError: abstract method `label` called on K, which no check saw implemented"
        ),
        "{err}"
    );
}

/// #320: `filter` and `find_all`, and so the guard of a `for`, are lowered
/// in place as `select` is: no function here makes a closure of its block.
#[test]
fn a_guard_of_a_for_is_lowered_in_place() {
    let src = "def by_select(xs: Array[Int]) -> Array[Int] = xs.select { |x| x > 1 }
def by_filter(xs: Array[Int]) -> Array[Int] = xs.filter { |x| x > 1 }
def by_find_all(xs: Array[Int]) -> Array[Int] = xs.find_all { |x| x > 1 }
def by_range(n: Int) -> Int = (0...n).filter { |x| x > 1 }.to_a.size
def by_guard(xs: Array[Int]) -> Array[Int]
  for x in xs when x > 1 do x * 2 end
end
p by_select([1, 2]), by_filter([1, 2]), by_find_all([1, 2]), by_range(3), by_guard([1, 2])
";
    let dir = std::env::temp_dir().join(format!("quarz-320-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("guard.qz");
    std::fs::write(&path, src).unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .args(["ir", path.to_str().unwrap()])
        .output()
        .expect("quarz ir");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let dump = String::from_utf8(out.stdout).unwrap();
    for name in [
        "by_select",
        "by_filter",
        "by_find_all",
        "by_range",
        "by_guard",
    ] {
        let body: Vec<&str> = dump
            .lines()
            .skip_while(|l| !(l.starts_with("fn ") && l.contains(&format!("\"main#{name}\""))))
            .skip(1)
            .take_while(|l| !l.starts_with("fn "))
            .collect();
        assert!(!body.is_empty(), "no main#{name} in the dump");
        assert!(
            !body.iter().any(|l| l.trim_start().starts_with("MakeBlock")),
            "{name} makes a closure:\n{}",
            body.join("\n")
        );
    }
}

/// #1279: `Trace.span`'s front (`on? ? traced_span(..., &) : yield`) is
/// inlined at a call with keywords and a literal block (#1286, #1295): the
/// calling function calls no `span`, and makes the block's closure once,
/// on the traced path, for `traced_span`.
#[test]
fn trace_span_is_inlined_at_its_call() {
    let src = "require \"trace\"
data Fetch(path: String)
  include Trace::Payload
  override def attributes -> Hash[String, Trace::Value] = {\"path\" => path}
end
def get(path: String) -> Int = path.size
def fetch(path: String, payload: Fetch) -> Int
  Trace.span(\"demo.fetch\", payload, kind: :client) { |_| get(path) }
end
p fetch(\"/a\", Fetch.new(\"/a\"))
";
    // (Through `quarz ir`, which loads the required module.)
    let dir = std::env::temp_dir().join(format!("quarz-1279-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("fetch.qz");
    std::fs::write(&path, src).unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .args(["ir", path.to_str().unwrap()])
        .output()
        .expect("quarz ir");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let dump = String::from_utf8(out.stdout).unwrap();
    // The ids of `Trace.span` and `Trace.traced_span` (`method N Trace.span ...`).
    let id = |name: &str| -> String {
        dump.lines()
            .find_map(|l| {
                let mut w = l.split_whitespace();
                (w.next() == Some("method") && l.split_whitespace().nth(2) == Some(name))
                    .then(|| w.next().unwrap().to_string())
            })
            .unwrap_or_else(|| panic!("no method {name}"))
    };
    let (span, traced) = (id("Trace.span"), id("Trace.traced_span"));
    let body: Vec<&str> = dump
        .lines()
        .skip_while(|l| !(l.starts_with("fn ") && l.contains("\"main#fetch\"")))
        .skip(1)
        .take_while(|l| !l.starts_with("fn "))
        .collect();
    assert!(!body.is_empty(), "no main#fetch in the dump");
    let calls = |m: &str| {
        body.iter()
            .any(|l| l.contains(&format!("kind: Method({m})")))
    };
    assert!(!calls(&span), "`Trace.span` is still called from `fetch`");
    assert!(calls(&traced), "the traced path calls `traced_span`");
    let blocks = body
        .iter()
        .filter(|l| l.trim_start().starts_with("MakeBlock"))
        .count();
    assert_eq!(
        blocks, 1,
        "the block's closure, made once on the traced path"
    );
}

/// Whether function `name` of the program still makes a block: a call
/// with a literal block the inliner left a call (#1223).
fn makes_block(src: &str, name: &str) -> bool {
    let module = common::lower(src);
    let f = module
        .functions
        .iter()
        .find(|f| f.name == name)
        .unwrap_or_else(|| panic!("no function {name}"));
    f.blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .any(|i| matches!(i, Inst::MakeBlock { .. }))
}

/// #1946, step 4, and #2060's item D: where the inliner releases (the
/// program has a class with a `deinitialize`), a callee that could raise
/// while holding a value whose release is observed is copied into its
/// caller, also under a handler of the caller and with a block that
/// leaves by `break` or `return`: the handler's clear
/// (`handler_clear`) and the jump's (#1944) release what the copy held
/// before the handler or the caller goes on. The rows of
/// `inline_narrow_1946.qz`, which prints what each copy releases beside
/// its call.
#[test]
fn a_copy_that_may_raise_is_made_under_a_handler_and_with_a_block_that_jumps_out() {
    let module = common::lower(include_str!("fixtures/inline_narrow_1946.qz"));
    // The calls of a `Direct`'s or a `Called`'s methods left in a function.
    let callees: Vec<usize> = (0..module.world.methods.len())
        .filter(|&m| {
            module.world.methods[m].func.is_some_and(|f| {
                let name = &module.functions[f as usize].name;
                name.starts_with("Direct#") || name.starts_with("Called#")
            })
        })
        .collect();
    let calls = |name: &str| {
        let f = module
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap_or_else(|| panic!("no function {name}"));
        f.blocks
            .iter()
            .flat_map(|b| b.insts.iter())
            .filter(|i| {
                matches!(i, Inst::Call { kind: quarz_ir::CallKind::Method(m), .. } if callees.contains(&(*m as usize)))
            })
            .count()
    };
    for (row, why) in [
        ("a", "a local of the callee"),
        ("b", "a temporary argument"),
        ("c", "no local of the callee"),
        ("d", "a block that raises"),
        ("e", "a caller's variable as argument"),
        ("f", "a copy in a copy"),
        ("g", "in a pass"),
        ("h", "a block that raises, forwarded on a path"),
        ("i", "a block that returns out, forwarded on a path"),
        ("j", "a copy that does not raise"),
        ("k", "a handler of the caller"),
        ("l", "no local of the callee, under a handler"),
        ("m", "a block that returns out"),
        ("n", "a block that breaks out"),
        ("o", "a block that breaks out, in a pass"),
        ("q", "an ensure of the caller"),
        ("r", "a handler of the caller in a pass"),
    ] {
        assert_eq!(calls(&format!("main#{row}_copy")), 0, "{row}: {why}");
        // (The twin's method is overridden: always a call.)
        assert!(calls(&format!("main#{row}_call")) > 0, "{row}'s twin");
    }
    // (A copy's own callee is copied into it first: `inner`'s `work`.)
    assert_eq!(calls("Direct#inner"), 0);
}

/// #2068: in a program with a `deinitialize`, a copy that neither holds
/// nor is given a value whose release is observed is not cleared at its
/// return, so `sroa` replaces what it makes: `plain` of
/// `inline_clear_2068.qz` constructs no `Vec` (one with the clear), nor
/// does `scalar`, whose copy is given an `Int` parameter of its caller
/// (#2070), nor `rest`, the same with a rest parameter after it (a splat
/// gives the rest only, #2071), nor `keyword`, given a keyword-only
/// `Int`. `given_rest`, whose copy is given the rest itself, keeps its
/// clear and the construction.
/// A copy given a value whose release is observed keeps its clear too,
/// which the fixture's other rows print.
#[test]
fn a_copy_that_holds_nothing_observable_is_not_cleared_at_its_return() {
    let module = common::lower(include_str!("fixtures/inline_clear_2068.qz"));
    let vec = class_id(&module, "Vec");
    for (name, left) in [
        ("main#plain", 0),
        ("main#scalar", 0),
        ("main#rest", 0),
        ("main#keyword", 0),
        ("main#given_rest", 1),
    ] {
        let f = module
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap_or_else(|| panic!("no function {name}"));
        let made = f
            .blocks
            .iter()
            .flat_map(|b| b.insts.iter())
            .filter(|i| {
                matches!(
                    i,
                    Inst::Call {
                        kind: quarz_ir::CallKind::Construct { class, .. },
                        ..
                    } if *class == vec
                )
            })
            .count();
        assert_eq!(made, left, "constructions of `Vec` left in `{name}`");
    }
}

/// #1946: a pass of a block lowered in place has a cleanup handler of its
/// own where a handler of the function is around it, and none elsewhere:
/// a function without a handler is lowered as if there were none.
#[test]
fn an_in_place_pass_has_a_cleanup_handler_only_under_a_handler() {
    let module = common::lower(
        "def bare(xs: Array[Int]) -> Int
  s = 0
  xs.each { |x| xs.each { |y| s += x * y } }
  s + 1.instance_exec(2) { |k| self + k }
end
def before(xs: Array[Int]) -> Int
  s = 0
  begin
    s = xs[0]
  rescue IndexError
    s = 1
  end
  xs.each { |x| s += x }
  s
end
def under(xs: Array[Int]) -> Int
  s = 0
  begin
    xs.each { |x| xs.each { |y| s += x / y } }
  rescue ZeroDivisionError
    s = 1
  end
  s
end
p bare([1]), before([1]), under([1])
",
    );
    // The cleanup handlers of a function's passes, each once: they catch
    // every flow, as an `ensure`'s does, and are not the one that ends a
    // `rescue` clause's handling (`Inst::Rescuing`).
    let cleanups = |name: &str| {
        let f = module
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap_or_else(|| panic!("no function {name}"));
        let handlers: std::collections::BTreeSet<_> = f
            .blocks
            .iter()
            .filter_map(|b| b.handler.as_ref().map(|h| h.block))
            .collect();
        let has = |b: u32, what: fn(&Inst) -> bool| f.blocks[b as usize].insts.iter().any(what);
        handlers
            .into_iter()
            .filter(|&b| {
                has(b, |i| matches!(i, Inst::CatchAny { .. }))
                    && !has(b, |i| matches!(i, Inst::Rescuing { .. }))
            })
            .count()
    };
    assert_eq!(cleanups("main#bare"), 0);
    // (The loop after the region is under no handler.)
    assert_eq!(cleanups("main#before"), 0);
    // (One per pass, the inner's inside the outer's.)
    assert_eq!(cleanups("main#under"), 2);
}

/// #1223: a call giving a literal block to a method that yields is
/// inlined with the block where `inline`'s rules allow it (the module's
/// doc), and stays a call for each form they refuse.
#[test]
fn a_literal_block_is_inlined_only_where_the_rules_allow() {
    let helpers = "class W
  def with(&blk: () -> Int) -> Int
    yield
  end
  def fwd(&blk: () -> Int) -> Int
    with(&blk) + 100
  end
  def two(&blk: (Int, Int) -> Int) -> Int
    yield 1, 2
  end
  def kept(&blk: () -> Int) -> Int
    blk.call
  end
  def guarded(&blk: () -> Int) -> Int
    begin
      yield
    rescue => e
      0
    end
  end
  def ensured(&blk: () -> Int) -> Int
    begin
      yield
    ensure
      nil
    end
  end
  def traced[T](&blk: () -> T) -> T?
    begin
      yield
    rescue ArgumentError, TypeError
      nil
    end
  end
  def four(&blk: () -> Int) -> Int
    yield + yield + yield + yield
  end
  def thrice(&blk: () -> Int) -> Int
    yield + yield + yield
  end
  def pair(&blk: ([Int, Int]) -> Int) -> Int
    yield [1, 2]
  end
  def walk(n: Int, &blk: () -> Int) -> Int
    n == 0 ? yield : walk(n - 1) { yield }
  end
end
class A
  def with(&blk: () -> Int) -> Int
    yield
  end
end
class B < A
  override def with(&blk: () -> Int) -> Int
    yield + 1
  end
end
";
    let big = (0..36)
        .map(|k| format!("x = x * 3 + {k}"))
        .collect::<Vec<_>>()
        .join("; ");
    let cases: Vec<(&str, String, bool)> = vec![
        ("inlined", "w.with { 1 }".into(), false),
        (
            "a block returning from its method",
            "w.with { return 1 }".into(),
            false,
        ),
        (
            "a block returning from its method under a handler",
            "begin; w.with { return 1 }; ensure; nil; end".into(),
            true,
        ),
        (
            "a block breaking under a handler",
            "begin; w.with { break 1 }; ensure; nil; end".into(),
            false,
        ),
        ("dynamic dispatch", "a.with { 1 }".into(), true),
        // (Nested uses are inlined level by level, `inline_calls`'s
        // passes bounding the depth.)
        ("nested", "w.with { w.with { 1 } }".into(), false),
        (
            "recursive through the block",
            "w.walk(2) { 1 }".into(),
            true,
        ),
        ("the block used as a value", "w.kept { 1 }".into(), true),
        ("a rescue in the callee", "w.guarded { 1 }".into(), false),
        // (A callee passing its block on reads its `BlockParam`, which
        // neither inliner takes: the call with the block written at it
        // stays, and so does what catches its `break`, #1237.)
        ("a forwarder of its block", "w.fwd { break 9 }".into(), true),
        // (The copy could raise while it holds the exception its
        // `rescue` binds, whose release a program may observe: copied
        // all the same since #2060's item D, the `break`'s clears
        // releasing what the copy and the block hold before the caller
        // goes on, in no order among them.)
        (
            "a rescue in the callee, a breaking block",
            "w.guarded { break 1 }".into(),
            false,
        ),
        ("an ensure in the callee", "w.ensured { 1 }".into(), false),
        (
            "an ensure around the yield, a breaking block",
            "w.ensured { break 1 }".into(),
            true,
        ),
        (
            "an ensure around the yield, a returning block",
            "w.ensured { return 1 }".into(),
            true,
        ),
        // (`Trace`'s shape: generic, `T?`, two classes rescued.)
        ("the guarded shape", "w.traced { 1 } || 0".into(), false),
        ("more yields than allowed", "w.four { 1 }".into(), true),
        (
            "the block with a frame",
            "w.with { x = 1; f = -> { x }; f.call }".into(),
            true,
        ),
        (
            "two parameters, two arguments",
            "w.two { |a, b| a + b }".into(),
            false,
        ),
        (
            "a destructuring block",
            "w.pair { |a, b| a + b }".into(),
            true,
        ),
        ("an arity mismatch", "w.two { |a| a }".into(), true),
        (
            "over the size bound",
            format!("w.thrice {{ x = 1; {big}; x }}"),
            true,
        ),
    ];
    for (what, call, stays) in cases {
        let src = format!("{helpers}def site(w: W, a: A) -> Int = {call}\np site(W.new, B.new)\n");
        assert_eq!(makes_block(&src, "main#site"), stays, "{what}: {call}");
    }
}
