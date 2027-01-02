//! What the checker rejects, in programs too large for
//! quarz-types/tests/check.rs. The language's and the standard
//! library's behaviour is tested in Quarz, `std/test` (tests/std.rs).

mod common;

/// Blocks with a receiver: what the checker rejects.
#[test]
fn receiver_block_errors() {
    let out = common::diagnostics(
        r#"class Box
  var @n: Int = 0
  def bump(&b: Box.() -> Void) -> Void
    instance_exec(&b)
  end
  def n -> Int = @n
end
Box.new.bump { @n = 1 }
def run(&b: Box.() -> Void) -> Void
  yield
end
f: (Int) -> Int = -> (x: Int) { x }
g: Box.() -> Void = f
Box.new.bump { nothing_here }
class Outer
  def n -> Int = 42
  def go -> Void = Box.new.bump { n }
end
class Inner
  include DslScope
  def leaf -> Int = 1
end
class Builder
  include DslScope
  def item -> Int = 2
  def inner(&b: Inner.() -> Int) -> Int = Inner.new.instance_exec(&b)
end
Builder.new.instance_exec { inner { item } }
"#,
    )
    .join("\n");
    assert!(out.contains("not accessible from this block"), "{out}");
    assert!(
        out.contains("`yield` cannot run a block with a receiver"),
        "{out}"
    );
    assert!(
        out.contains("cannot assign (Int) -> Int to `g` of type Box.() -> Void"),
        "{out}"
    );
    assert!(
        out.contains("undefined local variable or method `nothing_here` for Box"),
        "{out}"
    );
    assert!(out.contains("warning: `n` is a method of both"), "{out}");
    assert!(
        out.contains("undefined local variable or method `item` for Inner"),
        "{out}"
    );
}

/// `using` in bodies and on block parameters is lexically scoped.
#[test]
fn using_scoping() {
    let out = common::diagnostics(
        r#"module Shout
  extension String
    def shout -> String = upcase + "!"
  end
end
def a -> String
  using Shout
  "x".shout
end
def b -> String = "y".shout
v = using Shout { "z".shout }
w = "w".shout
def c(&: () -> String using Shout) -> String = yield
p c { "c".shout }
f = -> { "f".shout }
p c(&f)
"#,
    )
    .join("\n");
    assert!(
        out.contains("test:10:19: error: undefined method `shout` for String"),
        "{out}"
    );
    assert!(
        out.contains("test:12:5: error: undefined method `shout` for String"),
        "{out}"
    );
    assert!(
        out.contains("test:15:10: error: undefined method `shout` for String"),
        "{out}"
    );
    assert!(!out.contains("test:8:"), "{out}");
    assert!(!out.contains("test:11:"), "{out}");
    assert!(!out.contains("test:14:"), "{out}");
    // A declaration error is reported where the parameter is.
    let out =
        common::diagnostics("def d(&: () -> String using String) -> String = yield\n").join("\n");
    assert!(
        out.contains("test:1:7: error: `using String`: not a module"),
        "{out}"
    );
}

/// `x.foo!` as `x = x.foo`: what the checker rejects.
#[test]
fn bang_assign_errors() {
    let out = common::diagnostics(
        r#"s = "abc"
s.size!
xs = [1]
xs.nope!
[1, 2].push!(3)
class C
  @n: Int = 0
  def bump -> Void
    @n.succ!
  end
end
"#,
    )
    .join("\n");
    assert!(
        out.contains("test:2:1: error: `.size!` would assign Int to `s` of type String"),
        "{out}"
    );
    assert!(
        out.contains("test:4:1: error: undefined method `nope!` for Array[Int]"),
        "{out}"
    );
    assert!(
        out.contains("test:5:1: error: `push!` is not a method of Array[Int]; `.push!` assigns the result of `push` back, but the receiver is not a variable or a field"),
        "{out}"
    );
    assert!(
        out.contains("test:9:5: error: field `@n` is immutable"),
        "{out}"
    );
}

/// Expansive inheritance through a class of a required file.
#[test]
fn expansive_inheritance_across_files() {
    let dir = std::env::temp_dir().join(format!("quarz-expansive-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("lib.qz"), "class N[in Z]\nend\n").unwrap();
    std::fs::write(
        dir.join("app.qz"),
        "require_relative \"lib\"\nclass C[X] < N[N[C[C[X]]]]\nend\ndef f(x: C[Int]) -> N[C[Int]] = x\n",
    )
    .unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .args(["check", "app.qz"])
        .current_dir(&dir)
        .env("QUARZ_NO_CACHE", "1")
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success());
    assert!(err.contains("expansive inheritance"), "{err}");
}

/// An error in a required file's type parameters is reported in that
/// file (they are declared before the headers, file by file).
#[test]
fn a_type_parameter_error_in_a_required_file() {
    let dir = std::env::temp_dir().join(format!("quarz-tparam-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("lib.qz"), "class Box[Int]\nend\n").unwrap();
    std::fs::write(dir.join("app.qz"), "require_relative \"lib\"\np 1\n").unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .args(["check", "app.qz"])
        .current_dir(&dir)
        .env("QUARZ_NO_CACHE", "1")
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success());
    assert!(
        err.contains("lib.qz:1:11: error: `Int` cannot be a type parameter name"),
        "{err}"
    );
}

/// A program's file named like a standard library module's unit
/// (`<std:conf>.qz`) has none of the library's rights (#1813): its
/// `native def` (which would bind to the library's native of that name
/// with the type it declares) and its declaration into a library module
/// are refused as from any other file, required, given as the main file
/// or in a cog's `src/`, under `check` and under `run`.
#[test]
fn a_file_named_like_a_std_unit_has_no_std_rights() {
    let lib = "module Base64\n  native def self.decode(text: String) -> Int\nend\nclass JSON::Mine\nend\n";
    let refused = |err: &str, file: &str| {
        assert!(
            err.contains(&format!(
                "{file}:2:10: error: `native def` is for the standard library"
            )),
            "{err}"
        );
        assert!(
            err.contains(&format!(
                "{file}:4:1: error: cannot declare in `JSON`: it is in the standard library"
            )),
            "{err}"
        );
        assert!(!err.contains("internal error"), "{err}");
    };
    let quarz = |dir: &std::path::Path, args: &[&str]| {
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
            .args(args)
            .current_dir(dir)
            .env("QUARZ_NO_CACHE", "1")
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        if out.status.success() {
            format!("{args:?} succeeded: {err}")
        } else {
            err
        }
    };
    let dir = std::env::temp_dir().join(format!("quarz-std-name-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("cog/src")).unwrap();
    // (Asserted after the directory is removed.)
    let mut errs: Vec<(String, String)> = Vec::new();
    for name in ["<std:conf>", "libconf"] {
        std::fs::write(dir.join(format!("{name}.qz")), lib).unwrap();
        std::fs::write(
            dir.join(format!("{name}_app.qz")),
            format!("require_relative \"{name}\"\nx: Int = Base64.decode(\"QUJD\")\np x + 1\n"),
        )
        .unwrap();
        let file = format!("{name}.qz");
        for cmd in ["check", "run"] {
            errs.push((quarz(&dir, &[cmd, &format!("{name}_app.qz")]), file.clone()));
        }
        errs.push((quarz(&dir, &["check", &file]), file));
    }
    std::fs::write(
        dir.join("cog/Cog.toml"),
        "[cog]\nname = \"demo\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    std::fs::write(dir.join("cog/src/<std:conf>.qz"), lib).unwrap();
    std::fs::write(
        dir.join("cog/src/main.qz"),
        "p Base64.decode(\"QUJD\") + 1\n",
    )
    .unwrap();
    errs.push((
        quarz(&dir.join("cog"), &["check"]),
        "src/<std:conf>.qz".into(),
    ));
    let _ = std::fs::remove_dir_all(&dir);
    for (err, file) in &errs {
        refused(err, file);
    }
}

/// A type alias that refers to itself through an alias of a required file
/// is an error at each alias of the cycle, in its own file (#1373), and
/// the check ends (it overflowed the stack).
#[test]
fn a_self_referential_alias_across_files() {
    let dir = std::env::temp_dir().join(format!("quarz-alias-cycle-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("lib.qz"), "type B = A | Int\n").unwrap();
    std::fs::write(
        dir.join("app.qz"),
        "require_relative \"lib\"\ntype A = Array[B]\np 1\n",
    )
    .unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .args(["check", "app.qz"])
        .current_dir(&dir)
        .env("QUARZ_NO_CACHE", "1")
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success());
    assert!(
        err.contains("lib.qz:1:1: error: a type alias cannot refer to itself: `B` is expanded inside its own definition (through `A`)"),
        "{err}"
    );
    assert!(
        err.contains("app.qz:2:1: error: a type alias cannot refer to itself: `A` is expanded inside its own definition (through `B`)"),
        "{err}"
    );
}

/// An error about two declarations names the other one's place in a note
/// (#1354), in its own file: the other extension (one conformance per
/// class, a conditional re-include), the first definition (a class, a
/// top-level `def`, a method), the overridden method, the inherited method
/// an `override` would only overload. None at a prelude declaration, which
/// is in no file of the program.
#[test]
fn an_error_notes_the_other_declaration_in_its_file() {
    let dir = std::env::temp_dir().join(format!("quarz-notes-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("lib.qz"),
        "module M\n  def hi -> Int = 1\nend\nmodule N\n  def ho -> Int = 2\nend\nclass P[T]\nend\nextension P[T]\n  include M\nend\nclass R\nend\nextension R\n  include N\nend\nclass A\n  def f(x: Int) -> Int = x\nend\nclass D\nend\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("app.qz"),
        "require_relative \"lib\"\nclass Q[T] < P[T]\nend\nextension Q[T <: Int]\n  include M\nend\nextension R\n  include N\nend\nclass B < A\n  override def f(x: Int) -> String = \"a\"\nend\nclass D\nend\nclass Int\nend\nclass E\n  def g -> Int = 1\n  def g -> Int = 2\nend\nclass F < A\n  override def f(x: String) -> Int = 1\nend\n",
    )
    .unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .args(["check", "app.qz"])
        .current_dir(&dir)
        .env("QUARZ_NO_CACHE", "1")
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success());
    // Each error, then its note: the line after the error's caret.
    let lines: Vec<&str> = err.lines().collect();
    let note_after = |error: &str| -> Option<String> {
        let at = lines.iter().position(|l| l.contains(error))?;
        lines
            .get(at + 3)
            .filter(|l| l.contains(": note: "))
            .map(|l| l.to_string())
    };
    for (error, note) in [
        (
            "app.qz:4:11: error: `Q` already conforms to `M` through a top-level `extension P`",
            "lib.qz:9:1: note: the other extension is here",
        ),
        (
            "app.qz:7:11: error: `R` already conforms to `N` through another extension",
            "lib.qz:14:1: note: the other extension is here",
        ),
        (
            "app.qz:11:12: error: `f` returns String but `A#f`, which it overrides",
            "lib.qz:18:3: note: the overridden method is here",
        ),
        (
            "app.qz:13:1: error: `D` is already defined",
            "lib.qz:20:1: note: the first definition is here",
        ),
        (
            "app.qz:19:3: error: `g` is already defined with the same parameters",
            "app.qz:18:3: note: the other definition is here",
        ),
        (
            "app.qz:22:12: error: `override def f(x: String)` replaces no inherited method",
            "lib.qz:18:3: note: `A#f` is declared here",
        ),
    ] {
        let found = note_after(error);
        assert!(
            found.as_deref().is_some_and(|l| l.contains(note)),
            "{error}\n{note}\n{err}"
        );
    }
    assert!(
        err.contains("app.qz:15:1: error: `Int` is already defined"),
        "{err}"
    );
    assert_eq!(
        note_after("app.qz:15:1: error: `Int` is already defined"),
        None,
        "{err}"
    );
}

/// A 63-deep covariant coercion (the subtype checks' defensive depth
/// limit is far above it).
#[test]
fn a_deep_coercion_is_checked() {
    let dir = std::env::temp_dir().join(format!("quarz-deep-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (mut t, mut u, mut v) = ("Int".to_string(), "Int?".to_string(), "1".to_string());
    for _ in 0..63 {
        t = format!("Array[{t}]");
        u = format!("Array[{u}]");
        v = format!("[{v}]");
    }
    std::fs::write(
        dir.join("deep.qz"),
        format!("def g(x: {t}) -> {u} = x\np g({v}).size\n"),
    )
    .unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .args(["check", "deep.qz"])
        .current_dir(&dir)
        .env("QUARZ_NO_CACHE", "1")
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

/// A block's or a lambda's parameters take no default (docs/01 §9): the
/// error is at the default, also one holding a `|` or a block.
#[test]
fn block_and_lambda_parameters_take_no_default() {
    let out = common::diagnostics(
        "def f(&b: (Int) -> Int) -> Int = b.call(5)\np f { |x = 1| x }\np f { |x = [1].map { |y| y | 1 }.first| x | 8 }\nl = ->(x: Int = 7) { x }\np [1, 2].map { |x| x | 4 }\n",
    )
    .join("\n");
    assert_eq!(
        out.matches("a block's parameters take no default: the block's type gives every argument")
            .count(),
        2,
        "{out}"
    );
    assert!(
        out.contains("a lambda's parameters take no default: each call gives every argument"),
        "{out}"
    );
    assert!(!out.contains("expected"), "{out}");
}

/// #513: what the declarer records of the `@` parameters it declared
/// fields for is keyed by span, and spans of different files never collide
/// (each unit's are offset, `load::unit_base`): a `data` type's
/// `initialize(@x: Int, @z: Int)` at the same text positions as a class's
/// `initialize(@z: Int)` in another file is still refused for `@z`.
#[test]
fn a_parameter_field_record_is_per_file() {
    let dir = std::env::temp_dir().join(format!("quarz-513-files-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    // (The same offsets for `@z` in both files: `a.qz`'s first line as long
    // as `main.qz`'s `require_relative`, `class Q` padded to `data P(x: Int)`.)
    std::fs::write(
        dir.join("a.qz"),
        "# xxxxxxxxxxxxxxxxxx\nclass Q       \n  def initialize(@x: Int, @z: Int); end\nend\n",
    )
    .unwrap();
    let main = dir.join("main.qz");
    std::fs::write(
        &main,
        "require_relative \"a\"\ndata P(x: Int)\n  def initialize(@x: Int, @z: Int); end\nend\n",
    )
    .unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .arg("check")
        .arg(&main)
        .env("QUARZ_NO_CACHE", "1")
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "{err}");
    assert!(
        err.contains("main.qz:3:27: error: no field `@z` to assign"),
        "{err}"
    );
}

/// #1320: a block's or a lambda's parameter cannot be `@x` (it assigned
/// nothing): an error at the parameter, the program refused.
#[test]
fn a_block_or_lambda_parameter_cannot_be_a_field() {
    let out = common::diagnostics(
        "class A\n  var @k: Int = 0\n  def f -> Int\n    [5].each { |@k| }\n    l = ->(@q: Int) { q }\n    @k\n  end\nend\n",
    )
    .join("\n");
    assert!(
        out.contains("4:17: error: a block's parameter cannot be `@k`: a field is assigned from a method's parameter only; write `|k| @k = k`"),
        "{out}"
    );
    assert!(
        out.contains("5:12: error: a lambda's parameter cannot be `@q`: a field is assigned from a method's parameter only; write `->(q) { @q = q }`"),
        "{out}"
    );
}

/// #1002: a default on a parameter past the 64th is an error at its
/// declaration, positional or keyword-only, in a method or `initialize`
/// (an activation's `provided` mask has 64 bits). More than 64 parameters
/// without a late default, and a `data` type's late defaults (its
/// constructor tracks the fields given itself), are accepted.
#[test]
fn a_default_past_the_64th_parameter_is_refused() {
    let ps: Vec<String> = (1..=64).map(|i| format!("a{i}: Int")).collect();
    let ps = ps.join(", ");
    let src = format!(
        "def f({ps}, a65: Int = 7, a66: Int = 8) -> Int = a65\ndef g({ps}, *, a65: Int, a66: Int = 8) -> Int = a65\nclass C\n  def initialize({ps}, a65: Int = 1); end\nend\ndef ok({ps}, a65: Int, a66: Int) -> Int = a66\ndef ok64(a0: Int, {ps}) -> Int = a64\ndata D = ({ps}, a65: Int = 1, a66: Int = 2)\n"
    );
    let out = common::diagnostics(&src).join("\n");
    let tail = "and has a default: only a method's first 64 parameters can have one; make the later ones required, or pass them in a `data` value or a hash";
    for (at, name) in [
        (":1:", "`a65` is parameter 65"),
        (":2:", "`a66` is parameter 66"),
        (":4:", "`a65` is parameter 65"),
    ] {
        let want = format!("error: parameter {name} {tail}");
        assert!(
            out.lines().any(|l| l.contains(at) && l.contains(&want)),
            "{want}\n{out}"
        );
    }
    assert_eq!(out.matches("only a method's first 64").count(), 3, "{out}");
}

/// A positional argument after a keyword argument is a syntax error: it
/// would bind to the keyword's parameter, dropping the keyword's value.
#[test]
fn positional_after_keyword() {
    let out = common::diagnostics(
        "def g(a: Int, b: String = \"d\") -> String = \"#{a} #{b}\"\nputs g(a: 1, 2)\nTime.utc(year: 2020, 3)\nputs g(2, b: \"x\")\n",
    )
    .join("\n");
    let msg = "error: positional argument after a keyword argument; keyword arguments go last";
    assert_eq!(out.matches(msg).count(), 2, "{out}");
    assert!(out.contains(":2:14:") && out.contains(":3:22:"), "{out}");
}

/// What binding keyword arguments refuses is refused by the checker, the
/// same with `quarz run` and `quarz build` (#941: compiled code lays a
/// direct call's keywords out itself and never sees these calls): a
/// parameter without a default left out, one given by position and by
/// keyword or twice by keyword, an unknown keyword.
#[test]
fn keyword_argument_errors_are_the_checkers_with_run_and_build() {
    let dir = std::env::temp_dir().join(format!("quarz-kw-errors-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    for (src, want) in [
        (
            "def f(a: Int, *, b: Int) -> Int = a + b\np f(1)\n",
            "error: f(a: Int, b: Int) -> Int is missing the argument `b`",
        ),
        (
            "def f(a: Int, b: Int = 0) -> Int = a + b\np f(1, 2, b: 3)\n",
            "error: argument `b` given twice",
        ),
        (
            "def f(a: Int, *, b: Int = 0) -> Int = a + b\np f(1, b: 2, b: 3)\n",
            "error: argument `b` given twice",
        ),
        (
            "def f(a: Int, *, b: Int = 0) -> Int = a + b\np f(1, c: 3)\n",
            "error: f(a: Int, b: Int = ...) -> Int has no parameter `c`",
        ),
    ] {
        let path = dir.join("bad.qz");
        std::fs::write(&path, src).unwrap();
        for args in [vec!["run"], vec!["build", "-o"]] {
            let mut cmd = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"));
            cmd.args(&args);
            if args[0] == "build" {
                cmd.arg(dir.join("bad"));
            }
            let out = cmd.arg(&path).output().expect("quarz");
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(!out.status.success(), "{args:?} {src}");
            assert!(
                err.contains("bad.qz:2:3: ") && err.contains(want),
                "{args:?}: {err}"
            );
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// #1430: a constant in a required file, first reached from a check
/// thrown away in another file (a block's first check), keeps its
/// initializer's refusal, with the cache off, cold and warm.
#[test]
fn a_required_files_constant_keeps_its_refusal_cold_and_warm() {
    let dir = std::env::temp_dir().join(format!("quarz-lazy-const-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("lib.qz"),
        "extension Array[T <: Int]\n  def tag -> Int = sum\nend\nextension Array[T <: String]\n  def tag -> Int = join.size\nend\ndef pick(b: Bool) -> Array[Int] | Array[String] = b ? [1, 2] : [\"ab\", \"c\"]\nR = pick(false).tag\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("main.qz"),
        "require_relative \"lib\"\nA = [1].map { |v| R }\np A\n",
    )
    .unwrap();
    let cache = dir.join("cache");
    let check = |env: (&str, &str)| {
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
            .args(["check", "main.qz"])
            .current_dir(&dir)
            .env_remove("QUARZ_NO_CACHE")
            .env_remove("QUARZ_CACHE_DIR")
            .env(env.0, env.1)
            .output()
            .unwrap();
        (
            out.status.success(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    };
    for env in [
        ("QUARZ_NO_CACHE", "1"),
        ("QUARZ_CACHE_DIR", cache.to_str().unwrap()),
        ("QUARZ_CACHE_DIR", cache.to_str().unwrap()),
    ] {
        let (ok, err) = check(env);
        assert!(!ok, "{env:?}: accepted");
        assert!(
            err.contains("lib.qz:8:5: error: cannot tell at run time which `tag` to call"),
            "{env:?}: {err}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A negative judgment sees another file's extension (#1455's decision
/// (n)), with the cache on in both orders: `a.qz` alone has no extension
/// making `Nil` an `Mo`, so its `else` is dead and unchecked; `b.qz`
/// requires it and has one (scoped, in another module), so in that program
/// the `else` is checked (`x` stays an `Mo` there, as the lexical view names it) and refused. A file's key
/// holds every loaded file's interface, its extensions included
/// (`cache::interface`), so a result for `a.qz` alone is not reused for
/// the program with `b.qz`, nor the other way round.
#[test]
fn a_negative_judgment_sees_another_files_extension_cold_and_warm() {
    let dir = std::env::temp_dir().join(format!("quarz-any-ext-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("a.qz"),
        "module Mo\n  def n -> Int = 1\nend\ndef f(x: Mo) -> Int = x ? 1 : x.size\nputs 0\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("b.qz"),
        "require_relative \"a\"\nmodule Other\n  extension Nil\n    include Mo\n  end\nend\nputs 1\n",
    )
    .unwrap();
    let check = |file: &str, cache: &std::path::Path| {
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
            .args(["check", file])
            .current_dir(&dir)
            .env_remove("QUARZ_NO_CACHE")
            .env("QUARZ_CACHE_DIR", cache)
            .output()
            .unwrap();
        (
            out.status.success(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    };
    let refused = "a.qz:4:31: error: undefined method `size` for Mo";
    for (order, files) in [("a first", ["a.qz", "b.qz"]), ("b first", ["b.qz", "a.qz"])] {
        let cache = dir.join(format!("cache-{}", order.replace(' ', "-")));
        // Cold, then warm, in this order.
        for round in ["cold", "warm"] {
            for file in files {
                let (ok, err) = check(file, &cache);
                if file == "a.qz" {
                    assert!(
                        ok && !err.contains("`size`"),
                        "{order}, {round}, {file}: {err}"
                    );
                } else {
                    assert!(
                        !ok && err.contains(refused),
                        "{order}, {round}, {file}: {err}"
                    );
                }
            }
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// #1576: a conversion on a local builder that is its last use is told to
/// `drain`, once, by `quarz check` and `quarz run` alike. The site is the
/// checker's (a local whose every assignment is a fresh builder and whose
/// builder never leaves it: only ever a call's receiver, a `Self` result
/// unused or itself a receiver); "not read again" is the lowering's
/// liveness on the function as lowered. Each cell: the warnings expected.
/// Silent: read again (after, or by the next turn of a loop), a parameter,
/// a field, an alias (`c = b`, `c = (b << 1)`), passed to a call, stored
/// in an array or a field, returned later, captured by a closure, handed
/// to `tap`'s block. Warned: each of the six conversions, `b << 1 << 2`,
/// `b[0] = v` and `b[0] += v` as receivers, a `var` reassigned (each
/// value's last conversion).
#[test]
fn a_builders_conversion_at_its_last_use_is_told_to_drain() {
    let dir = std::env::temp_dir().join(format!("quarz-drain-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let cells: &[(&str, usize, &str)] = &[
        (
            "last",
            1,
            r#"def f -> Array[Int]
  b = Array::Builder[Int].new
  b << 1
  b.to_a
end
p f
"#,
        ),
        (
            "chain",
            1,
            r#"def f -> Array[Int]
  b = Array::Builder[Int].new
  b << 1 << 2
  b.to_a
end
p f
"#,
        ),
        (
            "loop",
            0,
            r#"def f -> Int
  b = Array::Builder[Int].new
  n = 0
  3.times do |i|
    b << i
    n += b.to_a.size
  end
  n
end
p f
"#,
        ),
        (
            "readafter",
            0,
            r#"def f -> Int
  b = Array::Builder[Int].new
  b << 1
  a = b.to_a
  a.size + b.size
end
p f
"#,
        ),
        (
            "param",
            0,
            r#"def f(b: Array::Builder[Int]) -> Array[Int] = b.to_a
p f(Array::Builder[Int].new)
"#,
        ),
        (
            "field",
            0,
            r#"class C
  @b: Array::Builder[Int] = Array::Builder[Int].new
  def g -> Array[Int] = @b.to_a
end
p C.new.g
"#,
        ),
        (
            "reassign",
            2,
            r#"def f -> Int
  b = Array::Builder[Int].new
  b << 1
  x = b.to_a
  b = Array::Builder[Int].new
  b << 2
  x.size + b.to_a.size
end
p f
"#,
        ),
        (
            "alias",
            0,
            r#"def f -> Int
  b = Array::Builder[Int].new
  c = b
  b << 1
  x = b.to_a
  x.size + c.size
end
p f
"#,
        ),
        (
            "passed",
            0,
            r#"def keep(b: Array::Builder[Int]) -> Int = b.size
def f -> Array[Int]
  b = Array::Builder[Int].new
  keep(b)
  b.to_a
end
p f
"#,
        ),
        (
            "stored",
            0,
            r#"def f -> Array[Array::Builder[Int]]
  b = Array::Builder[Int].new
  xs = [b]
  b.to_a
  xs
end
p f.size
"#,
        ),
        (
            "field_store",
            0,
            r#"class C
  var @k: Array::Builder[Int]? = nil
  def g -> Array[Int]
    b = Array::Builder[Int].new
    @k = b
    b.to_a
  end
end
p C.new.g
"#,
        ),
        (
            "returned",
            0,
            r#"def f -> [Array[Int], Array::Builder[Int]]
  b = Array::Builder[Int].new
  x = b.to_a
  [x, b]
end
p f[0]
"#,
        ),
        (
            "closure",
            0,
            r#"def f -> Array[Int]
  b = Array::Builder[Int].new
  g = -> { b.size }
  b << 1
  x = b.to_a
  g.call
  x
end
p f
"#,
        ),
        (
            "tap",
            0,
            r#"def f -> Array[Int]
  b = Array::Builder[Int].new
  b.tap { |z| z << 1 }
  b.to_a
end
p f
"#,
        ),
        (
            "alias_self",
            0,
            r#"def f -> Int
  b = Array::Builder[Int].new
  c = (b << 1)
  x = b.to_a
  x.size + c.size
end
p f
"#,
        ),
        (
            "str",
            1,
            r#"def f -> String
  b = String::Builder.new
  b << "x"
  b.to_s
end
p f
"#,
        ),
        (
            "hash",
            1,
            r#"def f -> Hash[Int, Int]
  b = Hash::Builder[Int, Int].new
  b[1] = 2
  b.to_h
end
p f
"#,
        ),
        (
            "set",
            1,
            r#"def f -> Set[Int]
  b = Set::Builder[Int].new
  b << 1
  b.to_set
end
p f
"#,
        ),
        (
            "bytes",
            1,
            r#"def f -> Bytes
  b = Bytes::Builder.new
  b << 1
  b.to_bytes
end
p f
"#,
        ),
        (
            "snap",
            1,
            r#"def f -> Array[Int]
  b = Array::Builder[Int].new
  b << 1
  b.snapshot
end
p f
"#,
        ),
        (
            "opidx",
            1,
            r#"def f -> Int
  b = Array::Builder[Int].new
  b << 1
  b[0] += 2
  b.to_a.sum
end
p f
"#,
        ),
        // A block lowered in place for one call and as a closure for
        // another: the local is a frame slot everywhere, silent.
        (
            "mixed",
            0,
            r#"def f -> Array[Int]
  b = Array::Builder[Int].new
  [1, 2].each { |x| b << x }
  g = -> { b.size }
  x = b.to_a
  g.call
  x
end
p f
"#,
        ),
        // The conversion inside an in-place block: the next turn reads
        // `b`, silent; the warning is the final `out.to_a`.
        (
            "inblock",
            1,
            r#"def f -> Array[Array[Int]]
  b = Array::Builder[Int].new
  out = Array::Builder[Array[Int]].new
  [1, 2].each { |x| b << x; out << b.to_a }
  out.to_a
end
p f
"#,
        ),
    ];
    let warning =
        "this copies the builder's contents, and the builder is not used again: write `drain`";
    for (name, expected, src) in cells {
        let file = format!("{name}.qz");
        std::fs::write(dir.join(&file), src).unwrap();
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
            .args(["check", &file])
            .current_dir(&dir)
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{name}: {err}");
        assert_eq!(err.matches(warning).count(), *expected, "{name}: {err}");
    }
    // `run` prints it too, once.
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .args(["run", "last.qz"])
        .current_dir(&dir)
        .output()
        .unwrap();
    let err = String::from_utf8_lossy(&out.stderr);
    assert_eq!(err.matches(warning).count(), 1, "run: {err}");
    // A builder of one constant's or field's initializer and one of
    // another's are two locals, though both are their initializer's
    // first (#2186): what one does with its builder (it leaves it,
    // `keep`) says nothing of the other's, whose conversion is warned
    // of, at its line, by `run` and by `check` (#2280). In the order of
    // the declarations and the other; a constant first checked by a use
    // in another's initializer, and by one in an overload's trial that is
    // thrown away; the fields of two classes, and two fields of one; a
    // top-level local beside a constant of its file; none leaving, where
    // both are warned of; and a module's constant, a header's default, a
    // generic class's field's and a parameter's.
    let keep = "def keep(b: Array::Builder[Int]) -> Int = 0\n";
    let left = |c: &str, x: &str| {
        format!("{c} = begin\n  {x} = Array::Builder[Int].new\n  keep({x})\n  {x}.to_a\nend\n")
    };
    let kept = |c: &str, x: &str, v: &str| {
        format!("{c} = begin\n  {x} = Array::Builder[Int].new\n  {x} << {v}\n  {x}.to_a\nend\n")
    };
    let field = |c: &str, body: &str| {
        format!("class {c}\n  @a: Array[Int] = begin\n    x = Array::Builder[Int].new\n    {body}\n    x.to_a\n  end\n  def a -> Array[Int] = @a\nend\n")
    };
    type Cell = (&'static str, String, &'static [(usize, usize)]);
    let initializers: [Cell; 9] = [
        (
            "left_first",
            format!("{keep}{}{}p A, B\n", left("A", "x"), kept("B", "y", "1")),
            &[(10, 3)],
        ),
        (
            "left_second",
            format!("{keep}{}{}p A, B\n", kept("B", "y", "1"), left("A", "x")),
            &[(5, 3)],
        ),
        (
            "lazy",
            format!(
                "{keep}{}{}p A, B\n",
                kept("B", "y", "A.size"),
                left("A", "x")
            ),
            &[(5, 3)],
        ),
        (
            "trial",
            format!(
                "{keep}def ov(f: () -> String) -> Int = 1\ndef ov(f: () -> Int) -> Int = 2\nB = ov(-> {{ A.size }})\n{}{}p A, B, E\n",
                kept("A", "x", "1"),
                left("E", "z")
            ),
            &[(8, 3)],
        ),
        (
            "fields",
            format!(
                "{keep}{}{}p C.new.a, D.new.a\n",
                field("C", "keep(x)"),
                field("D", "x << 2")
            ),
            &[(14, 5)],
        ),
        (
            "one_class",
            format!(
                "{keep}class C\n  @a: Array[Int] = begin\n    x = Array::Builder[Int].new\n    x << 1\n    x.to_a\n  end\n  @b: Array[Int] = begin\n    y = Array::Builder[Int].new\n    keep(y)\n    y.to_a\n  end\n  def a -> Array[Int] = @a\nend\np C.new.a\n"
            ),
            &[(6, 5)],
        ),
        (
            "top_level",
            format!(
                "{keep}{}y = Array::Builder[Int].new\ny << 1\np A, y.to_a\n",
                left("A", "x")
            ),
            &[(9, 6)],
        ),
        (
            "both",
            format!("{}{}p A, B\n", kept("A", "x", "1"), kept("B", "y", "1")),
            &[(4, 3), (9, 3)],
        ),
        (
            "places",
            "module M\n  C = [1].flat_map do |i|\n    x = Array::Builder[Int].new\n    x << i\n    x.to_a\n  end\nend\ndata P = (a: Array[Int] = [1].flat_map { |i| x = Array::Builder[Int].new; x << i; x.to_a })\nclass G[T]\n  @a: Array[Int] = begin\n    x = Array::Builder[Int].new\n    x << 1\n    x.to_a\n  end\n  @h: Array[Int]\n  def initialize(@h: Array[Int] = begin\n    x = Array::Builder[Int].new\n    x << 1\n    x.to_a\n  end); end\n  def a -> Array[Int] = @a + @h\nend\np M::C, P.new.a, G[Int].new.a\n".to_string(),
            &[(5, 5), (8, 83), (13, 5), (19, 5)],
        ),
    ];
    for (command, (name, src, lines)) in ["run", "check"]
        .into_iter()
        .flat_map(|c| initializers.iter().map(move |i| (c, i)))
    {
        let file = format!("init_{name}.qz");
        std::fs::write(dir.join(&file), src).unwrap();
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
            .args([command, &file])
            .current_dir(&dir)
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{command} {name}: {err}");
        assert_eq!(
            err.matches(warning).count(),
            lines.len(),
            "{command} {name}: {err}"
        );
        for (line, column) in *lines {
            assert!(
                err.contains(&format!("{file}:{line}:{column}: warning: {warning}")),
                "{command} {name}: {err}"
            );
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// The `case … when` without `else` the checker took as covering its
/// subject are recorded (`Output::covering_cases`, the checker's record of
/// its own verdict, which `check --tree` prints): one that covers is in,
/// one that does not is out; a covering case checked first in a check
/// that is thrown away (a block's first check, an overload trial) and one
/// in a constant's initializer are in.
#[test]
fn a_covering_case_is_recorded() {
    let h = "class Animal\n  def initialize; end\nend\nclass Dog < Animal\nend\n";
    let covering = "case x\n  when Animal then 1\n  when Int then 2\n  end";
    let count = |src: &str| common::checked_output(src).covering_cases.len();
    // In, and out (no `else`, not covered: `nil` possible).
    assert_eq!(
        count(&format!(
            "{h}def f(x: Animal | Int) -> Int\n  {covering}\nend\n"
        )),
        1
    );
    assert_eq!(
        count(&format!("{h}def f(x: Animal | Int | String) -> Int?\n  case x\n  when Animal then 1\n  when Int then 2\n  end\nend\n")),
        0
    );
    // With `else`: not recorded (nothing to decide).
    assert_eq!(
        count(&format!("{h}def f(x: Animal | Int) -> Int\n  case x\n  when Animal then 1\n  else 2\n  end\nend\n")),
        0
    );
    // In a block checked once per element type (its checks before the kept
    // one thrown away), in an overload trial, in a constant's initializer.
    assert_eq!(
        count(&format!(
            "{h}def f(xs: Array[Animal | Int]) -> Array[Int] = xs.map {{ |x| {covering} }}\n"
        )),
        1
    );
    assert_eq!(
        count(&format!("{h}def ov(f: () -> String) -> Int = 1\ndef ov(f: () -> Int) -> Int = 2\ndef pick -> Animal | Int = 1\nA = ov(-> {{ x = pick\n  {covering} }})\n")),
        1
    );
    assert_eq!(
        count(&format!("{h}def pick -> Animal | Int = 1\nB = [1].map {{ |v| R }}\nR = (x = pick\n  {covering})\n")),
        1
    );
}

/// A conversion function's name with a space before `(` is the class's
/// constant, and the `(` a parse error, as for `Integer` (#932: `Date`
/// and `Time` became functions too).
#[test]
fn a_conversion_functions_name_and_a_space_before_the_parenthesis() {
    for name in ["Integer", "Date", "Time"] {
        let out = common::diagnostics(&format!("puts {name} (\"2026-11-20\")\n")).join("\n");
        assert!(
            out.contains("error: expected end of line, found `(`"),
            "{out}"
        );
    }
}

/// A range pattern with neither bound would match every value (#1418, no
/// range is open at both ends): a parse error, in each place a pattern
/// goes. A local after `..` is no bound (it starts the body: #1411).
#[test]
fn a_range_pattern_needs_a_bound() {
    let msg = "error: a range pattern needs a bound";
    for src in [
        "def w(s: Int) -> Int\n  case s\n  in .. then 1\n  else 0\n  end\nend\n",
        "def w(s: Int) -> Int\n  case s\n  in ... then 1\n  else 0\n  end\nend\n",
        "def w(s: Int) -> Bool = s in ..\n",
        "def w(s: Int) -> Int\n  case s\n  in .. => y then y\n  else 0\n  end\nend\n",
        "def w(s: Int | String) -> Int\n  case s\n  in .. | \"q\" then 1\n  else 0\n  end\nend\n",
        "def w(s: Int, x: Int) -> Int\n  case s\n  in .. if x > 0 then 1\n  else 0\n  end\nend\n",
    ] {
        let out = common::diagnostics(src).join("\n");
        assert!(out.contains(msg), "{src:?}: {out}");
        assert_eq!(out.matches("error:").count(), 1, "{src:?}: {out}");
    }
    // Something else after `..` on the line (a local, a symbol, `self`,
    // `true`, `+5`, a bracketed expression): one error, that a bound is a
    // literal or a constant (not also the closing bracket's).
    for bound in [
        "hi",
        "self",
        "true",
        "+5",
        "(5)",
        "[1]",
        "(hi + 1)",
        "[[1], (2)]",
    ] {
        let src = format!("class C\n  def initialize; end\n  def w(s: Int, hi: Int?) -> Int\n    case s\n    in ..{bound} then 1\n    else 0\n    end\n  end\nend\n");
        let out = common::diagnostics(&src).join("\n");
        assert!(
            out.contains("error: a range pattern's bound is a literal (a number, a string, a symbol) or a constant"),
            "{bound}: {out}"
        );
        assert_eq!(out.matches("error:").count(), 1, "{bound}: {out}");
    }
    // A string with interpolation, on either side: no literal, one error
    // each (a pattern inside it could bind, as `"#{(e in Int => z)}"`).
    let out = common::diagnostics("def w(s: String, n: Int) -> Int\n  case s\n  in \"a\"..\"a#{n}\" then 1\n  in \"b#{n}\".. then 2\n  else 0\n  end\nend\n").join("\n");
    assert_eq!(
        out.matches("error: a range pattern's bound is a literal (a number, a string, a symbol) or a constant").count(),
        2,
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 2, "{out}");
    // A negated constant, on either side (decided 2026-12-08); a negated
    // local or a call on a constant is not one: one error each.
    let out = common::diagnostics("module M\n  MAX = 9\nend\nLIMIT = 5\ndef w(s: Int) -> Int\n  case s\n  in -LIMIT..LIMIT then 1\n  in ..-M::MAX then 2\n  in -M::MAX... then 3\n  else 0\n  end\nend\n").join("\n");
    assert!(!out.contains("error:"), "{out}");
    for (pattern, at) in [
        ("in -hi..", "-hi"),
        ("in ..-hi", "-hi"),
        ("in ..LIMIT.succ", "LIMIT.succ"),
        ("in -LIMIT.succ..", "-LIMIT.succ"),
    ] {
        let src = format!("LIMIT = 5\ndef w(s: Int, hi: Int) -> Int\n  case s\n  {pattern} then 1\n  else 0\n  end\nend\n");
        let out = common::diagnostics(&src).join("\n");
        assert_eq!(
            out.matches("error: a range pattern's bound is a literal (a number, a string, a symbol) or a constant").count(),
            1,
            "{pattern} ({at}): {out}"
        );
        assert_eq!(out.matches("error:").count(), 1, "{pattern}: {out}");
    }
    // A constant path, as before `..` (`::MAX` and `M::MAX`, #1427).
    let out = common::diagnostics("module M\n  MAX = 9\nend\nMAX = 9\ndef w(s: Int) -> Int\n  case s\n  in ..::MAX then 1\n  in ..M::MAX then 2\n  else 0\n  end\nend\n").join("\n");
    assert!(!out.contains("error:"), "{out}");
    // One bound is enough.
    for src in [
        "def w(s: Int) -> Int\n  case s\n  in ..5 then 1\n  in 9.. then 2\n  else 0\n  end\nend\n",
        "MAX = 5\ndef w(s: Int) -> Bool = s in ..MAX\n",
    ] {
        let out = common::diagnostics(src).join("\n");
        assert!(!out.contains("error:"), "{src:?}: {out}");
    }
}

/// What a procedure type's keywords and a block's or a lambda's keyword
/// parameters cannot be (docs/02 §1): a default in a written type, a
/// `*rest` in a type or in a lambda (#2075: its body saw an element where
/// a call bound an array), `&block` in a lambda (#2080), `**` in a block, `&block` in a block (#2089), a duplicate, a missing `->`.
#[test]
fn procedure_type_keyword_syntax() {
    let out = common::diagnostics(
        "a: (Int, *, k: Int = 1) -> Int = ->(x: Int, *, k: Int = 1) { x }\nb: (*xs) -> Int = -> { 1 }\nc = [1].map { |x, **o| x }\nd: (*, k: Int, k: Int) -> Int = ->(*, k: Int) { k }\ne: (Int, *, k: Int) = 1\nok = ->(x: Int, *, k: Int = 2) { x + k }\nr = ->(a: Int, *xs: String) { a }\nr1 = ->(*xs: String) { 1 }\nr2 = ->a, *xs { a }\nb = ->(a: Int, &blk: (Int) -> Int) { a }\nb1 = ->(&blk: () -> Int) { 1 }\n",
    )
    .join("\n");
    for msg in [
        "a procedure type lists its required keywords only",
        "a procedure type has no `*rest` parameter",
        "a procedure takes no `**rest`",
        "a lambda takes no `*rest`: a procedure's type has no rest parameter; take an array (`xs: Array[T]`)",
        "a lambda takes no `&block`: a procedure's type has no block parameter; take the procedure as a parameter (`b: (Int) -> Int`)",
        "keyword `k` is listed twice",
        "expected `->` after a procedure type's parameters",
    ] {
        assert!(out.contains(msg), "{msg:?} in {out}");
    }
    assert!(!out.contains("take no default"), "{out}");
    // Each of the three lambdas with a rest, and nothing for a block's.
    assert_eq!(out.matches("a lambda takes no `*rest`").count(), 3, "{out}");
    assert_eq!(
        out.matches("a lambda takes no `&block`").count(),
        2,
        "{out}"
    );
    let block =
        "def e(&: (Int, Int) -> Void)\n  yield 1, 2\nend\ne { |a, *r| x: Array[Int] = r }\n";
    let out = common::diagnostics(block).join("\n");
    assert!(!out.contains("error:"), "{out}");
    // A block's `&b` is refused as a lambda's is (#2089): it was accepted
    // and never bound.
    let amp = "def one(&: (Int) -> Int) -> Int = yield 1\np one { |x, &b| x }\none do |x, &b: (Int) -> Int|\n  x\nend\n";
    let out = common::diagnostics(amp).join("\n");
    assert_eq!(
        out.matches("a block takes no `&block`: a procedure's type has no block parameter")
            .count(),
        2,
        "{out}"
    );
}

/// A field default's error and a required field's are reported in the
/// class's own file, whatever unit is checked last: with a standard
/// library required, they were at its line 1 (#405).
#[test]
fn field_errors_in_their_own_file_with_a_library_required() {
    let dir = std::env::temp_dir().join(format!("quarz-field-file-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let body = "data D = (a: Int, b: Int = a * 2)\nclass C\n  @x: Int\nend\n";
    let mut outs = Vec::new();
    for (name, head) in [("with.qz", "require \"base64\"\n"), ("without.qz", "\n")] {
        std::fs::write(dir.join(name), format!("{head}{body}")).unwrap();
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
            .args(["check", name])
            .current_dir(&dir)
            .env("QUARZ_NO_CACHE", "1")
            .output()
            .unwrap();
        assert!(!out.status.success());
        let err = String::from_utf8_lossy(&out.stderr).replace(name, "FILE");
        outs.push(err);
    }
    let _ = std::fs::remove_dir_all(&dir);
    for err in &outs {
        assert!(
            err.contains("FILE:2:28: error: a field's default cannot use the object"),
            "{err}"
        );
        assert!(
            err.contains("FILE:4:3: error: field `@x` has no default and `C` has no `initialize` to assign it"),
            "{err}"
        );
    }
    assert_eq!(outs[0], outs[1]);
}

/// `Decimal` (std/decimal.qz, #889) is ordered against `Decimal`s only
/// and combines with no `Float`, and an `Int` takes no `Decimal`: each a
/// compile error (equality and order across the number classes are
/// #891).
#[test]
fn decimal_mixes_with_no_float_and_orders_only_decimals() {
    let dir = std::env::temp_dir().join(format!("quarz-decimal-mix-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("mix.qz"),
        "d = Decimal.parse(\"1\")\np d < 3\np d + 0.1\np 3 + d\np d == 3\n",
    )
    .unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .args(["check", "mix.qz"])
        .current_dir(&dir)
        .env("QUARZ_NO_CACHE", "1")
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert!(!out.status.success());
    let err = String::from_utf8_lossy(&out.stderr);
    for expected in [
        "mix.qz:2:7: error: argument `other` of <(other: T) -> Bool expects Decimal but found Int",
        "mix.qz:3:7: error: argument `other` of +(other: Decimal | Int | Integer) -> Decimal expects Decimal | Int | Integer but found Float",
        "mix.qz:4:3: error: no overload of `+` on Int matches (Decimal)",
    ] {
        assert!(err.contains(expected), "{expected}\n{err}");
    }
    // (`d == 3` compiles: `==` takes an `Object`, and is false.)
    assert!(!err.contains("mix.qz:5:"), "{err}");
}

/// `JSON.generate`'s protocol (#1333, decided 2026-12-01). Warned: a
/// `to_json` a class or module declares itself, taking no required
/// argument, whose owner is not a `JSON::Serializable` (a class not
/// including it, a module not including it, a `Decimal` subclass, a module
/// an including class includes, a superclass of an including class: the
/// generator calls it only through a class including the module); and a
/// class conforming that the generator does not write by `to_json` (a
/// conditional extension's conformance; a built-in value class; a
/// subclass's conditional extension re-including the module is refused
/// since #1340). Not warned: an including
/// class's optional-parameter `to_json` (it implements the requirement),
/// an including module's (reached by `super` or not), an including
/// abstract-free module, a `to_json` with a required argument, a class
/// method, an extension's own `to_json` (it takes no part in dynamic
/// dispatch), a generated `to_json` of an including class (one of a class
/// not including it is warned at the statement), a subclass of a
/// conditionally conforming class whose arguments meet the bound, nor
/// anything without `json`. Each warning is in the file of what it names.
#[test]
fn a_to_json_json_generate_does_not_call_is_warned() {
    let dir = std::env::temp_dir().join(format!("quarz-json-hooks-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let check = |name: &str, src: &str| -> String {
        std::fs::write(dir.join(name), src).unwrap();
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
            .args(["check", name])
            .current_dir(&dir)
            .env("QUARZ_NO_CACHE", "1")
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stderr).into_owned()
    };
    let err = check(
        "hooks.qz",
        r#"require "json"
class Plain
  def to_json -> String = "1"
end
module Loose
  abstract def to_json -> String
end
class D2 < Decimal
  override def to_json -> String = "2"
end
class G[T]
  @v: T
  def initialize(@v: T); end
end
extension G[T <: Int]
  include JSON::Serializable
  def to_json -> String = (@v + 1).to_s
end
class GInt < G[Int]
end
class Ser
  include JSON::Serializable
  def to_json(indent: Int = 2) -> String = "3"
end
module Tight
  include JSON::Serializable
end
class Other
  def to_json(indent: Int) -> String = "4"
  def self.to_json -> String = "5"
end
module Shown
  def to_json -> String = "6"
end
class ShownSer
  include JSON::Serializable
  include Shown
end
class Sup
  def to_json -> String = "7"
end
class SubSer < Sup
  include JSON::Serializable
end
extension Other
  def to_json -> String = "8"
end
extension Int
  include JSON::Serializable
  def to_json -> String = "10"
end
"#,
    );
    for expected in [
        "hooks.qz:3:3: warning: `Plain#to_json`: `Plain` is not a `JSON::Serializable`, so `JSON.generate` does not call it on `Plain` objects (it is called only through a class that includes the standard library's `JSON::Serializable`); include it in `Plain`",
        "hooks.qz:6:12: warning: `Loose#to_json`: `Loose` is not a `JSON::Serializable`",
        "hooks.qz:9:12: warning: `D2#to_json`: `D2` is not a `JSON::Serializable`",
        "hooks.qz:33:3: warning: `Shown#to_json`: `Shown` is not a `JSON::Serializable`",
        "hooks.qz:40:3: warning: `Sup#to_json`: `Sup` is not a `JSON::Serializable`",
        "hooks.qz:15:1: warning: `JSON.generate` does not call `to_json` on `G` objects: whether one is a `JSON::Serializable`, or which `to_json` it has, depends on a conditional extension's bounds, which the run time does not test",
        "hooks.qz:48:1: warning: `JSON.generate` writes `Int` values itself whatever they include: it does not call `to_json` on them",
    ] {
        assert!(err.contains(expected), "{expected}\n{err}");
    }
    assert_eq!(err.matches("warning:").count(), 7, "{err}");
    // In the file of what they name (a required one), a `to_json` a
    // `static` statement generates as a written one, and one reached by
    // `super` from an including class's not warned.
    std::fs::write(
        dir.join("lib.qz"),
        r#"class LibNo
  def to_json -> String = "1"
end
abstract class Base
  static def self.gen_json(text: String) -> Void
    def_method(:to_json) { text }
  end
end
module M1
  include JSON::Serializable
  def to_json -> String = "2"
end
"#,
    )
    .unwrap();
    let err = check(
        "main.qz",
        r#"require "json"
require_relative "lib"
class GenNo < Base
  gen_json "3"
end
class GenSer < Base
  include JSON::Serializable
  gen_json "4"
end
class C1
  include M1
  override def to_json -> String = "[" + super + "]"
end
"#,
    );
    for expected in [
        "lib.qz:2:3: warning: `LibNo#to_json`: `LibNo` is not a `JSON::Serializable`",
        "main.qz:4:3: warning: `GenNo#to_json`: `GenNo` is not a `JSON::Serializable`",
    ] {
        assert!(err.contains(expected), "{expected}\n{err}");
    }
    assert_eq!(err.matches("warning:").count(), 2, "{err}");
    // (Without `json`, nothing is warned.)
    let err = check(
        "plain.qz",
        "class Plain\n  def to_json -> String = \"1\"\nend\n",
    );
    let _ = std::fs::remove_dir_all(&dir);
    assert!(!err.contains("warning:"), "{err}");
}

/// `CommandLine`'s declarations (std/command_line.qz, #1089) refuse at
/// the statement a name, long name or short name taken, a name the
/// instances already answer or one starting with `__`, the help's own
/// names, a short name that is not one character, a type that is not a
/// value type, a second `rest` or `program`, `rest` beside `command`, a
/// `min:` above `max:`, a `raw: true` rest beside anything else, a bad
/// long name, a long name that is also a flag's negation, a command named
/// as a method the instances answer, two commands typed alike or a bad
/// command word, an enum two of whose variants have one name on the
/// command line; and at the
/// `class` line a class below a command class that declares options of
/// its own (one that declares none is accepted).
#[test]
fn command_line_declarations_are_checked_at_compile_time() {
    let dir = std::env::temp_dir().join(format!("quarz-command-line-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("bad.qz"),
        r#"require "command_line"

class Twice < CommandLine
  flag :verbose
  option :verbose, Int, default: 1
end

class Shorts < CommandLine
  flag :all, short: "a"
  flag :any, short: "a"
end

class Helps < CommandLine
  flag :help
end

class H < CommandLine
  flag :hidden, short: "h"
end

class LongShort < CommandLine
  flag :all, short: "ab"
end

class NotValue < CommandLine
  option :when, Time, default: nil
end

class TwoRests < CommandLine
  rest :a
  rest :b
end

class RestAndCommand < CommandLine
  command :x, H
  rest :a
end

class Parent < CommandLine
  flag :verbose
end

class Child < Parent
  flag :quiet
end

class Quiet < Parent
end

class Ranges < CommandLine
  rest :a, min: 3, max: 2
end

class Programs < CommandLine
  program "a"
  program "b"
end

class Methods < CommandLine
  option :hash, String, default: nil
  flag :error
  list :__values_of, String
end

class RawAfter < CommandLine
  flag :x
  rest :args, raw: true
end

class OptionAfterRaw < CommandLine
  rest :args, raw: true
  option :y, String, default: nil
end

class BadLong < CommandLine
  flag :a, long: "-a"
end

class Negates < CommandLine
  flag :color
  option :no_color, String, default: nil
end

class SameLong < CommandLine
  flag :color
  flag :b, long: "color"
end

enum Shape
  variant Circle(r: Float)
  variant Point
end

class Shapes < CommandLine
  option :shape, Shape, default: nil
end

class Commands < CommandLine
  flag :serve
  command :serve, H
end

class Commands2 < CommandLine
  command :to_s, H
end

enum Twin = HTTPServer | HttpServer

class Twins < CommandLine
  option :server, Twin, default: nil
end

class Words < CommandLine
  command :dry_run, H
  command :dry_run2, H, name: "dry-run"
end

class BadWord < CommandLine
  command :x, H, name: "-x"
end
"#,
    )
    .unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .args(["check", "bad.qz"])
        .current_dir(&dir)
        .env("QUARZ_NO_CACHE", "1")
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert!(!out.status.success());
    let err = String::from_utf8_lossy(&out.stderr);
    let expected = [
        "bad.qz:5:3: error: `option` raised ArgumentError: CommandLine: `verbose` is declared twice",
        "bad.qz:10:3: error: `flag` raised ArgumentError: CommandLine: `-a` is declared twice",
        "bad.qz:14:3: error: `flag` raised ArgumentError: CommandLine: `--help` is the help's own",
        "bad.qz:18:3: error: `flag` raised ArgumentError: CommandLine: `-h` is the help's own",
        "bad.qz:22:3: error: `flag` raised ArgumentError: CommandLine: the short name of `all` must be one letter or digit, not \"ab\"",
        "bad.qz:26:3: error: `option` raised ArgumentError: CommandLine: `Time` is not a value type (String, Int, Float, Bool, an enum whose variants have no fields)",
        "bad.qz:31:3: error: `rest` raised ArgumentError: CommandLine: `rest` is declared twice",
        "bad.qz:36:3: error: `rest` raised ArgumentError: CommandLine: a class with commands takes no `rest`",
        "bad.qz:43:1: error: `CommandLine.inherited`, run for `Child`, raised ArgumentError: CommandLine: options are declared on a direct subclass of CommandLine (`Child` is below one that declares them)",
        "bad.qz:51:3: error: `rest` raised ArgumentError: CommandLine: `min:` of `a` is above its `max:`",
        "bad.qz:56:3: error: `program` raised ArgumentError: CommandLine: `program` is given twice",
        "bad.qz:60:3: error: `option` raised ArgumentError: CommandLine: `hash` cannot name an option: `Methods` already has a method of that name (its reader would replace it); name it otherwise, and keep `--hash` with `long: \"hash\"`",
        "bad.qz:61:3: error: `flag` raised ArgumentError: CommandLine: `error` cannot name an option: `Methods` already has a method of that name (its reader would replace it); name it otherwise, and keep `--error` with `long: \"error\"`",
        "bad.qz:62:3: error: `list` raised ArgumentError: CommandLine: `__values_of` cannot name an option: names starting with `__` are CommandLine's own",
        "bad.qz:67:3: error: `rest` raised ArgumentError: CommandLine: a `rest` with `raw: true` takes every argument as given, so `RawAfter` declares nothing beside it (`x` is declared)",
        "bad.qz:72:3: error: `option` raised ArgumentError: CommandLine: `OptionAfterRaw` takes its arguments as given (`rest :args, raw: true`), so it declares nothing beside it",
        "bad.qz:76:3: error: `flag` raised ArgumentError: CommandLine: \"-a\" is not a long name for `a` (letters, digits and `-`, not starting with `-`)",
        "bad.qz:81:3: error: `option` raised ArgumentError: CommandLine: `--no-color` would both negate a flag and name an option",
        "bad.qz:86:3: error: `flag` raised ArgumentError: CommandLine: `--color` is declared twice",
        "bad.qz:95:3: error: `option` raised ArgumentError: CommandLine: `Shape` is not a value type (String, Int, Float, Bool, an enum whose variants have no fields)",
        "bad.qz:100:3: error: `command` raised ArgumentError: CommandLine: `serve` cannot name a command: `Commands` already has a method of that name (its reader would replace it); name it otherwise, and keep `serve` as the word typed with `name: \"serve\"`",
        "bad.qz:104:3: error: `command` raised ArgumentError: CommandLine: `to_s` cannot name a command: `Commands2` already has a method of that name (its reader would replace it); name it otherwise, and keep `to-s` as the word typed with `name: \"to-s\"`",
        "bad.qz:110:3: error: `option` raised ArgumentError: CommandLine: `Twin`'s variants `Twin::HTTPServer` and `Twin::HttpServer` are both `http-server` on the command line",
        "bad.qz:115:3: error: `command` raised ArgumentError: CommandLine: the command `dry-run` is declared twice",
        "bad.qz:119:3: error: `command` raised ArgumentError: CommandLine: \"-x\" is not a command's name for `x` (letters, digits, `-` and `_`, not starting with `-`)",
    ];
    for e in expected {
        assert!(err.contains(e), "{e}\n{err}");
    }
    assert_eq!(err.matches(": error: ").count(), expected.len(), "{err}");
}

/// #1224: a program's `CommandLine` subclass may not call the module's
/// own `__` methods; nor replace one, with `override` or without (#1245,
/// #552), while a program's own `__` method is replaced as any other. A
/// replacement is refused at its declaration, before the bodies are
/// checked, so a `super` in one (which #1224 refused as a call) is not
/// reached: the program with the calls has no replacement.
#[test]
fn a_command_line_subclass_uses_no_standard_double_underscore_method() {
    let dir = std::env::temp_dir().join(format!("quarz-command-line-own-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let check = |name: &str, src: &str| {
        let path = dir.join(name);
        std::fs::write(&path, src).unwrap();
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
            .arg("check")
            .arg(&path)
            .output()
            .unwrap();
        String::from_utf8_lossy(&out.stderr).into_owned()
    };
    let calls = check(
        "peek.qz",
        "class Peek < CommandLine\n  flag :x\n  def peek -> Object? = __value_of(:x)\nend\n",
    );
    let replaced = check(
        "over.qz",
        "class Over < CommandLine\n  flag :x\n  def __value_of(name: Symbol) -> Object? = super(name)\nend\nclass Marked < CommandLine\n  override def __value_of(name: Symbol) -> Object? = nil\nend\nclass Own\n  def __own -> Int = 1\nend\nclass Mine < Own\n  override def __own -> Int = 2\nend\n",
    );
    let _ = std::fs::remove_dir_all(&dir);
    let refused = "error: `CommandLine#__value_of(Symbol)` is the standard library's own: its `__` methods are not for programs";
    assert!(
        calls.contains(&format!("peek.qz:3:25: {refused}")),
        "{calls}"
    );
    assert_eq!(calls.matches(": error: ").count(), 1, "{calls}");
    for (at, class) in [("over.qz:3:3", "Over"), ("over.qz:6:12", "Marked")] {
        assert!(
            replaced.contains(&format!("{at}: error: `{class}#__value_of` replaces `CommandLine#__value_of`, the standard library's own: its `__` methods are not for programs")),
            "{replaced}"
        );
    }
    assert_eq!(replaced.matches(": error: ").count(), 2, "{replaced}");
}

/// The standard library's own `override` words, which a check takes on
/// trust (`Declarer::check_override_words`, so that checking the prelude
/// stays cheap), are validated here once for the std modules: `quarz test
/// --std --list` checks every module as a unit of its own, and with
/// `QUARZ_CHECK_STD_WORDS=1` an `override` there that replaces nothing is
/// an error (#552). `--list` runs nothing: the modules' examples are
/// run by `tests/std.rs` (`the_standard_librarys_examples_and_links`),
/// and need not run here again (#1799). The prelude's are
/// `quarz-types`' `std_words.rs`. Step 2 adds "no word missing" to both.
#[test]
fn the_standard_librarys_override_words_are_valid() {
    // (From the repository's root, where `quarz test --std` is run.)
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .args(["test", "--std", "--list"])
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .env("QUARZ_CHECK_STD_WORDS", "1")
        // (Checked, not taken from the cache: the cached results were made
        // without the switch.)
        .env("QUARZ_NO_CACHE", "1")
        .output()
        .unwrap();
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{err}");
    assert!(!err.contains("error:"), "{err}");
}

/// An accessor replaces no method with a body (#552): an `attr_reader`,
/// an `attr_writer` or a `data` field named like an inherited method with
/// a body (`Object#hash` too) is refused at its declaration, naming what
/// to write instead, and nothing else is said of it; one implementing an
/// abstract declaration is not refused.
#[test]
fn an_accessor_replaces_no_method_with_a_body() {
    let out = common::diagnostics(
        "class A\n  def name -> String = \"a\"\n  def name=(v: String) -> String = v\nend\nclass B < A\n  var @name: String = \"b\"\n  attr_reader :name\n  attr_writer :name\nend\nmodule Named\n  def label -> String = \"named\"\nend\ndata P(label: String)\n  include Named\nend\ndata Q = (hash: Int)\ndata R = (hash: String)\nabstract class C\n  abstract def size -> Int\nend\nclass D < C\n  @size: Int = 1\n  attr_reader :size\nend\n",
    );
    let text = out.join("");
    for want in [
        "test:7:3: error: `attr_reader :name` would replace `A#name`, which has a body: an accessor replaces no method; write `override def name` (docs/01 §3)",
        "test:8:3: error: `attr_writer :name` would replace `A#name=`, which has a body: an accessor replaces no method; write `override def name=` (docs/01 §3)",
        "test:13:8: error: the field `label` of `P` would replace `Named#label`, which has a body: an accessor replaces no method; name the field otherwise, or write `override def label`",
        "test:16:11: error: the field `hash` of `Q` would replace `Object#hash`, which has a body: an accessor replaces no method; name the field otherwise, or write `override def hash`",
        // (Its result type, String for `Object#hash`'s Int, is not
        // reported besides: the accessor is refused.)
        "test:17:11: error: the field `hash` of `R` would replace `Object#hash`, which has a body: an accessor replaces no method; name the field otherwise, or write `override def hash`",
    ] {
        assert!(text.contains(want), "{want}\n{text}");
    }
    assert_eq!(text.matches(": error: ").count(), 5, "{text}");
}

/// #1250: a `__` method the standard library generates into a program's
/// class (`CommandLine`'s `__spec`, made by the program's `flag`) is the
/// library's own too: a call with a receiver or without, `.:` and `&:`
/// of it are refused as #1224's are, while the library's own code that
/// reads it (`CommandLine.parse`) still works.
#[test]
fn a_generated_standard_double_underscore_method_is_the_librarys_own() {
    let dir = std::env::temp_dir().join(format!("quarz-generated-own-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("spec.qz");
    std::fs::write(
        &path,
        "class Peek < CommandLine\n  flag :x\n  def self.inner -> Object = __spec\nend\np Peek.__spec\nh = Peek.:__spec\nks: Array[Type[Peek]] = [Peek]\np ks.map(&:__spec)\n",
    )
    .unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .arg("check")
        .arg(&path)
        .output()
        .unwrap();
    std::fs::write(
        &path,
        "class Peek < CommandLine\n  flag :x\nend\np Peek.parse([\"--x\"]).x\n",
    )
    .unwrap();
    let ok = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .arg("run")
        .arg(&path)
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let err = String::from_utf8_lossy(&out.stderr);
    for at in ["spec.qz:3:30", "spec.qz:5:3", "spec.qz:6:5", "spec.qz:8:3"] {
        assert!(err.contains(&format!("{at}: error: ")), "{at}\n{err}");
    }
    assert!(
        err.contains(
            "`Peek.__spec` is the standard library's own: its `__` methods are not for programs"
        ),
        "{err}"
    );
    assert_eq!(err.matches(": error: ").count(), 4, "{err}");
    assert!(
        ok.status.success(),
        "{}",
        String::from_utf8_lossy(&ok.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&ok.stdout), "true\n");
}

/// An extension's include brings the module's class methods (#504): an
/// abstract one is required of the target class, implemented by the
/// extension's own `def self.` or the class's, else an error at the
/// extension; a module with only concrete ones needs nothing.
#[test]
fn an_extension_must_implement_an_included_modules_abstract_class_methods() {
    let out = common::diagnostics(
        r#"module M
  abstract def self.x -> String
  def self.y -> String = "y"
  def m -> Int = 1
end
module N
  def self.y -> String = "y"
  def n -> Int = 1
end
class Foo
end
extension Foo
  include M
end
class Bar
end
extension Bar
  include N
end
class Baz
  def self.x -> String = "own"
end
extension Baz
  include M
end
class Qux
end
extension Qux
  include M
  def self.x -> String = "extension's"
end
"#,
    )
    .join("\n");
    assert!(
        out.contains("`Foo` must implement `self.x` (abstract in `M`, which this extension includes): define `def self.x` in the extension or in `Foo`"),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 1, "{out}");
}

#[test]
fn a_generic_module_is_conformed_to_with_one_set_of_arguments() {
    // #504: a class conforms to a generic module with one set of
    // arguments across its includes and extensions (the class-side
    // witnesses are per module and class), the error naming the other.
    let out = common::diagnostics(
        r#"module Parsable[U]
  abstract def self.parse(s: String) -> U
  def self.again(s: String) -> U = parse(s)
end
class Num
end
module X
  extension Num
    include Parsable[String]
    def self.parse(s: String) -> String = s + "!"
  end
end
extension Num
  include Parsable[Int]
  def self.parse(s: String) -> Int = s.to_i
end
class Own
  include Parsable[String]
  def self.parse(s: String) -> String = s
end
extension Own
  include Parsable[Int]
end
class Same
end
extension Same
  include Parsable[Int]
  def self.parse(s: String) -> Int = s.to_i
end
module Y
  extension Same
    include Parsable[Int]
    def self.parse(s: String) -> Int = s.to_i + 1
  end
end
"#,
    )
    .join("\n");
    assert!(
        out.contains("`Num` already conforms to `Parsable[String]` through another extension (`extension Num` in `X`): this extension cannot make `Num` conform to `Parsable[Int]`, a generic module `Parsable` is included with one set of arguments"),
        "{out}"
    );
    assert!(
        out.contains("`Own` already includes `Parsable` (through its own `include`): an extension cannot include it again; override its methods in `Own` itself"),
        "{out}"
    );
    // (The same arguments twice: a second conformance, #517.)
    assert!(
        out.contains("31:13: error: `Same` already conforms to `Parsable[Int]` through another extension (a top-level `extension Same`): this extension cannot include it again; a class conforms to a module once"),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 3, "{out}");
}

/// #950's reproducer: a class method in the place of `Object#dup` on
/// the class value, which gave `g(B)` the class `A` typed `Type[B]`
/// (`k <= B` false), is refused at its declaration.
#[test]
fn a_class_method_in_the_place_of_dup_is_refused() {
    let out = common::diagnostics(
        "class A\n  override def self.dup -> Type[A] = A\nend\nclass B < A\nend\ndef g[T](t: Type[T]) -> Type[T] = t.dup\nk: Type[B] = g(B)\np k.name\np k <= B\n",
    )
    .join("\n");
    assert!(
        out.contains(":2:12: error: `A.dup` would take the place of `Object#dup` on the class value, whose result (Self) names the class it is called on"),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 1, "{out}");
}

#[test]
fn a_conditional_extensions_include_brings_class_methods_where_its_bound_holds() {
    // #504: `extension Box[T <: Int]; include Parsable[Int]` gives
    // `Box[Int]` the module's class methods, not `Box[String]`.
    let out = common::diagnostics(
        r#"module Parsable[U]
  abstract def self.parse(s: String) -> U
  def self.again(s: String) -> U = parse(s)
end
class Box[T]
  @v: T
  def initialize(@v: T); end
end
extension Box[T <: Int]
  include Parsable[Int]
  def self.parse(s: String) -> Int = s.to_i
end
p Box[Int].again("5") + 1
p Box[String].again("5")
"#,
    )
    .join("\n");
    assert!(
        out.contains("undefined method `again` for Type[Box[String]]"),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 1, "{out}");
}

#[test]
fn a_witness_of_an_extensions_conformance_is_checked_at_the_extension() {
    // #504: a superclass's class method is the witness of a module's
    // abstract one for the class an extension makes conform, checked as an
    // override where the extension is (wherever it is active). (A module's
    // class method with a body is its own witness, reached before the
    // superclass, #669's decision (y): accepted, below.)
    let out = common::diagnostics(
        r#"module Parsable
  abstract def self.describe -> String
end
class A
  def self.describe -> Int = 1
end
class B < A
end
module X
  extension B
    include Parsable
  end
end
"#,
    )
    .join("\n");
    assert!(
        out.contains("10:13: error: `describe` returns Int but `Parsable.describe`, which it overrides, returns String"),
        "{out}"
    );
    let out = common::diagnostics(
        r#"module Parsable
  def self.describe -> String = "parsable"
end
class A
  def self.describe -> Int = 1
end
class B < A
end
module X
  extension B
    include Parsable
  end
end
"#,
    )
    .join("\n");
    assert!(!out.contains("error:"), "{out}");
}

#[test]
fn an_abstract_class_including_the_module_itself_is_checked_for_what_runs() {
    // #748: `B` includes `M` itself below `A`'s extension's conformance, so
    // a call of `M.make` on `B` runs `B.make` (its own side's walk), not
    // the extension's recorded `A.make`; `check_abstract_type_args` reads
    // what runs (`World::class_method_target`, #681's option (a)), which
    // builds `self`: passing the abstract `B` as `Type[T]` is refused.
    let out = common::diagnostics(
        r#"module M
  abstract def self.make -> Self
end
module N
  include M
end
class A
  def initialize; end
end
extension A
  include N
  def self.make -> Self = raise "ext"
end
abstract class B < A
  include M
  def self.make -> Self
    puts "B.make runs"
    new
  end
end
def g[T <: M](t: Type[T]) -> String = t.make.class.name
puts g(B)
"#,
    )
    .join("\n");
    assert!(
        out.contains("22:8: error: cannot pass the abstract class `B` itself as `Type[T]`: `T`'s class method `make` calls `new` on its receiver, and through it would run as `B.make`; pass a concrete subclass"),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 1, "{out}");
}

#[test]
fn an_abstract_includers_concrete_subclass_implements_the_class_method() {
    // #759: an abstract class including a module with an abstract class
    // method is accepted (no witness-net internal error); a concrete
    // subclass without the class method is refused at compile time, by the
    // declarer's "must implement", and only by it.
    let out = common::diagnostics(
        r#"module M
  abstract def self.x -> String
end
abstract class A
  include M
end
class C < A
end
def f(t: Type[M]) -> String = t.x
puts f(C)
"#,
    )
    .join("\n");
    assert!(
        out.contains("error: `C` must implement `self.x` (abstract in the included module `M`)"),
        "{out}"
    );
    assert!(!out.contains("internal error"), "{out}");
    assert_eq!(out.matches("error:").count(), 1, "{out}");
}

#[test]
fn the_constructor_walk_reads_what_runs() {
    // The constructor walk reads `World::class_method_target` (#681): a
    // subclass's own class method below the class a witness is recorded
    // for takes the witness's place, and a `super` in it reaches the
    // witness, statically. So a `super` chain from the subclass's own
    // `make` reaches a module's default witness's `new` with the subclass
    // for `self` (top-level, scoped, conditional extension; a class's own
    // witness whose `super` goes on), and is refused there; the subclass's
    // own `make` without `super` (`p3n`) runs instead of the witness, whose
    // `new` it does not reach: accepted (the user's decision on #681,
    // 2026-11-15).
    let out = common::diagnostics(
        r#"module M
  def self.make -> Self = new
end
class F
  def initialize; end
end
extension F
  include M
end
class S < F
  @x: Int
  def initialize(@x: Int); end
  def self.make -> Self = super
  def x -> Int = @x
end
def f(t: Type[M]) -> String = t.make.class.name
def g[T <: M](t: Type[T]) -> String = t.make.class.name
puts f(S), g(S), S.make.class.name
"#,
    )
    .join("\n");
    assert!(out.contains("13:27: error: `super` in `S.make` runs `new` in `M.make` with `S` for `self`, but `S#initialize` does not take its arguments"), "{out}");
    let out = common::diagnostics(
        r#"module M
  def self.make -> Self = new
end
class F
  def initialize; end
end
module X
  extension F
    include M
  end
  class S < F
    @x: Int
    def initialize(@x: Int); end
    def self.make -> Self = super
    def x -> Int = @x
  end
  def self.f(t: Type[M]) -> String = t.make.class.name
  def self.run -> Void
    puts f(S), S.make.class.name
  end
end
X.run
"#,
    )
    .join("\n");
    assert!(out.contains("14:29: error: `super` in `X::S.make` runs `new` in `M.make` with `X::S` for `self`, but `X::S#initialize` does not take its arguments"), "{out}");
    let out = common::diagnostics(
        r#"module M
  def self.make -> Self = new
end
class F[T]
  def initialize; end
end
extension F[T <: Int]
  include M
end
class S < F[Int]
  @x: Int
  def initialize(@x: Int); end
  def self.make -> Self = super
  def x -> Int = @x
end
def f(t: Type[M]) -> String = t.make.class.name
puts f(S), S.make.class.name
"#,
    )
    .join("\n");
    assert!(out.contains("13:27: error: `super` in `S.make` runs `new` in `M.make` with `S` for `self`, but `S#initialize` does not take its arguments"), "{out}");
    let out = common::diagnostics(
        r#"module M
  def self.make -> Self = new
end
class F
  def initialize; end
end
module X
  extension F
    include M
  end
  def self.f(t: Type[M]) -> String = t.make.class.name
  def self.run -> Void
    puts f(S)
  end
end
class S < F
  @x: Int
  def initialize(@x: Int); end
  def self.make -> Self = new(1)
  def x -> Int = @x
end
X.run
"#,
    )
    .join("\n");
    assert!(!out.contains("error:"), "{out}");
    let out = common::diagnostics(
        r#"module M
  def self.make -> Self = new
end
class Base
  def initialize; end
  def self.make -> Self = new
end
class F < Base
  def initialize; end
  override def self.make -> Self = super
end
extension F
  include M
end
class S < F
  @x: Int
  def initialize(@x: Int); end
  override def self.make -> Self = super
  def x -> Int = @x
end
def f(t: Type[M]) -> String = t.make.class.name
def g[T <: M](t: Type[T]) -> String = t.make.class.name
puts f(S), g(S), S.make.class.name
"#,
    )
    .join("\n");
    assert!(out.contains("18:36: error: `super` in `S.make` runs `new` in `M.make` with `S` for `self`, but `S#initialize` does not take its arguments"), "{out}");
}

#[test]
fn a_super_in_the_class_method_over_a_witness_reaches_the_witness() {
    // #681's (c): `S.make` takes the extension's witness's place through
    // `Type[M]`, and its `super` reaches the extension's own `make`
    // statically (`Checker::check_super`), not `M.make`'s `new`: the
    // constructor walk puts the recorded witness after `S.make` on its
    // chain, so the witness (which raises, calling no `new`) excuses it.
    // Top-level (`p1`) and scoped (`p2`) extension.
    for src in [
        r#"module M
  def self.make -> Self = new
end
class F
  def initialize; end
end
extension F
  include M
  def self.make -> Self = raise "ext"
end
class S < F
  @x: Int
  def initialize(@x: Int); end
  def self.make -> Self = super
  def x -> Int = @x
end
def f(t: Type[M]) -> String
  t.make.class.name
rescue
  "raised"
end
def g[T <: M](t: Type[T]) -> String
  t.make.class.name
rescue
  "raised"
end
def h -> String
  S.make.class.name
rescue
  "raised"
end
puts f(S), g(S), h
"#,
        r#"module M
  def self.make -> Self = new
end
class F
  def initialize; end
end
module X
  extension F
    include M
    def self.make -> Self = raise "ext"
  end
  class S < F
    @x: Int
    def initialize(@x: Int); end
    def self.make -> Self = super
    def x -> Int = @x
  end
  def self.f(t: Type[M]) -> String
    t.make.class.name
  rescue
    "raised"
  end
  def self.g[T <: M](t: Type[T]) -> String
    t.make.class.name
  rescue
    "raised"
  end
  def self.h -> String
    S.make.class.name
  rescue
    "raised"
  end
  def self.run -> Void
    puts f(S), g(S), h
  end
end
X.run
"#,
    ] {
        let out = common::diagnostics(src).join("\n");
        assert!(!out.contains("error:"), "{out}");
    }
}

#[test]
fn an_abstract_class_method_over_a_witness_is_checked_for_what_runs() {
    // #681's (c), #748's shape: the abstract `A`'s own `make` takes the
    // extension's witness's place for `A`, and builds `new`: passing `A`
    // itself as `Type[T]` is refused (`check_abstract_type_args` reads
    // `World::class_method_target`). Top-level (`q1b`) and scoped (`q2b`)
    // extension.
    for (src, at) in [
        (
            r#"module M
  abstract def self.make -> Self
end
class F
  def initialize; end
end
extension F
  include M
  def self.make -> Self = raise "ext"
end
abstract class A < F
  def self.make -> Self
    puts "A.make runs"
    new
  end
end
def g[T <: M](t: Type[T]) -> String = t.make.class.name
puts g(A)
"#,
            "18:8",
        ),
        (
            r#"module M
  abstract def self.make -> Self
end
class F
  def initialize; end
end
abstract class A < F
  def self.make -> Self
    puts "A.make runs"
    new
  end
end
module X
  extension F
    include M
    def self.make -> Self = raise "ext"
  end
  def self.g[T <: M](t: Type[T]) -> String = t.make.class.name
  def self.run -> Void
    puts g(A)
  end
end
X.run
"#,
            "20:12",
        ),
    ] {
        let out = common::diagnostics(src).join("\n");
        assert!(
            out.contains(&format!(
                "{at}: error: cannot pass the abstract class `A` itself as `Type[T]`"
            )),
            "{out}"
        );
        assert_eq!(out.matches("error:").count(), 1, "{out}");
    }
}

#[test]
fn a_subclass_class_method_over_a_scoped_extensions_witness_is_checked() {
    // #681: the witness is resolved for the receiver, so a subclass's own
    // class method takes a scoped extension's witness's place through
    // `Type[Named]`; it is checked as an override of the module's method
    // wherever the extension is, as on the instance side (`View::Override`).
    let out = common::diagnostics(
        r#"module Named
  abstract def self.label -> String
end
class B
  def initialize; end
end
class S < B
  def initialize; end
  def self.label -> Int = 3
end
module Sc
  extension B
    include Named
    def self.label -> String = "ext"
  end
  def self.v(t: Type[Named]) -> String = t.label
  def self.go -> String = v(B) + " " + v(S)
end
puts Sc.go
"#,
    )
    .join("\n");
    assert!(
        out.contains(
            "9:3: error: `label` returns Int but `Named.label`, which it overrides, returns String"
        ),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 1, "{out}");
}

#[test]
fn a_first_candidate_of_another_type_is_refused() {
    // #669's decision (f2): the first class method of the name in the
    // class-side order with the extension active is the witness; one that
    // does not take the requirement's place by type is refused as an
    // override, not passed over. `K20` includes `O20` itself, whose `label`
    // returns Int, before the extension's `R20.label -> String` (fuzz gen4
    // seed 1895; main took `R20`'s default, `O20` being among the sources
    // it took last). The instance side's mirror is refused alike.
    let out = common::diagnostics(
        r#"module R20
  def self.label -> String = "20 default"
end
module O20
  def self.label -> Int = 20
end
class B20
  def initialize; end
end
class K20 < B20
  include O20
  def initialize; super; end
end
extension K20
  include R20
end
def via20(t: Type[R20]) -> String = t.label
x = K20.label
p via20(K20), x
"#,
    )
    .join("\n");
    assert!(
        out.contains(
            "14:11: error: `label` returns Int but `R20.label`, which it overrides, returns String"
        ),
        "{out}"
    );
    let out = common::diagnostics(
        r#"module R
  def label -> String = "R"
  def mm -> String = label + "!"
end
module O
  def label -> Int = 1
end
class B
  def initialize; end
end
class K < B
  include O
  def initialize; super; end
end
extension K
  include R
end
def via(v: R) -> String = v.label
def imp(v: R) -> String = v.mm
puts via(K.new), imp(K.new)
x = K.new.label
p x
"#,
    )
    .join("\n");
    assert!(
        out.contains("error: `label` returns Int but `R#label`, which it overrides in `K`, which includes `O`, returns String"),
        "{out}"
    );
}

#[test]
fn a_modules_own_include_pair_is_checked_at_the_module_on_both_sides() {
    // #732, shape A (the user's approval of 2026-11-15): a module's own
    // includes pair on its class side as on its instance side, and the
    // pair is checked at the module, whether or not a class includes it.
    let class_side = common::diagnostics(
        "module R\n  def self.label -> String = \"R\"\nend\nmodule O\n  def self.label -> Int = 1\nend\nmodule N\n  include R\n  include O\nend\nputs 1\n",
    )
    .join("\n");
    assert!(
        class_side.contains("error: `label` returns Int but `R.label`, which it overrides in `N`, which includes `O`, returns String"),
        "{class_side}"
    );
    let instance_side = common::diagnostics(
        "module R\n  def label -> String = \"R\"\nend\nmodule O\n  def label -> Int = 1\nend\nmodule N\n  include R\n  include O\nend\nputs 1\n",
    )
    .join("\n");
    assert!(
        instance_side.contains("error: `label` returns Int but `R#label`, which it overrides in `N`, which includes `O`, returns String"),
        "{instance_side}"
    );
}

#[test]
fn another_extensions_module_supplies_no_witness() {
    // #669's decision (y), with R0 and D: the class-side witness is looked
    // for in the class's order with this extension alone active, so a
    // scoped extension of the superclass active where it is declared
    // (`extension P17; include Q17`) supplies none: an extension completes
    // its conformance itself. Refused on both sides, as R0 refuses the
    // instance side's mirror.
    let out = common::diagnostics(
        r#"module R17
  abstract def self.label -> String
end
module Q17
  def self.label -> String = "17 superclass's extension"
end
class P17
end
class C17 < P17
  def initialize; end
end
module S17
  extension P17
    include Q17
  end
  extension C17
    include R17
  end
  def self.via17(t: Type[R17]) -> String = t.label
  def self.run -> Void
    puts via17(C17), C17.label
  end
end
S17.run
"#,
    )
    .join("\n");
    assert!(
        out.contains("error: `C17` must implement `self.label` (abstract in `R17`, which this extension includes)"),
        "{out}"
    );
    let out = common::diagnostics(
        r#"module R17
  abstract def label -> String
end
module Q17
  def label -> String = "17 superclass's extension"
end
class P17
  def initialize; end
end
class C17 < P17
  def initialize; super; end
end
module S17
  extension P17
    include Q17
  end
  extension C17
    include R17
  end
  def self.via17(v: R17) -> String = v.label
  def self.run -> Void
    puts via17(C17.new)
  end
end
S17.run
"#,
    )
    .join("\n");
    assert!(
        out.contains("error: this extension includes `R17` but nothing here implements `label`: define it in the extension or in `C17`"),
        "{out}"
    );
}

#[test]
fn a_module_default_witness_checks_new_for_the_class() {
    // #669's decision (y): `M.make`, with a body, is its own witness for
    // `A` (implementing the superclass's abstract `Base.make`; over one
    // with a body, the extension's include is refused, #1533), so its
    // `new` runs for `A` through `Type[M]`, whose `initialize` does not
    // take its arguments: refused (the program
    // `extension_class_side_no_dispatch` ran before the decision; the
    // fixture keeps its abstract variant).
    let out = common::diagnostics(
        r#"# An extension's include makes no override of a superclass's class method
# at run time (#504): `Base.make`, the witness, runs for `A` through
# `Type[Base]`, though `A` includes another module itself.
module Z
  def z -> Int = 0
end
module M
  def self.make -> Self = new
end
abstract class Base
  @i: Int
  def initialize(@i: Int); end
  abstract def self.make -> Self
  def i -> Int = @i
end
class A < Base
  include Z
end
extension A
  include M
end
def k(t: Type[Base]) -> Base = t.make
puts k(A).i + 1
"#,
    )
    .join("\n");
    assert!(
        out.contains("error: `Base#initialize`, which `A` builds with, does not take the arguments of `new` in `M.make`, which runs for `A` through its conformance by an extension"),
        "{out}"
    );
}

#[test]
fn an_extension_conformance_takes_the_modules_new_arguments() {
    // #504: a module's default class method calling `new`, which a class
    // conforming through an extension (or its subclass) reaches, is
    // checked against the class's `initialize` as for a class's own
    // include.
    let out = common::diagnostics(
        r#"module Made
  def self.make -> Self = new
end
class Num
  @v: Int
  def initialize(@v: Int); end
end
extension Num
  include Made
end
class Base
  def initialize; end
end
extension Base
  include Made
end
class Sub < Base
  @w: String
  def initialize(@w: String); end
end
def g(k: Type[Made]) -> Made = k.make
g(Num)
g(Sub)
"#,
    )
    .join("\n");
    assert!(
        out.contains("`Num#initialize` does not take the arguments of `new` in `Made.make`, which runs for `Num` through its conformance by an extension"),
        "{out}"
    );
    assert!(
        out.contains("`Sub#initialize` does not take the arguments of `new` in `Made.make`, which runs for `Sub` through its conformance by an extension"),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 2, "{out}");
}

#[test]
fn a_siblings_extension_does_not_pin_the_inherited_new() {
    // #768: `Q.make` runs for `R` through `Type[M]` below `P`'s record
    // (#681's (c)) and by inheritance; the sibling `X`'s extension records
    // `Q.make` as `X`'s witness, which says nothing about `R`, so the
    // message is the one without `extension X`.
    let out = common::diagnostics(
        r#"module M
  abstract def self.make -> Self
end
class P
  def initialize; end
  def self.make -> Self = new
end
class Q < P
  override def self.make -> Self = new
end
class R < Q
  @x: Int
  def initialize(@x: Int); end
end
class X < Q
end
extension P
  include M
end
extension X
  include M
end
def f(t: Type[M]) -> String = t.make.class.name
puts f(R) + " " + f(X)
"#,
    )
    .join("\n");
    assert!(
        out.contains("error: `R#initialize` does not take the arguments of `new` in `Q.make`, which `R` inherits: keep the parameters of `P#initialize`, their names and whether they are optional (adding only optional ones), or override `self.make` in `R`"),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 1, "{out}");
}

/// #1550: an assignment to a field without `var` that a loop's next round
/// reaches after a leave its own round made is refused at the assignment,
/// with a note at the leave saying the code runs again.
#[test]
fn a_next_round_after_a_leave_is_said_in_the_note() {
    let out = common::diagnostics(
        r#"class Reg
  def initialize; end
  def add(o: Object) -> Void
  end
end
class C
  @a: Int | String
  def initialize(r: Reg)
    @a = 0
    i = 0
    while i < 2
      @a = i
      r.add(self)
      i += 1
    end
  end
end
"#,
    )
    .join("\n");
    assert!(
        out.contains("field `@a` is assigned after the object may have left `initialize`"),
        "{out}"
    );
    assert!(
        out.contains("`self` lets the object leave here, and the code around runs again, reaching the assignment above after it"),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 1, "{out}");
}

/// #1328: the subclass whose `initialize` keeps the block `new` on `Self`
/// passes may be in another file than the class making it: refused at
/// the subclass's `initialize`, in its file.
#[test]
fn an_inherited_new_reaches_no_keeping_initialize_in_another_file() {
    let dir = std::env::temp_dir().join(format!("quarz-1328-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("base.qz"),
        "class P\n  def initialize(&: () -> Void)\n    yield\n  end\n  def self.make(&: () -> Void) -> Self\n    new(&)\n  end\nend\n",
    )
    .unwrap();
    let main = dir.join("main.qz");
    std::fs::write(
        &main,
        "require_relative \"base\"\nclass Q < P\n  var @kept: (() -> Void)? = nil\n  def initialize(&blk: () -> Void)\n    @kept = blk\n  end\nend\nQ.make { }\n",
    )
    .unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .arg("check")
        .arg(&main)
        .env("QUARZ_NO_CACHE", "1")
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "{err}");
    assert!(
        err.contains("main.qz:4:3: error: `Q#initialize` (it keeps its block, `&blk`, which `P#initialize` only yields to, `&:`, and `new` passes it as such: take it `&:`) does not take the arguments of `new` in `P.make`, which `Q` inherits"),
        "{err}"
    );
}

#[test]
fn a_siblings_extension_leaves_the_inherited_new_running() {
    // #768: the same classes, with `R` taking `new`'s arguments, run.
    common::expect(
        r#"module M
  abstract def self.make -> Self
end
class P
  def initialize; end
  def self.make -> Self = new
end
class Q < P
  override def self.make -> Self = new
end
class R < Q
end
class X < Q
end
extension P
  include M
end
extension X
  include M
end
def f(t: Type[M]) -> String = t.make.class.name
puts f(R) + " " + f(X)
"#,
        "R X\n",
    );
}

#[test]
fn a_generic_extensions_class_side_witness_is_seen_through_its_arguments() {
    // #775: a witness that another include of the same extension brings
    // (`E[...]`'s `self.label` for `R[...]`'s) is checked seen through its
    // module's arguments in the target's parameters, as one the include's
    // own modules bring. (The generic case, `E[U]` and `R[U]`, is the
    // matrix fixture `class_own_conformance_matrix`'s generic `ext_sup`
    // cells.) Concrete arguments fit and run.
    common::expect(
        "module R[T]\n  abstract def self.label(x: T) -> String\nend\nmodule E[T]\n  def self.label(x: T) -> String = \"E\"\nend\nclass B[U]\n  def initialize; end\nend\nextension B[U]\n  include E[Int]\n  include R[Int]\nend\ndef f(t: Type[R[Int]]) -> String = t.label(1)\nputs f(B[Int])\n",
        "E\n",
    );
    // One that does not take the requirement's calls stays refused: `E`
    // over another argument, and a non-generic `E` of `Int` for `R[U]`.
    for (src, msg) in [
        (
            "module R[T]\n  abstract def self.label(x: T) -> String\nend\nmodule E[T]\n  def self.label(x: T) -> String = \"E\"\nend\nclass B[U]\n  def initialize; end\nend\nextension B[U]\n  include E[String]\n  include R[U]\nend\ndef f(t: Type[R[Int]]) -> String = t.label(1)\nputs f(B[Int])\n",
            "error: `label` takes String for `x` but `R.label`, which it overrides, is given U: an override takes what the method it overrides does",
        ),
        (
            "module R[T]\n  abstract def self.label(x: T) -> String\nend\nmodule E\n  def self.label(x: Int) -> String = \"E\"\nend\nclass B[U]\n  def initialize; end\nend\nextension B[U]\n  include E\n  include R[U]\nend\ndef f(t: Type[R[Int]]) -> String = t.label(1)\nputs f(B[Int])\n",
            "error: `label` takes Int for `x` but `R.label`, which it overrides, is given U: an override takes what the method it overrides does",
        ),
    ] {
        let out = common::diagnostics(src).join("\n");
        assert!(out.contains(msg), "{src}\n{out}");
        assert_eq!(out.matches("error:").count(), 1, "{src}\n{out}");
    }
}

#[test]
fn a_superclass_extensions_conformance_fixes_a_generic_modules_arguments() {
    // #504: witnesses are found up the superclass chain, so a subclass's
    // extension cannot conform to the module with other arguments.
    let out = common::diagnostics(
        r#"module Parsable[U]
  abstract def self.parse(s: String) -> U
end
class Top
end
class Low < Top
end
extension Top
  include Parsable[String]
  def self.parse(s: String) -> String = s
end
extension Low
  include Parsable[Int]
  def self.parse(s: String) -> Int = s.to_i
end
"#,
    )
    .join("\n");
    assert!(
        out.contains("`Top` already conforms to `Parsable[String]` through another extension (a top-level `extension Top`): this extension cannot make `Low` conform to `Parsable[Int]`"),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 1, "{out}");
}

#[test]
fn one_set_of_arguments_compares_parameters_through_the_targets_arguments() {
    // #514's review: an extension's `T` is its target's `T` (through the
    // target's arguments), and a superclass's parameters are the
    // subclass's instantiation of them (`Box`'s extension is refused
    // as including what `Box` includes itself, #504).
    let out = common::diagnostics(
        r#"module Parsable[U]
  def self.again(s: String) -> String = s
end
class Box[T]
  include Parsable[T]
  def initialize; end
end
extension Box[T]
  include Parsable[T]
end
class Pair[A]
  def initialize; end
end
extension Pair[X]
  include Parsable[X]
end
module Q
  extension Pair[Y]
    include Parsable[Y]
  end
end
class Low[Z] < Pair[Z]
end
extension Low[W]
  include Parsable[W]
end
class Bad < Pair[Int]
end
extension Bad
  include Parsable[String]
end
"#,
    )
    .join("\n");
    assert!(
        out.contains("`Pair` already conforms to `Parsable[Int]` through another extension (a top-level `extension Pair`): this extension cannot make `Bad` conform to `Parsable[String]`"),
        "{out}"
    );
    assert!(
        out.contains("`Box` already includes `Parsable` (through its own `include`): an extension cannot include it again"),
        "{out}"
    );
    // (`Pair[X]` and `Pair[Y]` both including `Parsable` of the target's
    // parameter: a second conformance, #517.)
    assert!(
        out.contains("18:13: error: `Pair` already conforms to `Parsable[A]` through another extension (a top-level `extension Pair`): this extension cannot include it again; a class conforms to a module once"),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 3, "{out}");
}

#[test]
fn an_extension_cannot_include_what_the_class_includes_itself() {
    // #504 (the user's decision): a class that has the module through its
    // own or a superclass's own `include` conforms already and overrides
    // with its own `def self.`; a superclass's conformance through an
    // extension does not count, so a subclass may conform on its own.
    let out = common::diagnostics(
        r#"module M
  def self.describe -> String = "M"
end
class Base
  include M
end
class A < Base
end
extension A
  include M
  def self.describe -> String = "extA"
end
class Own
  include M
end
extension Own
  include M
end
class C
end
extension C
  include M
end
class D < C
end
extension D
  include M
  def self.describe -> String = "D"
end
"#,
    )
    .join("\n");
    assert!(
        out.contains("9:11: error: `A` already includes `M` (through `Base`'s `include`): an extension cannot include it again; override its methods in `A` itself"),
        "{out}"
    );
    assert!(
        out.contains("16:11: error: `Own` already includes `M` (through its own `include`)"),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 2, "{out}");
}

/// #1340 (decided 2026-12-02): a conditional extension cannot include a
/// module an ancestor's conformance already gives the class, conditionally
/// or not: through a superclass's unconditional extension (h4), a
/// superclass's conditional one whose bound the subclass meets (h6b), two
/// conditional ones up a chain, and on the class side. Its witness would
/// stand for every value of the class at run time. An unconditional
/// re-include stays (#517, the test above), and a conditional extension
/// that is the only source is the fixture `inherited_conditional_witness`.
/// An `include` in an extension whose type parameters have bounds is not
/// supported in 0.1.0 and refused outside the prelude (#1899), with the
/// tests' switch off (`QUARZ_UNSUPPORTED_BOUNDED_INCLUDE`, on for every
/// other test): once per extension, at its first include, top-level and
/// scoped alike, and where the class's own parameter has the bound already
/// (#1897's shape). A bounded extension's methods, an unbounded
/// extension's includes, and the prelude's own bounded include stay.
#[test]
fn a_bounded_extensions_include_is_refused_outside_the_prelude_1899() {
    let text = |ext: &str, m: &str| {
        format!("`{ext}` cannot include `{m}`: an `include` in an extension whose type parameters have bounds is not supported yet (#1899); the extension may define methods, and an extension without bounds may include modules")
    };
    let off = |src: &str| {
        quarz_types::with_bounded_include(false, || common::diagnostics(src)).join("\n")
    };
    let head =
        "module M\n  def hi -> String = \"hi\"\nend\nmodule N\n  def ho -> String = \"ho\"\nend\n";
    for (label, src, at, ext) in [
        (
            "top-level, two includes, one error",
            format!("{head}class G[T]\nend\nextension G[T <: Int]\n  include M\n  include Comparable[G[T]]\nend\nputs 1\n"),
            "10:11",
            "extension G[T <: Int]",
        ),
        (
            "scoped",
            format!("{head}class G[T, U]\nend\nmodule S\n  extension G[T <: Int, U]\n    include N\n  end\nend\nputs 1\n"),
            "11:13",
            "extension G[T <: Int, U]",
        ),
        (
            "the class's own bound written again",
            format!("{head}class Box[T <: Int]\nend\nextension Box[T <: Int]\n  include M\nend\nputs 1\n"),
            "10:11",
            "extension Box[T <: Int]",
        ),
        (
            "a module's arguments as written",
            format!("{head}class Box[T]\nend\nextension Box[T <: Int]\n  include Comparable[Box[T]]\nend\nputs 1\n"),
            "10:11",
            "extension Box[T <: Int]",
        ),
    ] {
        let out = off(&src);
        let m = match label {
            "scoped" => "N",
            "a module's arguments as written" => "Comparable[Box[T]]",
            _ => "M",
        };
        assert!(out.contains(&format!("test:{at}: error: {}", text(ext, m))), "{label}\n{out}");
        assert_eq!(out.matches("error:").count(), 1, "{label}\n{out}");
    }
    // Accepted with the switch off: a bounded extension's own methods, an
    // unbounded extension's include over a bounded class (its methods see
    // the class's bound through the module's parameter), and the prelude's
    // `extension Array[T <: Comparable[T]]; include Comparable[Array[T]]`.
    let src = format!("{head}module Num[U]\n  abstract def get -> U\nend\nclass Box[T <: Int]\n  @v: T\n  def initialize(@v: T); end\n  def get -> T = @v\nend\nextension Box[T]\n  include Num[T]\n  include M\nend\nextension Box[T <: Int]\n  def plus1 -> Int = get + 1\nend\ndef s[U <: Int](x: Num[U]) -> Int = x.get + 1\nputs s(Box.new(3)), Box.new(1).plus1, Box.new(1).hi, [[2], [1]].sort.to_s, [[1]] <= [[2]]\n");
    let out = off(&src);
    assert!(!out.contains("error:"), "{out}");
    // A bounded extension of a module keeps rule B's error, as on main.
    let out = off(&format!(
        "{head}extension Enumerable[T <: Int]\n  include M\nend\nputs 1\n"
    ));
    assert!(
        out.contains(
            "test:7:11: error: an extension of the module `Enumerable` cannot include `M`"
        ),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 1, "{out}");
    // The Shareable error at an extension's include advises the class's
    // own bound, not the refused form; at the class's own include, as
    // before.
    let (box_, sendable) = ("class Counter\n  var @n: Int\n  def initialize(@n: Int); end\nend\nclass Box[T]\n  @v: T\n  def initialize(@v: T); end\nend\n", "module Sendable\n  include Shareable\nend\n");
    let out = off(&format!(
        "{sendable}{box_}extension Box[T]\n  include Sendable\nend\nputs 1\n"
    ));
    assert!(out.contains("(its field `@v` holds one): give the class's own parameter the bound (`T <: Shareable`) and include the module in the class (an `include` in an extension with bounds is not supported yet, #1899)"), "{out}");
    let out = off(&format!("{sendable}class Box[T]\n  include Sendable\n  @v: T\n  def initialize(@v: T); end\nend\nputs 1\n"));
    assert!(
        out.contains("(its field `@v` holds one): bound it `T <: Shareable`"),
        "{out}"
    );
}

#[test]
fn a_conditional_extension_cannot_reinclude_an_inherited_conformance() {
    let out = common::diagnostics(
        r#"module Ser
  abstract def tj -> String
end
class P[T]
  @v: T
  def initialize(@v: T); end
end
extension P[T]
  include Ser
  def tj -> String = "P"
end
class Q[T] < P[T]
end
extension Q[T <: Int]
  include Ser
  def tj -> String = "Q #{@v + 1}"
end
class G[T]
  @v: T
  def initialize(@v: T); end
end
extension G[T <: Int]
  include Ser
  def tj -> String = "G"
end
class Mid < G[Int]
end
class Leaf[U] < Mid
  @u: U
  def initialize(v: Int, @u: U)
    super(v)
  end
end
extension Leaf[U <: String]
  include Ser
  def tj -> String = "Leaf #{@u.size}"
end
class A[T]
  @v: T
  def initialize(@v: T); end
end
extension A[T <: Int]
  include Ser
  def tj -> String = "A"
end
class B[T] < A[T]
end
extension B[T <: Int]
  include Ser
  def tj -> String = "B"
end
module Maker[X]
  abstract def self.mk(v: X) -> String
end
class CP[T]
end
extension CP[T]
  include Maker[T]
  def self.mk(v: T) -> String = "P"
end
class CQ[T] < CP[T]
end
extension CQ[T <: Int]
  include Maker[T]
  def self.mk(v: T) -> String = "Q #{v + 1}"
end
"#,
    )
    .join("\n");
    for expected in [
        "14:11: error: `Q` already conforms to `Ser` through a top-level `extension P`: a conditional extension cannot include it again",
        "34:11: error: `Leaf` already conforms to `Ser` through a top-level `extension G`",
        "48:11: error: `B` already conforms to `Ser` through a top-level `extension A`",
        "63:11: error: `CQ` already conforms to `Maker[T]` through a top-level `extension CP`",
    ] {
        assert!(out.contains(expected), "{expected}\n{out}");
    }
    assert_eq!(out.matches("error:").count(), 4, "{out}");
}

/// #1340's completed rule (i′): every module the conditional extension's
/// include brings is compared, not only the one written (a module that
/// includes `M`, a module whose default body calls the extension's
/// method), and "conditional" is "bounds that do not hold for every
/// value" (`extension_bounds_hold` over the target's own parameters): a
/// bound the class's own implies (`QI[T <: Int]`), or `T <: Object`, is
/// #517's unconditional re-include, accepted (the fixture
/// `inherited_conditional_witness`). An ancestor's conditional conformance
/// counts even where its bounds cannot hold at the subclass's arguments:
/// an approximation that refuses more (`Sub < P[String]` under
/// `extension P[T <: Int]`).
#[test]
fn a_conditional_extension_cannot_bring_an_inherited_conformance() {
    let out = common::diagnostics(
        r#"module M
  abstract def tj -> String
end
class P[T]
  @v: T
  def initialize(@v: T); end
end
module M2
  include M
  abstract def k -> Int
end
extension P[T]
  include M
  def tj -> String = "P"
end
class Q[T] < P[T]
end
extension Q[T <: Int]
  include M2
  def tj -> String = "Q #{@v + 1}"
  def k -> Int = 1
end
module N
  abstract def m -> String
end
module N2
  include N
  def m -> String = "N2 #{extra}"
  abstract def extra -> Int
end
class R[T]
  @v: T
  def initialize(@v: T); end
end
extension R[T]
  include N
  def m -> String = "R"
end
class S[T] < R[T]
end
extension S[T <: Int]
  include N2
  def extra -> Int = @v + 1
end
module L
  abstract def l -> String
end
class U[T]
  @v: T
  def initialize(@v: T); end
end
extension U[T <: Int]
  include L
  def l -> String = "U"
end
class Sub[V] < U[String]
end
extension Sub[V <: Int]
  include L
  def l -> String = "Sub"
end
"#,
    )
    .join("\n");
    for expected in [
        "`Q` already conforms to `M` through a top-level `extension P`: a conditional extension cannot include it again",
        "`S` already conforms to `N` through a top-level `extension R`: a conditional extension cannot include it again",
        "`Sub` already conforms to `L` through a top-level `extension U`: a conditional extension cannot include it again",
        "define the methods in `Q`'s body instead",
    ] {
        assert!(out.contains(expected), "{expected}\n{out}");
    }
    // (And `S` then lacks `m`, which only the refused include gave.)
    assert_eq!(out.matches("error:").count(), 4, "{out}");
}

/// #1340's third review: a superclass's include counts as "elsewhere" (a
/// `Bx` held as an `Enumerable` outside the bounds ran `Summable#count`,
/// and its `total`, on a `String`: a QIR fact violated on main), named as
/// whose `include` and through which written module; the class's own
/// include does not (the fixture `conditional_own_include`), nor does a
/// marker module both sides bring.
#[test]
fn a_superclass_include_counts_for_a_conditional_extension() {
    let out = common::diagnostics(
        r#"module Summable[T]
  include Enumerable[T]
  abstract def total -> Int
  override def count -> Int = total
end
class Bx0[T]
  include Enumerable[T]
  @v: T
  def initialize(@v: T); end
  def each(&: (T) -> Void) -> Void
    yield(@v)
  end
end
class Bx[T] < Bx0[T]
end
extension Bx[T <: Int]
  include Summable[T]
  def total -> Int = @v + 1
end
"#,
    )
    .join("\n");
    let expected = "`Bx` already conforms to `Enumerable[T]` through `Bx0`'s `include`: a conditional extension cannot include it again (`Summable[T]` brings it)";
    assert!(out.contains(expected), "{expected}\n{out}");
    assert!(
        out.contains("define the methods in `Bx`'s body instead"),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 1, "{out}");
}

#[test]
fn what_an_extensions_include_brings_counts_for_the_rules() {
    // #514's review: the one-arguments rule covers the generic modules an
    // include brings (`Gen[String]` through `Wrap[String]`), on the class
    // side and the instance side.
    for (src, want) in [
        (r#"module Gen[T]
  abstract def self.zero -> T
end
module Wrap[U]
  include Gen[U]
end
class C
end
extension C
  include Gen[Int]
  def self.zero -> Int = 0
end
module Y
  extension C
    include Wrap[String]
    def self.zero -> String = "s"
  end
  def self.z[T <: Wrap[String]](t: Type[T]) -> String = t.zero
  def self.w(t: Type[Wrap[String]]) -> String = t.zero
  def self.run -> Void
    s = z(C)
    puts s
    puts s.size
    puts w(C).size
  end
end
def zi[T <: Gen[Int]](t: Type[T]) -> Int = t.zero
puts zi(C) + 1
Y.run
"#, "14:13: error: `C` already conforms to `Gen[Int]` through another extension (a top-level `extension C`): this extension cannot make `C` conform to `Gen[String]` (through `Wrap[String]`)"),
        (r#"module Gen[T]
  abstract def zero -> T
end
module Wrap[U]
  include Gen[U]
end
class C
end
extension C
  include Gen[Int]
  def zero -> Int = 0
end
module Y
  extension C
    include Wrap[String]
    def zero -> String = "s"
  end
  def self.z[T <: Wrap[String]](t: T) -> String = t.zero
  def self.run -> Void
    s = z(C.new)
    puts s.size
  end
end
Y.run
"#, "14:13: error: `C` already conforms to `Gen[Int]` through another extension"),
            ] {
        let out = common::diagnostics(src).join("\n");
        assert!(out.contains(want), "{out}");
        assert_eq!(out.matches("error:").count(), 1, "{out}");
    }
}

#[test]
fn one_set_of_arguments_holds_within_an_extension() {
    // #514's review: two includes of one extension that bring a generic
    // module with other arguments.
    let out = common::diagnostics(
        r#"module Gen[T]
  def self.tag -> String = "gen"
end
module Wrap[U]
  include Gen[U]
end
class C
end
extension C
  include Gen[Int]
  include Gen[String]
end
def zi[T <: Gen[Int]](t: Type[T]) -> String = t.tag
def zs[T <: Gen[String]](t: Type[T]) -> String = t.tag
puts zi(C), zs(C)
"#,
    )
    .join("\n");
    assert!(
        out.contains("9:11: error: `C` already conforms to `Gen[Int]` through an earlier `include` of this extension: this extension cannot make `C` conform to `Gen[String]`"),
        "{out}"
    );
}

#[test]
fn witnesses_through_a_module_and_a_generic_superclass_are_checked() {
    // #514's review: an extension of a module including a module with
    // class methods is refused (#530); a generic superclass's class method
    // is checked as the class sees it.
    let out = common::diagnostics(
        r#"module M
  abstract def self.make -> Self
end
module Mid
end
extension Mid
  include M
  def self.make -> Self = new
end
class K
  include Mid
  @x: Int
  def initialize(@x: Int); end
  def self.make -> Self = new(1)
  def x -> Int = @x
end
def h[T <: M](t: Type[T]) -> T = t.make
p h(K).as(K).x + 1
"#,
    )
    .join("\n");
    assert!(
        out.contains(
            "an extension of the module `Mid` cannot include `M`: include it in `Mid` itself"
        ),
        "{out}"
    );
    let out = common::diagnostics(
        r#"module Maker[T]
  abstract def self.make(x: T) -> Self
end
class Base[T]
  @x: T
  def initialize(@x: T); end
  def self.make(x: T) -> Self = new(x)
  def x -> T = @x
end
class C < Base[Int]
end
extension C
  include Maker[String]
end


"#,
    )
    .join("\n");
    assert!(
        out.contains("12:11: error: `make` takes Int for `x` but `Maker.make`, which it overrides, is given String"),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 1, "{out}");
}

#[test]
fn a_generic_class_witness_is_checked_in_its_own_parameters() {
    // #514's review: a generic class's own (or superclass's) class method
    // taken as the witness is checked in the class's parameters, not the
    // extension's. (The module-witness cases of this review are refused
    // as extensions of a module, #530.)
    for src in [
        r#"module Maker[T]
  abstract def self.make(x: T) -> Self
end
class Base[T]
  @x: T
  def initialize(@x: T); end
  def self.make(x: T) -> Self = new(x)
  def x -> T = @x
end
class G[U] < Base[U]
end
extension G[U]
  include Maker[U]
end
def mk3[U](t: Type[Maker[U]], v: U) -> Maker[U] = t.make(v)
p mk3(G[String], "a").class
"#,
        r#"module Maker[T]
  abstract def self.make(x: T) -> Self
end
class G[U]
  @x: U
  def initialize(@x: U); end
  def self.make(x: U) -> Self = new(x)
  def x -> U = @x
end
extension G[U]
  include Maker[U]
end
def mk3[U](t: Type[Maker[U]], v: U) -> Maker[U] = t.make(v)
p mk3(G[String], "a").class
"#,
    ] {
        let out = common::diagnostics(src).join("\n");
        assert!(!out.contains("error:"), "{out}");
    }
}

#[test]
fn witness_matrix_refusals() {
    // The refusals of the #504 witness matrix (the runs: the
    // `witness_matrix_*.qz` fixtures and cogs.rs), per target (class,
    // generic class, module): an extension including what the class
    // includes itself, an abstract class method without a witness, a
    // witness of another type and `new` arguments per witness source, two
    // argument sets. (A witness of another type is said once: at the
    // method where the class side's override check said it, else at the
    // extension, #525.)
    let cells: &[(&str, &str, &str)] = &[
        (
            "refused include (class)",
            r#"module M
  def self.d -> String = "M"
end
class X
  include M
  def initialize; end
end
extension X
  include M
end
"#,
            "already includes `M` (through its own `include`): an extension cannot include it again",
        ),
        (
            "abstract without witness (class)",
            r#"module M
  abstract def self.d -> String
end
class X
  def initialize; end
end
extension X
  include M
end
"#,
            "`X` must implement `self.d` (abstract in `M`, which this extension includes)",
        ),
        (
            "witness of another type, ext (class)",
            r#"module M
  def self.d -> String = "M"
end
class X
  def initialize; end
end
extension X
  include M
  def self.d -> Int = 1
end
"#,
            "`d` returns Int but `M.d`, which it overrides, returns String",
        ),
        // A generic extension including a generic module through its own
        // parameter, its own method of another result over the module's:
        // the pair is found by the pairing rule through the extension's
        // view (`World::replaces`); the override table's entry for the
        // extension's method has no such pair (#716's oracle), so a check
        // reading the table would accept these.
        (
            "witness of another type, generic ext through its parameter (instance)",
            r#"module M[T]
  def m(x: T) -> String = "M"
end
class C[U]
  def initialize; end
end
extension C[U]
  include M[U]
  def m(x: U) -> Int = 1
end
"#,
            "`m` returns Int but `M#m`, which it overrides, returns String",
        ),
        (
            "witness of another type, generic ext through its parameter (class)",
            r#"module M[T]
  def self.m(x: T) -> String = "M"
end
class C[U]
  def initialize; end
end
extension C[U]
  include M[U]
  def self.m(x: U) -> Int = 1
end
"#,
            "`m` returns Int but `M.m`, which it overrides, returns String",
        ),
        (
            "witness of another type, own (class)",
            r#"module M
  def self.d -> String = "M"
end
class X
  def initialize; end
  def self.d -> Int = 1
end
extension X
  include M
end
"#,
            "`d` returns Int but `M.d`, which it overrides, returns String",
        ),
        (
            // (`M.d` abstract: with a body it would be its own witness,
            // reached before the superclass, #669's decision (y).)
            "witness of another type, sup (class)",
            r#"module M
  abstract def self.d -> String
end
class B
  def initialize; end
  def self.d -> Int = 1
end
class X < B
  def initialize; end
end
extension X
  include M
end
"#,
            "`d` returns Int but `M.d`, which it overrides, returns String",
        ),
        (
            "witness of another type, nmod (class)",
            r#"module M
  def self.d -> String = "M"
end
module N
  include M
  override def self.d -> Int = 1
end
class X
  def initialize; end
end
extension X
  include N
end
"#,
            "`d` returns Int but `M.d`, which it overrides, returns String",
        ),
        (
            "new arguments, ext (class)",
            r#"module M
  abstract def self.make -> Self
end
class X
  def initialize; end
end
extension X
  include M
  def self.make -> Self = new
end
class S < X
  @x: Int
  def initialize(@x: Int); end
end
"#,
            "`S#initialize` does not take the arguments of `new` in `X.make`",
        ),
        (
            "new arguments, own (class)",
            r#"module M
  abstract def self.make -> Self
end
class X
  def initialize; end
  def self.make -> Self = new
end
extension X
  include M
end
class S < X
  @x: Int
  def initialize(@x: Int); end
end
"#,
            "`S#initialize` does not take the arguments of `new` in `X.make`",
        ),
        (
            "new arguments, sup (class)",
            r#"module M
  abstract def self.make -> Self
end
class B
  def initialize; end
  def self.make -> Self = new
end
class X < B
  def initialize; end
end
extension X
  include M
end
class S < X
  @x: Int
  def initialize(@x: Int); end
end
"#,
            "`S#initialize` does not take the arguments of `new` in `B.make`",
        ),
        (
            "new arguments, nmod (class)",
            r#"module M
  abstract def self.make -> Self
end
module N
  include M
  def self.make -> Self = new
end
class X
  def initialize; end
end
extension X
  include N
end
class S < X
  @x: Int
  def initialize(@x: Int); end
end
"#,
            "`S#initialize` does not take the arguments of `new` in `N.make`",
        ),
        (
            "new arguments, default (class)",
            r#"module M
  def self.make -> Self = new
end
class X
  def initialize; end
end
extension X
  include M
end
class S < X
  @x: Int
  def initialize(@x: Int); end
end
"#,
            "`S#initialize` does not take the arguments of `new` in `M.make`",
        ),
        (
            "two argument sets (class)",
            r#"module G[T]
  def self.d(x: T) -> String = "G"
end
class X
  def initialize; end
end
extension X
  include G[Int]
end
module Y
  extension X
    include G[String]
  end
end
"#,
            "a generic module `G` is included with one set of arguments",
        ),
        (
            "refused include (generic)",
            r#"module M
  def self.d -> String = "M"
end
class X[U]
  include M
  def initialize; end
end
extension X[V]
  include M
end
"#,
            "already includes `M` (through its own `include`): an extension cannot include it again",
        ),
        (
            "abstract without witness (generic)",
            r#"module M
  abstract def self.d -> String
end
class X[U]
  def initialize; end
end
extension X[V]
  include M
end
"#,
            "`X` must implement `self.d` (abstract in `M`, which this extension includes)",
        ),
        (
            "witness of another type, ext (generic)",
            r#"module M
  def self.d -> String = "M"
end
class X[U]
  def initialize; end
end
extension X[V]
  include M
  def self.d -> Int = 1
end
"#,
            "`d` returns Int but `M.d`, which it overrides, returns String",
        ),
        (
            "witness of another type, own (generic)",
            r#"module M
  def self.d -> String = "M"
end
class X[U]
  def initialize; end
  def self.d -> Int = 1
end
extension X[V]
  include M
end
"#,
            "`d` returns Int but `M.d`, which it overrides, returns String",
        ),
        (
            // (`M.d` abstract: with a body it would be its own witness,
            // reached before the superclass, #669's decision (y).)
            "witness of another type, sup (generic)",
            r#"module M
  abstract def self.d -> String
end
class B[U]
  def initialize; end
  def self.d -> Int = 1
end
class X[U] < B[U]
  def initialize; end
end
extension X[V]
  include M
end
"#,
            "`d` returns Int but `M.d`, which it overrides, returns String",
        ),
        (
            "witness of another type, nmod (generic)",
            r#"module M
  def self.d -> String = "M"
end
module N
  include M
  override def self.d -> Int = 1
end
class X[U]
  def initialize; end
end
extension X[V]
  include N
end
"#,
            "`d` returns Int but `M.d`, which it overrides, returns String",
        ),
        (
            "new arguments, ext (generic)",
            r#"module M
  abstract def self.make -> Self
end
class X[U]
  def initialize; end
end
extension X[V]
  include M
  def self.make -> Self = new
end
class S < X[Int]
  @x: Int
  def initialize(@x: Int); end
end
"#,
            "`S#initialize` does not take the arguments of `new` in `X.make`",
        ),
        (
            "new arguments, own (generic)",
            r#"module M
  abstract def self.make -> Self
end
class X[U]
  def initialize; end
  def self.make -> Self = new
end
extension X[V]
  include M
end
class S < X[Int]
  @x: Int
  def initialize(@x: Int); end
end
"#,
            "`S#initialize` does not take the arguments of `new` in `X.make`",
        ),
        (
            "new arguments, sup (generic)",
            r#"module M
  abstract def self.make -> Self
end
class B[U]
  def initialize; end
  def self.make -> Self = new
end
class X[U] < B[U]
  def initialize; end
end
extension X[V]
  include M
end
class S < X[Int]
  @x: Int
  def initialize(@x: Int); end
end
"#,
            "`S#initialize` does not take the arguments of `new` in `B.make`",
        ),
        (
            "new arguments, nmod (generic)",
            r#"module M
  abstract def self.make -> Self
end
module N
  include M
  def self.make -> Self = new
end
class X[U]
  def initialize; end
end
extension X[V]
  include N
end
class S < X[Int]
  @x: Int
  def initialize(@x: Int); end
end
"#,
            "`S#initialize` does not take the arguments of `new` in `N.make`",
        ),
        (
            "new arguments, default (generic)",
            r#"module M
  def self.make -> Self = new
end
class X[U]
  def initialize; end
end
extension X[V]
  include M
end
class S < X[Int]
  @x: Int
  def initialize(@x: Int); end
end
"#,
            "`S#initialize` does not take the arguments of `new` in `M.make`",
        ),
        (
            "two argument sets (generic)",
            r#"module G[T]
  def self.d(x: T) -> String = "G"
end
class X[U]
  def initialize; end
end
extension X[V]
  include G[Int]
end
module Y
  extension X[V]
    include G[String]
  end
end
"#,
            "a generic module `G` is included with one set of arguments",
        ),
        (
            "abstract without witness (module)",
            r#"module M
  abstract def self.d -> String
end
module Mid
end
class K
  include Mid
  def initialize; end
end
extension Mid
  include M
end
"#,
            "an extension of the module `Mid` cannot include",
        ),
        (
            "witness of another type, ext (module)",
            r#"module M
  def self.d -> String = "M"
end
module Mid
end
class K
  include Mid
  def initialize; end
end
extension Mid
  include M
  def self.d -> Int = 1
end
"#,
            "an extension of the module `Mid` cannot include",
        ),
        (
            "witness of another type, own (module)",
            r#"module M
  def self.d -> String = "M"
end
module Mid
  def self.d -> Int = 1
end
class K
  include Mid
  def initialize; end
end
extension Mid
  include M
end
"#,
            "an extension of the module `Mid` cannot include",
        ),
        (
            "witness of another type, nmod (module)",
            r#"module M
  def self.d -> String = "M"
end
module N
  include M
  override def self.d -> Int = 1
end
module Mid
end
class K
  include Mid
  def initialize; end
end
extension Mid
  include N
end
"#,
            "an extension of the module `Mid` cannot include",
        ),
        (
            "new arguments, ext (module)",
            r#"module M
  abstract def self.make -> Self
end
module Mid
end
class K
  include Mid
  def initialize; end
end
extension Mid
  include M
  def self.make -> Self = new
end
class S < K
  @x: Int
  def initialize(@x: Int); end
end
"#,
            "an extension of the module `Mid` cannot include",
        ),
        (
            "new arguments, own (module)",
            r#"module M
  abstract def self.make -> Self
end
module Mid
  def self.make -> Self = new
end
class K
  include Mid
  def initialize; end
end
extension Mid
  include M
end
class S < K
  @x: Int
  def initialize(@x: Int); end
end
"#,
            "an extension of the module `Mid` cannot include",
        ),
        (
            "new arguments, nmod (module)",
            r#"module M
  abstract def self.make -> Self
end
module N
  include M
  def self.make -> Self = new
end
module Mid
end
class K
  include Mid
  def initialize; end
end
extension Mid
  include N
end
class S < K
  @x: Int
  def initialize(@x: Int); end
end
"#,
            "an extension of the module `Mid` cannot include",
        ),
        (
            "new arguments, default (module)",
            r#"module M
  def self.make -> Self = new
end
module Mid
end
class K
  include Mid
  def initialize; end
end
extension Mid
  include M
end
class S < K
  @x: Int
  def initialize(@x: Int); end
end
"#,
            "an extension of the module `Mid` cannot include",
        ),
        (
            "two argument sets (module)",
            r#"module G[T]
  def self.d(x: T) -> String = "G"
end
module Mid
end
class K
  include Mid
  def initialize; end
end
extension Mid
  include G[Int]
end
module Y
  extension Mid
    include G[String]
  end
end
"#,
            "an extension of the module `Mid` cannot include",
        ),
    ];
    for (label, src, want) in cells {
        let out = common::diagnostics(src).join("\n");
        assert!(out.contains(want), "{label}: {out}");
    }
}

#[test]
fn a_subclass_own_class_method_takes_a_witnesss_place_for_new() {
    // #514's review pinned these refused while witnesses were fixed: the
    // witness ran for `Sub` through `Type[M]`, and its `super` reached a
    // `new` that `Sub#initialize` does not take. Since #681's (c) `Sub`'s
    // own `make` (no `super`) takes the witness's place (a class's own
    // witness with a `super` chain, or the extension's own), so that `new`
    // is not reached with `Sub` for `self`: accepted, and each prints 2
    // (the user's decision on #681, 2026-11-15).
    for src in [
        // (Two witnesses of `make` for two modules: the higher one's
        // `super`, whichever extension comes first.)
        r#"module M1
  abstract def self.make -> Self
end
module M2
  abstract def self.make -> Self
end
class Base
  def self.make -> Self = new
end
class Mid < Base
  override def self.make -> Self = super
end
class C < Mid
  override def self.make -> Self = raise "no"
end
module X
  extension C
    include M1
  end
  extension Mid
    include M2
  end
  def self.t -> Type[M2] = Sub
end
class Sub < C
  @x: Int
  def initialize(@x: Int); end
  override def self.make -> Self = new(1)
  def x -> Int = @x
end
def f(t: Type[M2]) -> M2 = t.make
puts f(X.t).as(Sub).x + 1
"#,
        r#"module M
  abstract def self.make -> Self
end
class Base
  def self.make -> Self = new
end
class C < Base
  override def self.make -> Self = super
end
module X
  extension C
    include M
  end
  def self.t -> Type[M] = Sub
end
class Sub < C
  @x: Int
  def initialize(@x: Int); end
  override def self.make -> Self = new(1)
  def x -> Int = @x
end
def f(t: Type[M]) -> M = t.make
puts f(X.t).as(Sub).x + 1
"#,
        r#"module M
  abstract def self.make -> Self
end
class C
  def self.make -> Self = new
end
module X
  extension C
    include M
    def self.make -> Self = super
  end
  def self.t -> Type[M] = Sub
end
class Sub < C
  @x: Int
  def initialize(@x: Int); end
  override def self.make -> Self = new(1)
  def x -> Int = @x
end
def f(t: Type[M]) -> M = t.make
puts f(X.t).as(Sub).x + 1
"#,
    ] {
        let out = common::diagnostics(src).join("\n");
        assert!(!out.contains("error:"), "{out}");
    }
}

#[test]
fn one_set_of_arguments_counts_extensions_of_included_modules() {
    // #514's review: an extension of a module the class includes
    // (`extension Mid; include P[String]`) beside one of the class
    // (`include P[Int]`): such an extension of a module is refused (#530;
    // since rule B, any include in an extension of a module), in either
    // order.
    let out = common::diagnostics(
        r#"module P[T]
  def self.d(x: T) -> T = x
end
module Mid
end
extension Mid
  include P[String]
  def self.d(x: String) -> String = x + "!"
end
class K
  include Mid
  def initialize; end
end
extension K
  include P[Int]
  def self.d(x: Int) -> Int = x * 2
end
def g(t: Type[P[String]]) -> String = t.d("a")
puts g(K)
"#,
    )
    .join("\n");
    assert!(
        out.contains(
            "an extension of the module `Mid` cannot include `P`: include it in `Mid` itself"
        ),
        "{out}"
    );
    let out = common::diagnostics(
        r#"module P[T]
  def self.d(x: T) -> T = x
end
module Mid
end
extension K
  include P[Int]
  def self.d(x: Int) -> Int = x * 2
end
extension Mid
  include P[String]
  def self.d(x: String) -> String = x + "!"
end
class K
  include Mid
  def initialize; end
end
def g(t: Type[P[String]]) -> String = t.d("a")
puts g(K)
"#,
    )
    .join("\n");
    assert!(
        out.contains(
            "an extension of the module `Mid` cannot include `P`: include it in `Mid` itself"
        ),
        "{out}"
    );
}

#[test]
fn an_extension_declares_no_abstract_method() {
    // #534: an `abstract def` in an extension, whatever its target and on
    // either side, is an error at the declaration (nothing would
    // implement it: the requirement belongs to the module or abstract
    // class itself).
    let out = common::diagnostics(
        r#"module P
end
extension P
  abstract def self.make -> Self
  abstract def foo -> Int
end
class C
end
extension C
  abstract def self.make -> Self
  abstract def foo -> Int
end
abstract class A
end
extension A
  abstract def foo -> Int
end
"#,
    )
    .join("\n");
    for line in [4, 5, 10, 11, 16] {
        assert!(
            out.contains(&format!(
                "{line}:12: error: an extension cannot declare an abstract method"
            )),
            "{line}: {out}"
        );
    }
    assert_eq!(out.matches("error:").count(), 5, "{out}");
}

#[test]
fn a_synthesized_method_is_checked_as_an_override() {
    // #532: `attr_reader`, `attr_accessor`, `attr_writer` and a `data`
    // type's accessors are paired and checked as overrides as written
    // methods are (the runtime dispatches to them alike): here against
    // abstract declarations, since one that would replace a method with
    // a body is refused as such (#552, `an_accessor_replaces_no_method_with_a_body`).
    for (src, want) in [
        (
            r#"abstract class A
  abstract def name -> String
end
class B < A
  @name: Int
  attr_reader :name
  def initialize; @name = 1; end
end
def g(a: A) -> String = a.name
puts g(B.new).size
"#,
            "6:3: error: `name` returns Int but `A#name`, which it overrides, returns String",
        ),
        (
            r#"abstract class A
  abstract def name -> String
  abstract def name=(v: Int) -> Int
end
class B < A
  var @name: Int
  attr_accessor :name
  def initialize; @name = 1; end
end
"#,
            "7:3: error: `name` returns Int but `A#name`, which it overrides, returns String",
        ),
        (
            r#"abstract class A
  abstract def name=(v: Int) -> String
end
class B < A
  var @name: Int
  attr_writer :name
  def initialize; @name = 1; end
end
def g(a: A) -> Int = (a.name = 2).size
p g(B.new)
"#,
            "6:3: error: `name=` returns Int but `A#name=`, which it overrides, returns String",
        ),
        (
            r#"module Named
  abstract def name -> String
end
data P(name: Int)
  include Named
end
def g(n: Named) -> String = n.name
puts g(P.new(1)).size
"#,
            "4:8: error: `name` returns Int but `Named#name`, which it overrides, returns String",
        ),
    ] {
        let out = common::diagnostics(src).join("\n");
        assert!(out.contains(want), "{out}");
        assert_eq!(out.matches("error:").count(), 1, "{out}");
    }
}

/// #1849 (decided 2026-12-15, option 1): statically a bare generic class
/// conforms to nothing an extension with bounds brings: as a type it
/// stands for every instantiation, the bound is taken as met for it only
/// in the run-time table's walk (`World::bounds_met_in_walk`). Refused:
/// `Type[G]` as a `Type[M]`, `G` inferred for `K <: M` (the issue's
/// reproducer, a fault on main; `K` only in `Type[K]`, since where `K`
/// types a value the bare decision is refused first, #1868, the cell
/// `fv`), a bare constant or class of the module
/// in the class's body, `G::LIMIT`; an extension whose bounds the class's
/// own do not give (two parameters, one unbounded) or do not show
/// (#1857). Refused on main too: the class side on the bare class
/// (`G.label`), a generic subclass bare. The accepted cells are the
/// fixture `conditional_bare_static_1849.qz`.
#[test]
fn a_bare_generic_class_does_not_conform_statically_through_a_bound() {
    let pre = "module M\n  LIMIT = 7\n  abstract def k -> Int\n  def twice -> Int = k * 2\n  def self.label -> String = \"M.label\"\nend\nclass G[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nextension G[T <: Int]\n  include M\n  def k -> Int = mv\nend\nclass GS[T] < G[T]\nend\ndef f[K <: M](k: Type[K]) -> String = k.label\ndef lab(t: Type[M]) -> String = t.label\n";
    for (cell, want) in [
        ("k: Type[M] = G", "20:14: error: cannot assign Type[G] to `k` of type Type[M]"),
        ("puts lab(G)", "20:10: error: argument `t` of lab(t: Type[M]) -> String expects Type[M] but found Type[G]"),
        ("puts f(G)", "20:6: error: type argument G for `K` does not satisfy the bound M"),
        ("def fv[K <: M](k: Type[K], x: K) -> Int = x.twice\nputs fv(G, G.new(3))", "21:9: error: `K` cannot be `G` here, a generic class written without its type arguments, since `K` is the type of `x`: write them (as `G[Int]`)"),
        ("puts G.label", "20:6: error: undefined method `label` for Type[G[?0]]"),
        ("puts lab(GS)", "20:10: error: argument `t` of lab(t: Type[M]) -> String expects Type[M] but found Type[GS]"),
        (
            "class H[T]\n  def initialize; end\n  def lim -> Int = LIMIT\nend\nextension H[T <: Int]\n  include M\n  def k -> Int = 1\nend",
            "22:20: error: unknown constant `LIMIT`",
        ),
        ("puts G::LIMIT", "20:6: error: unknown constant `LIMIT` in `G`"),
        (
            "module MI\n  class Inner\n  end\nend\nclass HI[T]\n  def initialize; end\n  def mk -> Object = Inner.new\nend\nextension HI[T <: Int]\n  include MI\nend",
            "26:22: error: unknown constant `Inner`",
        ),
        // (A bound every value meets that `extension_bounds_hold` does not
        // show from the class's own: counted as conditional, #1857.)
        (
            "class R[T <: Int]\n  @x: T\n  def initialize(@x: T); end\nend\nextension R[T <: Comparable[T]]\n  include M\n  def k -> Int = 1\nend\nputs f(R)",
            "28:6: error: type argument R for `K` does not satisfy the bound M",
        ),
        // (Two parameters, one bound the class's own does not give.)
        (
            "class P[A <: Int, B]\n  @a: A\n  @b: B\n  def initialize(@a: A, @b: B); end\n  def a -> A = @a\nend\nextension P[A <: Int, B <: Int]\n  include M\n  def k -> Int = a\nend\nputs f(P)",
            "30:6: error: type argument P for `K` does not satisfy the bound M",
        ),
    ] {
        let out = common::diagnostics(&format!("{pre}{cell}\n")).join("\n");
        assert!(out.contains(want), "{cell}: {want}\n{out}");
        assert_eq!(out.matches("error:").count(), 1, "{cell}\n{out}");
    }
}

/// #1754: a call's result that is an inference variable bound to a class
/// object's type, a `Cog` or a subclass's class object, is coerced as the
/// type it is bound to: `Type[Own]` is a `Type[Foo]`, a `Cog` a
/// `Type[Object]` (the fixture `class_object_inferred_result_1754` runs
/// the first); the converse stays refused.
#[test]
fn a_variable_bound_to_a_class_objects_type_coerces_as_it_1754() {
    let pre = "class Foo\nend\nclass Own < Foo\nend\ndef h[A](v: A) -> A = v\n";
    let ok = common::diagnostics(&format!("{pre}def f(c: Cog) -> Type[Object]\n  q: Type[Object] = h(c)\n  q\nend\nq: Type[Foo] = h(Own)\n"));
    assert!(ok.is_empty(), "{ok:?}");
    let out = common::diagnostics(&format!("{pre}q: Type[Own] = h(Foo)\n"));
    assert!(
        out.iter()
            .any(|d| d.contains(":6:16: error: cannot assign Type[Foo] to `q` of type Type[Own]")),
        "{out:?}"
    );
}

/// #1862 (decided 2026-12-15, O1): a class object written bare is no
/// instantiation's (`World::bare_args_compatible`), std's `Array` too.
/// The values typed as a bare class that #1862 refused at their uses
/// are not made since #1868 (decided 2026-12-16): the call that would
/// decide a type parameter typing a value as the bare class is refused
/// at its class-object argument, with the arguments to write: a value
/// argument, a result, a container's element, a block's result, and
/// `K <: Comparable[K]` (where main compared an `S[Int]` with an
/// `S[String]`). One error each. The accepted cells are fixture
/// `bare_class_instantiation_1862.qz`; #1868's own matrix is
/// `bare_value_type_1868.qz` and `a_type_parameter_typing_a_value_is_not_decided_as_a_bare_class_1868`.
#[test]
fn a_value_typed_as_a_bare_class_is_no_instantiation_1862() {
    let pre = "class G[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\ndef id[K](k: Type[K], x: K) -> K = x\ndef only[K](k: Type[K]) -> Array[K] = []\ndef first[K](k: Type[K], xs: Array[K]) -> K = xs[0]\ndef mk[K](k: Type[K], &b: () -> K) -> K = b.call\ndef hi(x: G[Int]) -> Int = x.mv * 2\n";
    let bare = |k: &str, why: &str, ex: &str| {
        format!("error: `{k}` cannot be `{ex}` here, a generic class written without its type arguments, since {why}")
    };
    for (cell, want) in [
        ("puts hi(id(G, G.new(\"s\")))\n", format!("11:12: {}: write them (as `G[String]`)", bare("K", "`K` is the type of `x`", "G"))),
        ("xs = only(G)\n", format!("11:11: {}: write them (as `G[...]`)", bare("K", "`K` is in the type of the result", "G"))),
        ("puts hi(first(G, [G.new(\"s\")]))\n", format!("11:15: {}: write them (as `G[...]`)", bare("K", "`K` is in the type of `xs`", "G"))),
        ("puts hi(mk(G) { G.new(\"s\") })\n", format!("11:12: {}: write them (as `G[...]`)", bare("K", "`K` is in the type of the block", "G"))),
        ("def r -> G[Int] = id(G, G.new(\"s\"))\n", format!("11:22: {}: write them (as `G[String]`)", bare("K", "`K` is the type of `x`", "G"))),
        ("def ty(t: Type[G[Int]]) -> String = t.name\nputs ty(G)\n", "12:9: error: argument `t` of ty(t: Type[G[Int]]) -> String expects Type[G[Int]] but found Type[G]".to_string()),
        ("def fa(t: Type[Array[Int]]) -> String = t.name\nputs fa(Array)\n", "12:9: error: argument `t` of fa(t: Type[Array[Int]]) -> String expects Type[Array[Int]] but found Type[Array]".to_string()),
        ("class S[T]\n  include Comparable[S[T]]\n  @x: T\n  def initialize(@x: T); end\n  def x -> T = @x\n  def <=>(o: S[T]) -> Int = o.x.hash - 1\nend\ndef mx[K <: Comparable[K]](k: Type[K], a: K, b: K) -> Bool = a < b\nputs mx(S, S.new(1), S.new(\"s\"))\n", format!("19:9: {}: write them (as `S[Int]`)", bare("K", "`K` is the type of `a`", "S"))),
    ] {
        let out = common::diagnostics(&format!("{pre}{cell}")).join("\n");
        assert!(out.contains(&want), "{cell}: {want}\n{out}");
        assert_eq!(out.matches("error:").count(), 1, "{cell}\n{out}");
    }
}

/// #1868 (decided 2026-12-16): a call does not decide a type parameter
/// as a type mentioning a generic class written without its arguments
/// outside `Type[...]` where the parameter types a value: it occurs
/// outside `Type[...]` in a parameter's type, the block's or the result,
/// or is the class's parameter at `new` (a bound is not such a place).
/// Refused at the class-object argument, one error, with the arguments a
/// value typed exactly `K` has, else `G[...]`: a class, a subclass, a
/// generic module, an enum, a payload variant's class; the class object
/// written, in a variable, returned as a `Type[K]`; `K` in a parameter, a
/// container, a block's parameter or result, the result, a result's
/// container, a class's parameter at `new`; a value failing against the
/// bare `K` (`id(G, 1)`: this error, not the argument's). The accepted
/// cells are the fixture `bare_value_type_1868.qz`.
#[test]
fn a_type_parameter_typing_a_value_is_not_decided_as_a_bare_class_1868() {
    let pre = "class G[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nclass Sub[T] < G[T]\nend\nmodule GM[T]\n  def gm -> Int = 1\nend\nclass C\n  include GM[Int]\n  def initialize; end\nend\nenum E[T]\n  variant Some(v: T)\n  variant None\nend\ndef id[K](k: Type[K], x: K) -> K = x\ndef all[K](k: Type[K], a: Array[K]) -> Int = a.size\ndef each[K](k: Type[K], x: K, &b: (K) -> Int) -> Int = b.call(x)\ndef mk[K](k: Type[K], &b: () -> K) -> Int = 1\ndef none[K](k: Type[K]) -> K? = nil\ndef only[K](k: Type[K]) -> Array[K] = []\ndef cls[K](k: Type[K]) -> Type[K] = k\nclass W[K]\n  def initialize(k: Type[K]); end\nend\nclass V[K]\n  def initialize(k: Type[K], @v: K); end\n  @v: K\nend\n";
    let x = "`K` is the type of `x`";
    let block = "`K` is in the type of the block";
    let result = "`K` is in the type of the result";
    let made = "`K` is the parameter of the class made";
    for (cell, at, class, why, ex) in [
        ("id(G, G.new(1))", "33:4", "G", x, "G[Int]"),
        ("id(Sub, Sub.new(1))", "33:4", "Sub", x, "Sub[Int]"),
        ("id(GM, C.new)", "33:4", "GM", x, "GM[...]"),
        ("id(E, E::Some.new(1))", "33:4", "E", x, "E[...]"),
        (
            "id(E::Some, E::Some.new(1))",
            "33:4",
            "E::Some",
            x,
            "E::Some[Int]",
        ),
        ("c = G\nid(c, G.new(1))", "34:4", "G", x, "G[Int]"),
        ("id(cls(G), G.new(1))", "33:4", "G", x, "G[Int]"),
        (
            "all(G, [G.new(1)])",
            "33:5",
            "G",
            "`K` is in the type of `a`",
            "G[...]",
        ),
        ("each(G, G.new(1)) { |g| 1 }", "33:6", "G", x, "G[Int]"),
        ("mk(G) { G.new(1) }", "33:4", "G", block, "G[...]"),
        ("none(G)", "33:6", "G", result, "G[...]"),
        ("only(G)", "33:6", "G", result, "G[...]"),
        ("W.new(G)", "33:7", "G", made, "G[...]"),
        ("V.new(G, G.new(2))", "33:7", "G", made, "G[Int]"),
        ("V.new(G, 1)", "33:7", "G", made, "G[...]"),
        ("id(G, 1)", "33:4", "G", x, "G[...]"),
    ] {
        // (`GM` is a generic module.)
        let what = if class == "GM" {
            "a generic module"
        } else {
            "a generic class"
        };
        let want = format!("{at}: error: `K` cannot be `{class}` here, {what} written without its type arguments, since {why}: write them (as `{ex}`)");
        let out = common::diagnostics(&format!("{pre}{cell}\n")).join("\n");
        assert!(out.contains(&want), "{cell}: {want}\n{out}");
        assert_eq!(out.matches("error:").count(), 1, "{cell}\n{out}");
    }
}

/// #1868, plan-1868 section 11 (decided 2026-12-18): the rule is kept where
/// a variable is bound, so no path binds a value variable to a bare generic
/// class: through a class's parameter (a `W` made by `new`, a class
/// method's receiver, a method reference), an array of class objects whose
/// element decides the variable later (`push!`, an assignment), a bound
/// (`U <: K`, `U <: Array[K]`), a lower bound handing `K`'s variable to
/// `U` (`U >: K`, hole 1), a class object's arguments (`Type[W[K]]`). Each was
/// accepted, and ran `G[String]`'s value as a `G[Int]`'s, with the rule
/// checked after the call (#1920's round one). Refused at the class
/// object (the push or the assignment that decides it), its error first.
#[test]
fn no_path_binds_a_value_variable_to_a_bare_class_1868() {
    let pre = "class G[T]\n  var @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\n  def x=(v: T) -> Void\n    @x = v\n  end\nend\ndef hi(x: G[Int]) -> Int = x.mv * 2\nclass W[K]\n  var @items: Array[K]\n  def initialize\n    @items = []\n  end\n  def self.of(k: Type[K]) -> W[K] = W[K].new\n  def self.make -> W[K] = W[K].new\n  def set(k: Type[K]) -> Void; end\n  def add(x: K) -> Void\n    @items = @items.push(x)\n  end\n  def all -> Array[K] = @items\nend\ndef mkv[K](ts: Array[Type[K]]) -> Array[K] = []\ndef hold[K](ts: Array[Type[K]]) -> W[K] = W[K].new\ndef mk5w[K, U <: K](k: Type[K]) -> W[U] = W[U].new\ndef wc[K](k: Type[K]) -> Type[W[K]] = W[K]\n";
    let use_w =
        "a = G.new(1)\nw.add(a)\nw.add(G.new(\"s\"))\nxs = w.all\nxs[0].x = xs[1].mv\nputs hi(a)\n";
    let kept = "`W`'s `K` cannot be `G` here, a generic class written without its type arguments, since it types the `W`'s values: write them (as `G[...]`)";
    let result = |k: &str| {
        format!("`{k}` cannot be `G` here, a generic class written without its type arguments, since `{k}` is in the type of the result: write them (as `G[...]`)")
    };
    for (cell, at, want) in [
        (format!("w = W.new\nw.set(G)\n{use_w}"), "28:7", kept.to_string()),
        (format!("w = W.of(G)\n{use_w}"), "27:10", kept.to_string()),
        (format!("f = W.:of\nw = f.call(G)\n{use_w}"), "28:12", format!("expected Type[?0] but found Type[G]: {kept}")),
        (format!("w = mk5w(G)\n{use_w}"), "27:10", result("U")),
        // (Hole 1, decided 2026-12-18 (a): a lower bound hands `K`'s
        // variable to `U`; an upper bound decides `U` through the binder.)
        (format!("def mkl[K, U >: K](k: Type[K]) -> W[U] = W[U].new\nw = mkl(G)\n{use_w}"), "28:9", "`K` cannot be `G` here, a generic class written without its type arguments, since `K` is in `U`'s lower bound, and `U` is in the type of the result: write them (as `G[...]`)".to_string()),
        ("def mka[K, U <: Array[K]](k: Type[K]) -> W[U] = W[U].new\nw = mka(G)\na = G.new(1)\nw.add([a])\nw.add([G.new(\"s\")])\nputs hi(a)\n".to_string(), "28:9", "`U` cannot be `Array[G]` here, which holds `G`, a generic class written without its type arguments, since `U` is in the type of the result: write them (as `G[...]`)".to_string()),
        (format!("w = wc(G).make\n{use_w}"), "27:8", result("K")),
        (
            "ts = []\nv = mkv(ts)\nts.push!(G)\na = G.new(1)\nv = v.push(a)\nv = v.push(G.new(\"s\"))\nv[0].x = v[1].mv\nputs hi(a)\n".to_string(),
            "29:1",
            format!("`.push!` cannot assign to `ts`: {}", result("K")),
        ),
        (
            format!("ts = []\nw = hold(ts)\nts = ts.push(G)\n{use_w}"),
            "29:6",
            format!("cannot assign to `ts`: {}", result("K")),
        ),
    ] {
        let out = common::diagnostics(&format!("{pre}{cell}"));
        let first = out.first().map(String::as_str).unwrap_or("");
        let want = format!("{at}: error: {want}");
        assert!(first.contains(&want), "{cell}\n{want}\n{out:?}");
    }
    // What the refusal says, wherever the coerce that met it is (round
    // one's messages): a keyword splat, a lambda's result, a block's
    // result in an overload list, a class-only variable another call made
    // a value one (with the caret at the class object), an assignment.
    let why = |k: &str, w: &str| {
        format!("`{k}` cannot be `G` here, a generic class written without its type arguments, since {w}: write them (as `G[...]`)")
    };
    for (cell, at, want) in [
        ("def mko[K](k: Type[K]? = nil, **opts: K) -> W[K] = W[K].new\nw = mko(G)\n".to_string(), "28:9", why("K", "`K` is in the type of `opts`")),
        ("def mkf[K](f: () -> Type[K]) -> W[K] = W[K].new\nw = mkf(-> { G })\n".to_string(), "28:9", format!("lambda returns Type[G]: {}", why("K", "`K` is in the type of the result"))),
        ("def hold2[K](ts: Array[Type[K]]) -> Array[Type[K]] = ts\nts = []\nt2 = hold2(ts)\nts = ts.push(G)\nu = t2.map { |c| c.cast?(G.new(\"s\")) }\n".to_string(), "31:5", "no overload of `map` on Array[Type[G]] matches ({ block }):\n    map(&: (T) -> U) -> Array[U]: `cast?` on a `Type[G]` value would give a value typed `G?`, which holds `G`, a generic class written without its type arguments: give the class object its arguments (as `G[...]`), or test the value's class instead (`is_a?`, a pattern)".to_string()),
        ("def hold3[K](ts: Array[Type[K]]) -> Type[K] = ts[0]\ndef bagof[J](t: Type[J]) -> W[J] = W[J].new\nts = []\nt = hold3(ts)\nw = bagof(t)\nts = ts.push(G)\n".to_string(), "32:6", "cannot assign to `ts`: `K` of `hold3` cannot be `G` here, a generic class written without its type arguments, since it stands for `J` of `bagof` here, and `J` is in the type of the result: write them (as `G[...]`)".to_string()),
        ("def hold4[K](ts: Array[Type[K]]) -> Type[K] = ts[0]\ndef bagof[J](t: Type[J]) -> W[J] = W[J].new\ndef same[A](x: Type[A], y: Type[A]) -> Int = 1\nts = []\nt = hold4(ts)\nw = bagof(t)\nsame(t, G)\n".to_string(), "33:9", "`K` of `hold4` cannot be `G` here, a generic class written without its type arguments, since it stands for `J` of `bagof` here, and `J` is in the type of the result: write them (as `G[...]`)".to_string()),
    ] {
        let out = common::diagnostics(&format!("{pre}{cell}"));
        let first = out.first().map(String::as_str).unwrap_or("");
        let want = format!("{at}: error: {want}");
        assert!(first.contains(&want), "{cell}\n{want}\n{out:?}");
    }
}

/// #1927: a lower bound that is another parameter of the same call
/// (`U >: K`) is decided first where the arguments' types are known before
/// the call (`tests/fixtures/lower_bound_same_call_1927.qz`). Where `K` is
/// decided by a literal typed against its parameter, it is not, and the
/// call is refused as before (an approximation toward refusing). The
/// decision keeps #1868's rule: `K` stays a value variable through `U`'s
/// lower bound, so a bare generic class is refused there.
#[test]
fn a_lower_bound_decided_by_a_literal_is_not_widened() {
    let pre = "class G[T]\n  var @x: T\n  def initialize(@x: T); end\nend\ndef by_value[K, U >: K](k: K, d: U) -> Array[U] = [d]\ndef by_class[K, U >: K](k: Type[K], d: U) -> Array[U] = [d]\ndef mixed[K, U >: K](x: K, t: Type[K], d: U) -> Array[U] = [d]\n";
    for (cell, want) in [
        ("r = by_value(1, \"s\")\n", "test:8:17: error: argument `d` of by_value(k: K, d: U) -> Array[U] expects Int but found String"),
        ("r = by_class(G, 1)\n", "test:8:14: error: `K` cannot be `G` here, a generic class written without its type arguments, since `K` is in `U`'s lower bound, and `U` is the type of `d`: write them (as `G[...]`)"),
        // (`K` decided by the class value, typed first, #1090; `x`'s
        // argument then fits it.)
        ("r = mixed(1, Float, \"s\")\nn: Int = r\n", "test:9:10: error: cannot assign Array[Float | String] to `n` of type Int"),
    ] {
        let out = common::diagnostics(&format!("{pre}{cell}"));
        let first = out.first().map(String::as_str).unwrap_or("");
        assert!(first.contains(want), "{cell}\n{want}\n{out:?}");
    }
}

/// #1925 (decided 2026-12-19, option 1): `cast` and `cast?` on a class
/// object typed by a generic class written without its arguments
/// (`Type[G]`, which only the class object `G` as a value gives) are
/// refused: their `T` is the receiver's, and the value would be typed by
/// the bare `G` (#1868's rule, `bare_in_value`). The receiver written
/// (`G.cast?`, which raised `ArgumentError` at run time before; a
/// variant with a payload, `E::Some.cast?`), a
/// method reference (`ts[1].:cast`, `G.:cast?`, one given as a block),
/// from a variable, an array literal, a generic function's `Type[K]`, `&.`, a
/// union with another class object, a generic module; both methods. The
/// accepted cells run in `fixtures/bare_class_object_cast_1925.qz`.
#[test]
fn cast_on_a_bare_class_object_is_refused_1925() {
    let pre = "class G[T]\n  var @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nclass DI < G[Int]\nend\nclass Foo\n  def initialize; end\nend\nmodule M[T]\nend\nclass MI\n  include M[Int]\n  def initialize; end\nend\ndef nar[K](k: Type[K], a: Type[K]) -> Array[Type[K]] = [k, a]\n";
    let gives = |m: &str, t: &str, c: &str, what: &str| {
        let held = if t == c {
            format!("a value typed `{c}`, {what}")
        } else {
            format!("a value typed `{t}`, which holds `{c}`, {what}")
        };
        format!("`{m}` on a `Type[{c}]` value would give {held} written without its type arguments: give the class object its arguments (as `{c}[...]`), or test the value's class instead (`is_a?`, a pattern)")
    };
    for (cell, at, want) in [
        (
            "enum E[T]\n  variant Some(v: T)\n  variant None\nend\nx = E::Some.cast?(1)\n",
            "test:22:5",
            gives("cast?", "E::Some?", "E::Some", "a generic class"),
        ),
        (
            "ts = [G, DI]\nc = ts[1].:cast\n",
            "test:19:5",
            gives("cast", "G", "G", "a generic class"),
        ),
        (
            "c = G.:cast?\n",
            "test:18:5",
            gives("cast?", "G?", "G", "a generic class"),
        ),
        (
            "def app[U](&f: (Object) -> U) -> U = f.call(1)\nts = [G, DI]\ng = app(&ts[1].:cast)\n",
            "test:20:10",
            gives("cast", "G", "G", "a generic class"),
        ),
        (
            "x = G.cast?(DI.new(1))\n",
            "test:18:5",
            gives("cast?", "G?", "G", "a generic class"),
        ),
        (
            "t = G\nx = t.cast(DI.new(1))\n",
            "test:19:5",
            gives("cast", "G", "G", "a generic class"),
        ),
        (
            "ts = [G, DI]\nx = ts[1].cast(DI.new(1))\n",
            "test:19:5",
            gives("cast", "G", "G", "a generic class"),
        ),
        (
            "ts = [G, DI]\nx = ts[1].cast?(DI.new(1))\n",
            "test:19:5",
            gives("cast?", "G?", "G", "a generic class"),
        ),
        (
            "ts = nar(G, DI)\nx = ts[1].cast(DI.new(1))\n",
            "test:19:5",
            gives("cast", "G", "G", "a generic class"),
        ),
        (
            "ts = [G, DI]\no = ts.size > 5 ? ts[0] : nil\nx = o&.cast(DI.new(1))\n",
            "test:20:5",
            gives("cast", "G", "G", "a generic class"),
        ),
        (
            "ts = [G, DI]\nu = ts.size > 1 ? ts[0] : Foo\nx = u.cast(DI.new(1))\n",
            "test:20:5",
            gives("cast", "G", "G", "a generic class"),
        ),
        (
            "ms = [M, MI]\nx = ms[1].cast(MI.new)\n",
            "test:19:5",
            gives("cast", "M", "M", "a generic module"),
        ),
    ] {
        let out = common::diagnostics(&format!("{pre}{cell}"));
        let first = out.first().map(String::as_str).unwrap_or("");
        let want = format!("{at}: error: {want}");
        assert!(first.contains(&want), "{cell}\n{want}\n{out:?}");
    }
}

/// #1954's round two (decided 2026-12-19, option 1): `cast` on a receiver
/// whose argument is not decided at the call (`Type[?K]`, `hold`'s `K`)
/// and is bound to the bare class later (`ts.push(G)`). The result's
/// variable is made a value variable at the call (`mark_values`), so the
/// later binding is refused (`bind_var`), by a call, `.:cast` and `&.`
/// with `cast?`. Where another argument decides it first (`push(G)` then
/// `push(DI)`, widened to a union), the assignment's mismatch is the
/// error. A receiver decided later as a class with its arguments stays.
#[test]
fn a_cast_on_a_receiver_decided_later_is_refused_1925() {
    let pre = "class G[T]\n  var @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nclass DI < G[Int]\n  def initialize(@x: Int); end\nend\nclass DS < G[String]\n  def initialize(@x: String); end\nend\ndef hold[K](ts: Array[Type[K]]) -> Type[K] = ts[ts.size - 1]\ndef hold_opt[K](ts: Array[Type[K]], i: Int) -> Type[K]? = ts.size > i ? ts[i] : nil\nts = []\n";
    let union =
        "test:17:6: error: cannot assign Array[Type[DI] | Type[G]] to `ts` of type Array[Type[DI]]";
    for (cell, want) in [
        ("t = hold(ts)\ny = t.cast(DS.new(\"s\"))\nts = ts.push(G).push(DI)\n", union),
        ("t = hold(ts)\nc = t.:cast\nts = ts.push(G).push(DI)\n", union),
        ("t = hold_opt(ts, 1)\ng = t&.cast?(DS.new(\"s\"))\nts = ts.push(G).push(DI)\n", union),
        ("t = hold(ts)\ny = t.cast(DS.new(\"s\"))\nts = ts.push(G)\n", "test:17:6: error: cannot assign to `ts`: `K` of `hold` cannot be `G` here, a generic class written without its type arguments, since it stands for `Type`'s `T` here, which types its values: write them (as `G[...]`)"),
    ] {
        let out = common::diagnostics(&format!("{pre}{cell}"));
        let first = out.first().map(String::as_str).unwrap_or("");
        assert!(first.contains(want), "{cell}\n{want}\n{out:?}");
    }
    let ok = common::diagnostics(&format!(
        "{pre}t = hold(ts)\ny = t.cast?(DI.new(3))\nts = ts.push(DI)\n"
    ));
    assert!(ok.is_empty(), "{ok:?}");
}

/// #1955 (decided 2026-12-19, option (a)): on a class object typed by a
/// generic class without its arguments (`Type[H]`) that is not the class
/// written, a class-side method whose signature names the class's
/// arguments is refused: the value may be a subclass that fixed them
/// (`HI < H[Int]`), whose method would take a `String` as its `T`. Each
/// route: a call, `.:make`, a `Self` result, a block parameter, a
/// `Type[H[T]]` result, an extension's method, a ternary join, `t = H`
/// (sound, but the same type), a symbol procedure, a `!` call, a
/// `Type[K]` given back; and inside a block with a receiver at any depth
/// (decided 2026-12-19, option 1), `self` and an implicit receiver, the
/// class written included (`H.instance_exec { make(x) }`), a generic
/// `K.() -> R` block or lambda, `self.:make`, an operator on `self`. `new`
/// there is main's (`union_self_receiver.qz`). The accepted cells
/// (members naming no argument, the class written) run in
/// `fixtures/class_side_bare_receiver_1955.qz`.
#[test]
fn a_class_method_naming_its_arguments_is_refused_on_a_class_value_1955() {
    let pre = "class H[T]\n  var @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\n  def self.make(v: T) -> H[T] = new(v)\n  def self.build(v: T) -> Self = new(v)\n  def self.each_of(v: T, &: (H[T]) -> Void) -> Void\n    yield new(v)\n  end\n  def self.me -> Type[H[T]] = self\n  def self.empty -> Array[T] = []\n  def self.label -> String = \"H\"\nend\nclass HI < H[Int]\nend\nextension H[T]\n  def self.mk(v: Object) -> H[T] = cast(v)\nend\nts = [H, HI]\n";
    let why = |m: &str| {
        format!("error: cannot call `{m}` on a `Type[H]` value: its signature depends on `H`'s type arguments, and the value may be a subclass that fixed them; call it on the class written (`H.{m}`, `H[...].{m}`)")
    };
    for (cell, at, m) in [
        ("x = ts[1].make(\"s\")\n", "test:20:5", "make"),
        ("f = ts[1].:make\n", "test:20:5", "make"),
        ("x = ts[1].build(\"s\")\n", "test:20:5", "build"),
        (
            "ts[1].each_of(\"s\") { |h| puts h.mv }\n",
            "test:20:1",
            "each_of",
        ),
        ("t = ts[1].me\n", "test:20:5", "me"),
        ("x = ts[1].mk(HI.new(1))\n", "test:20:5", "mk"),
        (
            "c = ts.size > 5\nu = c ? HI : H\nx = u.make(\"s\")\n",
            "test:22:5",
            "make",
        ),
        ("t = H\nx = t.make(\"s\")\n", "test:21:5", "make"),
        ("x = ts.map(&:empty)\n", "test:20:13", "empty"),
        // (A block with a receiver, #1956's reviews: implicit, `self.`,
        // `self.:`, on a class value and on the class written, nested,
        // in a lambda, a generic block or lambda given a class value.)
        ("x = ts[1].instance_exec { make(\"s\") }\n", "test:20:27", "make"),
        ("x = ts[1].instance_exec { self.make(\"s\") }\n", "test:20:27", "make"),
        ("f = ts[1].instance_exec { self.:make }\n", "test:20:27", "make"),
        ("x = H.instance_exec { make(\"s\") }\n", "test:20:23", "make"),
        ("x = H.instance_exec { self.make(\"s\") }\n", "test:20:23", "make"),
        ("f = H.instance_exec { self.:make }\n", "test:20:23", "make"),
        ("x = H.instance_exec { 1.instance_exec { make(\"s\") } }\n", "test:20:41", "make"),
        ("x = ts[1].instance_exec { [1].map { |i| make(\"s\") } }\n", "test:20:41", "make"),
        ("x = H.instance_exec { -> { make(\"s\") }.call }\n", "test:20:28", "make"),
        ("extension Object\n  def run_b[K, R](k: K, &b: K.() -> R) -> R = k.instance_exec(&b)\nend\nx = H.run_b(ts[1]) { make(\"s\") }\n", "test:23:22", "make"),
        ("extension Object\n  def run_l[K, R](k: K, f: K.() -> R) -> R = k.instance_exec(&f)\nend\nx = H.run_l(ts[1], -> { make(\"s\") })\n", "test:23:25", "make"),
        ("extension Object\n  def run_b[K, R](k: K, &b: K.() -> R) -> R = k.instance_exec(&b)\nend\nf = H.run_b(ts[1]) { self.:make }\n", "test:23:22", "make"),
        // (An operator on `self`.)
        ("extension H[T]\n  def self.+(v: T) -> H[T] = make(v)\nend\nx = H.instance_exec { self + \"s\" }\n", "test:23:23", "+"),
        ("extension H[T]\n  def self.! -> Array[T] = []\nend\nx = H.instance_exec { !self }\n", "test:23:23", "!"),
        // (`k.at!(x)`, which is `k = k.at(x)`.)
        ("extension H[T]\n  def self.at(v: T) -> Type[H[T]] = self\nend\nk = ts[1]\nk.at!(\"s\")\n", "test:24:1", "at"),
        // (A `Type[K]` a call gives back.)
        ("def idk[K](k: Type[K]) -> Type[K] = k\nx = idk(H).make(\"s\")\n", "test:21:5", "make"),
    ] {
        let out = common::diagnostics(&format!("{pre}{cell}"));
        let first = out.first().map(String::as_str).unwrap_or("");
        let want = format!("{at}: {}", why(m));
        assert!(first.contains(&want), "{cell}\n{want}\n{out:?}");
    }
    // `new` in a block with a receiver: main's answer (it builds `self`'s
    // static class, #335, #337), not this rule's.
    let out = common::diagnostics(&format!(
        "{pre}x = H.instance_exec {{ new(\"s\") }}\ny = ts[1].instance_exec {{ new(\"s\") }}\n"
    ));
    assert!(out.is_empty(), "{out:?}");
}

/// #1957 (decided 2026-12-20, option 1): on a class value that a class
/// with a variant parameter reads (`Type[C[Object]]` may be `CI <
/// C[Int]`), a class method whose signature, at that class, has the
/// parameter against its variance is refused. Each axis: the position (a
/// parameter, a procedure's parameter in the result, `Array[T]`, a method
/// type parameter's bound, `T?`; for `in`, the result), the receiver (a
/// value, `&.`, a ternary join, an array element, two widenings, `K <:
/// Type[C[Object]]`, `Type[K]` with one class bound, with two in both
/// orders (`Unreadable`, every class method), a union of `Type[K]`s, a
/// block with a receiver, a fall-through, a field, `k = self` in a class
/// method), the form (a call, `.:`, `&:`, an operator, a `!` call, the
/// writer of a compound assignment: `+=`, `[]+=`, `||=`, `&&=`, `&.`,
/// on `self` in a block), the owner (the class, an extension, a
/// superclass's method on a variant subclass, a module's), a declared
/// `def self.new` (as any member, #1962's review). The built-in `new`
/// stays as on main, and a receiver with inference variables keeps
/// #1955's message. The accepted cells run in
/// `fixtures/class_side_variance_1957.qz`.
#[test]
fn a_class_method_against_its_variance_is_refused_on_a_class_value_1957() {
    let pre = "class C[out T]\n  def initialize(@x: T); end\n  def mv -> T = @x\n  def self.make(v: T) -> C[T] = new(v)\n  def self.fn -> (T) -> Int = ->(v: T) { 0 }\n  def self.arr(v: Array[T]) -> Int = v.size\n  def self.pick[U <: T](v: U) -> Int = 0\n  def self.opt(v: T?) -> Int = 0\n  def self.+(v: T) -> C[T] = new(v)\n  def self.at(v: T) -> Type[C[T]] = self\n  def self.lbl -> String = \"C\"\n  def self.x=(v: T); end\n  def self.x -> String = \"s\"\n  def self.y=(v: T); end\n  def self.y -> String? = nil\n  def self.[]=(i: Int, v: T); end\n  def self.[](i: Int) -> String = \"s\"\nend\nclass CI < C[Int]\nend\nclass C2[in T]\n  def self.dflt -> T = raise \"no\"\nend\nclass D[out U] < C[U]\nend\nmodule M[out T]\n  def self.mk(v: T) -> Int = 0\nend\nclass K2\n  include M[Int]\nend\nextension C[T]\n  def self.ext(v: T) -> Int = 0\nend\nclass E[U] < C[Int]\nend\nclass Nw[out T]\n  def self.new(v: T) -> Int = 0\nend\nc = ARGV.size == 0\ndef tc(b: Bool) -> Type[C[Object]] = b ? CI : C[Object]\ndef td -> Type[D[Object]] = D[Object]\ndef tm -> Type[M[Object]] = K2\ndef tw -> Type[C2[Int]] = C2[Int]\ndef tn -> Type[Nw[Object]] = Nw[Object]\nt = tc(c)\n";
    for (cell, at, want) in [
        ("x = t.make(\"s\")\n", "test:47:5", "cannot call `make` on a `Type[C[Object]]` value: `T` appears in a parameter position of `make`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].make`)"),
        ("x = t.fn\n", "test:47:5", "cannot call `fn` on a `Type[C[Object]]` value: `T` appears in a parameter position of `fn`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].fn`)"),
        ("x = t.arr([\"s\"])\n", "test:47:5", "cannot call `arr` on a `Type[C[Object]]` value: `T` appears in a parameter position of `arr`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].arr`)"),
        ("x = t.pick(1)\n", "test:47:5", "cannot call `pick` on a `Type[C[Object]]` value: `T` appears in a parameter position of `pick`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].pick`)"),
        ("x = t.opt(\"s\")\n", "test:47:5", "cannot call `opt` on a `Type[C[Object]]` value: `T` appears in a parameter position of `opt`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].opt`)"),
        ("f = t.:make\n", "test:47:5", "cannot call `make` on a `Type[C[Object]]` value: `T` appears in a parameter position of `make`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].make`)"),
        ("x = [t].map(&:fn)\n", "test:47:14", "cannot call `fn` on a `Type[C[Object]]` value: `T` appears in a parameter position of `fn`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].fn`)"),
        ("x = t + \"s\"\n", "test:47:5", "cannot call `+` on a `Type[C[Object]]` value: `T` appears in a parameter position of `+`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].+`)"),
        ("u = c ? t : nil\nx = u&.make(\"s\")\n", "test:48:5", "cannot call `make` on a `Type[C[Object]]` value: `T` appears in a parameter position of `make`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].make`)"),
        ("k = t\nk.at!(\"s\")\n", "test:48:1", "cannot call `at` on a `Type[C[Object]]` value: `T` appears in a parameter position of `at`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].at`)"),
        ("x = t.ext(1)\n", "test:47:5", "cannot call `ext` on a `Type[C[Object]]` value: `T` appears in a parameter position of `ext`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].ext`)"),
        ("u = c ? CI : C[Object]\nx = u.make(\"s\")\n", "test:48:5", "cannot call `make` on a `Type[C[Object]]` value: `T` appears in a parameter position of `make`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].make`)"),
        ("ts: Array[Type[C[Object]]] = [C[Object], CI]\nx = ts[1].make(\"s\")\n", "test:48:5", "cannot call `make` on a `Type[C[Object]]` value: `T` appears in a parameter position of `make`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].make`)"),
        ("def w(t: Type[C[Int]]) -> Type[C[Object]] = t\nx = w(CI).make(\"s\")\n", "test:48:5", "cannot call `make` on a `Type[C[Object]]` value: `T` appears in a parameter position of `make`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].make`)"),
        ("def g[K <: Type[C[Object]]](k: K) -> C[Object] = k.make(\"s\")\n", "test:47:50", "cannot call `make` on a `K` value: `T` appears in a parameter position of `make`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].make`)"),
        ("def g[K <: C[Object]](k: Type[K]) -> C[Object] = k.make(\"s\")\n", "test:47:50", "cannot call `make` on a `Type[K]` value: `T` appears in a parameter position of `make`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].make`)"),
        ("def g[K <: C[Object] & E[String]](k: Type[K]) -> String = k.lbl\n", "test:47:59", "cannot call `lbl` on a `Type[K]` value: its type parameter has several class bounds, one of them with a variant parameter, and the value may be a subclass that fixed it; call it on the class written"),
        ("def g[K <: E[String] & C[Object]](k: Type[K]) -> String = k.lbl\n", "test:47:59", "cannot call `lbl` on a `Type[K]` value: its type parameter has several class bounds, one of them with a variant parameter, and the value may be a subclass that fixed it; call it on the class written"),
        ("def g[K <: C[Object], J <: C[Object]](b: Bool, k: Type[K], j: Type[J]) -> C[Object]\n  u = b ? k : j\n  u.make(\"s\")\nend\n", "test:49:3", "cannot call `make` on a `Type[K]` value: `T` appears in a parameter position of `make`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].make`)"),
        ("x = t.instance_exec { make(\"s\") }\n", "test:47:23", "cannot call `make` on a `Type[C[Object]]` value: `T` appears in a parameter position of `make`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].make`)"),
        ("x = t.instance_exec { 1.instance_exec { make(\"s\") } }\n", "test:47:41", "cannot call `make` on a `Type[C[Object]]` value: `T` appears in a parameter position of `make`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].make`)"),
        ("x = td.make(\"s\")\n", "test:47:5", "cannot call `make` on a `Type[D[Object]]` value: `U` appears in a parameter position of `make`, against its variance in D, and the value may be a subclass that fixed it; call it on the class written (`D[...].make`)"),
        ("x = tm.mk(\"s\")\n", "test:47:5", "cannot call `mk` on a `Type[M[Object]]` value: `T` appears in a parameter position of `mk`, against its variance in M, and the value may be a subclass that fixed it; call it on the class written (`M[...].mk`)"),
        ("x = tw.dflt\n", "test:47:5", "cannot call `dflt` on a `Type[C2[Int]]` value: `T` appears in a result position of `dflt`, against its variance in C2, and the value may be a subclass that fixed it; call it on the class written (`C2[...].dflt`)"),
        ("k = t\nk.x += \"a\"\n", "test:48:1", "cannot call `x=` on a `Type[C[Object]]` value: `T` appears in a parameter position of `x=`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].x=`)"),
        ("k = t\nk[0] += \"a\"\n", "test:48:1", "cannot call `[]=` on a `Type[C[Object]]` value: `T` appears in a parameter position of `[]=`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].[]=`)"),
        ("k = t\nk.y ||= \"a\"\n", "test:48:1", "cannot call `y=` on a `Type[C[Object]]` value: `T` appears in a parameter position of `y=`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].y=`)"),
        ("k = t\nk.x &&= \"a\"\n", "test:48:1", "cannot call `x=` on a `Type[C[Object]]` value: `T` appears in a parameter position of `x=`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].x=`)"),
        ("u = c ? t : nil\nu&.x += \"a\"\n", "test:48:1", "cannot call `x=` on a `Type[C[Object]]` value: `T` appears in a parameter position of `x=`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].x=`)"),
        ("x = t.instance_exec { self.x += \"a\" }\n", "test:47:23", "cannot call `x=` on a `Type[C[Object]]` value: `T` appears in a parameter position of `x=`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].x=`)"),
        ("def g[K <: Type[C[Object]]](k: K)\n  k.x += \"a\"\nend\n", "test:48:3", "cannot call `x=` on a `K` value: `T` appears in a parameter position of `x=`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].x=`)"),
        ("def g[K <: C[Object]](k: Type[K])\n  k.x += \"a\"\nend\n", "test:48:3", "cannot call `x=` on a `Type[K]` value: `T` appears in a parameter position of `x=`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].x=`)"),
        ("class Ho\n  def initialize(@t: Type[C[Object]]); end\n  def go\n    @t.x += \"a\"\n  end\nend\n", "test:50:5", "cannot call `x=` on a `Type[C[Object]]` value: `T` appears in a parameter position of `x=`, against its variance in C, and the value may be a subclass that fixed it; call it on the class written (`C[...].x=`)"),
        ("x = tn.instance_exec { new(\"s\") }\n", "test:47:24", "cannot call `new` on a `Type[Nw[Object]]` value: `T` appears in a parameter position of `new`, against its variance in Nw, and the value may be a subclass that fixed it; call it on the class written (`Nw[...].new`)"),
        ("f = tn.:new\n", "test:47:5", "cannot call `new` on a `Type[Nw[Object]]` value: `T` appears in a parameter position of `new`, against its variance in Nw, and the value may be a subclass that fixed it; call it on the class written (`Nw[...].new`)"),
        ("t2 = C\nx = t2.make(3)\n", "test:48:5", "cannot call `make` on a `Type[C]` value: its signature depends on `C`'s type arguments, and the value may be a subclass that fixed them; call it on the class written (`C.make`, `C[...].make`)"),
        ("class G2[out T]\n  def self.make(v: T) -> Int = 0\n  def self.b3(v: T) -> Int\n    k = self\n    k.make(v)\n  end\nend\n", "test:51:5", "cannot call `make` on a `Type[G2[T]]` value: `T` appears in a parameter position of `make`, against its variance in G2, and the value may be a subclass that fixed it; call it on the class written (`G2[...].make`)"),
        // (A declared `def self.new` on a bare class value, #1963.)
        ("class G[T]\n  def initialize; end\n  def self.new(v: T) -> Int = 0\nend\nclass GI < G[Int]\nend\nts = [G, GI]\nx = ts[1].instance_exec { new(\"s\") }\n", "test:54:27", "cannot call `new` on a `Type[G]` value: its signature depends on `G`'s type arguments, and the value may be a subclass that fixed them; call it on the class written (`G.new`, `G[...].new`)"),
        // (A generic enum: no variant fixes `T`, so this is sound; refused
        // as any class, which #1965 decides.)
        ("enum E2[out T]\n  variant Some(v: T)\n  variant None\n  def self.make(v: T) -> Int = 0\nend\ndef te -> Type[E2[Object]] = E2[Int]\nx = te.make(\"s\")\n", "test:53:5", "cannot call `make` on a `Type[E2[Object]]` value: `T` appears in a parameter position of `make`, against its variance in E2, and the value may be a subclass that fixed it; call it on the class written (`E2[...].make`)"),
    ] {
        let out = common::diagnostics(&format!("{pre}{cell}"));
        let first = out.first().map(String::as_str).unwrap_or("");
        let want = format!("{at}: error: {want}");
        assert!(first.contains(&want), "{cell}\n{want}\n{out:?}");
    }
    // (`new` on a class value: its own refusal, as on main; `.:new` finds
    // no method.)
    let out = common::diagnostics(&format!("{pre}x = t.new(\"s\")\n"));
    assert!(
        out.first().is_some_and(
            |d| d.contains("cannot call `new` on a `Type[C[Object]]` value: `new` constructs")
        ),
        "{out:?}"
    );
    let out = common::diagnostics(&format!("{pre}f = t.:new\n"));
    assert!(
        out.first()
            .is_some_and(|d| d.contains("undefined method `new` for Type[C[Object]]")),
        "{out:?}"
    );
}

/// #1960 (agreed 2026-12-20, plan-1960): a private instance method is
/// called only on `self`, but `self` is the object's own (its class's
/// exact arguments) only in the class's or module's own methods: in a
/// block with a receiver it is the receiver (a widened value), and in an
/// extension's method its arguments are the receiver's static ones. There
/// a private method whose signature, at `self`'s class, has a variant
/// parameter against its variance is refused, the walk being #1957's
/// (`variance_fault`). Each axis: the position (a parameter, a bound, a
/// lower bound and the result under `in`, a block's result, `Array[T]`,
/// `(T) -> Int` in the result, `T?`, a module's method, a superclass's
/// read at a variant subclass), the form (implicit, `self.m`, `self.:m`, a
/// writer, `[]`, `[]=`, `||=`, `&&=`), the `self` (a widened value, `K <:
/// C[Object]`, a `K` with two bounds (`Unreadable`), a union, a lambda and
/// a nested block in the block, a block on another object in the class's
/// own method, an extension's method, its `self.m`, `self.:m`, a block on
/// `self` in it, a fall-through to it), and the class written as the
/// receiver (`C[Object].new(...)`, refused as #1962's F3, #1964); a
/// block lifted to a generated method by a module's macro, or given to
/// another class's `Meta::ClassDef` (its `Self` only bounded), with a
/// fall-through, a block on `self`, a lambda and `self.:m` in it; the
/// private overload chosen over a public one (refused, not switched); a
/// generic enum (#1965); `super` in an extension's method, plain, in a
/// block, in a block on `self`, in a lambda (it runs on the method's own
/// `self`, which is not the object's own there: #1967's second round,
/// decided (a)). Each is accepted on main 8c904aad. The accepted cells run in
/// `fixtures/private_variance_1960.qz`.
#[test]
fn a_private_method_against_its_variance_is_refused_on_a_self_not_the_objects_own_1960() {
    let pre = "class C[out T]\n  def initialize(@x: T); end\n  def get -> T = @x\n  private def chk(v: T) -> Int = 0\n  private def w -> T = @x\n  private def w=(v: T)\n  end\n  private def [](v: T) -> Int = 0\n  private def []=(i: Int, v: T)\n  end\n  private def bnd[U <: T](u: U) -> Int = 0\n  private def blk(&b: (Int) -> T) -> Int = 0\n  private def arr(xs: Array[T]) -> Int = 0\n  private def fn -> (T) -> Int = ->(v: T) { 0 }\n  private def opt(v: T?) -> Int = 0\n  private def ok -> T = @x\nend\nclass C2[in T]\n  def initialize; end\n  private def mk -> T = mk\n  private def lw[U >: T](u: U) -> Int = 0\nend\nmodule M[out T]\n  private def mchk(v: T) -> Int = 0\nend\nclass E[out T]\n  include M[T]\n  def initialize; end\nend\nclass D[out U] < C[U]\nend\nclass CI < C[Int]\nend\ndef ci -> C[Object] = CI.new(1)\ndef c2 -> C2[Int] = C2[Int].new\ndef e -> E[Object] = E[Int].new\ndef d -> D[Object] = D[Int].new(1)\n";
    for (cell, at, want) in [
        // (position: a parameter (implicit))
        ("x = ci.instance_exec { chk(\"s\") }\n", "test:38:24", "cannot call private `chk` on `self` here: `self` is a `C[Object]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in C; call it from C's own methods"),
        // (a method type parameter bound)
        ("x = ci.instance_exec { bnd(\"s\") }\n", "test:38:24", "cannot call private `bnd` on `self` here: `self` is a `C[Object]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `bnd`, against its variance in C; call it from C's own methods"),
        // (a lower bound, in T)
        ("x = c2.instance_exec { lw(1) }\n", "test:38:24", "cannot call private `lw` on `self` here: `self` is a `C2[Int]` value, which may be a subclass that fixed `T`, and `T` appears in a result position of `lw`, against its variance in C2; call it from C2's own methods"),
        // (a block result)
        ("x = ci.instance_exec { blk { |i| \"s\" } }\n", "test:38:24", "cannot call private `blk` on `self` here: `self` is a `C[Object]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `blk`, against its variance in C; call it from C's own methods"),
        // (Array[T])
        ("x = ci.instance_exec { arr([\"s\"]) }\n", "test:38:24", "cannot call private `arr` on `self` here: `self` is a `C[Object]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `arr`, against its variance in C; call it from C's own methods"),
        // (result (T) -> Int)
        ("x = ci.instance_exec { fn }\n", "test:38:24", "cannot call private `fn` on `self` here: `self` is a `C[Object]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `fn`, against its variance in C; call it from C's own methods"),
        // (T?)
        ("x = ci.instance_exec { opt(\"s\") }\n", "test:38:24", "cannot call private `opt` on `self` here: `self` is a `C[Object]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `opt`, against its variance in C; call it from C's own methods"),
        // (in T result)
        ("x = c2.instance_exec { mk }\n", "test:38:24", "cannot call private `mk` on `self` here: `self` is a `C2[Int]` value, which may be a subclass that fixed `T`, and `T` appears in a result position of `mk`, against its variance in C2; call it from C2's own methods"),
        // (module)
        ("x = e.instance_exec { mchk(\"s\") }\n", "test:38:23", "cannot call private `mchk` on `self` here: `self` is a `E[Object]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `mchk`, against its variance in E; call it from E's own methods"),
        // (superclass method at D)
        ("x = d.instance_exec { chk(\"s\") }\n", "test:38:23", "cannot call private `chk` on `self` here: `self` is a `D[Object]` value, which may be a subclass that fixed `U`, and `U` appears in a parameter position of `chk`, against its variance in D; call it from D's own methods"),
        // (self.m)
        ("x = ci.instance_exec { self.chk(\"s\") }\n", "test:38:24", "cannot call private `chk` on `self` here: `self` is a `C[Object]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in C; call it from C's own methods"),
        // (self.:m)
        ("x = ci.instance_exec { self.:chk }\n", "test:38:24", "cannot call private `chk` on `self` here: `self` is a `C[Object]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in C; call it from C's own methods (in `.:chk`)"),
        // (writer)
        ("ci.instance_exec { self.w = \"s\" }\n", "test:38:20", "cannot call private `w=` on `self` here: `self` is a `C[Object]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `w=`, against its variance in C; call it from C's own methods"),
        // (index)
        ("x = ci.instance_exec { self[\"s\"] }\n", "test:38:24", "cannot call private `[]` on `self` here: `self` is a `C[Object]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `[]`, against its variance in C; call it from C's own methods"),
        // (index writer)
        ("ci.instance_exec { self[0] = \"s\" }\n", "test:38:20", "cannot call private `[]=` on `self` here: `self` is a `C[Object]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `[]=`, against its variance in C; call it from C's own methods"),
        // (compound ||=)
        ("ci.instance_exec { self.w ||= \"s\" }\n", "test:38:20", "cannot call private `w=` on `self` here: `self` is a `C[Object]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `w=`, against its variance in C; call it from C's own methods"),
        // (compound &&=)
        ("ci.instance_exec { self.w &&= \"s\" }\n", "test:38:20", "cannot call private `w=` on `self` here: `self` is a `C[Object]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `w=`, against its variance in C; call it from C's own methods"),
        // (K)
        ("def g[K <: C[Object]](k: K) -> Int = k.instance_exec { chk(\"s\") }\n", "test:38:56", "cannot call private `chk` on `self` here: `self` is a `K` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in C; call it from C's own methods"),
        // (Unreadable)
        ("module Mo\nend\ndef g[K <: C[Object] & Mo](k: K) -> Int = k.instance_exec { ok; 0 }\n", "test:40:61", "cannot call private `ok` on `self` here: `self` is a `K` value, whose type parameter has several class bounds, one of them with a variant parameter, and it may be a subclass that fixed it; call it from the class's own methods"),
        // (union)
        ("u: C[Object] | String = ci\nx = u.instance_exec { chk(\"s\") }\n", "test:39:23", "cannot call private `chk` on `self` here: `self` is a `C[Object]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in C; call it from C's own methods"),
        // (lambda)
        ("x = ci.instance_exec { ->() { chk(\"s\") }.call }\n", "test:38:31", "cannot call private `chk` on `self` here: `self` is a `C[Object]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in C; call it from C's own methods"),
        // (nested block)
        ("x = ci.instance_exec { [1].map { |_| chk(\"s\") } }\n", "test:38:38", "cannot call private `chk` on `self` here: `self` is a `C[Object]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in C; call it from C's own methods"),
        // (own method, other object)
        ("class F[out T]\n  def initialize(@x: T); end\n  private def chk(v: T) -> Int = 0\n  private def via(o: F[T], v: T) -> Int = o.instance_exec { chk(v) }\nend\n", "test:41:61", "cannot call private `chk` on `self` here: `self` is a `F[T]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in F; call it from F's own methods"),
        // (extension)
        ("extension C[T]\n  def ext(v: T) -> Int = chk(v)\nend\n", "test:39:26", "cannot call private `chk` on `self` here: `self` is a `C[T]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in C; call it from C's own methods"),
        // (extension self.chk)
        ("extension C[T]\n  def ext(v: T) -> Int = self.chk(v)\nend\n", "test:39:26", "cannot call private `chk` on `self` here: `self` is a `C[T]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in C; call it from C's own methods"),
        // (extension self.:)
        ("extension C[T]\n  def ext -> (T) -> Int = self.:chk\nend\n", "test:39:27", "cannot call private `chk` on `self` here: `self` is a `C[T]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in C; call it from C's own methods (in `.:chk`)"),
        // (extension block on self)
        ("extension C[T]\n  def ext(v: T) -> Int = self.instance_exec { chk(v) }\nend\n", "test:39:47", "cannot call private `chk` on `self` here: `self` is a `C[T]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in C; call it from C's own methods"),
        // (extension fall-through)
        ("extension C[T]\n  def ext(v: T) -> Int = [1].instance_exec { chk(v) }\nend\n", "test:39:46", "cannot call private `chk` on `self` here: `self` is a `C[T]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in C; call it from C's own methods"),
        // (p16 consequence)
        ("x = C[Object].new(\"a\").instance_exec { chk(3) }\n", "test:38:40", "cannot call private `chk` on `self` here: `self` is a `C[Object]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in C; call it from C's own methods"),
        // (a module macro's lifted block (L1))
        ("module Mac[K <: C[Object]]\n  static def self.gen -> Void\n    def_method(:foo) { chk(\"s\") }\n  end\nend\n", "test:40:24", "cannot call private `chk` on `self` here: `self` is a `K` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in C; call it from C's own methods"),
        // (a lifted block on another ClassDef (L2))
        ("class H[out T]\n  def initialize(@x: T); end\n  private def chk(v: T) -> Int = 0\n  static def self.gen2[K <: H[Object]](d: Meta::ClassDef[K]) -> Void\n    d.def_method(:bar) { chk(\"s\") }\n  end\nend\n", "test:42:26", "cannot call private `chk` on `self` here: `self` is a `K` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in H; call it from H's own methods"),
        // (self.: in a lifted block (L5))
        ("module Mac[K <: C[Object]]\n  static def self.gen -> Void\n    def_method(:baz) { self.:chk.call(\"s\") }\n  end\nend\n", "test:40:24", "cannot call private `chk` on `self` here: `self` is a `K` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in C; call it from C's own methods (in `.:chk`)"),
        // (a fall-through in a lifted block (S_macro3))
        ("module Mac[K <: C[Object]]\n  static def self.gen -> Void\n    def_method(:bad1) { 1.instance_exec { chk(\"s\") } }\n  end\nend\n", "test:40:43", "cannot call private `chk` on `self` here: `self` is a `K` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in C; call it from C's own methods"),
        // (a block on self in a lifted block (S_macro3_3))
        ("module Mac[K <: C[Object]]\n  static def self.gen -> Void\n    def_method(:bad3) { self.instance_exec { chk(\"s\") } }\n  end\nend\n", "test:40:46", "cannot call private `chk` on `self` here: `self` is a `K` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in C; call it from C's own methods"),
        // (a lambda in a lifted block (S_macro3_4))
        ("module Mac[K <: C[Object]]\n  static def self.gen -> Void\n    def_method(:bad4) { f = -> { chk(\"s\") }; f.call }\n  end\nend\n", "test:40:34", "cannot call private `chk` on `self` here: `self` is a `K` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in C; call it from C's own methods"),
        // (a module method from a macro (S_macro5))
        ("module Mac[K <: E[Object]]\n  static def self.gen -> Void\n    def_method(:bad) { mchk(\"s\") }\n  end\nend\n", "test:40:24", "cannot call private `mchk` on `self` here: `self` is a `K` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `mchk`, against its variance in E; call it from E's own methods"),
        // (the private overload chosen (S_ovl3))
        ("class V[out T]\n  def initialize(@x: T); end\n  private def ov(v: T) -> Int = 0\n  def ov(v: Object) -> Int = 5\nend\nx = V[String].new(\"a\").instance_exec { ov(\"s\") }\n", "test:43:40", "cannot call private `ov` on `self` here: `self` is a `V[String]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `ov`, against its variance in V; call it from V's own methods"),
        // (a generic enum (S_fr4, #1965))
        ("enum Opt[out T]\n  variant Some(v: T)\n  variant None\n  private def chk(x: T) -> Int = 1\nend\ndef o -> Opt[Object] = Opt::Some.new(1)\nx = o.instance_exec { chk(\"s\") }\n", "test:44:23", "cannot call private `chk` on `self` here: `self` is a `Opt[Object]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in Opt; call it from Opt's own methods"),
        // (a generic enum's extension (S_fr5, #1965))
        ("enum Opt[out T]\n  variant Some(v: T)\n  variant None\n  private def chk(x: T) -> Int = 1\nend\nextension Opt[T]\n  def ext(v: T) -> Int = chk(v)\nend\n", "test:44:26", "cannot call private `chk` on `self` here: `self` is a `Opt[T]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in Opt; call it from Opt's own methods"),
        // (`super` in an extension (T_ext_super_plain, N_ext_super))
        ("extension C[T]\n  def chk(v: T) -> Int = super(v)\nend\n", "test:39:26", "cannot call private `chk` on `self` here: `self` is a `C[T]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in C; call it from C's own methods"),
        // (`super` in a block in an extension (T_ext_super_blk))
        ("extension C[T]\n  def chk(v: T) -> Int = 1.instance_exec { super(v) }\nend\n", "test:39:44", "cannot call private `chk` on `self` here: `self` is a `C[T]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in C; call it from C's own methods"),
        // (`super` in a block on `self` in an extension (T_ext_super_selfblk))
        ("extension C[T]\n  def chk(v: T) -> Int = self.instance_exec { super(v) }\nend\n", "test:39:47", "cannot call private `chk` on `self` here: `self` is a `C[T]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in C; call it from C's own methods"),
        // (`super` in a lambda in an extension (N_ext_super_lam))
        ("extension C[T]\n  def chk(v: T) -> Int\n    f = -> { super(v) }\n    f.call\n  end\nend\n", "test:40:14", "cannot call private `chk` on `self` here: `self` is a `C[T]` value, which may be a subclass that fixed `T`, and `T` appears in a parameter position of `chk`, against its variance in C; call it from C's own methods"),
    ] {
        let out = common::diagnostics(&format!("{pre}{cell}"));
        let want = format!("{at}: error: {want}");
        assert!(out.iter().any(|d| d.contains(&want)), "{cell}\n{want}\n{out:?}");
    }
    // (The prelude alone is accepted.)
    let out = common::diagnostics(pre);
    assert!(out.is_empty(), "{out:?}");
    // (A private overload beside a public one: as on main, the call is
    // ambiguous; the refusal never makes it take the other one.)
    let ovl = "class V[out T]\n  def initialize(@x: T); end\n  private def ov(v: T) -> Int = 0\n  def ov(v: Object) -> Int = 5\nend\nclass VI < V[Int]\nend\ndef vi -> V[Object] = VI.new(1)\nx = vi.instance_exec { ov(3) }\n";
    let out = common::diagnostics(&format!("{pre}{ovl}"));
    assert!(
        out.iter()
            .any(|d| d.contains("test:46:24: error: the call of `ov` is ambiguous")),
        "{out:?}"
    );
}

/// #1856 (decided 2026-12-15, option 1): a method of an extension with
/// bounds is not found on a value whose type gives no argument for a
/// bounded parameter: the class written without arguments stands for every
/// instantiation, so the bound is not shown to hold (as #1849 reads it for
/// the modules the extension includes). Since #1868 (decided 2026-12-16)
/// a call does not make such a value of a class (`id(G, G.new(3))` is
/// refused at `G`, one error); the binding refused, a lambda's parameter
/// typed by the call's `K` has the type the value argument gave it
/// (`G[String]`, plan-1868 11.2), where #1920 gave it the bare `G`. A payload-free variant of a generic enum
/// (`E::None`, refused on main too, its argument being the enum's
/// parameter); the class side (a bare class object takes inference
/// variables for its arguments, decided by the call's: as on main). The
/// accepted cells are the fixture `conditional_bare_receiver_1856.qz`.
#[test]
fn an_extension_method_with_bounds_is_not_found_on_a_bare_receiver() {
    let pre = "module M\n  def twice -> Int = 2\nend\nclass G[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nextension G[T <: Int]\n  include M\n  def k -> Int = mv\n  def self.cm(x: T) -> Int = x + 1\nend\nenum E[T]\n  variant Some(v: T)\n  variant None\nend\nextension E[T <: Int]\n  def ek -> Int = 1\nend\ndef id[K](k: Type[K], x: K) -> K = x\ndef ap[K](k: Type[K], x: K, f: (K) -> Int) -> Int = f.call(x)\ndef idk[K](k: Type[K]) -> Type[K] = k\n";
    let bare = |ex: &str| {
        format!("`K` cannot be `G` here, a generic class written without its type arguments, since `K` is the type of `x`: write them (as `{ex}`)")
    };
    let gk = "`k` requires T to be Int, and the receiver's type `G` gives no argument for T: a class written without arguments stands for every instantiation; give it its arguments (as `G[Int]`)";
    let gs = "24:9: error: BS";
    let gi = "24:9: error: BI";
    for (cell, wants) in [
        ("puts id(G, G.new(\"s\")).k + 1", vec![gs]),
        ("puts id(G, G.new(3)).k", vec![gi]),
        (
            "puts ap(G, G.new(\"s\"), ->(g) { g.k })",
            vec![gs, "24:32: error: `k` requires T to be Int (found String)"],
        ),
        (
            "puts ap(G, G.new(3), ->(g) { f = g.:k\n  f.call })",
            vec![gi],
        ),
        ("puts ap(G, G.new(3), ->(g) { g.twice })", vec![gi]),
        (
            "n = E::None\nputs n.ek",
            vec!["25:6: error: `ek` requires T to be Int (found T)"],
        ),
        (
            "puts idk(G).cm(\"s\")",
            vec!["24:6: error: `cm` requires T to be Int (found String)"],
        ),
    ] {
        let out = common::diagnostics(&format!("{pre}{cell}\n")).join("\n");
        for want in &wants {
            let want = want
                .replace("BS", &bare("G[String]"))
                .replace("BI", &bare("G[Int]"))
                .replace("GK", gk);
            assert!(out.contains(&want), "{cell}: {want}\n{out}");
        }
        assert_eq!(out.matches("error:").count(), wants.len(), "{cell}\n{out}");
    }
    // No type is given to write where the class has another parameter
    // (the user's choice). These reached the bare receiver through the
    // lambda's parameter under #1920; the binding refused, the parameter
    // has the value argument's type (`P[?, String]`, `Outer::N[Int]`).
    let whole = [
        (
            "class P[A, B]\n  @b: B\n  def initialize(@b: B); end\n  def b -> B = @b\nend\nextension P[X, Y <: Int]\n  def k -> Int = b * 2\nend\ndef ap[K](k: Type[K], x: K, f: (K) -> Int) -> Int = f.call(x)\nputs ap(P, P.new(\"t\"), ->(g) { g.k })\n",
            vec![
                "10:9: error: `K` cannot be `P` here, a generic class written without its type arguments, since `K` is the type of `x`: write them (as `P[...]`)\n",
                "10:32: error: `k` requires Y to be Int (found String)\n",
            ],
        ),
        (
            "module Outer\n  class N[T]\n    @x: T\n    def initialize(@x: T); end\n    def mv -> T = @x\n  end\nend\nextension Outer::N[T <: Comparable[T]]\n  def k -> Bool = mv < mv\nend\ndef ap[K](k: Type[K], x: K, f: (K) -> Bool) -> Bool = f.call(x)\nputs ap(Outer::N, Outer::N.new(3), ->(g) { g.k })\n",
            vec!["12:9: error: `K` cannot be `Outer::N` here, a generic class written without its type arguments, since `K` is the type of `x`: write them (as `Outer::N[Int]`)\n"],
        ),
    ];
    for (src, wants) in whole {
        let out = common::diagnostics(src).join("\n") + "\n";
        for want in &wants {
            assert!(out.contains(want), "{src}: {want}\n{out}");
        }
        assert_eq!(out.matches("error:").count(), wants.len(), "{src}\n{out}");
    }
}

#[test]
fn a_conditional_extensions_bound_is_tested_along_the_superclass_chain() {
    // #516: `extension Box[T <: Int]` makes `Box[Int]` and a subclass of
    // `Box[Int]` conform, not `Box[String]` nor a subclass of it, on the
    // instance side and the class side.
    let out = common::diagnostics(
        r#"module Parsable[U]
  abstract def parse(s: String) -> U
end
module Maker[U]
  abstract def self.make(s: String) -> U
  def self.again(s: String) -> U = make(s)
end
class Box[T]
  @v: T
  def initialize(@v: T); end
end
extension Box[T <: Int]
  include Parsable[Int]
  include Maker[Int]
  def parse(s: String) -> Int = @v + s.to_i
  def self.make(s: String) -> Int = s.to_i
end
class SI < Box[Int]
  def initialize; super(1); end
end
class SS < Box[String]
  def initialize; super("s"); end
end
def gen[T <: Maker[Int]](t: Type[T]) -> Int = t.again("6")
a: Parsable[Int] = Box[Int].new(1)
b: Parsable[Int] = SI.new
p SI.again("2"), gen(SI), a.parse("1"), b.parse("1")
c: Parsable[Int] = SS.new
d: Parsable[Int] = Box[String].new("t")
p SS.again("2")
p gen(SS)
"#,
    )
    .join("\n");
    assert!(
        out.contains("cannot assign SS to `c` of type Parsable[Int]"),
        "{out}"
    );
    assert!(
        out.contains("cannot assign Box[String] to `d` of type Parsable[Int]"),
        "{out}"
    );
    assert!(
        out.contains("undefined method `again` for Type[SS]"),
        "{out}"
    );
    assert!(
        out.contains("type argument SS for `T` does not satisfy the bound Maker[Int]"),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 4, "{out}");
}

#[test]
fn a_class_a_conditional_extension_does_not_reach_needs_no_new_check() {
    // #516: `SB < Box[String]` does not conform to `N` through
    // `extension Box[T <: Int]`, so no `Type[N]` holds it and `N.make`'s
    // `new` is not checked against its `initialize`.
    let out = common::diagnostics(
        r#"module N
  def self.make -> Self = new
end
class Box[T]
  def initialize; end
end
class SB < Box[String]
  @x: Int
  def initialize(@x: Int); end
  def x -> Int = @x
end
extension Box[T <: Int]
  include N
end
def f(t: Type[N]) -> N = t.make
p f(Box[Int])
p SB.new(3).x
"#,
    )
    .join("\n");
    assert!(!out.contains("error:"), "{out}");
}

#[test]
fn a_module_bound_met_elsewhere_keeps_the_new_check() {
    // #516: `extension Box[T <: Q]`'s bound is met for `SB < Box[String]`
    // where `extension String; include Q` is active (in `X`), where a
    // `Type[N]` may hold `SB`: `N.make`'s `new` is checked against it.
    let out = common::diagnostics(
        r#"module Q
end
module N
  def self.make -> Self = new
end
class Box[T]
  def initialize; end
end
class SB < Box[String]
  @x: Int
  def initialize(@x: Int); end
  def x -> Int = @x
end
module X
  extension String
    include Q
  end
  extension Box[T <: Q]
    include N
  end
  def self.t -> Type[N] = SB
  def self.go -> Int
    v = t.make
    v.as(SB).x + 1
  end
end
p X.go
"#,
    )
    .join("\n");
    assert!(
        out.contains("`SB#initialize` does not take the arguments of `new` in `N.make`"),
        "{out}"
    );
}

#[test]
fn a_nested_argument_not_inferred_yet_is_refused_for_a_conditional_bound() {
    // #519's decision (i): `Bx.new([])` is a `Bx[Array[?]]`; whether it
    // meets `extension Bx[T <: Array[Int]]`'s bound is not known yet, so
    // it is no `Summ` there (assigned or passed), an error saying which
    // bound and to write the type argument. A known argument conforms;
    // the extension's own method, chosen statically, still binds the
    // variable (`y.total`).
    let out = common::diagnostics(
        r#"module Summ
  abstract def total -> Int
end
class Bx[T]
  @v: T
  def initialize(@v: T); end
  def v -> T = @v
end
extension Bx[T <: Array[Int]]
  include Summ
  def total -> Int = v.sum
end
def tk(s: Summ) -> Int = s.total
w: Summ = Bx.new([])
p w.total, tk(Bx.new([])), tk(Bx.new([1, 2]))
y = Bx.new([])
p y.total
"#,
    )
    .join("\n");
    let note =
        "`Bx[T]`'s extension applies only where `T <: Array[Int]`, which is not known for `Array[?";
    assert!(
        out.contains("cannot assign Bx[Array[?1]] to `w` of type Summ: ") && out.contains(note),
        "{out}"
    );
    assert!(
        out.contains("argument `s` of tk(s: Summ) -> Int expects Summ but found Bx[Array[?"),
        "{out}"
    );
    assert!(
        out.contains("write the type argument (as `Bx[...]`)"),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 2, "{out}");
}

#[test]
fn an_overload_on_a_bound_not_known_yet_is_refused() {
    // #519's decision (i): an overloaded call whose choice turns on a
    // conditional extension's bound against an argument not inferred yet
    // is an error at the call, never the other overload (the calls taken
    // out of the `extension_bound_not_inferred*` fixtures). One whose
    // bound can never hold (`Bx[Array[Array[?]]]`) takes `Object`'s.
    for (src, n) in [
        (
            r#"module Summ
  abstract def total -> Int
end
class Bx[T]
  @v: T
  def initialize(@v: T); end
  def v -> T = @v
end
extension Bx[T <: Array[Int]]
  include Summ
  def total -> Int = v.sum
end
def f(s: Summ) -> String = "summ #{s.total}"
def f(o: Object) -> String = "obj"
p f(Bx.new([]))
p f(Bx.new([[]]))
"#,
            1,
        ),
        (
            r#"module Summ
  abstract def total -> Int
end
class Sink[in T]
  def initialize; end
  def put(x: T) -> Int = 1
end
class Bx[T]
  @v: T
  def initialize(@v: T); end
  def v -> T = @v
end
extension Bx[T <: Sink[Array[Int]]]
  include Summ
  def total -> Int = v.put([1])
end
def mk[X] -> Sink[Enumerable[X]] = Sink[Enumerable[X]].new
def f(s: Summ) -> String = "summ #{s.total}"
def f(o: Object) -> String = "obj"
p f(Bx.new(mk))
"#,
            1,
        ),
        (
            r#"module Summ
  abstract def total -> Int
end
class Bx[T]
  @v: T
  def initialize(@v: T); end
  def v -> T = @v
end
extension Bx[T <: Array[Object]]
  include Summ
  def total -> Int = v.size
end
def f(s: Summ) -> String = "summ #{s.total}"
def f(o: Object) -> String = "obj"
p f(Bx.new([[]]))
"#,
            1,
        ),
        (
            r#"module Summ
  abstract def total -> Int
end
class Bx[T]
  @v: T
  def initialize(@v: T); end
  def v -> T = @v
end
data Pr[A] = (a: A)
extension Bx[T <: Shareable]
  include Summ
  def total -> Int = 7
end
def f(s: Summ) -> String = "summ #{s.total}"
def f(o: Object) -> String = "obj"
p f(Bx.new(Pr.new([])))
p f(Bx.new([]))
p f(Bx.new([[]]))
p f(Bx.new({}))
"#,
            4,
        ),
    ] {
        let out = common::diagnostics(src).join("\n");
        assert_eq!(
            out.matches("error: which overload this call takes depends on a conditional extension's bound not yet known here, which f(s: Summ) -> String needs: `Bx[T]`'s extension applies only where `T <: ").count(),
            n,
            "{out}"
        );
        assert_eq!(out.matches("error:").count(), n, "{out}");
    }
}

#[test]
fn an_overloads_bound_survives_an_overloaded_call_in_its_block_2165() {
    // The outer call's candidate is refused by a bound not known yet, and
    // its block holds another overloaded call: that one cleared the text
    // of the bound where it began, and the outer error fell back to the
    // Shareable wording ("which must be Shareable for h(...)"), which is
    // not what `h` needs. Each choice now leaves the text as it found it.
    let out = common::diagnostics(
        r#"def s2(a: Int) -> Int = a
def s2(a: String) -> Int = 2
def h(a: Comparable[Array[Int]], &b: () -> Int) -> String = "A"
def h(a: Object, &b: () -> Int) -> String = "B"
x = []
puts h(x) { s2(1) }
"#,
    )
    .join("\n");
    assert!(
        out.contains(
            "error: which overload this call takes depends on a conditional extension's bound \
             not yet known here, which h(a: Comparable[Array[Int]], &b: () -> Int) -> String \
             needs: `Array[T]`'s extension applies only where `T <: Comparable[?0]`"
        ),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 1, "{out}");
}

#[test]
fn a_value_escaping_before_its_bound_is_known_is_refused() {
    // #519's reproducers: a `Holder[?]` escaping as a `Parsable[Int]` into
    // an array before `T` is inferred, and an `Array[?]` passed where std's
    // `extension Array[T <: Comparable[T]]` must make it `Comparable`,
    // were accepted and ran the extension on an instantiation that does
    // not meet the bound. Both are refused where the value is used; with
    // the variable inferred first, the conformance holds.
    let out = common::diagnostics(
        r#"module Parsable[U]
  abstract def parse(s: String) -> U
end
class Holder[T]
  var @a: Array[T]
  def initialize(@a: Array[T]); end
  def add(x: T) -> Void
    @a.push!(x)
  end
end
extension Holder[T <: Int]
  include Parsable[Int]
  def parse(s: String) -> Int = @a[0] + s.to_i
end
h = Holder.new([])
ps: Array[Parsable[Int]] = [h]
h.add("s")
p ps[0].parse("1") + 1
"#,
    )
    .join("\n");
    assert!(
        out.contains("array elements have type Holder[?0] but Parsable[Int] was expected: `Holder[T]`'s extension applies only where `T <: Int`, which is not known for `?0` here"),
        "{out}"
    );
    let out = common::diagnostics(
        r#"class H[T]
  var @a: Array[T]
  def initialize(@a: Array[T]); end
  def add(x: T) -> Void
    @a.push!(x)
  end
  def arr -> Array[T] = @a
end
class Blob
  def initialize; end
end
def big[T <: Comparable[T]](a: T, b: T) -> T = a > b ? a : b
h = H.new([])
f = -> { p big(h.arr, h.arr) }
h.add(Blob.new)
h.add(Blob.new)
f.call
"#,
    )
    .join("\n");
    assert!(
        out.contains("type argument Array[?0] for `T` does not satisfy the bound Comparable[Array[?0]]: `Array[T]`'s extension applies only where"),
        "{out}"
    );
    let out = common::diagnostics(
        r#"module Parsable[U]
  abstract def parse(s: String) -> U
end
class Holder[T]
  var @a: Array[T]
  def initialize(@a: Array[T]); end
  def add(x: T) -> Void
    @a.push!(x)
  end
end
extension Holder[T <: Int]
  include Parsable[Int]
  def parse(s: String) -> Int = @a[0] + s.to_i
end
h = Holder.new([])
h.add(1)
x: Parsable[Int] = h
p x.parse("2")
"#,
    )
    .join("\n");
    assert!(!out.contains("error:"), "{out}");
}

/// #1529 (decided 2026-12-16): an undecided argument failing a bound is
/// explained by a conditional extension's condition only where that
/// extension is what would meet the bound: one of its `include`s, at the
/// arguments it was judged at, coerces to it (`Array[T <: Comparable[T]]`
/// includes `Comparable[Array[T]]`: a `Comparable[Array[Int]]` bound, or a
/// union holding it, keeps the note; `Comparable[Int]` does not). Failing
/// `Shareable`, the argument is said to be not yet fully known, without the
/// unrelated extension or `?1`, and an overload's line says it is not yet
/// known to be Shareable.
#[test]
fn an_undecided_argument_names_only_the_extension_of_its_bound_1529() {
    let out = common::diagnostics(
        "def f[R <: Shareable](x: R) -> Int = 0\np f([])\nt = Task.spawn(&-> { [] })\np f({})\n",
    );
    let want = |class: &str| {
        format!("the type argument for `R` is {class} not yet fully known here, but it must be Shareable: annotate what decides it")
    };
    assert_eq!(out.len(), 3, "{out:?}");
    assert!(
        out[0].contains(&format!("2:3: error: {}", want("an `Array`"))),
        "{out:?}"
    );
    assert!(
        out[1].contains(&format!("3:5: error: {}", want("an `Array`"))),
        "{out:?}"
    );
    assert!(
        out[2].contains(&format!("4:3: error: {}", want("a `Hash`"))),
        "{out:?}"
    );
    assert!(
        out.iter()
            .all(|d| !d.contains("extension") && !d.contains("?")),
        "{out:?}"
    );
    let note = "`Array[T]`'s extension applies only where `T <: Comparable[?1]`";
    for (bound, kept) in [
        ("Comparable[Array[Int]]", true),
        ("Comparable[Array[Int]]?", true),
        ("Comparable[Int]", false),
    ] {
        let out = common::diagnostics(&format!("def f[R <: {bound}](x: R) -> Int = 0\np f([])\n"));
        assert_eq!(out.len(), 1, "{bound}: {out:?}");
        assert_eq!(out[0].contains(note), kept, "{bound}: {out:?}");
    }
    let out = common::diagnostics(
        "def f[R <: Shareable](x: R) -> Int = 0\ndef f(x: Int) -> Int = 1\np f([[]])\n",
    );
    assert!(
        out.join("\n").contains("f(x: R) -> Int: `R <: Shareable`: `Array[Array[?1]]` is not yet known to be Shareable\n"),
        "{out:?}"
    );
    // One that can never be Shareable (a `Box` in it) is not one, known
    // or not (#1936's round two).
    let out = common::diagnostics(
        "class Box\nend\ndef f[R <: Shareable](x: R) -> Int = 0\ndef f(x: Int) -> Int = 1\nb = Box.new\np f([b, []])\n",
    );
    assert!(
        out.join("\n").contains(
            "f(x: R) -> Int: `R <: Shareable`: `Array[Box | Array[?1]]` is not Shareable\n"
        ),
        "{out:?}"
    );
    // The same at a coerce's failure (decided by quarz-manager on #1936):
    // an assignment, an argument, an element and an overload's line drop
    // the unrelated note; a `Comparable[Array[Int]]` target keeps it.
    let out = common::diagnostics(
        "y = [[]]\nx: Shareable = y\ndef g(x: Shareable) -> Int = 0\nz = [[]]\np g(z)\nw = [[]]\nxs: Array[Shareable] = [w]\ndef f[R <: Shareable](x: R) -> Int = 0\ndef f(x: Int) -> Int = 1\np f([[]])\nv = []\nc: Comparable[Array[Int]] = v\n",
    );
    let unknown = "(the type is not yet known here, and it must be Shareable: annotate it, as `a: Array[Int] = []`)";
    assert_eq!(out.len(), 5, "{out:?}");
    assert!(
        out[0].contains(&format!(
            "2:16: error: cannot assign Array[Array[?0]] to `x` of type Shareable {unknown}"
        )),
        "{out:?}"
    );
    assert!(out[1].contains(&format!("5:5: error: argument `x` of g(x: Shareable) -> Int expects Shareable but found Array[Array[?1]] {unknown}")), "{out:?}");
    assert!(out[2].contains(&format!("7:24: error: array elements have type Array[Array[?3]] but Shareable was expected {unknown}")), "{out:?}");
    assert!(
        out[3].contains(
            "    argument `x` of f(x: Int) -> Int expects Int but found Array[Array[?4]]\n"
        ),
        "{out:?}"
    );
    assert!(out[..4].iter().all(|d| !d.contains("extension")), "{out:?}");
    assert!(out[4].contains("12:29: error: cannot assign Array[?5] to `c` of type Comparable[Array[Int]]: `Array[T]`'s extension applies only where `T <: Comparable[?5]`"), "{out:?}");
}

#[test]
fn an_argument_not_inferred_yet_meets_a_bound_only_if_it_still_can() {
    // #518's review: `Bx[Array[Array[?]]]` can never meet `T <: Array[Int]`
    // (refused as a `Summ`, with no note: nothing left to know). A bound
    // naming a variable (`B <: Array[A]`) is not known yet (#519's
    // decision (i)): refused as a `Cnt`, with the note.
    let out = common::diagnostics(
        r#"module Summ
  abstract def total -> Int
end
class Bx[T]
  @v: T
  def initialize(@v: T); end
  def v -> T = @v
end
extension Bx[T <: Array[Int]]
  include Summ
  def total -> Int = v.sum
end
w: Summ = Bx.new([[]])
p w.total
def tk(s: Summ) -> Int = s.total
p tk(Bx.new([[]]))
"#,
    )
    .join("\n");
    assert!(
        out.contains("cannot assign Bx[Array[Array[?1]]] to `w` of type Summ"),
        "{out}"
    );
    let out = common::diagnostics(
        r#"module Cnt
  abstract def cnt -> Int
end
class P[A, B]
  @a: A
  @b: B
  def initialize(@a: A, @b: B); end
  def b -> B = @b
end
extension P[A, B <: Array[A]]
  include Cnt
  def cnt -> Int = b.size
end
def tk(s: Cnt) -> Int = s.cnt
x = P.new([], [[1]])
p x.cnt
p tk(P.new([], [[1]]))
w: Cnt = P.new([], [[1]])
p w.cnt
"#,
    )
    .join("\n");
    assert!(
        out.contains("argument `s` of tk(s: Cnt) -> Int expects Cnt but found P[Array[?")
            && out.contains(
                "to `w` of type Cnt: `P[A, B]`'s extension applies only where `B <: Array[Array[?"
            ),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 2, "{out}");
    // (Method lookup alike, #542: `Bx.new([[]]).total` is refused.)
    let out = common::diagnostics(
        r#"module Summ
  abstract def total -> Int
end
class Bx[T]
  @v: T
  def initialize(@v: T); end
  def v -> T = @v
end
extension Bx[T <: Array[Int]]
  include Summ
  def total -> Int = v.sum
end
y = Bx.new([[]])
p y.total
"#,
    )
    .join("\n");
    assert!(
        out.contains("`total` requires T to be Array[Int] (found Array[Array[?1]])"),
        "{out}"
    );
    // (A union with a variable: `Array[Array[?] | String]` can never be an
    // `Array[Int]`.)
    let out = common::diagnostics(
        r#"module Summ
  abstract def total -> Int
end
class Bx[T]
  @v: T
  def initialize(@v: T); end
  def v -> T = @v
end
extension Bx[T <: Array[Int]]
  include Summ
  def total -> Int = v.sum
end
w: Summ = Bx.new([[], "a"])
p w.total
"#,
    )
    .join("\n");
    assert!(
        out.contains("cannot assign Bx[Array[Array[?1] | String]] to `w` of type Summ"),
        "{out}"
    );
    // (`Array[Foo | ?]` with `Foo` not shareable meets `T <: Shareable`
    // with neither fill: refused, and `Object`'s overload runs.)
    let out = common::diagnostics(
        r#"module Summ
  abstract def total -> Int
end
class Bx[T]
  @v: T
  def initialize(@v: T); end
  def v -> T = @v
end
extension Bx[T <: Shareable]
  include Summ
  def total -> Int = 1
end
class Foo
  var @n: Int
  def initialize; @n = 0; end
end
def mk[A] -> Array[Foo | A] = [Foo.new]
def f(s: Summ) -> String = "summ"
def f(o: Object) -> String = "obj"
p f(Bx.new(mk))
w: Summ = Bx.new(mk)
"#,
    )
    .join("\n");
    assert!(
        out.contains("cannot assign Bx[Array[Foo | ?4]] to `w` of type Summ"),
        "{out}"
    );
}

/// #1358: a test narrows a tuple member as its `Array` and a procedure
/// member as a `Proc` (`World::runtime_reading`): a tuple or a procedure
/// a test lets into a branch is in it, so a method only the other member
/// has is refused there (on main the branch was typed as the other member
/// alone, and its method ran on an `Array` or a `Proc`), and no false
/// "never" warning is given.
#[test]
fn a_test_lets_a_tuple_or_a_procedure_into_its_branch() {
    for (src, expected) in [
        (
            r#"module Sz[T]
  abstract def one -> T
end
extension Array[T]
  include Sz[T]
  def one -> T = self[0]
end
class Us
  include Sz[Int]
  @n: Int
  def initialize(n: Int)
    @n = n
  end
  def one -> Int = 9
  def only -> Int = @n + 1
end
def g(v: [Int, Int] | Us) -> Int
  case v
  in Sz then v.only
  else v[0]
  end
end
p g([1, 2])
"#,
            "undefined method `only` for [Int, Int]",
        ),
        (
            r#"module Cl
  abstract def cl -> Int
end
extension Proc
  include Cl
  def cl -> Int = 3
end
class Us
  include Cl
  @n: Int
  def initialize(n: Int)
    @n = n
  end
  def cl -> Int = 9
  def only -> Int = @n + 1
end
def f(v: ((Int) -> Int) | Us) -> Int
  if v.is_a?(Cl)
    v.only
  else
    v.call(1)
  end
end
p f(Us.new(1))
p f(->(x: Int) { x + 1 })
"#,
            "undefined method `only` for (Int) -> Int",
        ),
    ] {
        let out = common::diagnostics(src).join("\n");
        assert!(out.contains(expected), "{expected}\n{out}");
    }
    let out = common::diagnostics(
        r#"module Sz[T]
  abstract def one -> T
end
extension Array[T]
  include Sz[T]
  def one -> T = self[0]
end
t: [Int, String] = [1, "a"]
case t
in Sz then p "sz"
else p "not"
end
a: Array[Int | String] = [1, "a"]
case a
in Sz then p "sz"
else p "not"
end
"#,
    )
    .join("\n");
    assert!(!out.contains("never"), "{out}");
}

/// #1370: exhaustiveness and an `else` branch read a class pattern's
/// member as the run time's test sees it (`World::runtime_reading`, as the
/// narrowing does): `in Array` covers a tuple member and `in Proc` a
/// procedure member, so the `else` branch holds only the other member.
/// And `when C[Int]` on a `C[String]` value is taken (the run time's
/// `===` tests the class only), the branch keeping the value's
/// `C[String]`: pinned (2026-12-02's note on #1370).
#[test]
fn a_class_pattern_covers_a_tuple_or_a_procedure_as_the_run_time_tests_it() {
    common::expect(
        r#"def tp2(x: [Int, String] | ((Int) -> Int)) -> Int
  case x
  in Array then x[0] + x[1].size
  else x.call(1)
  end
end
def tp6(x: [Int, String] | ((Int) -> Int)) -> Int
  case x
  in Proc then x.call(1)
  else x[0]
  end
end
def tp3(x: Array[Int] | ((Int) -> Int)) -> Int
  case x
  in Array then x[0]
  else x.call(1)
  end
end
def ex(x: [Int, String] | ((Int) -> Int)) -> Int
  case x
  in Array then x[0]
  in Proc then x.call(2)
  end
end
p tp2([1, "abc"]), tp2(->(x: Int) { x + 9 }), tp6([5, "a"]), tp6(->(x: Int) { x + 1 }), tp3([7]), ex([3, "a"]), ex(->(x: Int) { x * 10 })
class C[T]
  def initialize(@v: T); end
  def v -> T = @v
end
def k(x: C[String] | Int) -> String
  case x
  when C[Int] then "taken " + x.v.size.to_s
  else "not"
  end
end
p k(C.new("s"))
"#,
        "4\n10\n5\n2\n7\n3\n20\n\"taken 1\"\n",
    );
    // A pattern that does not cover a tuple member still does not.
    let out = common::diagnostics(
        "def h(x: [Int, String] | Int) -> Int\n  case x\n  in Hash then 1\n  in Int then 2\n  end\nend\n",
    )
    .join("\n");
    assert!(
        out.contains("`case` does not cover: [Int, String]"),
        "{out}"
    );
    // In the `when C[Int]` branch the value is still a `C[String]`.
    let out = common::diagnostics(
        "class C[T]\n  def initialize(@v: T); end\n  def v -> T = @v\nend\ndef k(x: C[String] | Int) -> Int\n  case x\n  when C[Int] then x.v + 1\n  else 0\n  end\nend\n",
    )
    .join("\n");
    assert!(out.contains("expects String but found Int"), "{out}");
}

#[test]
fn a_rescue_class_is_a_run_time_test() {
    // #533: a `rescue` class goes through the testability check as
    // `is_a?` does (docs/02 §7): the test sees the class, not its type
    // arguments, so `rescue MyErr[Int]` is an error (alone or beside
    // another class); a generic exception class is rescued through a
    // non-generic superclass (the fixture `rescue_generic_superclass.qz`).
    let out = common::diagnostics(
        r#"class MyErr[T <: Shareable] < StandardError
  @payload: T
  def initialize(@payload: T); super("e"); end
  def payload -> T = @payload
end
begin
  raise MyErr[String].new("s")
rescue MyErr[Int] => e
  p e.payload + 1
end
"#,
    )
    .join("\n");
    assert!(
        out.contains("8:8: error: `rescue` cannot check at run time that a value of type Exception is a MyErr[Int] (type arguments are not known then)"),
        "{out}"
    );
    let out = common::diagnostics(
        r#"class MyErr[T <: Shareable] < StandardError
  @payload: T
  def initialize(@payload: T); super("e"); end
  def payload -> T = @payload
end
begin
  raise MyErr[String].new("s")
rescue ArgumentError, MyErr[String] => e
  p e.message
end
"#,
    )
    .join("\n");
    assert!(
        out.contains(
            "`rescue` cannot check at run time that a value of type Exception is a MyErr[String]"
        ),
        "{out}"
    );
}

#[test]
fn a_modules_new_reaching_a_runtime_built_class_is_refused() {
    // #535: a module's class method calling `new` cannot build a class the
    // runtime builds (`World::built_by_runtime`: `Time` and the other
    // built-in values; `Array`, `Random` and the classes with a native
    // `self.new`), reached through an extension's conformance; every such
    // class is in quarz-types' generated test.
    for (src, class) in [
        (
            r#"module M
  def self.make -> Self = new
end
extension Time
  include M
end
def mk(t: Type[M]) -> M = t.make
x = mk(Time).as(Time)
puts "made"
p x.to_i
"#,
            "Time",
        ),
        (
            r#"module M
  def self.make -> Self = new
end
extension Array[T]
  include M
end
def mk(t: Type[M]) -> M = t.make
x = mk(Array[Int]).as(Array[Int])
p x.size
"#,
            "Array",
        ),
        (
            r#"module M
  def self.make -> Self = new
end
extension Random
  include M
end
def mk(t: Type[M]) -> M = t.make
x = mk(Random).as(Random)
p x.rand(10) < 10
"#,
            "Random",
        ),
    ] {
        let out = common::diagnostics(src).join("\n");
        assert!(
            out.contains(&format!(
                "4:1: error: `new` in `M.make` reaches `{class}`, whose values the runtime makes"
            )),
            "{out}"
        );
    }
    // (A subclass too: a user's `MyIO < IO`, through a module and written
    // `new`; std's `TCPSocket < IO` likewise, with `require`. A subclass
    // of `Random` is refused at its declaration, #1417.)
    for (src, want) in [
        (
            r#"module M
  def self.make -> Self = new
end
class MyIO < IO
  include M
end
def mk(t: Type[M]) -> M = t.make
x = mk(MyIO).as(MyIO)
puts "made"
x.puts "hi"
"#,
            "4:1: error: `new` in `M.make` reaches `MyIO`, whose values the runtime makes",
        ),
        (
            r#"class MyIO < IO
end
x = MyIO.new
puts "made"
x.puts "hi"
"#,
            "`MyIO` is not built with `new`",
        ),
    ] {
        let out = common::diagnostics(src).join("\n");
        assert!(out.contains(want), "{out}");
    }
}

/// A std class with a native `self.new` of its own cannot be inherited
/// from (#1620, decided (1)): its `new` made the superclass's object. A
/// subclass of `IO`, which has none, is declared as before.
#[test]
fn a_std_class_with_a_native_new_is_not_inherited_from() {
    let dir = std::env::temp_dir().join(format!("quarz-native-new-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let check = |name: &str, src: &str| {
        std::fs::write(dir.join(name), src).unwrap();
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
            .args(["check", name])
            .current_dir(&dir)
            .env("QUARZ_NO_CACHE", "1")
            .output()
            .unwrap();
        (
            out.status.success(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    };
    for (name, src, class) in [
        (
            "gcm.qz",
            "require \"crypto\"\nclass G2 < Crypto::AES::GCM\n  def extra -> Int = 7\nend\np 1\n",
            "Crypto::AES::GCM",
        ),
        (
            "server.qz",
            "require \"socket\"\nclass S2 < TCPServer\nend\np 1\n",
            "TCPServer",
        ),
    ] {
        let (ok, err) = check(name, src);
        assert!(!ok, "{err}");
        let want = format!("{name}:2:12: error: cannot inherit from the built-in class `{class}`");
        assert!(err.contains(&want), "{err}");
        assert_eq!(err.matches("error:").count(), 1, "{err}");
    }
    // Such a class has no subclass (`World::has_no_subclass`, #1631):
    // `Self` in it is the class itself, so a bound it meets is met; and
    // it is never equal to another class no subclass can be.
    let (ok, err) = check(
        "self.qz",
        "require \"socket\"\nmodule Ord\n  extension TCPServer\n    include Comparable[TCPServer]\n    def <=>(o: TCPServer) -> Int = 0\n    def r -> Range[Self]? = nil\n  end\nend\np 1\n",
    );
    assert!(ok && !err.contains("warning"), "{err}");
    let (ok, err) = check(
        "eq.qz",
        "require \"socket\"\ndef f(r: Random, s: TCPServer) -> Bool = r == s\ndef h(s: TCPServer, xs: Array[Random]) -> Bool = xs.include?(s)\np 1\n",
    );
    assert!(ok, "{err}");
    assert!(
        err.contains(
            "eq.qz:2:42: warning: `==` compares `Random` with `TCPServer`: they are never equal"
        ),
        "{err}"
    );
    assert!(
        err.contains("eq.qz:3:50: warning: `include?` compares `TCPServer` with the elements, of type `Random`: they are never equal, so it finds none"),
        "{err}"
    );
    let (ok, err) = check("io.qz", "require \"socket\"\nclass MyIO < IO\nend\np 1\n");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(ok, "{err}");
}

/// #1837 (replacing #1770's rule): a `Self` written in any method body
/// is the opaque one, whatever the signature, so `Range[Self]` in a body
/// is refused as in a signature (`Self` may be a variant), and a value of
/// the enum does not fill a local annotated `Self`; the enum's own name
/// does both.
#[test]
fn self_in_an_enum_body_is_the_opaque_self_whatever_the_signature() {
    let e = "enum E\n  variant A(n: Int)\n  variant B(s: String)\n  include Comparable[E]\n  def <=>(o: E) -> Int = 0\n";
    let errs = common::diagnostics(&format!(
        "{e}  def r(other: E) -> Int\n    s: E = other\n    x: Range[E]? = s..self\n    0\n  end\nend\np E::A.new(1).r(E::B.new(\"x\"))\n"
    ));
    assert!(errs.iter().all(|d| !d.contains("error")), "{errs:?}");
    for ret in ["Int", "Self"] {
        let errs = common::diagnostics(&format!(
            "{e}  def r(other: E) -> {ret}\n    s: Self = other\n    x: Range[Self]? = nil\n    {}\n  end\nend\np E::A.new(1).r(E::B.new(\"x\"))\n",
            if ret == "Int" { "0" } else { "self" }
        ));
        for want in [
            "test:7:15: error: cannot assign E to `s` of type Self",
            "test:8:8: error: type argument Self for `T` of `Range` must be Comparable[Self]",
        ] {
            assert!(
                errs.iter().any(|d| d.contains(want)),
                "{ret}: {want}\n{errs:?}"
            );
        }
    }
}

/// The refusal of a module's `new` reaching a class the runtime makes is
/// placed at the program's extension, not in the module's file (#549).
#[test]
fn a_modules_new_reaching_a_runtime_built_class_is_reported_at_the_extension() {
    let dir = std::env::temp_dir().join(format!("quarz-reach-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("m.qz"),
        "module M\n  def self.make -> Self = new\nend\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("app.qz"),
        "require_relative \"m\"\nextension Time\n  include M\nend\nclass MyIO < IO\n  include M\nend\n",
    )
    .unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .args(["check", "app.qz"])
        .current_dir(&dir)
        .env("QUARZ_NO_CACHE", "1")
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success());
    assert!(
        err.contains("app.qz:2:1: error: `new` in `M.make` reaches `Time`"),
        "{err}"
    );
    assert!(
        err.contains("app.qz:5:1: error: `new` in `M.make` reaches `MyIO`"),
        "{err}"
    );
    assert!(!err.contains("m.qz:"), "{err}");
}

#[test]
fn an_overload_of_another_parameter_type_is_no_implementation() {
    // The decision of 2026-11-14 on #536, (e1'): a method of the name that
    // takes the requirement's calls by arity only (`B#m(x: Int)` for
    // `M#m(x: String)`) is no witness of a class's own conformance; with no
    // other, the class must implement it. (Main took it by arity and
    // refused it as an override: "`m` takes Int for `x` but `M#m`, which it
    // overrides, is given String".)
    let out = common::diagnostics(
        "module M\n  abstract def m(x: String) -> String\nend\nclass B\n  def initialize; end\n  def m(x: Int) -> String = \"B\"\nend\nclass K < B\n  include M\n  def initialize; super; end\nend\n",
    )
    .join("\n");
    assert!(
        out.contains("8:1: error: `K` must implement `m` (abstract in `M`)"),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 1, "{out}");
}

#[test]
fn a_class_method_of_another_parameter_type_is_no_implementation() {
    // #749: the class side's twin. A class method of the name that takes
    // an abstract class method's calls by arity only is not what a call
    // through the module runs (`World::class_method_target`): the class
    // must implement it, said as such. (Main took it by arity, and the
    // witness net then refused the class through its internal error.)
    // An extension's own class method stays no implementation (rule A);
    // a top-level extension's module is one, below (#733).
    let head = "module M\n  abstract def self.make(x: Int) -> String\nend\n";
    let must = "error: `C1` must implement `self.make` (abstract in the included module `M`)";
    for (case, body) in [
        // Its own, of another parameter type.
        (
            "own",
            "class C1\n  include M\n  def self.make(x: String) -> String = \"c\"\nend\n",
        ),
        // Its own, of another arity.
        (
            "arity",
            "class C1\n  include M\n  def self.make(x: Int, y: Int) -> String = \"c\"\nend\n",
        ),
        // A superclass's.
        (
            "superclass",
            "class B\n  def self.make(x: String) -> String = \"b\"\nend\nclass C1 < B\n  include M\nend\n",
        ),
        // Through a module that includes `M`.
        (
            "module",
            "module K\n  include M\nend\nclass C1\n  include K\n  def self.make(x: String) -> String = \"c\"\nend\n",
        ),
        // A superclass's, declared below the includer: every class's
        // members are declared before the check runs, and the override
        // table (`World::overrides`) is asked of them then.
        (
            "superclass below",
            "class C1 < B\n  include M\nend\nclass B\n  def self.make(x: String) -> String = \"b\"\nend\n",
        ),
        // An extension's own class method is no implementation of a
        // requirement of the class's own side (rule A), as on main: a
        // top-level extension of the class, of a superclass, a scoped one
        // under `using`, and an extension of a module a top-level
        // extension includes.
        (
            "extension of the class",
            "class C1\n  include M\nend\nextension C1\n  def self.make(x: Int) -> String = \"e\"\nend\n",
        ),
        (
            "extension of a superclass",
            "class B\nend\nclass C1 < B\n  include M\nend\nextension B\n  def self.make(x: Int) -> String = \"e\"\nend\n",
        ),
        (
            "scoped extension",
            "class C1\n  include M\nend\nmodule X\n  extension C1\n    def self.make(x: Int) -> String = \"e\"\n  end\nend\nusing X\n",
        ),
        // Nor an extension's own class method of a module a top-level
        // extension includes.
        (
            "extension of an extension's module",
            "module N\nend\nclass C1\n  include M\nend\nextension C1\n  include N\nend\nextension N\n  def self.make(x: Int) -> String = \"n\"\nend\n",
        ),
        // Nor the module of an extension that is not on the class
        // object's dispatch (#681): a scoped one, or a top-level
        // conditional one, of the class or of a superclass. (`E` gives
        // `self.make(x: Int)`.)
        (
            "a scoped extension's module",
            "module E\n  def self.make(x: Int) -> String = \"e\"\nend\nclass C1\n  include M\nend\nmodule X\n  extension C1\n    include E\n  end\nend\nusing X\n",
        ),
        (
            "a conditional extension's module",
            "module E\n  def self.make(x: Int) -> String = \"e\"\nend\nclass C1[T]\n  include M\nend\nextension C1[T <: Int]\n  include E\nend\n",
        ),
        (
            "a superclass's scoped extension's module",
            "module E\n  def self.make(x: Int) -> String = \"e\"\nend\nclass B\nend\nclass C1 < B\n  include M\nend\nmodule X\n  extension B\n    include E\n  end\nend\nusing X\n",
        ),
        (
            "a superclass's conditional extension's module",
            "module E\n  def self.make(x: Int) -> String = \"e\"\nend\nclass B[T]\nend\nclass C1[T] < B[T]\n  include M\nend\nextension B[T <: Int]\n  include E\nend\n",
        ),
    ] {
        let out = common::diagnostics(&format!("{head}{body}")).join("\n");
        assert!(out.contains(must), "{case}: {out}");
        assert_eq!(out.matches("error:").count(), 1, "{case}: {out}");
    }
    // Fuzz 7303 (#760's review): `S` includes `R` through `O`; a top-level
    // extension of its superclass `B` includes `N`, which gives `label`,
    // and defines its own. Refused by rule A's order check, as its instance
    // mirror is (#733): the extension's own `label` on `B` comes before
    // `N`, the owner of what runs. (The mirror is refused by rule E too,
    // whose class side is #761's.)
    let out = common::diagnostics(
        "module R\n  abstract def self.label -> String\nend\nmodule O\n  include R\nend\nmodule N\n  include R\n  def self.label -> String = \"N\"\nend\nmodule E\n  def self.label -> String = \"E\"\nend\nclass B\nend\nclass K < B\nend\nclass S < K\n  include O\nend\nextension B\n  include E\n  include N\n  def self.label -> String = \"ext\"\nend\ndef via(t: Type[R]) -> String = t.label\nputs via(S)\n",
    )
    .join("\n");
    assert!(
        out.contains(
            "error: `S` has `R.label` from the module `R` it includes itself, so it is implemented in `S` (its own class methods, includes or superclasses), not by a top-level `extension B`'s class method"
        ),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 1, "{out}");
    // Rule A newly refuses programs main ran (#733, approved 2026-11-16):
    // fuzz 2340's minimal form. Main printed `O ext ext`: through
    // `Type[R]` the class's own side runs `O.label`, through `Type[N]` and
    // by the direct call the extension's own `label` runs. Its instance
    // mirror is refused by rule A.
    let out = common::diagnostics(
        "module R\n  abstract def self.label -> String\nend\nmodule O\n  include R\n  def self.label -> String = \"O\"\nend\nmodule N\n  def self.label -> String = \"N\"\nend\nclass S\n  include O\n  def initialize; end\nend\nextension S\n  include N\n  def self.label -> String = \"ext\"\nend\ndef via(t: Type[R]) -> String = t.label\ndef vn(t: Type[N]) -> String = t.label\nputs via(S) + \" \" + vn(S) + \" \" + S.label\n",
    )
    .join("\n");
    assert!(
        out.contains(
            "error: `S` has `R.label` from the module `R` it includes itself, so it is implemented in `S` (its own class methods, includes or superclasses), not by a top-level `extension S`'s class method"
        ),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 1, "{out}");
    // What a call through `M` runs implements it: a wider parameter, a
    // superclass's of the same signature, another module's, and a
    // top-level extension's module (the class object's dispatch has it,
    // #681; the instance side's own conformance counts it, #672; #733).
    let call = "def f(t: Type[M]) -> String = t.make(1)\nputs f(C1)\n";
    for body in [
        "class C1\n  include M\n  def self.make(x: Object) -> String = \"c\"\nend\n",
        "class B\n  def self.make(x: Int) -> String = \"b\"\nend\nclass C1 < B\n  include M\nend\n",
        "module N\n  def self.make(x: Int) -> String = \"n\"\nend\nclass C1\n  include M\n  include N\nend\n",
        // A superclass's, declared below the includer.
        "class C1 < B\n  include M\nend\nclass B\n  def self.make(x: Int) -> String = \"b\"\nend\n",
        "module E\n  def self.make(x: Int) -> String = \"e\"\nend\nclass C1\n  include M\nend\nextension C1\n  include E\nend\n",
    ] {
        let out = common::diagnostics(&format!("{head}{body}{call}")).join("\n");
        assert!(!out.contains("error:"), "{body}: {out}");
    }
}

#[test]
fn a_std_classs_own_include_is_not_checked_against_an_extension_of_object() {
    // #1533 (ア), decided 2026-12-08: std's and dependency cogs' classes
    // are out of (b)'s scope; their own includes are not checked again
    // against the program's extensions. `Int`'s `Comparable#between?`
    // stands over `Mq#between?`, which `extension Object` brings, as on
    // main (round two's q02).
    common::expect("module Mq\n  def between?(min: Int, max: Int) -> Bool = false\nend\nextension Object\n  include Mq\nend\ndef o(v: Object) -> Bool = v.between?(1, 9)\nputs o(5)\nputs o(\"s\")\nputs 5.between?(1, 9)\n", "true\nfalse\ntrue\n");
}

/// #1914 (decided 2026-12-18, option 2 narrowed): the application's
/// top-level unconditional extension of a standard-library class whose
/// include makes a module's method replace an inherited method with a
/// body there (#1533's rule, its (b-3) exception for `Object`'s kept) is
/// refused at the include, one error: the issue's program (mistyped too:
/// the one error), through a module the included one includes, a
/// replaced method of `Exception`'s own (`==`), a target above the
/// application's own subclass, a generic target's partial pair (#602), a
/// module an extension of a superclass brings, the same with a redundant
/// include of that module on the target, a partial pair against the
/// class's own method, the class side mistyped. Accepted as on main: a new name, `Object`'s
/// `===` with `override`, the class side over `Type#name` with `override`
/// (as #1533 has it for a program's class), a scoped extension, the
/// class's own method below the module (no pair). Run: fixture
/// `extension_elsewhere_1914.qz`; a cog's class: tests/cogs.rs
/// `an_extension_of_a_cogs_class_replaces_no_body_1914`.
#[test]
fn an_extension_of_a_class_declared_elsewhere_replaces_no_body_1914() {
    let refused = |cls: &str, by: &str, o: &str| {
        format!("`include M` makes `{by}` replace `{o}`, which has a body, in `{cls}`, a class of the standard library: an extension does not replace a method of a class declared elsewhere; rename it, or define a function taking the value")
    };
    for (src, at, want) in [
        ("module M; def message -> Int = 42; end\nextension ArgumentError; include M; end\ndef f(e: Exception) -> String = e.message\nputs f(ArgumentError.new(\"x\")).size\n", "2:34", refused("ArgumentError", "M#message", "Exception#message")),
        ("module M\n  def message -> String = \"M\"\nend\nextension StandardError\n  include M\nend\nclass MyErr < StandardError\nend\nputs MyErr.new(\"x\").message\n", "5:11", refused("StandardError", "M#message", "Exception#message")),
        ("module N\n  def full_message -> String = \"N\"\nend\nmodule M\n  include N\nend\nextension StandardError\n  include M\nend\n", "8:11", "`include M` makes `N#full_message` (through `M`) replace `Exception#full_message`, which has a body, in `StandardError`, a class of the standard library".to_string()),
        ("module M\n  override def ==(o: Object) -> Bool = true\nend\nextension StandardError\n  include M\nend\n", "5:11", refused("StandardError", "M#==", "Exception#==")),
        // (A generic target: #602's partial pair, as with the prelude's
        // precompiled state, tests/cogs.rs.)
        ("module M\n  def unwrap_or(d: Int) -> Int = d + 99\nend\nextension Result::Ok[T, E]\n  include M\nend\n", "5:11", "`include M` makes `M#unwrap_or(d: Int) -> Int` replace `Result#unwrap_or(default: T) -> T` only for some type arguments of `Result::Ok`".to_string()),
        // (Over a module an extension of a superclass brings: an inherited
        // body.)
        ("module M; def foo -> String = \"M\"; end\nextension StandardError; include M; end\nmodule K; def foo -> String = \"K\"; end\nextension Exception; include K; end\n", "2:34", refused("StandardError", "M#foo", "K#foo")),
        // (A scoped extension bringing the module too, before or after the
        // top-level one: it makes no pair, and does not hide this one.)
        ("module M\n  def message -> String = \"M\"\nend\nmodule Scope\n  extension StandardError\n    include M\n  end\nend\nextension ArgumentError\n  include M\nend\n", "10:11", refused("ArgumentError", "M#message", "Exception#message")),
        ("module M\n  def message -> String = \"M\"\nend\nextension ArgumentError\n  include M\nend\nmodule Scope\n  extension StandardError\n    include M\n  end\nend\n", "5:11", refused("ArgumentError", "M#message", "Exception#message")),
        // (#602's partial pair against the class's own method: the walk
        // skips no class whose own method is the other one, round three.)
        ("module M\n  def key?(key: Int) -> Bool = key == 99\nend\nextension Hash[K, V]\n  include M\nend\n", "5:11", "`include M` makes `Hash#key?(key: K) -> Bool` replace `M#key?(key: Int) -> Bool` only for some type arguments of `Hash`".to_string()),
        // (A redundant include of the replaced method's module on the
        // target does not make it less inherited: only the replacing
        // module's bringers decide, round three.)
        ("module K\n  def foo -> String = \"K\"\nend\nmodule M\n  def foo -> String = \"M\"\nend\nextension Exception\n  include K\nend\nextension StandardError\n  include K\nend\nextension StandardError\n  include M\nend\n", "14:11", refused("StandardError", "M#foo", "K#foo")),
        ("module K\n  def foo -> String = \"K\"\nend\nmodule M\n  def foo -> String = \"M\"\nend\nextension Exception\n  include K\nend\nextension StandardError\n  include K\n  include M\nend\n", "12:11", refused("StandardError", "M#foo", "K#foo")),
        // (The class side, mistyped: this error, not the conformance's
        // type check besides.)
        ("module K\n  def self.mk -> String = \"K\"\nend\nmodule M\n  def self.mk -> Object = 7\nend\nextension Exception\n  include K\nend\nextension ArgumentError\n  include K\n  include M\nend\n", "12:11", refused("ArgumentError", "M.mk", "K.mk")),
    ] {
        let out = common::diagnostics(src).join("\n");
        let want = format!("{at}: error: {want}");
        assert!(out.contains(&want), "{src}: {want}\n{out}");
        assert_eq!(out.matches("error:").count(), 1, "{src}\n{out}");
    }
    for src in [
        "module M\n  def shout -> String = \"S\"\nend\nextension StandardError\n  include M\nend\nputs ArgumentError.new(\"x\").shout\n",
        "module M\n  override def ===(o: Object) -> Bool = true\nend\nextension StandardError\n  include M\nend\nputs ArgumentError.new(\"a\") === 3\n",
        "module M\n  override def self.name -> String = \"M\"\nend\nextension StandardError\n  include M\nend\nputs ArgumentError.name\n",
        "module M\n  def message -> String = \"M\"\nend\nmodule Sc\n  extension StandardError\n    include M\n  end\nend\n",
        "module M\n  def message -> String = \"M\"\nend\nextension Exception\n  include M\nend\nputs ArgumentError.new(\"x\").message\n",
    ] {
        let out = common::diagnostics(src).join("\n");
        assert!(!out.contains("error:"), "{src}\n{out}");
    }
}

#[test]
fn the_class_sides_include_pairs_reach_a_superclasss_modules() {
    // #733's piece 4 (approved 2026-11-16): the class side's include pairs
    // take the instance side's candidate set, a superclass's modules
    // included. A subclass's own include would put its module's class
    // method over a superclass's include's (#733's reproducer: main
    // printed `X M M`, then `X X M`): that pair is #1533 (b)'s, refused at
    // the include, as on the instance side.
    let out = common::diagnostics("module M\n  def self.d -> String = \"M\"\nend\nmodule X\n  def self.d -> String = \"X\"\nend\nclass Num\n  include M\nend\nclass Sub2 < Num\n  include X\nend\ndef f(t: Type[M]) -> String = t.d\nputs Sub2.d + \" \" + f(Sub2) + \" \" + f(Num)\n").join("\n");
    assert!(
        out.contains("11:11: error: `include X` makes `X.d` replace `M.d`, which has a body"),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 1, "{out}");
    // With the class's own method the include is legal, and the pair
    // still forms through `Type[M]`.
    common::expect("module M\n  def self.d -> String = \"M\"\nend\nmodule X\n  def self.d -> String = \"X\"\nend\nclass Num\n  include M\nend\nclass Sub2 < Num\n  include X\n  override def self.d -> String = super\nend\ndef f(t: Type[M]) -> String = t.d\nputs Sub2.d + \" \" + f(Sub2) + \" \" + f(Num)\n", "X X M\n");
    // So a pair forms over a superclass's module's class method, checked
    // as an override: of another result, refused (fuzz 1473's minimal
    // form; main ran it and printed `N 1 N`), at the extension's module,
    // as its instance mirror is; and, as a top-level extension's include
    // over a superclass's module's method with a body, (b)'s (#1533).
    let out = common::diagnostics("module O\n  def self.label -> Int = 1\nend\nmodule N\n  def self.label -> String = \"N\"\nend\nclass B\n  include O\nend\nclass S < B\nend\nextension S\n  include N\nend\ndef vn(t: Type[N]) -> String = t.label\ndef vo(t: Type[O]) -> String = t.label.to_s\nputs vn(S) + \" \" + vo(S) + \" \" + S.label.to_s\n").join("\n");
    assert!(
        out.contains(
            "error: `label` returns String but `O.label`, which it overrides, returns Int"
        ),
        "{out}"
    );
    assert!(
        out.contains("13:11: error: `include N` makes `N.label` replace `O.label`"),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 2, "{out}");
    // And a superclass's module's class method now replaces an abstract
    // one that a subclass's extension's module brings: of another result,
    // refused (fuzz 1138's minimal form; main printed `ext 1 ext`).
    let out = common::diagnostics("module R\n  abstract def self.label -> String\nend\nmodule O\n  def self.label -> Int = 1\nend\nmodule N\n  include R\nend\nclass K\n  include O\nend\nclass S < K\nend\nextension S\n  include N\n  def self.label -> String = \"ext\"\nend\ndef via(t: Type[R]) -> String = t.label\ndef vo(t: Type[O]) -> String = t.label.to_s\nputs via(S) + \" \" + vo(S) + \" \" + S.label\n").join("\n");
    assert!(
        out.contains("error: `label` returns Int but `R.label`, which it overrides in `S`, which includes `O`, returns String"),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 1, "{out}");
}

#[test]
fn a_requirement_hidden_by_re_abstraction() {
    // #687's option 1 (the maintainer's decision of 2026-11-14): an
    // abstract class's `abstract def` hides what is above it in the
    // concrete class's dispatch by name, so a method there implements
    // nothing; one error per (class, requirement), at the class. (The
    // accepted forms are the fixture `abstract_requirement_further_up`.)
    let base = "class Base\n  def initialize; end\n  def m -> Int = 1\nend\n";
    let cells: [(&str, &str); 4] = [
        // A superclass's method.
        (
            "abstract class A < Base\n  abstract override def m -> Int\nend\nclass C < A\n  def initialize; super; end\nend\n",
            "`C` must implement `m` (abstract in `A`): `Base#m`, a superclass's, is hidden by the abstract declaration; define it in `C` or in a module it includes",
        ),
        // A module the abstract class includes itself.
        (
            "module N\n  def m -> Int = 2\nend\nabstract class A < Base\n  include N\n  abstract override def m -> Int\nend\nclass C < A\n  def initialize; super; end\nend\n",
            "`C` must implement `m` (abstract in `A`): the module `N`'s `m`, which comes after it, is hidden by the abstract declaration",
        ),
        // A top-level extension's module of the abstract class.
        (
            "module N\n  def m -> Int = 2\nend\nabstract class A < Base\n  abstract override def m -> Int\nend\nextension A\n  include N\nend\nclass C < A\n  def initialize; super; end\nend\n",
            "`C` must implement `m` (abstract in `A`): the module `N`'s `m`, which comes after it, is hidden by the abstract declaration",
        ),
        // A generic abstract class.
        (
            "class GB[T]\n  def initialize; end\n  def m -> Int = 1\nend\nabstract class GA[T] < GB[T]\n  abstract override def m -> Int\nend\nclass C < GA[String]\n  def initialize; super; end\nend\n",
            "`C` must implement `m` (abstract in `GA`): `GB#m`, a superclass's, is hidden by the abstract declaration",
        ),
    ];
    for (src, msg) in cells {
        let out = common::diagnostics(&format!("{base}{src}")).join("\n");
        assert!(out.contains(msg), "{out}");
        assert_eq!(out.matches("error:").count(), 1, "{out}");
    }
    // Two abstract levels: one error for each requirement.
    let out = common::diagnostics(&format!(
        "{base}abstract class A < Base\n  abstract override def m -> Int\nend\nabstract class A2 < A\n  abstract override def m -> Int\nend\nclass C < A2\n  def initialize; super; end\nend\n"
    ))
    .join("\n");
    assert!(out.contains("(abstract in `A`): `Base#m`"), "{out}");
    assert!(out.contains("(abstract in `A2`): `Base#m`"), "{out}");
    assert_eq!(out.matches("error:").count(), 2, "{out}");
}

#[test]
fn a_requirement_hidden_through_a_conditional_extension_1884() {
    // #1884: whether an abstract declaration hides the module method a
    // class's own include brings is judged in the order the runtime
    // dispatches by (`runtime_ancestors`), not the static lookup. With `M`
    // already above `AF` through `extension AG[T <: Int]; include M`, `C`'s
    // `include M` is a no-op at run time and `AF`'s abstract `k` is found
    // first (main accepted e9 and faulted: "abstract method `k` called on
    // C"): refused with the text of `M` reaching the superclass by its own
    // include (e6) or an unconditional extension (e7), which are
    // unchanged; e8 adds a sibling `D` without the include, refused as on
    // main; f2 (no include, `P`'s requirement) unchanged. The verdict is
    // dispatch's walk (`find_override_in`, #1890): a module the row
    // reaches first, in front of `AF`, implements `k` (the fixtures
    // `abstract_hides_conditional_module_*_1884`); the text names the
    // first method the row reaches after `AF`.
    let hidden = "`C` must implement `k` (abstract in `AF`): the module `M`'s `k`, which comes after it, is hidden by the abstract declaration; define it in `C` or in a module it includes";
    for (src, wants, count) in [
        (
            r##"module M
  def k -> Object = "M#k"
end
abstract class AG[T]
end
extension AG[T <: Int]
  include M
end
abstract class AF < AG[Int]
  def initialize; end
  abstract def k -> Object
end
class C < AF
  include M
  def initialize; end
end
def viaaf(x: AF) -> String = "#{x.k}"
puts viaaf(C.new)
"##,
            vec![hidden],
            1,
        ),
        (
            r##"module M
  def k -> Object = "M#k"
end
abstract class AG[T]
end
extension AG[T <: Int]
  include M
end
abstract class AF < AG[Int]
  def initialize; end
  abstract def k -> Object
end
class C < AF
  include M
  def initialize; end
end
class D < AF
  def initialize; end
end
def viaaf(x: AF) -> String = "#{x.k}"
puts viaaf(C.new)
"##,
            vec![hidden, "`D` must implement `k` (abstract in `AF`)"],
            2,
        ),
        (
            r##"module M
  def k -> Object = "M#k"
end
abstract class P
end
extension P
  include M
end
abstract class AF < P
  def initialize; end
  abstract def k -> Object
end
class C < AF
  include M
  def initialize; end
end
def viaaf(x: AF) -> String = "#{x.k}"
puts viaaf(C.new)
"##,
            vec![hidden],
            1,
        ),
        (
            r##"module M
  def k -> String = "M#k"
end
abstract class P
  abstract def k -> String
end
abstract class AG[T] < P
end
extension AG[T <: Int]
  include M
end
abstract class AF < AG[Int]
  def initialize; end
end
class C < AF
  def initialize; end
end
class G[T] < AG[T]
  def initialize; end
end
def viap(x: P) -> String = x.k
puts viap(C.new)
puts viap(G[Int].new)
"##,
            vec![
                "`C` must implement `k` (abstract in `P`)",
                "`G` must implement `k` (abstract in `P`)",
            ],
            2,
        ),
        // `M` reached through a module `C` includes (`M2`).
        (
            r##"module M
  def k -> Object = "M#k"
end
module M2
  include M
end
abstract class AG[T]
end
extension AG[T <: Int]
  include M
end
abstract class AF < AG[Int]
  def initialize; end
  abstract def k -> Object
end
class C < AF
  include M2
  def initialize; end
end
def viaaf(x: AF) -> String = "#{x.k}"
puts viaaf(C.new)
"##,
            vec![hidden],
            1,
        ),
        // The include on an abstract class between (`B < AF`).
        (
            r##"module M
  def k -> Object = "M#k"
end
abstract class AG[T]
end
extension AG[T <: Int]
  include M
end
abstract class AF < AG[Int]
  def initialize; end
  abstract def k -> Object
end
abstract class B < AF
  include M
end
class C < B
  def initialize; end
end
class C2 < B
  def initialize; end
  override def k -> Object = "C2#k"
end
def viaaf(x: AF) -> String = "#{x.k}"
puts viaaf(C.new), viaaf(C2.new)
"##,
            vec![hidden],
            1,
        ),
        // Both `X` and `M` above `AF`: the module the row reaches first is named.
        (
            r##"module M
  def k -> Object = "M#k"
end
module X
  def k -> Object = "X#k"
end
abstract class AG[T]
end
extension AG[T <: Int]
  include X
  include M
end
abstract class AF < AG[Int]
  def initialize; end
  abstract def k -> Object
end
class C < AF
  include M
  include X
  def initialize; end
end
def viaaf(x: AF) -> String = "#{x.k}"
puts viaaf(C.new), C.new.k
"##,
            vec![hidden],
            1,
        ),
    ] {
        let out = common::diagnostics(src).join("\n");
        for want in &wants {
            assert!(out.contains(want), "{src}\n{out}");
        }
        assert_eq!(out.matches("error:").count(), count, "{src}\n{out}");
    }
    let out = common::diagnostics(
        r##"module M
  def k -> Object = "M#k"
end
abstract class P
  include M
end
abstract class AF < P
  def initialize; end
  abstract def k -> Object
end
class C < AF
  include M
  def initialize; end
end
def viaaf(x: AF) -> String = "#{x.k}"
puts viaaf(C.new)
"##,
    )
    .join("\n");
    assert!(out.contains(hidden), "{out}");
    // A class #1838's check refuses for the include (b1), or one below
    // such a class (b4), or one whose extension includes the module again
    // (q9): that error alone, as on main, no "hidden" one beside it.
    let out = common::diagnostics(
        r##"module M
  def k -> Object = "M#k"
end
abstract class AG[T]
end
extension AG[T <: Int]
  include M
end
abstract class AF[T] < AG[T]
  def initialize; end
  abstract def k -> Object
end
class G[T] < AF[T]
  include M
  def initialize; end
end
def via(x: AF[String]) -> String = "#{x.k}"
def viai(x: AF[Int]) -> String = "#{x.k}"
puts via(G[String].new), viai(G[Int].new), G[Int].new.k, G[String].new.k
"##,
    )
    .join("\n");
    assert!(
        out.contains("`G` already conforms to `M` through its own `include`"),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 1, "{out}");
    let out = common::diagnostics(
        r##"module M
  def k -> Object = "M#k"
end
abstract class AG[T]
end
extension AG[T <: Int]
  include M
end

abstract class AF[T] < AG[T]
  def initialize; end
  abstract def k -> Object
end
abstract class B[T] < AF[T]
  include M
end
class G[T] < B[T]
  def initialize; end
end
def via(x: AF[String]) -> String = "#{x.k}"
def viai(x: AF[Int]) -> String = "#{x.k}"
puts via(G[String].new), viai(G[Int].new)
"##,
    )
    .join("\n");
    assert!(
        out.contains("`B` already conforms to `M` through its own `include`"),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 1, "{out}");
    let out = common::diagnostics(
        r##"module M
  def k -> Object = "M#k"
end
abstract class AG[T]
end

extension AG[T <: Int]
  include M
end
abstract class AF < AG[Int]
  def initialize; end
  abstract def k -> Object
end
module S
  class C < AF
    include M
    def initialize; end
  end
  extension C
    include M
  end
  def self.mk -> AF = C.new
end
def viaaf(x: AF) -> String = "#{x.k}"
puts viaaf(S.mk)
"##,
    )
    .join("\n");
    assert!(
        out.contains("`S::C` already includes `M` (through its own `include`)"),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 1, "{out}");
    // #1873 (#1881): with the run-time table built in the run-time view,
    // a scoped extension's include meeting the bound (e4s) and the same
    // classes inside a module (n2) are refused as e9 is.
    let out = common::diagnostics(
        r##"module Showy
  def show -> String = "showy"
end
module M
  def k -> Object = "M#k"
end
abstract class AG[T]
  abstract def mv -> T
end
extension AG[T <: Showy]
  include M
end
class Foo
  def initialize; end
end
module S
  extension Foo
    include Showy
  end
end
abstract class AF < AG[Foo]
  def initialize; end
  def mv -> Foo = Foo.new
  abstract def k -> Object
end
class C < AF
  include M
  def initialize; end
end
class E < C
  def initialize; end
  override def k -> Object = "E#k"
end
def viaaf(x: AF) -> String = "#{x.k}"
def viam(x: M) -> String = "#{x.k}"
puts viaaf(C.new), viam(C.new), viaaf(E.new), viam(E.new), C.new.k, E.new.k
"##,
    )
    .join("\n");
    assert!(out.contains("`C` must implement `k` (abstract in `AF`): the module `M`'s `k`, which comes after it, is hidden by the abstract declaration"), "{out}");
    assert_eq!(out.matches("error:").count(), 1, "{out}");
    let out = common::diagnostics(
        r##"module Showy
  def show -> String = "showy"
end
module M
  def k -> Object = "M#k"
end
abstract class AG[T]
end
extension AG[T <: Showy]
  include M
end
class Foo
  def initialize; end
end
module S
  extension Foo
    include Showy
  end
  abstract class AF < AG[Foo]
    def initialize; end
    abstract def k -> Object
  end
  class C < AF
    include M
    def initialize; end
  end
  def self.mk -> AF = C.new
  def self.go(x: AF) -> String = "#{x.k}"
end
puts S.go(S.mk)
"##,
    )
    .join("\n");
    assert!(out.contains("`S::C` must implement `k` (abstract in `S::AF`): the module `M`'s `k`, which comes after it, is hidden by the abstract declaration"), "{out}");
    assert_eq!(out.matches("error:").count(), 1, "{out}");
}

/// A concrete class implements every abstract class method an abstract
/// superclass leaves to it (#1898): implemented exactly when what a call
/// on the class object runs (`class_method_target`, the run time's own
/// answer) is a method, as on the instance side (#1890). Refused, with
/// the plain text (each faulted on main): nothing implements it; an
/// overload beside the requirement (#1892's rule); re-abstraction over a
/// superclass's class method (#687's); a scoped extension's module, which
/// the walk does not take. Refused by rule A, as on the instance side
/// (`taken_extension`): an extension's own class method, of the class
/// (faulted on main), of the class beside a class between's (one program,
/// two answers on main), or of the abstract class (ran on main).
/// Accepted: the class's own, a module it includes, a class in between,
/// and an unconditional extension's module the walk takes.
#[test]
fn an_abstract_class_method_is_required_of_a_concrete_subclass_1898() {
    for (src, want) in [
        (
            r##"abstract class A
  def initialize; end
  abstract def self.f(x: Int) -> String
end
class B < A
end
def via(t: Type[A]) -> String = t.f(1)
puts via(B)
"##,
            "`B` must implement `self.f` (abstract in `A`)",
        ),
        (
            r##"abstract class A
  def initialize; end
  abstract def self.f(x: Int) -> String
  def self.f(x: Object) -> String = "A.f(Object)"
end
class B < A
end
def via(t: Type[A]) -> String = t.f(1)
puts via(B)
"##,
            "`B` must implement `self.f` (abstract in `A`)",
        ),
        (
            r##"class Base
  def initialize; end
  def self.tag -> String = "Base.tag"
end
abstract class AF < Base
  override abstract def self.tag -> String
end
class C < AF
end
def via(t: Type[AF]) -> String = t.tag
puts via(C)
"##,
            "`C` must implement `self.tag` (abstract in `AF`)",
        ),
        (
            r##"abstract class AF
  def initialize; end
  abstract def self.tag -> String
end
class C < AF
end
extension C
  def self.tag -> String = "ext C.tag"
end
def via(t: Type[AF]) -> String = t.tag
puts via(C)
"##,
            "`C` has `AF.tag` from its superclass `AF`, so it is implemented in `C` (its own class methods, includes or superclasses), not by a top-level `extension C`'s class method",
        ),
        (
            r##"abstract class AF
  def initialize; end
  abstract def self.tag -> String
end
class C < AF
  def initialize; end
end
module M
  def self.tag -> String = "M.tag"
end
module S
  extension C
    include M
  end
end
using S
def via(t: Type[AF]) -> String = t.tag
puts via(C)
"##,
            "`C` must implement `self.tag` (abstract in `AF`)",
        ),
        (r##"abstract class A
  def initialize; end
  abstract def self.tag -> String
end
class Mid < A
  def self.tag -> String = "Mid.tag"
end
class C < Mid
end
extension C
  def self.tag -> String = "ext C.tag"
end
def via(t: Type[A]) -> String = t.tag
def g[T <: A](t: Type[T]) -> String = t.tag
puts C.tag, via(C), g(C)
"##, "`C` has `A.tag` from its superclass `A`, so it is implemented in `C` (its own class methods, includes or superclasses), not by a top-level `extension C`'s class method"),
        (r##"module M
  def self.f(x: Int) -> String = "M.f"
end
abstract class A
  def initialize; end
  abstract def self.f(x: Int) -> String
end
extension A
  def self.f(x: Int) -> String = "ext A.f"
end
class B < A
end
puts B.f(1)
"##, "`B` has `A.f` from its superclass `A`, so it is implemented in `B` (its own class methods, includes or superclasses), not by a top-level `extension A`'s class method"),
    ] {
        let out = common::diagnostics(src).join("\n");
        assert!(out.contains(want), "{src}\n{out}");
        assert_eq!(out.matches("error:").count(), 1, "{src}\n{out}");
    }
    for src in [
        r##"module M
  def self.tag -> String = "M.tag"
end
abstract class AF
  def initialize; end
  abstract def self.tag -> String
end
class C < AF
  def self.tag -> String = "C.tag"
end
class D < AF
  include M
end
abstract class Mid < AF
  def self.tag -> String = "Mid.tag"
end
class E < Mid
end
def via(t: Type[AF]) -> String = t.tag
puts via(C), via(D), via(E)
"##,
        r##"module M
  def self.tag -> String = "M.tag"
end
abstract class AF
  def initialize; end
  abstract def self.tag -> String
end
class C < AF
end
extension C
  include M
end
def via(t: Type[AF]) -> String = t.tag
puts via(C)
"##,
    ] {
        let out = common::diagnostics(src).join("\n");
        assert!(!out.contains("error:"), "{src}\n{out}");
    }
}

/// A class-side requirement with another overload of the name standing
/// that takes its place says so, as the instance side does
/// (`passed_over_text`, #1892; the test is `World::takes_place_of`, the
/// instance side's): what to write to implement it. One of the name that
/// does not take its place is not named, as on the instance side.
#[test]
fn a_class_side_requirement_names_the_overload_standing_there() {
    let head = "`B` must implement `self.f` (abstract in `A`)";
    for (other, want) in [
        // (Another parameter type: not named, as `f(x: String)` on the
        // instance side.)
        ("def self.f(x: String) -> Int = 1", head.to_string()),
        ("def self.f(x: Int, y: Int) -> Int = 1", head.to_string()),
        // (Generic: its own type parameter stands for the requirement's,
        // as on the instance side.)
        (
            "def self.f[U](x: U, y: Int = 0) -> U = x",
            format!("{head}: `A.f(x: U, y: Int = ...)` is another overload, not an override of `self.f(x: T)`; write `override def self.f(x: T)`"),
        ),
        (
            "def self.f(x: Int, *, y: Int = 2) -> Int = 1",
            format!("{head}: `A.f(x: Int, *, y: Int = ...)` is another overload, not an override of `self.f(x: Int)`; write `override def self.f(x: Int)`"),
        ),
    ] {
        let abs = if other.contains("[U]") { "f[T](x: T) -> T" } else { "f(x: Int) -> Int" };
        let src = format!("abstract class A\n  abstract def self.{abs}\n  {other}\nend\nclass B < A\nend\nputs B.f(1)\n");
        let out = common::diagnostics(&src).join("\n");
        let line = out.lines().find(|l| l.contains("must implement")).unwrap_or("");
        assert!(line.ends_with(&want), "{src}\n{out}");
        assert_eq!(out.matches("error:").count(), 1, "{src}\n{out}");
    }
    // The class's own method of another type (k3: not named; one that
    // takes the requirement's place implements it, what a call on the
    // class object runs); one with the requirement's signature above it, hidden by the re-abstraction, not an overload (k1), also
    // with its keywords in another order (#1632's equality); one of
    // another signature above it, not named (k2); two abstract overloads
    // of one name, one error, the one with a method standing in its place
    // named whatever the declarations' order.
    let base = |m: &str, abs: &str, own: &str| {
        format!("class Base\n  def initialize; end\n  {m}\nend\nabstract class A < Base\n  abstract override def self.{abs}\nend\nclass C < A\n  {own}\nend\n")
    };
    let hidden = "`C` must implement `self.f` (abstract in `A`): `Base.f`, a superclass's, is hidden by the abstract declaration; define it in `C` or in a module it includes";
    let cases = [
        (base("def self.f(x: String) -> String = x\n  def self.f(x: Int) -> String = \"b\"", "f(x: Int) -> String", "def self.g -> Int = 1"), hidden),
        (base("def self.f(*, a: Int, b: Int) -> Int = a", "f(*, b: Int, a: Int) -> Int", "def self.g -> Int = 1"), hidden),
        ("abstract class A\n  abstract def self.f(x: Int) -> String\nend\nclass C < A\n  def self.f(x: String) -> String = x\nend\n".to_string(), "`C` must implement `self.f` (abstract in `A`)"),
        ("abstract class A\n  abstract def self.f(x: Int) -> String\n  abstract def self.f(x: String) -> String\nend\nclass C < A\nend\n".to_string(), "`C` must implement `self.f` (abstract in `A`)"),
        ("class Base\n  def initialize; end\n  def self.f(x: String) -> String = x\nend\nabstract class A < Base\n  abstract def self.f(x: Int) -> String\nend\nclass C < A\nend\n".to_string(), "`C` must implement `self.f` (abstract in `A`)"),
        ("abstract class A\n  abstract def self.f(x: String) -> String\n  abstract def self.f(x: Int) -> String\n  def self.f(x: Int, y: Int = 0) -> String = \"a\"\nend\nclass C < A\nend\n".to_string(), "`C` must implement `self.f` (abstract in `A`): `A.f(x: Int, y: Int = ...)` is another overload, not an override of `self.f(x: Int)`; write `override def self.f(x: Int)`"),
        ("abstract class A\n  abstract def self.f(x: Int) -> String\n  abstract def self.f(x: String) -> String\n  def self.f(x: Int, y: Int = 0) -> String = \"a\"\nend\nclass C < A\nend\n".to_string(), "`C` must implement `self.f` (abstract in `A`): `A.f(x: Int, y: Int = ...)` is another overload, not an override of `self.f(x: Int)`; write `override def self.f(x: Int)`"),
        // (Both named, an overload and a hidden method: the overload, in
        // either order.)
        (base("def self.f(x: String) -> String = x", "f(x: String) -> String\n  abstract def self.f(x: Int) -> String\n  def self.f(x: Int, y: Int = 0) -> String = \"a\"", "def self.g -> Int = 1"), "`C` must implement `self.f` (abstract in `A`): `A.f(x: Int, y: Int = ...)` is another overload, not an override of `self.f(x: Int)`; write `override def self.f(x: Int)`"),
    ];
    for (src, want) in cases {
        let out = common::diagnostics(&src).join("\n");
        let line = out
            .lines()
            .find(|l| l.contains("must implement"))
            .unwrap_or("");
        assert!(line.ends_with(want), "{src}\n{out}");
        assert_eq!(out.matches("error:").count(), 1, "{src}\n{out}");
    }
}

/// #1890, #1892: an abstract class's requirement is implemented exactly
/// when dispatch's walk (`find_override_in`) finds a method for it, the
/// one the run time calls. A module in front that a class's own include
/// brings while a conditional extension below `AF` (its target `AG`)
/// already gives the class the module, so the include is a no-op at run
/// time (#1890; main faulted: "abstract method `k` called on C"), with a
/// call through `AF` and without one (d7); an overload taking the calls
/// by type (#1892; main faulted alike). The texts name what the reader
/// can act on: the extension, or the override to write.

#[test]
fn a_requirement_is_implemented_by_what_dispatch_runs_1890() {
    let module_text = "`C` must implement `k` (abstract in `AF`): `M#k` does not take its place, since `C` is a `M` through a top-level `extension AG`, whose `include` takes no part in dynamic dispatch; define `k` in `C`";
    let below = r##"module M
  def k -> Object = "M#k"
end
abstract class AF
  def initialize; end
  abstract def k -> Object
end
abstract class AG[T <: Int] < AF
end
extension AG[T <: Int]
  include M
end
class C < AG[Int]
  include M
  def initialize; end
end
"##;
    for tail in [
        "def viaaf(x: AF) -> String = \"#{x.k}\"\nputs viaaf(C.new)\n",
        "puts C.new.k\n",
    ] {
        let src = format!("{below}{tail}");
        let out = common::diagnostics(&src).join("\n");
        assert!(out.contains(module_text), "{src}\n{out}");
        assert_eq!(out.matches("error:").count(), 1, "{src}\n{out}");
    }
    let src = r##"class Base9
  def f(x: Int) -> String = "Base9:#{x}"
end
abstract class A9 < Base9
  abstract override def f(x: Int) -> String
  def f(x: String) -> String = "A9:" + x
  override def f(x: Object) -> String = "A9obj"
end
class C9 < A9
  def initialize; end
end
a9: A9 = C9.new
puts a9.f(1)
"##;
    let out = common::diagnostics(src).join("\n");
    assert!(
        out.contains("`C9` must implement `f` (abstract in `A9`): `A9#f(x: Object)` is another overload, not an override of `f(x: Int)`; write `override def f(x: Int)`"),
        "{src}\n{out}"
    );
    assert_eq!(out.matches("error:").count(), 1, "{src}\n{out}");
    // An overload with a keyword beside the requirement: the same, its
    // parameters shown (main ran it, `A#f kw`).
    let src = r##"abstract class A
  def initialize; end
  abstract def f(x: Int) -> String
  def f(x: Int, *, y: Int = 0) -> String = "A#f kw"
end
class C < A
end
puts C.new.f(1, y: 2)
"##;
    let out = common::diagnostics(src).join("\n");
    assert!(
        out.contains("`C` must implement `f` (abstract in `A`): `A#f(x: Int, *, y: Int = ...)` is another overload, not an override of `f(x: Int)`; write `override def f(x: Int)`"),
        "{src}\n{out}"
    );
    assert_eq!(out.matches("error:").count(), 1, "{src}\n{out}");
    // The hidden method named is one of the requirement's signature (main's
    // `Base#k`), not `N#k(String)`, which implements nothing.
    let src = r##"module N
  def k(x: String) -> String = "N#k(String)"
end
class Base
  def initialize; end
  def k -> String = "Base#k"
end
abstract class AF < Base
  include N
  override abstract def k -> String
end
class C < AF
end
def via(a: AF) -> String = a.k
puts via(C.new)
"##;
    let out = common::diagnostics(src).join("\n");
    assert!(
        out.contains("`C` must implement `k` (abstract in `AF`): `Base#k`, a superclass's, is hidden by the abstract declaration"),
        "{src}\n{out}"
    );
    assert_eq!(out.matches("error:").count(), 1, "{src}\n{out}");
    // A walk answering by an always-active extension's method (the
    // prelude's `extension Enumerable[T <: Int]`'s `sum`), whether or not
    // its bound holds for the class: rule A's refusal, as on main. (#1874's
    // rule makes that extension no candidate for `Enumerable[String]`,
    // which then gets a plain "must implement".)
    for (elem, value) in [("Int", "1"), ("String", "\"a\"")] {
        let src = format!(
            "abstract class AF\n  def initialize; end\n  abstract def sum -> Int\nend\nclass C < AF\n  include Enumerable[{elem}]\n  def each(&: ({elem}) -> Void) -> Void\n    yield {value}\n  end\nend\ndef via(x: AF) -> Int = x.sum\nputs via(C.new)\n"
        );
        let out = common::diagnostics(&src).join("\n");
        assert!(
            out.contains("`C` has `AF#sum` from its superclass `AF`, so it is implemented in `C` (its own methods, includes or superclasses), not by a top-level `extension Enumerable`'s method"),
            "{src}\n{out}"
        );
        assert_eq!(out.matches("error:").count(), 1, "{src}\n{out}");
    }
}

#[test]
fn an_include_pair_is_checked_in_each_classs_frame() {
    // #688 (the user's decision of 2026-11-14): the frame check of an
    // include pair is made for each class, never stood for by another
    // class's. `G#m -> T` over `M#m -> Int` passes in `A < G[Int]`'s frame
    // and fails in `B < G[String]`'s, whichever is declared first.
    for src in [
        r##"module M
  abstract def m -> Int
  def mm -> String = "#{m + 1}!"
end
class G[T]
  @v: T
  def initialize(@v: T); end
  def m -> T = @v
end
class A < G[Int]
  def initialize; super(1); end
end
class B < G[String]
  def initialize; super("s"); end
end
extension B
  include M
  def m -> Int = 100
end
extension A
  include M
end
def via(v: M) -> String = v.mm
puts via(B.new), via(A.new)
"##,
        r##"module M
  abstract def m -> Int
  def mm -> String = "#{m + 1}!"
end
class G[T]
  @v: T
  def initialize(@v: T); end
  def m -> T = @v
end
class A < G[Int]
  def initialize; super(1); end
end
extension A
  include M
end
class B < G[String]
  def initialize; super("s"); end
end
extension B
  include M
  def m -> Int = 100
end
def via(v: M) -> String = v.mm
puts via(B.new), via(A.new)
"##,
    ] {
        let out = common::diagnostics(src).join("\n");
        assert!(
            out.contains("8:3: error: `m` returns String but `M#m`, which it overrides in `B`, which includes `M`, returns Int"),
            "{out}"
        );
        assert_eq!(out.matches("error:").count(), 1, "{out}");
    }
    // (The classes' own includes: the implementation each class's own
    // conformance takes, `G#m`, checked in B's frame too.)
    let out = common::diagnostics(
        r##"module M
  abstract def m -> Int
  def mm -> String = "#{m + 1}!"
end
class G[T]
  @v: T
  def initialize(@v: T); end
  def m -> T = @v
end
class A < G[Int]
  include M
  def initialize; super(1); end
end
class B < G[String]
  include M
  def initialize; super("s"); end
end
def via(v: M) -> String = v.mm
puts via(A.new), via(B.new)
"##,
    )
    .join("\n");
    assert!(
        out.contains("8:3: error: `m` returns String but `M#m`, which it overrides, returns Int"),
        "{out}"
    );
}

/// #602: a pair no type argument makes hold is no error: a parameter's
/// class that is not the other's (`Array[U]` for an `Int`) or a block of
/// another count of parameters (one for two, as `Hash#select`'s
/// `(K, V) -> Object` over `Enumerable[[K, V]]#select`'s
/// `([K, V]) -> Object` in the prelude): no argument changes a class or a
/// count, so neither the exact rule nor its approximation refuses it.
#[test]
fn a_pair_no_type_argument_makes_hold_is_not_refused() {
    let out = common::diagnostics(
        r##"class EA
  def m(x: Int) -> String = "base"
  def each_of(&b: (Int, Int) -> Void) -> String = "base"
end
module G[U]
  def m(x: Array[U]) -> String = "module"
  def each_of(&b: (U) -> Void) -> String = "module"
end
class Box[T] < EA
  include G[T]
end
"##,
    )
    .join("\n");
    assert!(!out.contains("error:"), "{out}");
    // The prelude itself, which this holds of, checks (`Hash`).
    let out = common::diagnostics("p({1 => 2}.select { |k, v| v > 1 })\n").join("\n");
    assert!(!out.contains("error:"), "{out}");
}

/// #602 (the maintainer's decision of 2026-11-20, and of 2026-11-21 for
/// a conditional extension's include): an include, the class's own or an
/// extension's, whose method would replace another (or be replaced) only
/// for some of the type arguments the class and the extension's bound
/// admit is an error at that include; a class value carries none at run
/// time, so the override table pairs for every instantiation or for none.
/// The error names both methods and, when found, an instantiation of each
/// kind; one that may hold for every argument the extension's bound admits
/// says so; one no argument is found for says the check does not decide.
#[test]
fn an_include_replacing_only_for_some_type_arguments_is_refused() {
    for (src, want) in [
        (
            r##"class EA
  def initialize; end
  def m(x: Int) -> String = "base"
  def call_m -> String = m(1)
end
module G[U]
  def m(x: U) -> String = "module"
end
class Box[T] < EA
  include G[T]
  def initialize; end
end
b = Box[Int].new
puts b.m(1)
puts b.call_m
"##,
            "10:11: error: `include G[T]` makes `G#m(x: U) -> String` replace `EA#m(x: Int) -> String` only for some type arguments of `Box`: for `Box[Int]` it replaces it, for `Box[Nil]` it does not. A method replaces another for every type argument or for none (a class value carries none at run time): give one of them another name, or parameters that do not depend on `T`",
        ),
        (
            r##"module G[U]
  def m(x: U) -> String = "module"
end
class Box[T]
  def initialize; end
  def m(x: Int) -> String = "box"
end
extension Box[T <: Int]
  include G[T]
end
def via(g: G[Int]) -> String = g.m(1)
b = Box[Int].new
puts b.m(1)
puts via(b)
"##,
            "9:11: error: under `extension Box[T <: Int]`, `Box#m(x: Int) -> String` replaces `G#m(x: U) -> String` for the type arguments the extension's bound admits (for `Box[Int]`, for one), a pair of methods the override table cannot make: give one of them another name, or parameters that do not depend on `T`",
        ),
        (
            r##"module G[U]
  def m(x: U) -> String = "module"
end
class Box[T]
  def initialize; end
  def m(x: Int) -> Int = 7
end
extension Box[T <: Int]
  include G[T]
end
"##,
            "9:11: error: under `extension Box[T <: Int]`, `Box#m(x: Int) -> Int` replaces `G#m(x: U) -> String` for the type arguments the extension's bound admits (for `Box[Int]`, for one), a pair of methods the override table cannot make: give one of them another name, or parameters that do not depend on `T`",
        ),
        (
            r##"module Num
end
extension Int
  include Num
end
extension Float
  include Num
end
module G[U]
  def m(x: U) -> String = "module"
end
class Box[T]
  def initialize; end
  def m(x: Int) -> String = "box"
end
extension Box[T <: Num]
  include G[T]
end
"##,
            "17:11: error: `extension Box[T <: Num]`'s `include G[T]` makes `Box#m(x: Int) -> String` replace `G#m(x: U) -> String` only for some type arguments of `Box`: for `Box[Int]` it replaces it, for `Box[Float]` it does not. A method replaces another for every type argument or for none (a class value carries none at run time): give one of them another name, or parameters that do not depend on `T`",
        ),
        (
            r##"class EA
  def m(*, k: Int) -> String = "base"
end
module G[U]
  def m(*, k: U) -> String = "module"
end
class Box[T] < EA
  include G[T]
end
"##,
            "8:11: error: `include G[T]` makes `G#m(k: U) -> String` replace `EA#m(k: Int) -> String` only for some type arguments of `Box`: for `Box[Int]` it replaces it, for `Box[Nil]` it does not. A method replaces another for every type argument or for none (a class value carries none at run time): give one of them another name, or parameters that do not depend on `T`",
        ),
        (
            r##"class EA
  def m(&b: (Int) -> Void) -> String = "base"
end
module G[U]
  def m(&b: (U) -> Void) -> String = "module"
end
class Box[T] < EA
  include G[T]
end
"##,
            "8:11: error: `include G[T]` makes `G#m(&b: (U) -> Void) -> String` replace `EA#m(&b: (Int) -> Void) -> String` only for some type arguments of `Box`: for `Box[Int]` it replaces it, for `Box[Object]` it does not. A method replaces another for every type argument or for none (a class value carries none at run time): give one of them another name, or parameters that do not depend on `T`",
        ),
        (
            r##"class EA
  def m(x: Array[Int]) -> String = "base"
end
module G[U]
  def m(x: Array[U]) -> String = "module"
end
class Box[T] < EA
  include G[T]
end
"##,
            "8:11: error: `include G[T]` makes `G#m(x: Array[U]) -> String` replace `EA#m(x: Array[Int]) -> String` only for some type arguments of `Box`: for `Box[Int]` it replaces it, for `Box[Nil]` it does not. A method replaces another for every type argument or for none (a class value carries none at run time): give one of them another name, or parameters that do not depend on `T`",
        ),
        (
            r##"class EA
  def m(x: Int, y: String) -> String = "base"
end
module G[U]
  def m(x: U, y: U) -> String = "module"
end
class Box[T] < EA
  include G[T]
end
"##,
            "8:11: error: `include G[T]` makes `G#m(x: U, y: U) -> String` replace `EA#m(x: Int, y: String) -> String` for some type arguments of `Box` but perhaps not for all (their parameters' types depend on `T` in a way this check does not decide). A method replaces another for every type argument or for none (a class value carries none at run time): give one of them another name, or parameters that do not depend on `T`",
        ),
        (
            r##"class EA
  def self.k(x: Int) -> String = "base"
end
module G[U]
  def self.k(x: U) -> String = "module"
end
class Box[T] < EA
  include G[T]
end
"##,
            "8:11: error: `include G[T]` makes `G.k(x: U) -> String` replace `EA.k(x: Int) -> String` only for some type arguments of `Box`: for `Box[Int]` it replaces it, for `Box[Nil]` it does not. A method replaces another for every type argument or for none (a class value carries none at run time): give one of them another name, or parameters that do not depend on `T`",
        ),
        // A parameter bound from above (`T <: Animal` from `G#m(x: T)` under
        // `Box#m(x: Animal)`) whose solution `Animal` the bound refuses: a
        // smaller admitted argument, the bound `Dog`, makes it hold.
        (
            r##"class Animal
  def initialize; end
end
class Dog < Animal
  def initialize; end
end
module G[U]
  def m(x: U) -> String = "module"
end
class Box[T]
  def initialize; end
  def m(x: Animal) -> String = "box"
end
extension Box[T <: Dog]
  include G[T]
end
def via(g: G[Dog]) -> String = g.m(Dog.new)
b = Box[Dog].new
puts b.m(Dog.new)
puts via(b)
"##,
            "15:11: error: under `extension Box[T <: Dog]`, `Box#m(x: Animal) -> String` replaces `G#m(x: U) -> String` for the type arguments the extension's bound admits (for `Box[Dog]`, for one), a pair of methods the override table cannot make: give one of them another name, or parameters that do not depend on `T`",
        ),
        // From above, with a bound that shares nothing with the type (`T <:
        // String` and `T <: Int`): no argument is found, and the pair is
        // refused all the same (the approximation, toward refusing, #556).
        (
            r##"module G[U]
  def m(x: U) -> String = "module"
end
class Box[T]
  def initialize; end
  def m(x: Int) -> String = "box"
end
extension Box[T <: String]
  include G[T]
end
"##,
            "9:11: error: `extension Box[T <: String]`'s `include G[T]` makes `Box#m(x: Int) -> String` replace `G#m(x: U) -> String` for some type arguments of `Box` but perhaps not for all (their parameters' types depend on `T` in a way this check does not decide). A method replaces another for every type argument or for none (a class value carries none at run time): give one of them another name, or parameters that do not depend on `T`",
        ),
        // A `**` parameter, the one position that depends on `T`.
        (
            r##"class EA
  def m(**opts: Int) -> String = "base"
end
module G[U]
  def m(**opts: U) -> String = "module"
end
class Box[T] < EA
  include G[T]
end
"##,
            "8:11: error: `include G[T]` makes `G#m(**opts: U) -> String` replace `EA#m(**opts: Int) -> String` only for some type arguments of `Box`: for `Box[Int]` it replaces it, for `Box[Nil]` it does not. A method replaces another for every type argument or for none (a class value carries none at run time): give one of them another name, or parameters that do not depend on `T`",
        ),
        // The class's own method against one a superclass brings, through a
        // module it includes or its own: no include of the class makes the
        // pair, so the error is at the method (#990).
        (
            r##"module G[U]
  def m(x: U) -> String = "module"
end
class Base[T]
  include G[T]
  def initialize; end
end
class Sub[T] < Base[T]
  def initialize; end
  def m(x: Int) -> String = "sub"
end
def via(g: G[Int]) -> String = g.m(1)
s = Sub[Int].new
puts s.m(1)
puts via(s)
"##,
            "10:3: error: `Sub#m(x: Int) -> String` replaces `G#m(x: U) -> String`, which `Sub` inherits, only for some type arguments of `Sub`: for `Sub[Int]` it replaces it, for `Sub[Object]` it does not. A method replaces another for every type argument or for none (a class value carries none at run time): give one of them another name, or parameters that do not depend on `T`",
        ),
        (
            r##"class Base[T]
  def initialize; end
  def m(x: T) -> String = "base"
  def call_m(x: T) -> String = m(x)
end
class Sub[T] < Base[T]
  def initialize; end
  def m(x: Int) -> String = "sub"
end
s = Sub[Int].new
puts s.m(1)
puts s.call_m(1)
b: Base[Int] = s
puts b.m(1)
"##,
            "8:3: error: `Sub#m(x: Int) -> String` replaces `Base#m(x: T) -> String`, which `Sub` inherits, only for some type arguments of `Sub`: for `Sub[Int]` it replaces it, for `Sub[Object]` it does not. A method replaces another for every type argument or for none (a class value carries none at run time): give one of them another name, or parameters that do not depend on `T`",
        ),
        // On the class side: a class method over a superclass's.
        (
            r##"class Base[T]
  def self.m(x: T) -> String = "base"
  def self.call_m(x: T) -> String = m(x)
end
class Sub[T] < Base[T]
  def self.m(x: Int) -> String = "sub"
end
puts Sub[Int].m(1)
puts Sub[Int].call_m(1)
"##,
            "6:3: error: `Sub.m(x: Int) -> String` replaces `Base.m(x: T) -> String`, which `Sub` inherits, only for some type arguments of `Sub`: for `Sub[Int]` it replaces it, for `Sub[Object]` it does not. A method replaces another for every type argument or for none (a class value carries none at run time): give one of them another name, or parameters that do not depend on `T`",
        ),
        // ... and over the class method of a module the superclass includes.
        (
            r##"module G[U]
  def self.m(x: U) -> String = "module"
end
class Base[T]
  include G[T]
end
class Sub[T] < Base[T]
  def self.m(x: Int) -> String = "sub"
end
puts Sub[Int].m(1)
"##,
            "8:3: error: `Sub.m(x: Int) -> String` replaces `G.m(x: U) -> String`, which `Sub` inherits, only for some type arguments of `Sub`: for `Sub[Int]` it replaces it, for `Sub[Object]` it does not. A method replaces another for every type argument or for none (a class value carries none at run time): give one of them another name, or parameters that do not depend on `T`",
        ),
        // Through a superclass's conditional extension: at the method, which is
        // what the class can change, the bound assumed (`Float` admitted).
        (
            r##"module Num
end
extension Int
  include Num
end
extension Float
  include Num
end
module G[U]
  def m(x: U) -> String = "module"
end
class Base[T]
  def initialize; end
end
extension Base[T <: Num]
  include G[T]
end
class Sub[T] < Base[T]
  def initialize; end
  def m(x: Int) -> String = "sub"
end
"##,
            "20:3: error: `Sub#m(x: Int) -> String` replaces `G#m(x: U) -> String`, which `Sub` inherits through `extension Base[T <: Num]`'s `include G[T]`, only for some type arguments of `Sub`: for `Sub[Int]` it replaces it, for `Sub[Float]` it does not. A method replaces another for every type argument or for none (a class value carries none at run time): give one of them another name, or parameters that do not depend on `T`",
        ),
    ] {
        let out = common::diagnostics(src).join("\n");
        assert!(out.contains(want), "{out}");
        assert_eq!(out.matches("error:").count(), 1, "{out}");
    }
    // Accepted, as before: an argument the class's bound refuses (`T <:
    // String` against `Int`); a pair that holds for every argument, an
    // override; parameters of other kinds (no argument changes a kind); a
    // subclass's `initialize`, which overrides nothing (a constructor's
    // chain: `new` and `super` run the class's own).
    for src in [
        r##"class AppError < StandardError
  def initialize(message: String); super(message); end
end
class MyErr[T <: Shareable] < AppError
  @payload: T
  def initialize(@payload: T); super("payload"); end
end
"##,
        r##"class EA
  def m(x: Int) -> String = "base"
end
module G[U]
  def m(*xs: U) -> String = "module"
end
class Box[T] < EA
  include G[T]
end
"##,
        r##"class EA
  def m(x: Int) -> String = "base"
end
module G[U]
  def m(x: U) -> String = "module"
end
class Box[T <: String] < EA
  include G[T]
end
"##,
        // (Over an abstract method: over one with a body, the include is
        // refused, #1533.)
        r##"abstract class EA
  abstract def m(x: Int) -> String
end
module G[U]
  def m(x: Object) -> String = "module"
end
class Box[T] < EA
  include G[T]
end
puts Box[Int].new.m(1)
"##,
    ] {
        let out = common::diagnostics(src).join("\n");
        assert!(!out.contains("error:"), "{out}");
    }
}

#[test]
fn the_class_relative_override_pairs_are_checked() {
    // #536 step 1: a later-included module's method over an earlier one's,
    // a superclass's method implementing an included module's abstract
    // one, and the class-side pair, all from the one override table, are
    // checked as overrides (result type), once each.
    for (src, want) in [
        (r#"module M1
  def m -> String = "a"
end
module M2
  def m -> Int = 1
end
class C
  include M1
  include M2
  def initialize; end
end
"#, "5:3: error: `m` returns Int but `M1#m`, which it overrides in `C`, which includes `M2`, returns String"),
        (r#"module AK
  abstract def m -> String
end
class AB
  def initialize; end
  def m -> Int = 1
end
class AS < AB
  include AK
end
"#, "6:3: error: `m` returns Int but `AK#m`, which it overrides, returns String"),
        (r#"module K1
  def self.label -> String = "a"
end
module K2
  def self.label -> Int = 1
end
class KC
  include K1
  include K2
end
"#, "5:3: error: `label` returns Int but `K1.label`, which it overrides, returns String"),
    ] {
        let out = common::diagnostics(src).join("\n");
        assert!(out.contains(want), "{out}");
        assert_eq!(out.matches("error:").count(), 1, "{out}");
    }
}

/// #536 (g) on the std side: what a std class's own includes bring over a
/// module an extension includes is checked at the extension.
#[test]
fn a_std_include_over_an_extensions_module_is_checked() {
    let out = common::diagnostics(
        "module OM\n  def first -> String = \"om\"\nend\nextension Set[T]\n  include OM\nend\n",
    );
    assert!(
        out.iter()
            .any(|d| d.contains("`first` returns T? but `OM#first`, which it overrides")),
        "{out:?}"
    );
    // A std ancestor implementing the module's abstract method.
    let out = common::diagnostics(
        "module OM\n  abstract def hash -> String\nend\nextension Int\n  include OM\nend\n",
    );
    assert!(
        out.iter()
            .any(|d| d.contains("`hash` returns Int but `OM#hash`, which it overrides")),
        "{out:?}"
    );
}

/// #525: a witness of another type is reported once, at the method where
/// the class side's own check reported it (for some extension active
/// there); a class whose method no such report names gets its report at
/// the extension.
#[test]
fn a_witness_of_another_type_is_reported_once() {
    let out = common::diagnostics(
        "module M\n  def self.d -> String = \"M\"\nend\nclass X\n  def initialize; end\n  def self.d -> Int = 1\nend\nextension X\n  include M\nend\n",
    );
    let n = out
        .iter()
        .filter(|d| d.contains("`d` returns Int but `M.d`"))
        .count();
    assert_eq!(n, 1, "{out:?}");
    let out = common::diagnostics(
        "module M\n  def self.d -> String = \"M\"\nend\nclass X\n  def initialize; end\n  def self.d -> Int = 1\nend\nclass Y\n  def initialize; end\n  def self.d -> Int = 2\nend\nextension X\n  include M\nend\nmodule Sc\n  extension Y\n    include M\n  end\nend\n",
    );
    let n = out
        .iter()
        .filter(|d| d.contains("`d` returns Int but `M.d`"))
        .count();
    assert_eq!(n, 2, "{out:?}");
}

/// #522: `super` passes over an abstract declaration; with no method with
/// a body after it, the call is an error as an undefined `super` is.
#[test]
fn super_past_an_abstract_declaration_with_nothing_after() {
    let out = common::diagnostics(
        "module P\n  abstract def parse(s: String) -> String\nend\nclass Num\n  include P\n  def initialize; end\n  def parse(s: String) -> String = super(s)\nend\n",
    );
    assert!(
        out.iter()
            .any(|d| d.contains("no superclass method `parse`")),
        "{out:?}"
    );
}

/// #511: `...` forwards the enclosing method's arguments, written alone
/// as a call's whole argument list; each refusal with its text: beside
/// other arguments, without parentheses, in a parameter's default (the
/// parameters after it have no value yet, #1078), outside a method, in
/// `yield`, in a quoted block, and the method's block where the callee takes
/// none or may keep an anonymous one (the forwarded block counts as
/// given, as `&` would).
#[test]
fn forwarding_where_it_is_refused() {
    let cases = [
        ("def f(x: Int) -> Int = g(1, ...)\n", "test:1:29: error: `...` forwards the method's arguments and is written alone: `f(...)`"),
        ("def f(x: Int) -> Int = g(..., k: 1)\n", "test:1:26: error: `...` forwards the method's arguments and is written alone: `f(...)`"),
        ("def f(x: Int) -> Object = g ...\n", "test:1:29: error: `g ...` is not a call: write `g(...)` to forward the method's arguments (an endless range is written `g...`)"),
        ("def h(a: Int, b: Int = 7) -> Int = a * 10 + b\ndef g(a: Int, b: Int = h(...)) -> Int = a + b\n", "test:2:26: error: `...` in a parameter's default: the parameters after it have no value yet; write the arguments"),
        ("puts(...)\n", "test:1:6: error: `...` forwards the enclosing method's arguments: there is no method here"),
        ("def f(x: Int, &: (Int) -> Void) -> Void\n  yield(...)\nend\n", "test:2:9: error: `...` forwards the method's arguments to a call: `yield` passes values to the block, write them"),
        ("def g(x: Int) -> Int = x\ndef f(x: Int, &b: () -> Int) -> Int = g(...)\n", "test:2:39: error: g(x: Int) -> Int does not take a block"),
        ("def g(x: Int, &b: () -> Int) -> Int = b.call\ndef f(x: Int, &: () -> Int) -> Int = g(...)\n", "test:2:40: error: the method's block (`&`) cannot be passed to `g`, which may keep it: name the block parameter (`&blk`) to keep it"),
        ("def where(&f: Quoted[(Int) -> Bool]) -> Int = f.captures.size\ndef g(x: Int) -> Bool = x > 1\ndef f(x: Int) -> Int = where { |y| g(...) }\n", "test:3:38: error: `...` cannot be quoted: a block given as a `Quoted` holds literals, ranges, variables, `self`, calls (`&.` too), `&&`, `||`, `!`, `if` and blocks (docs/14 §6)"),
    ];
    for (src, expected) in cases {
        let out = common::diagnostics(src);
        assert!(
            out.iter().any(|d| d.starts_with(expected)),
            "{src:?}: {out:#?}"
        );
    }
}

/// #511 step 3: a bare `super` is `super()`; where the method has a
/// parameter or a block and `super(...)` would compile as well, it is
/// an error; where only `super(...)` would, `super()`'s error says so.
/// The rows of the decision's table, the three shapes that would have
/// changed meaning silently (`*rest`/`**opts`, an overload `super()`
/// picks, a parameter the parent defaults), a method with a block only,
/// and a bare `super` in a block, a lambda and `initialize`.
#[test]
fn a_bare_super_passes_nothing() {
    const BOTH: &str = "a bare `super` passes nothing here, but `super(...)` would pass the method's arguments and also compile: write `super()` to pass none, or `super(...)` to pass the method's arguments";
    const HINT: &str =
        " (a bare `super` passes nothing: write `super(...)` to pass the method's arguments)";
    let errors = |src: &str| -> Vec<String> {
        common::diagnostics(src)
            .into_iter()
            .filter(|d| d.contains(": error: "))
            .map(|d| d.lines().next().unwrap().to_string())
            .collect()
    };
    let ok = [
        // No parameters over no parameters; parameters over none; none
        // over optional ones.
        "class A\n  def f -> Int = 1\nend\nclass B < A\n  override def f -> Int = super + 1\nend\n",
        "class A\n  def f -> Int = 1\nend\nclass B < A\n  def f(x: Int) -> Int = super + x\nend\n",
        "class A\n  def f(x: Int = 1) -> Int = x\nend\nclass B < A\n  def f -> Int = super\nend\n",
        // `super()` and `super(...)` written are each what they say.
        "class A\n  def f(x: Int = 1) -> Int = x\nend\nclass B < A\n  override def f(x: Int = 1) -> Int = super() + super(...)\nend\n",
        // In a parameter's default, `super(...)` is refused (#1078): a bare
        // `super` there is `super()` alone.
        "class P\n  def initialize(a: Int = 1, b: Int = 0); end\nend\nclass C < P\n  def initialize(a: Int, b: Int = (super; 1)); end\nend\n",
    ];
    for src in ok {
        assert_eq!(errors(src), Vec::<String>::new(), "{src}");
    }
    let refused = [
        // Parameters over the same, taken optionally (the parent's
        // default), `*rest` and `**opts`, an overload `super()` picks.
        ("class A\n  def f(x: Int = 1) -> Int = x\nend\nclass B < A\n  override def f(x: Int = 1) -> Int = super\nend\n", format!("test:5:39: error: {BOTH}")),
        ("class A\n  def g(*xs: Int, **kw: String) -> Int = xs.size + kw.size\nend\nclass B < A\n  override def g(*xs: Int, **kw: String) -> Int = super + 100\nend\n", format!("test:5:51: error: {BOTH}")),
        ("class A\n  def it -> String = \"A\"\n  def it(x: Int) -> String = \"A#{x}\"\nend\nclass B < A\n  override def it(x: Int) -> String = \"B>\" + super\nend\n", format!("test:6:46: error: {BOTH}")),
        // A block only, over a parent whose block is optional.
        ("class A\n  def r(&b: (() -> Int)?) -> Int = 0\nend\nclass B < A\n  override def r(&b: (() -> Int)?) -> Int = super\nend\n", format!("test:5:45: error: {BOTH}")),
        // Parameters over required ones: `super()`'s error, and the hint;
        // in a block and a lambda, and in `initialize`.
        ("class A\n  def f(x: Int) -> Int = x\nend\nclass B < A\n  override def f(x: Int) -> Int = super\nend\n", format!("test:5:35: error: f(x: Int) -> Int is missing the argument `x`{HINT}")),
        ("class A\n  def f(x: Int) -> Int = x\nend\nclass B < A\n  override def f(x: Int) -> Int = [1].map { |i| super }.sum\nend\n", format!("test:5:49: error: f(x: Int) -> Int is missing the argument `x`{HINT}")),
        ("class A\n  def f(x: Int) -> Int = x\nend\nclass B < A\n  override def f(x: Int) -> Int\n    g = -> { super }\n    g.call\n  end\nend\n", format!("test:6:14: error: f(x: Int) -> Int is missing the argument `x`{HINT}")),
        ("class A\n  @x: Int\n  def initialize(@x: Int); end\nend\nclass B < A\n  def initialize(x: Int)\n    super\n  end\nend\n", format!("test:7:5: error: initialize(x: Int) -> Void is missing the argument `x`{HINT}")),
        // A block only, over a parent that requires it; an anonymous one.
        // #1080: `super(...)` hands the anonymous block to a parent that
        // may keep it: refused, as `f(&)` would be.
        ("class A\n  def r(&b: (() -> Int)?) -> Int = 0\nend\nclass B < A\n  override def r(&: (() -> Int)?) -> Int = super(...)\nend\n", "test:5:50: error: the method's block (`&`) cannot be passed to `r`, which may keep it: name the block parameter (`&blk`) to keep it".to_string()),
        ("class A\n  def r(&: () -> Int) -> Int = yield\nend\nclass B < A\n  override def r(&: () -> Int) -> Int = super\nend\n", format!("test:5:41: error: r(&: () -> Int) -> Int requires a block{HINT}")),
    ];
    for (src, expected) in refused {
        let got = errors(src);
        assert!(
            got.contains(&expected),
            "{src}\nexpected {expected}\ngot {got:#?}"
        );
    }
}

/// #1322: the programs whose block outlived a `&:` method's call (run on
/// the VM and compiled before the fix: `local 2` printed after the call
/// returned) are refused by `quarz run` and `quarz build` alike, so the
/// late call cannot happen: shape D (two modules' concrete `each`s paired
/// by a class) and shape 2 (a superclass's module keeping the block under
/// a subclass's `include Enumerable`).
#[test]
fn a_kept_block_pair_stops_the_program_before_it_runs() {
    let keeper = "module Keeper\n  abstract def stash(b: (Int) -> Int) -> Void\n  def each(&blk: (Int) -> Void)\n    stash(->(n: Int) { blk.call(n); n })\n    blk.call(1)\n  end\nend\n";
    let holder = "  var @kept: ((Int) -> Int)? = nil\n  def kept -> ((Int) -> Int)? = @kept\n  def stash(b: (Int) -> Int)\n    @kept = b\n  end\n";
    let d = format!("module Yields\n  def each(&: (Int) -> Void)\n    yield 1\n  end\nend\n{keeper}class D\n  include Yields\n  include Keeper\n{holder}end\ndef run(y: Yields)\n  acc = \"local\"\n  y.each {{ |x| puts \"#{{acc}} #{{x}}\" }}\nend\nd = D.new\nrun(d)\nk = d.kept\nk.call(2) if k\n");
    let two = format!("{keeper}class A2\n  include Keeper\n{holder}end\nclass B2 < A2\n  include Enumerable[Int]\nend\ndef run(b: B2)\n  acc = \"local\"\n  b.map {{ |x| puts \"#{{acc}} #{{x}}\"; x }}\n  nil\nend\nb = B2.new\nrun(b)\nk = b.kept\nk.call(2) if k\n");
    let dir = std::env::temp_dir().join(format!("quarz-1322-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (name, src, class) in [("d.qz", d, "D"), ("two.qz", two, "B2")] {
        let path = dir.join(name);
        std::fs::write(&path, &src).unwrap();
        for args in [
            vec!["run"],
            vec!["build", "-o", dir.join("out").to_str().unwrap()],
        ] {
            let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
                .args(&args)
                .arg(&path)
                .env("QUARZ_NO_CACHE", "1")
                .output()
                .unwrap();
            let (stdout, stderr) = (
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr),
            );
            assert!(!out.status.success(), "{name} {args:?}: {stdout}");
            assert!(!stdout.contains("local"), "{name} {args:?} ran: {stdout}");
            assert!(
                stderr.contains(&format!("error: `{class}` gets `")),
                "{name} {args:?}: {stderr}"
            );
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// #1322, the third review's hole: the method that keeps its block is the
/// standard library's (a class's, `Logger#with_fields`, from a module;
/// a module's class method, `Signal.trap`), and the `&:` declaration and
/// the class pairing them are the program's. Refused by `quarz check`
/// (the check runs whatever the program declares itself).
#[test]
fn a_standard_keeper_under_a_programs_anonymous_declaration_is_refused() {
    let dir = std::env::temp_dir().join(format!("quarz-1322-std-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (name, src, want) in [
        (
            "log.qz",
            "require \"logger\"\nmodule Req\n  abstract def with_fields(&: shareable () -> Hash[Symbol, Object]) -> Logger\nend\nclass MyLog < Logger\n  include Req\nend\n",
            "log.qz:5:1: error: `MyLog` gets `Req#with_fields`, which only yields to its block (`&:`), and its implementation is `Logger#with_fields`, which keeps it (`&blk`)",
        ),
        (
            "trap.qz",
            "module Req\n  abstract def self.trap(name: String, &: shareable () -> Void) -> Void\nend\nclass C\n  include Req\n  include Signal\nend\n",
            "trap.qz:4:1: error: `C` gets `Req.trap`, which only yields to its block (`&:`), and its implementation is `Signal.trap`, which keeps it (`&handler`)",
        ),
    ] {
        let path = dir.join(name);
        std::fs::write(&path, src).unwrap();
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
            .arg("check")
            .arg(&path)
            .current_dir(&dir)
            .env("QUARZ_NO_CACHE", "1")
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{name}: {stderr}");
        assert!(stderr.contains(want), "{name}: {stderr}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// #1075, #1085: `when p` is `p === subject`. A class's `===` takes one
/// `Object` and returns `Bool`, the class side's cannot be defined, an
/// extension's is not what `when` (or `in`) calls, and a procedure-typed
/// pattern is called: one parameter the subject fits, no keyword, a
/// `Bool`; a union that may be a procedure is refused.
#[test]
fn case_eq_rules() {
    let cases = [
        ("class A\n  def ===(n: Int) -> Bool = true\nend\n", "test:2:3: error: `===` takes one parameter of type `Object`: it is called with any value (`x == y` with an operand typed `Object`, `Array#==`, `case`/`when`); test the class in the body (`other.is_a?(Foo) && ...`)"),
        ("class A\n  override def ===(o: Object) -> Int = 1\nend\n", "test:2:12: error: `===` returns Int but `Object#===`, which it overrides, returns Bool"),
        ("class A\n  override def self.===(o: Object) -> Bool = true\nend\n", "test:2:12: error: `===` on the class side would replace `Type#===`, which `when` uses for class patterns: it cannot be defined"),
        ("class A\nend\nmodule M\n  extension A\n    def ===(o: Object) -> Bool = true\n  end\nend\nusing M\ncase 1\nwhen A.new then 1\nend\n", "test:10:6: error: `when` calls `===` on the pattern's class, not an extension's: `A`'s `===` from `extension A` in `M` is not used here; define it on the class, or test with a procedure (`when ->(v) { ... }`)"),
        ("module M\n  extension String\n    def ===(o: Object) -> Bool = true\n  end\nend\nusing M\ncase \"a\"\nin \"b\" then 1\nelse 2\nend\n", "test:8:4: error: `in` calls `===` on the pattern's class, not an extension's: `String`'s `===` from `extension String` in `M` is not used here; define it on the class, or match with a guard (`in v if ...`)"),
        ("f = ->(n: Int) { n > 1 }\ncase \"s\"\nwhen f then 1\nend\n", "test:3:6: error: `when` calls the procedure with the subject: `(Int) -> Bool` takes `Int`, not `String`; give it a subject of type `Int`, or give the procedure an `Object` parameter"),
        ("def t(x: Int | String) -> Int\n  f = ->(n: Int) { n > 1 }\n  case x\n  when f then 1\n  else 2\n  end\nend\n", "test:4:8: error: `when` calls the procedure with the subject: `(Int) -> Bool` takes `Int`, not `Int | String`; take `String` in a `when` before it, or give the procedure an `Object` parameter"),
        ("f = -> { true }\ncase 1\nwhen f then 1\nend\n", "test:3:6: error: `when` calls the procedure with the subject alone: `() -> Bool` takes 0 arguments"),
        ("f = ->(a: Int, b: Int) { true }\ncase 1\nwhen f then 1\nend\n", "test:3:6: error: `when` calls the procedure with the subject alone: `(Int, Int) -> Bool` takes 2 arguments"),
        ("f = ->(*, k: Int) { true }\ncase 1\nwhen f then 1\nend\n", "test:3:6: error: `when` calls the procedure with the subject alone: `(*, k: Int) -> Bool` takes the keyword `k:`"),
        ("f = ->(n: Int) { n }\ncase 1\nwhen f then 1\nend\n", "test:3:6: error: `when` calls the procedure as `===`, which gives a `Bool`: `(Int) -> Int` gives `Int`; return a `Bool` from it (`x != nil`, `x > 0`)"),
        ("f = ->(n: Int) { n > 1 }\np(f === \"s\")\n", "test:2:3: error: `===` calls the procedure with the subject: `(Int) -> Bool` takes `Int`, not `String`; narrow the operand to `Int` first, or give the procedure an `Object` parameter"),
        ("def u(p: Int | (Int) -> Bool) -> Int\n  case 3\n  when p then 1\n  else 2\n  end\nend\n", "test:3:8: error: `when` decides when it compiles whether it calls its pattern: `Int | (Int) -> Bool` may be the procedure `(Int) -> Bool` or not; give the pattern a procedure type, or a type with no procedure in it"),
        // A subclass of `Proc` may define `===`, but no value of it exists.
        ("class X < Proc\n  override def ===(o: Object) -> Bool = true\nend\nx = X.new\n", "test:4:5: error: `X` is not built with `new`"),
    ];
    for (src, expected) in cases {
        let out = common::diagnostics(src);
        assert!(
            out.iter().any(|d| d.starts_with(expected)),
            "{src:?}: {out:#?}"
        );
    }
    // An extension's `===` not active where the `when` is: nothing. (The
    // subject an `A`, which the pattern may equal: #1087.)
    let quiet = "class A\nend\nmodule M\n  extension A\n    def ===(o: Object) -> Bool = true\n  end\nend\ncase A.new\nwhen A.new then 1\nend\n";
    assert!(
        common::diagnostics(quiet)
            .iter()
            .all(|d| !d.contains("error")),
        "{quiet}"
    );
    // A union pattern, member by member (#1633): one member's extension
    // `===` active is refused; a union with none is not.
    let ab = "class A\n  def initialize; end\nend\nclass B\n  def initialize; end\nend\nmodule M\n  extension A\n    def ===(o: Object) -> Bool = true\n  end\nend\n";
    let union = |using: &str| {
        format!(
            "{ab}{using}def f(v: A | B) -> Int\n  case 1\n  when v then 1\n  else 2\n  end\nend\n"
        )
    };
    let out = common::diagnostics(&union("using M\n"));
    assert!(
        out.iter().any(|d| {
            d.contains(
            "error: `when` calls `===` on the pattern's class, not an extension's: `A`'s `===` from"
        )
        }),
        "{out:#?}"
    );
    let out = common::diagnostics(&union(""));
    assert!(out.iter().all(|d| !d.contains("error")), "{out:#?}");
    // #1407's probe `w1`: each member's extension `===` (`P`'s, and `Q`'s
    // at `T <: Int`) is refused by #1075's rule, not only by `never_taken`.
    let w1 = include_str!("union_tables/refute1407_w1.qz");
    let out = common::diagnostics(w1);
    for class in ["Q[Int]", "P[String]"] {
        assert!(
            out.iter().any(|d| d.contains(&format!(
                "error: `when` calls `===` on the pattern's class, not an extension's: `{class}`'s `===` from"
            ))),
            "{class}: {out:#?}"
        );
    }
}

/// #577: two active scoped extensions whose includes give the class a
/// method of the name, neither overriding the other: the call is
/// ambiguous, naming both extensions and modules, wherever the `using`s
/// are and on both sides.
#[test]
fn two_active_extensions_includes_are_ambiguous() {
    let base = "module M1\n  def it -> String = \"M1\"\n  def self.tag -> String = \"M1\"\nend\nmodule M2\n  def it -> Int = 2\n  def self.tag -> Int = 2\nend\nclass C\n  def initialize; end\nend\n";
    let exts = "module S1\n  extension C\n    include M1\n  end\nend\nmodule S2\n  extension C\n    include M2\n  end\nend\n";
    let both = "module Both\n  extension C\n    include M1\n  end\n  extension C\n    include M2\n  end\nend\n";
    let cases = [
        format!("{base}{exts}def f -> Object\n  using S1\n  using S2\n  C.new.it\nend\n"),
        format!("{base}{exts}def f -> Object\n  using S2\n  using S1\n  C.new.it\nend\n"),
        format!("{base}{exts}using S1\nusing S2\nx = C.new.it\n"),
        format!("{base}{both}def f -> Object\n  using Both\n  C.new.it\nend\n"),
        format!("{base}{exts}def f -> Object\n  using S1\n  using S2\n  C.tag\nend\n"),
        // A receiver of a bounded type parameter, a method reference,
        // `&:name`, an interpolation, `super` in another extension's
        // method, a `for` loop's `each`.
        format!("{base}{exts}def f[T <: C](x: T) -> Object\n  using S1\n  using S2\n  x.it\nend\n"),
        format!("{base}{exts}def f -> Object\n  using S1\n  using S2\n  m = C.new.:it\n  m.call\nend\n"),
        format!("{base}{exts}def f -> Object\n  using S1\n  using S2\n  [C.new].map(&:it)\nend\n"),
        format!("{base}{exts}def f -> Object\n  using S1\n  using S2\n  \"#{{C.new}}\"\nend\n").replace("def it ->", "override def to_s ->").replace(".map(&:it)", ""),
        format!("{base}{exts}module S3\n  using S1\n  using S2\n  extension C\n    def it -> Object = super\n  end\nend\n"),
    ];
    for src in &cases {
        let out = common::diagnostics(src);
        assert!(
            out.iter().any(|d| d.contains("is ambiguous: ")
                && d.contains("extension")
                && d.contains("`M1`")
                && d.contains("`M2`")),
            "{src}\n{out:?}"
        );
    }
}

/// #577: a scoped conditional extension's include beside another scoped
/// one's, both active and the bound holding: ambiguous; with the bound
/// failing (`Box[String]`), the other's alone.
#[test]
fn a_conditional_extensions_include_beside_a_scoped_one_is_ambiguous() {
    let src = "module M1\n  def it -> String = \"M1\"\nend\nmodule M2\n  def it -> String = \"M2\"\nend\nclass Box[T]\n  def initialize; end\nend\nmodule S1\n  extension Box[T <: Int]\n    include M1\n  end\nend\nmodule S2\n  extension Box[T]\n    include M2\n  end\nend\ndef f -> String\n  using S1\n  using S2\n  Box[Int].new.it\nend\ndef g -> String\n  using S1\n  using S2\n  Box[String].new.it\nend\n";
    let out = common::diagnostics(src);
    let amb: Vec<_> = out.iter().filter(|d| d.contains("is ambiguous")).collect();
    assert_eq!(amb.len(), 1, "{out:?}");
    assert!(amb[0].contains("the extension of `Box` in `S1`"), "{out:?}");
}

/// #917: a conditional extension's bound that holds only through a
/// scoped extension is decided where the checker asks, not once for the
/// program: the walk's memo keys the extensions active there. `g`, with
/// no `using`, is refused whether `f`'s use under `using Sa` comes first
/// or not (before, `f` first made `g`'s call accepted).
#[test]
fn a_bound_held_through_a_scoped_extension_is_decided_where_it_is_active() {
    let lib = "class Box[T]\nend\nmodule Greet\n  def hi -> String = \"hi\"\nend\nmodule Cmp\nend\nclass X\nend\nmodule Sa\n  extension X\n    include Cmp\n  end\nend\nextension Box[T <: Cmp]\n  include Greet\nend\n";
    let f = "def f -> String\n  using Sa\n  Box[X].new.hi\nend\n";
    let g = "def g -> String = Box[X].new.hi\n";
    for src in [format!("{lib}{f}{g}"), format!("{lib}{g}{f}")] {
        let out = common::diagnostics(&src);
        assert_eq!(out.len(), 1, "{out:?}");
        assert!(
            out[0].contains("undefined method `hi` for Box[X]"),
            "{out:?}"
        );
    }
}

/// #1105: a bare name an ancestor and an enclosing module both declare,
/// as different things, is an error at the name, naming both in full and
/// where each comes from.
#[test]
fn an_ambiguous_bare_name_names_both() {
    let src = "class Base\n  class Help\n  end\nend\nmodule M\n  class Help\n  end\n  class Sub < Base\n    def self.who -> String = Help.name\n  end\nend\n";
    let out = common::diagnostics(src);
    assert!(
        out.iter().any(|d| d.starts_with("test:9:30: error: `Help` names two things here: `M::Help`, a member of the enclosing module `M`, and `Base::Help`, inherited from `Base`; write the one you mean in full")),
        "{out:?}"
    );
}

/// #577: the pair named is two the others do not override (M2 overrides
/// M1, which it includes, but ties with M3), and a module that comes
/// through an extension's include is said to be brought. (A third
/// extension including M1 itself, the cell before #517, would bring M1 to
/// `C` a second time: refused since #517.)
#[test]
fn an_ambiguity_names_the_tied_modules() {
    let src = "module M1\n  def it -> String = \"M1\"\nend\nmodule M2\n  include M1\n  override def it -> String = \"M2\"\nend\nmodule M3\n  def it -> String = \"M3\"\nend\nmodule N3\n  include M3\nend\nclass C\n  def initialize; end\nend\nmodule S2\n  extension C\n    include M2\n  end\nend\nmodule S3\n  extension C\n    include N3\n  end\nend\ndef f -> String\n  using S2\n  using S3\n  C.new.it\nend\n";
    let out = common::diagnostics(src);
    assert!(
        out.iter()
            .any(|d| d.contains("in `S2` includes `M2`") && d.contains("in `S3` brings `M3`")),
        "{out:?}"
    );
}

/// #577: a `for` loop whose `each` two active extensions' modules give
/// reports the ambiguity, not its fallback's error.
#[test]
fn a_for_loop_over_an_ambiguous_each_says_so() {
    let src = "module M1\n  def each(&: (Int) -> Void) -> Void\n    yield 1\n  end\nend\nmodule M2\n  def each(&: (Int) -> Void) -> Void\n    yield 2\n  end\nend\nclass C\n  def initialize; end\nend\nmodule S1\n  extension C\n    include M1\n  end\nend\nmodule S2\n  extension C\n    include M2\n  end\nend\ndef f -> Void\n  using S1\n  using S2\n  for x in C.new\n    puts x\n  end\nend\n";
    let out = common::diagnostics(src);
    assert!(
        out.iter()
            .any(|d| d.contains("the call of `each` is ambiguous")),
        "{out:?}"
    );
}

/// #577: compound assignment and `&:name` on a union element, where two
/// active extensions' modules give the operator or method, are ambiguous
/// too; and a trial of `&:name` that an overload discards counts for no
/// `for` loop (one over another overload's result is accepted).
#[test]
fn compound_assignment_and_union_symbols_are_ambiguous() {
    let base = "module M1\n  def +(o: Int) -> C = C.new\n  def it -> String = \"M1\"\nend\nmodule M2\n  def +(o: Int) -> C = C.new\n  def it -> String = \"M2\"\nend\nclass C\n  def initialize; end\nend\nclass D\n  def initialize; end\n  def it -> String = \"D\"\nend\nmodule S1\n  extension C\n    include M1\n  end\nend\nmodule S2\n  extension C\n    include M2\n  end\nend\n";
    for body in [
        "def f -> Object\n  using S1\n  using S2\n  x = C.new\n  x += 1\n  x\nend\n",
        "def f -> Object\n  using S1\n  using S2\n  xs: Array[C | D] = [C.new, D.new]\n  xs.map(&:it)\nend\n",
    ] {
        let out = common::diagnostics(&format!("{base}{body}"));
        assert!(
            out.iter().any(|d| d.contains("is ambiguous: the extension of `C` in `S")),
            "{body}\n{out:?}"
        );
    }
}

/// #1348: `!=` over a union whose members' `==` a class test cannot choose
/// between (two instances of one generic class, each with an extension's
/// `==`) reports the ambiguity, as `==` does, where the checker panicked.
#[test]
fn a_not_equal_over_an_ambiguous_union_is_refused() {
    let out = common::diagnostics(
        "class B[T]\n  @v: T\n  def initialize(@v: T); end\nend\nextension B[T <: Int]\n  def ==(o: Int) -> Bool = @v == o\nend\nextension B[T <: String]\n  def ==(o: Int) -> Bool = @v.size == o\nend\ndef f(v: B[Int] | B[String]) -> Bool = v != 1\nputs f(B.new(1))\n",
    );
    assert!(
        out.iter()
            .any(|d| d
                .contains("cannot tell at run time which `==` to call for B[Int] and B[String]")),
        "{out:?}"
    );
}

/// #577 (quarz-manager's review): a class object of a type parameter, two
/// top-level conditional extensions, and a method reference whose rival
/// modules' overloads differ in parameters (no arguments to choose with)
/// are ambiguous too.
#[test]
fn more_forms_of_two_extensions_are_ambiguous() {
    let hdr = "module M1\n  def it -> String = \"M1\"\n  def self.tag -> String = \"M1t\"\nend\nmodule M2\n  def it -> String = \"M2\"\n  def self.tag -> String = \"M2t\"\nend\nclass C\n  def initialize; end\nend\nmodule S1\n  extension C\n    include M1\n  end\nend\nmodule S2\n  extension C\n    include M2\n  end\nend\n";
    let cases = [
        format!("{hdr}def g[T <: C](k: Type[T]) -> String\n  using S1\n  using S2\n  k.tag\nend\n"),
        "module M1\n  def it -> String = \"M1\"\nend\nmodule M2\n  def it -> String = \"M2\"\nend\nclass Box[T]\n  def initialize; end\nend\nextension Box[T <: Int]\n  include M1\nend\nextension Box[T <: Comparable[T]]\n  include M2\nend\nputs Box[Int].new.it\n".to_string(),
        "module M1\n  def it(x: Int) -> String = \"M1\"\nend\nmodule M2\n  def it(x: Float) -> String = \"M2\"\nend\nclass K\n  def initialize; end\nend\nmodule S1\n  extension K\n    include M1\n  end\nend\nmodule S2\n  extension K\n    include M2\n  end\nend\ndef f -> Object\n  using S1\n  using S2\n  K.new.:it\nend\n".to_string(),
    ];
    for src in &cases {
        let out = common::diagnostics(src);
        assert!(
            out.iter().any(|d| d.contains("is ambiguous: ")),
            "{src}\n{out:?}"
        );
    }
}

/// #577: an ambiguity inside an overload trial that is discarded counts
/// for no `for` loop: the loop over the other overload's result falls back
/// as without it.
#[test]
fn a_discarded_trials_ambiguity_leaves_a_for_loop_alone() {
    let src = "module M1\n  def it -> String = \"M1\"\nend\nmodule M2\n  def it -> String = \"M2\"\nend\nclass C\n  def initialize; end\nend\nclass Z\n  def initialize; end\n  def it -> String = \"Z\"\nend\nmodule S1\n  extension C\n    include M1\n  end\nend\nmodule S2\n  extension C\n    include M2\n  end\nend\nclass W\n  def initialize; end\n  def map(&b: (Int) -> Object) -> Array[Object] = [b.call(1)]\nend\ndef pick(&b: (C) -> String) -> W = W.new\ndef pick(&b: (Z) -> String) -> W = W.new\ndef f -> Void\n  using S1\n  using S2\n  for x in pick { |c| c.it }\n    puts x\n  end\nend\n";
    let out = common::diagnostics(src);
    assert!(
        !out.iter().any(|d| d.contains("undefined method `each`")),
        "{out:?}"
    );
}

/// #577: a module credited to a top-level conditional extension only where
/// its bound holds for the receiver: an extension of the superclass that
/// does not apply does not hide the rivalry of the class's own one with a
/// scoped one. (`Sub`'s includes a module of its own: re-including `A`,
/// which `Base`'s conditional extension gives a `Sub[String]`, is refused
/// since #1340.)
#[test]
fn an_inapplicable_conditional_extension_hides_no_rivalry() {
    let src = "module A\n  def foo -> String = \"A\"\nend\nmodule A2\n  def foo -> String = \"A2\"\nend\nmodule M2\n  def foo -> String = \"M2\"\nend\nclass Base[T]\n  def initialize(v: T); end\nend\nclass Sub[T] < Base[T]\n  def initialize(v: T); end\nend\nextension Base[T <: String]\n  include A\nend\nextension Sub[T <: Int]\n  include A2\nend\nmodule S\n  extension Sub[T]\n    include M2\n  end\nend\ndef r1\n  using S\n  puts Sub.new(1).foo\nend\nr1\n";
    let out = common::diagnostics(src);
    assert!(
        out.iter()
            .any(|d| d.contains("is ambiguous: the top-level extension of `Sub`")),
        "{out:?}"
    );
}

/// #580: under `using`, `C.tag` on a class written by name is typed as the
/// extension's module's class method, which runs: its Object result is not
/// a String.
#[test]
fn a_class_call_under_using_is_typed_as_the_extensions_module() {
    let src = "module A\n  def self.tag -> Object = \"A\"\nend\nclass P\n  def self.tag -> String = \"P\"\nend\nclass C < P\nend\nmodule Sa\n  extension C\n    include A\n  end\nend\ndef f -> String\n  using Sa\n  s: String = C.tag\n  s\nend\n";
    let out = common::diagnostics(src);
    assert!(
        out.iter()
            .any(|d| d.contains("cannot assign Object to `s`")),
        "{out:?}"
    );
}

/// #585: `super` in an extension's method, with two other extensions of
/// the target active where it is declared that define the method with the
/// same parameters, neither overriding the other: ambiguous, naming both.
#[test]
fn super_between_two_other_extensions_is_ambiguous() {
    let src = "class Base\n  def f(x: Int) -> String = \"Base\"\nend\nclass A < Base\n  def initialize; end\nend\nmodule Y\n  extension A\n    def f(x: Int) -> String = \"Y/\" + super(x)\n  end\nend\nmodule W\n  extension A\n    def f(x: Int) -> String = \"W/\" + super(x)\n  end\nend\nmodule X\n  using Y\n  using W\n  extension A\n    def f(x: Int) -> String = \"X/\" + super(x)\n  end\nend\n";
    let out = common::diagnostics(src);
    assert!(
        out.iter().any(|d| d.contains("the call of `f` is ambiguous: the extension of `A` in `Y` and the extension of `A` in `W`")),
        "{out:?}"
    );
}

/// #1688: an interpolation and `&:to_s` of a value two active extensions
/// give their own `to_s` (#585), on the instance and the class side, are
/// refused as the call `v.to_s` is, where they ran the first one.
#[test]
fn an_interpolation_between_two_extensions_to_s_is_refused_as_the_call() {
    let src = "class Foo\n  def initialize; end\nend\nmodule S1\n  extension Foo\n    def to_s -> String = \"S1\"\n    def self.to_s -> String = \"CS1\"\n  end\nend\nmodule S2\n  extension Foo\n    def to_s -> String = \"S2\"\n    def self.to_s -> String = \"CS2\"\n  end\nend\nusing S1\nusing S2\nputs \"#{Foo.new}\"\nputs \"#{Foo}\"\nputs [Foo.new].map(&:to_s)\n";
    let out = common::diagnostics(src);
    let ambiguous = |line: usize| {
        out.iter().any(|d| {
            d.contains(&format!(":{line}:"))
                && d.contains("the call of `to_s` is ambiguous: the extension of `Foo` in `S1` and the extension of `Foo` in `S2`")
        })
    };
    assert!(ambiguous(18) && ambiguous(19) && ambiguous(20), "{out:?}");
}

/// #1657 (plan param-lookup, rule I): an interpolation of a type
/// parameter runs the `to_s` the call `v.to_s` resolves, so an `A | String`
/// whose `A` finds a module's extension's `to_s` is refused as that call
/// is (a module beside an unrelated member, `entries_clash` (ii)), where
/// it ran the value's own; alone, `"#{v}"` on `A` is accepted.
#[test]
fn an_interpolation_runs_the_to_s_the_call_resolves_1657() {
    let pre = "class Q[out T]\n  def initialize; end\nend\nmodule M\nend\nclass R < Q[Int]\n  include M\n  def initialize; end\nend\nmodule SC\n  extension M\n    def to_s -> String = \"Mext\"\n  end\nend\n";
    let out = common::diagnostics(&format!("{pre}def m[A <: Q[Int] & M](v: A | String) -> String\n  using SC\n  \"#{{v}}\"\nend\nputs m[R](R.new)\n"));
    assert_eq!(out.len(), 1, "{out:?}");
    assert!(
        out[0].contains(":17:6: error: cannot tell at run time which `to_s` the interpolation calls for M and String (give the value one type first)"),
        "{out:?}"
    );
    let out = common::diagnostics(&format!("{pre}def m[A <: Q[Int] & M](v: A) -> String\n  using SC\n  \"#{{v}}\"\nend\nputs m[R](R.new)\n"));
    assert!(out.is_empty(), "{out:?}");
}

/// #1669 (decided (a)): `call`, `.()`, `[]` and `===` on a type parameter
/// call the procedure only where its bound closure is one procedure type
/// (the matrix fixture `param_lookup_matrix`, (x)): two procedure bounds,
/// or one beside a module, leave `call` undefined (no `Proc` method), and a union with a
/// class whose own `call` is a method is refused as a procedure type's
/// union is (#1437); so is a `when` pattern that may be such a parameter
/// or not (#1085).
#[test]
fn a_procedure_bound_calls_the_procedure_1669() {
    for (src, want) in [
        ("def two[F <: ((Int) -> Int) & ((String) -> Int)](f: F) -> Int = f.call(1)\n", "1:65: error: undefined method `call` for F"),
        ("module M\nend\ndef beside[F <: ((Int) -> Int) & M](f: F) -> Int = f.call(1)\n", "3:52: error: undefined method `call` for F"),
        ("class Foo\n  def initialize; end\n  def call(i: Int) -> Int = 99\nend\ndef un[F <: (Int) -> Int](f: F | Foo) -> Int = f.call(1)\nputs un(Foo.new)\n", "5:48: error: `call` is a procedure call for F and a method for Foo"),
        ("def wrong[F <: (Int) -> Int](f: F) -> Int = f.call(\"s\")\n", "1:52: error: expected Int but found String"),
        ("def mixed[F <: (Int) -> Bool](f: F | Int) -> String\n  case 1\n  when f then \"y\"\n  else \"n\"\n  end\nend\n", "3:8: error: `when` decides when it compiles whether it calls its pattern: `F | Int` may be the procedure"),
    ] {
        let out = common::diagnostics(src);
        assert!(out.iter().any(|d| d.contains(want)), "{src}\n{want}\n{out:?}");
    }
}

/// #2149, #2151 (decided 2026-12-26): a call on a union receiver gives
/// one block to every member, lowered once, so the members' readings of
/// the call's own block must agree: as a procedure that copies what it
/// captures (a `shareable` procedure, with a receiver or none, or a
/// task's block) or a plain one, and as returning `Void` or a value. The
/// matrix: the members' readings (plain `P`, plain with a receiver `PR`,
/// shareable `S`, shareable with a receiver `SR`, `Void` `V`, shareable
/// and `Void` `SV`, a task's `Task::Scope#spawn`), in both orders and
/// three together, by what is given (a literal block that names nothing
/// of `self`, one that calls a method of it, one that names `self`, a
/// lambda, `&:name`). The refusal does not ask whether the block uses
/// `self`: a copy also takes its captured variables by value. Readings
/// of one kind are accepted as before (the fixture
/// `union_block_readings_2149` runs them); `&:name` read as `Void` by
/// one member has its own message (#706); a class being defined beside
/// an object (`Meta::ClassDef[C] | Runner`, `at_class_end`) is the last
/// row. Skipped: a member that is a type parameter or a class object
/// (the readings are the methods'). A lambda given as an ordinary
/// argument, and the blocks inside:
/// `the_members_of_a_union_read_every_block_in_the_call_alike_2157`.
#[test]
fn the_members_of_a_union_read_the_calls_block_alike_2149() {
    let pre = "class Recv\n  def initialize; end\n  def v -> Int = 1\nend\n\
class P\n  def initialize; end\n  def m(&blk: () -> Int) -> Int = blk.call\nend\n\
class P2\n  def initialize; end\n  def m(&blk: () -> Int) -> Int = blk.call + 10\nend\n\
class PR\n  def initialize; end\n  def m(&blk: Recv.() -> Int) -> Int = Recv.new.instance_exec(&blk)\nend\n\
class S\n  def initialize; end\n  def m(&blk: shareable () -> Int) -> Int = blk.call\nend\n\
class S2\n  def initialize; end\n  def m(&blk: shareable () -> Int) -> Int = blk.call + 10\nend\n\
class SR\n  def initialize; end\n  def m(&blk: shareable Recv.() -> Int) -> Int = Recv.new.instance_exec(&blk)\nend\n\
class V\n  def initialize; end\n  def m(&blk: () -> Void) -> Int\n    yield\n    0\n  end\nend\n\
class V2\n  def initialize; end\n  def m(&blk: () -> Void) -> Int\n    yield\n    1\n  end\nend\n\
class SV\n  def initialize; end\n  def m(&blk: shareable () -> Void) -> Int\n    blk.call\n    0\n  end\nend\n\
class Plain\n  def initialize; end\n  def v -> Int = 2\n  def size -> Int = 3\n";
    let copies = |c: &str, p: &str| {
        format!("error: the block is a procedure that copies what it captures for {c} (a `shareable` procedure or a task's block) and a plain one for {p}: a call on a union gives one block to every member, so the members must read it alike; narrow the receiver with `case` and give the block to each member apart")
    };
    let voids = |v: &str, u: &str| {
        format!("error: the block returns `Void` for {v} and a value for {u}: a call on a union gives one block to every member, so the members must read it alike; narrow the receiver with `case` and give the block to each member apart")
    };
    // (members, the refusal: none where the readings agree.)
    let rows: Vec<(&str, Option<String>)> = vec![
        ("P | P2", None),
        ("P | PR", None),
        ("S | S2", None),
        ("S | SR", None),
        ("V | V2", None),
        ("P | S", Some(copies("S", "P"))),
        ("S | P", Some(copies("S", "P"))),
        ("P | SR", Some(copies("SR", "P"))),
        ("PR | S", Some(copies("S", "PR"))),
        ("PR | SR", Some(copies("SR", "PR"))),
        ("SV | P", Some(copies("SV", "P"))),
        ("S | V", Some(copies("S", "V"))),
        ("P | S | V", Some(copies("S", "P"))),
        ("P | V", Some(voids("V", "P"))),
        ("V | P", Some(voids("V", "P"))),
        ("S | SV", Some(voids("SV", "S"))),
        ("P | P2 | V", Some(voids("V", "P"))),
    ];
    // (What is given, and whether it names `self` or a method of it.)
    let blocks = [
        ("u.m { 5 }", false),
        ("u.m { v }", true),
        ("u.m { self.size }", true),
        ("u.m(&-> { 5 })", false),
    ];
    for (members, want) in &rows {
        for (call, uses_self) in blocks {
            let src = format!("{pre}  def go(u: {members}) -> Int = {call}\nend\n");
            let out = common::diagnostics(&src);
            let errors: Vec<&String> = out.iter().filter(|d| d.contains("error:")).collect();
            match want {
                Some(want) => assert!(
                    errors.iter().any(|d| d.contains(want.as_str())),
                    "{members}, {call}\n{want}\n{out:?}"
                ),
                // (A shareable reading of a block that uses `self`, or
                // `size` on the receiver `Recv`, has its own error.)
                None if uses_self && (members.contains('S') || members.contains("PR")) => {
                    assert!(
                        !errors
                            .iter()
                            .any(|d| d.contains("a call on a union gives one block")),
                        "{members}, {call}\n{out:?}"
                    )
                }
                None => assert!(errors.is_empty(), "{members}, {call}\n{out:?}"),
            }
        }
    }
    // `&:name`, and a task's block beside a plain one.
    let sym = "class P\n  def initialize; end\n  def m(&blk: (String) -> Int) -> Int = blk.call(\"ab\")\nend\n\
class P2\n  def initialize; end\n  def m(&blk: (String) -> Int) -> Int = blk.call(\"a\")\nend\n\
class S\n  def initialize; end\n  def m(&blk: shareable (String) -> Int) -> Int = blk.call(\"abc\")\nend\n";
    for members in ["P | S", "S | P"] {
        let out = common::diagnostics(&format!("{sym}def a(u: {members}) -> Int = u.m(&:size)\n"));
        assert!(out.iter().any(|d| d.contains(&copies("S", "P"))), "{out:?}");
    }
    let out = common::diagnostics(&format!("{sym}def a(u: P | P2) -> Int = u.m(&:size)\n"));
    assert!(out.is_empty(), "{out:?}");
    for members in ["Task::Scope | Mine", "Mine | Task::Scope"] {
        let task = format!("class Mine\n  def initialize; end\n  def spawn(&blk: () -> Int) -> Int = blk.call\nend\ndef go(s: {members}) -> Int\n  s.spawn {{ 5 }}\n  1\nend\n");
        let out = common::diagnostics(&task);
        assert!(
            out.iter()
                .any(|d| d.contains(&copies("Task::Scope", "Mine"))),
            "{members}: {out:?}"
        );
    }
    // A member refused before its block is read (its method takes no
    // block) has no reading: its own error is the call's.
    let none = "class NB\n  def initialize; end\n  def m -> Int = 1\nend\nclass S\n  def initialize; end\n  def m(&blk: shareable () -> Int) -> Int = blk.call\nend\ndef go(u: NB | S) -> Int = u.m { 5 }\n";
    let out = common::diagnostics(none);
    assert!(
        out.iter().any(|d| d.contains("does not take a block")),
        "{out:?}"
    );
    assert!(
        !out.iter()
            .any(|d| d.contains("a call on a union gives one block")),
        "{out:?}"
    );
    // A class being defined beside an object, in a `static def`:
    // `Meta::ClassDef#at_class_end` keeps its block as a shareable
    // procedure and the user class's method of the name reads it as a
    // plain one. Refused as any such pair, and accepted per member, the
    // receiver narrowed (`class_def_calls_through_a_union_receiver` in
    // `static.rs` runs that form).
    let class_def = |call: &str| {
        format!("class Runner\n  def at_class_end(key: Symbol, &hook: () -> Void) -> Void = nil\nend\nclass Base\n  static def self.gen(flag: Bool) -> Void\n    r = flag ? self : Runner.new\n{call}  end\nend\n")
    };
    let out = common::diagnostics(&class_def("    r.at_class_end(:ended) { nil }\n"));
    assert!(
        out.iter()
            .any(|d| d.contains(&copies("Meta::ClassDef[Base]", "Runner"))),
        "{out:?}"
    );
    let out = common::diagnostics(&class_def(
        "    case r\n    in Runner then r.at_class_end(:ended) { nil }\n    else r.at_class_end(:ended) { nil }\n    end\n",
    ));
    assert!(out.is_empty(), "{out:?}");
}

/// #2157: the refusal of #2149 and #2151 for every block, lambda and
/// `&:name` in the call, wherever it stands: each is lowered once, so
/// two members of the union receiver that read one differently would
/// have one of them run the other's procedure. The matrix: where the
/// node stands (a lambda given as an argument; the block of a call
/// inside the call's block, by the block's parameter, whose type is the
/// member's: at depth 1, as a lambda argument there, at depth 2 inside
/// another block; the same inside an argument's lambda at depth 1 and
/// 2; a `&:name` inside the call's block) by the members' readings
/// (alike: accepted; a copying procedure beside a plain one, `Void`
/// beside a value: refused, in both orders, at the inner node); three
/// members; which node is reported where two are read differently (the
/// outermost). The readings
/// that agree run in the fixture `union_block_readings_2149`. Skipped:
/// `&:name` read as `Void` (its own message, #706), and the call's own
/// block (`the_members_of_a_union_read_the_calls_block_alike_2149`).
#[test]
fn the_members_of_a_union_read_every_block_in_the_call_alike_2157() {
    let pre = "class RP\n  def initialize; end\n  def run(&b: () -> Int) -> Int = b.call\n  def take(f: () -> Int) -> Int = f.call\n  def ask(&b: (String) -> Int) -> Int = b.call(\"ab\")\nend\n\
class RP2\n  def initialize; end\n  def run(&b: () -> Int) -> Int = b.call + 1\n  def take(f: () -> Int) -> Int = f.call + 1\n  def ask(&b: (String) -> Int) -> Int = b.call(\"a\")\nend\n\
class RS\n  def initialize; end\n  def run(&b: shareable () -> Int) -> Int = b.call\n  def take(f: shareable () -> Int) -> Int = f.call\n  def ask(&b: shareable (String) -> Int) -> Int = b.call(\"abc\")\nend\n\
class RV\n  def initialize; end\n  def run(&b: () -> Void) -> Int\n    b.call\n    0\n  end\n  def take(f: () -> Void) -> Int\n    f.call\n    0\n  end\nend\n\
class Wrap\n  def initialize; end\n  def wrap(&b: () -> Int) -> Int = b.call\nend\n";
    let copies = |c: &str, p: &str| {
        format!("error: the block is a procedure that copies what it captures for {c} (a `shareable` procedure or a task's block) and a plain one for {p}: a call on a union gives one block to every member, so the members must read it alike; narrow the receiver with `case` and give the block to each member apart")
    };
    let voids = |v: &str, u: &str| {
        format!("error: the block returns `Void` for {v} and a value for {u}: a call on a union gives one block to every member, so the members must read it alike; narrow the receiver with `case` and give the block to each member apart")
    };
    // (The two readers, and the refusal by the names of the members that
    // read it so: none where the readings agree.)
    type Refusal = Option<
        fn(&dyn Fn(&str, &str) -> String, &dyn Fn(&str, &str) -> String, [&str; 2]) -> String,
    >;
    let pairs: [(&str, &str, Refusal); 5] = [
        ("RP", "RP2", None),
        ("RP", "RS", Some(|c, _, m| c(m[1], m[0]))),
        ("RS", "RP", Some(|c, _, m| c(m[0], m[1]))),
        ("RP", "RV", Some(|_, v, m| v(m[1], m[0]))),
        ("RV", "RP", Some(|_, v, m| v(m[0], m[1]))),
    ];
    // A lambda given as an argument: the receivers are the readers.
    for (x, y, refusal) in pairs {
        let src = format!("{pre}def go(u: {x} | {y}) -> Int = u.take(-> {{ 6 }})\n");
        let out = common::diagnostics(&src);
        match refusal {
            None => assert!(out.is_empty(), "{x} | {y}: {out:?}"),
            Some(f) => {
                let want = f(&copies, &voids, [x, y]);
                assert!(
                    out.iter().any(|d| d.contains(&want)),
                    "{x} | {y}\n{want}\n{out:?}"
                );
            }
        }
    }
    // Inside the call's block or an argument's lambda: the members `A`
    // and `B` give the block a reader each.
    let inner = [
        "u.k { |x| x.run { 1 } }",
        "u.k { |x| x.take(-> { 1 }) }",
        "u.k { |x| Wrap.new.wrap { x.run { 1 } } }",
        "u.l(->(x) { x.run { 1 } })",
        "u.l(->(x) { x.take(-> { 1 }) })",
        "u.l(->(x) { Wrap.new.wrap { x.run { 1 } } })",
        // (A block that captures a variable.)
        "(n = 4; u.k { |x| x.run { n } })",
    ];
    let members = |x: &str, y: &str| {
        format!("class A\n  def initialize; end\n  def k(&b: ({x}) -> Int) -> Int = b.call({x}.new)\n  def l(f: ({x}) -> Int) -> Int = f.call({x}.new)\nend\n\
class B\n  def initialize; end\n  def k(&b: ({y}) -> Int) -> Int = b.call({y}.new)\n  def l(f: ({y}) -> Int) -> Int = f.call({y}.new)\nend\n")
    };
    for (x, y, refusal) in pairs {
        for call in inner {
            let src = format!("{pre}{}def go(u: A | B) -> Int = {call}\n", members(x, y));
            let out = common::diagnostics(&src);
            match refusal {
                None => assert!(out.is_empty(), "{x}, {y}, {call}: {out:?}"),
                Some(f) => {
                    let want = f(&copies, &voids, ["A", "B"]);
                    assert!(
                        out.iter().any(|d| d.contains(&want)),
                        "{x}, {y}, {call}\n{want}\n{out:?}"
                    );
                }
            }
        }
    }
    // A `&:name` inside the call's block.
    for (x, y, refused) in [
        ("RP", "RP2", None),
        ("RP", "RS", Some(("B", "A"))),
        ("RS", "RP", Some(("A", "B"))),
    ] {
        let src = format!(
            "{pre}{}def go(u: A | B) -> Int = u.k {{ |x| x.ask(&:size) }}\n",
            members(x, y)
        );
        let out = common::diagnostics(&src);
        match refused {
            None => assert!(out.is_empty(), "{x}, {y}: {out:?}"),
            Some((c, p)) => assert!(
                out.iter().any(|d| d.contains(&copies(c, p))),
                "{x}, {y}: {out:?}"
            ),
        }
    }
    // A `&:name` inside an argument's lambda.
    let src = format!(
        "{pre}{}def go(u: A | B) -> Int = u.l(->(x) {{ x.ask(&:size) }})\n",
        members("RP", "RS")
    );
    let out = common::diagnostics(&src);
    assert!(out.iter().any(|d| d.contains(&copies("B", "A"))), "{out:?}");
    // Three members: the first two alike, the third apart.
    let three =
        "class C3\n  def initialize; end\n  def k(&b: (RV) -> Int) -> Int = b.call(RV.new)\nend\n";
    let src = format!(
        "{pre}{}{three}def go(u: A | B | C3) -> Int = u.k {{ |x| x.run {{ 1 }} }}\n",
        members("RP", "RP2")
    );
    let out = common::diagnostics(&src);
    assert!(out.iter().any(|d| d.contains(&voids("C3", "A"))), "{out:?}");
    // The outermost node that is read differently is the one reported:
    // the call's own block before a block inside it.
    let outer = "class BV\n  def initialize; end\n  def k(&b: (RV) -> Void) -> Int\n    b.call(RV.new)\n    0\n  end\nend\n";
    let src = format!(
        "{pre}{}{outer}def go(u: A | BV) -> Int = u.k {{ |x| x.run {{ 1 }} }}\n",
        members("RP", "RP2")
    );
    let out = common::diagnostics(&src);
    assert_eq!(out.len(), 1, "{out:?}");
    assert!(out[0].contains(&voids("BV", "A")), "{out:?}");
    assert!(out[0].contains(" ^^^^^^^^^^^^^^^^^^^\n"), "{out:?}");
}

/// #2177: a `for` inside a call on a union receiver is lowered once, as
/// a loop (`each` calls, its value unused) or as a comprehension, so the
/// members' checks must read it alike. The matrix: what the members give
/// the block's parameter (`Array[Int]`, where an unused `for` is the
/// loop; `Result[Int, String]`, which has no `each`, where it is the
/// comprehension) by where the `for` stands (the call's block; a block
/// inside it; an argument's lambda) and whether its value is used (a
/// `for` whose value is used is the comprehension for every member:
/// accepted), in both orders, and three members; with a guard, nested,
/// and with the union as an outer `for`'s source; a member whose
/// comprehension does not check (its error alone); a member that never
/// reaches the `for` (refused all the same). Narrowed with `case`:
/// accepted. The loops of different classes (`Array`, `Range`, `Hash`,
/// a class with its own `each`) run in the fixture
/// `union_block_readings_2149`.
#[test]
fn the_members_of_a_union_read_a_for_in_the_call_alike_2177() {
    let pre = "def ok[T](x: T) -> Result[T, String] = Result::Ok.new(x)\n\
class Wrap\n  def initialize; end\n  def wrap(&b: () -> Int) -> Int = b.call\nend\n";
    let member = |name: &str, t: &str, v: &str| {
        format!("class {name}\n  def initialize; end\n  def e(&b: ({t}) -> Int) -> Int = b.({v})\n  def l(f: ({t}) -> Int) -> Int = f.({v})\nend\n")
    };
    let arr = |n: &str| member(n, "Array[Int]", "[7, 8]");
    let res = |n: &str| member(n, "Result[Int, String]", "ok(5)");
    let forms = |l: &str, c: &str| {
        format!("error: the `for` is a loop for {l} (`each` calls, its value unused) and a comprehension for {c} (`map` calls): a call on a union gives one block to every member, so the members must read it alike; narrow the receiver with `case` and write the `for` for each member apart")
    };
    let unused = "for j in xs\n      puts j\n    end\n    1";
    let used = "ys = for j in xs\n      j + 1\n    end\n    1";
    let calls = [
        "u.e { |xs|\n    FOR\n  }",
        "u.e { |xs|\n    Wrap.new.wrap {\n    FOR\n    }\n  }",
        "u.l(->(xs) {\n    FOR\n  })",
    ];
    // (the members' classes, the loop's and the comprehension's member:
    // none where the forms agree.)
    type Forms = Option<(&'static str, &'static str)>;
    let unions: [(&str, String, Forms); 5] = [
        ("A | A2", arr("A") + &arr("A2"), None),
        ("R | R2", res("R") + &res("R2"), None),
        ("A | R", arr("A") + &res("R"), Some(("A", "R"))),
        ("R | A", arr("A") + &res("R"), Some(("A", "R"))),
        (
            "A | A2 | R",
            arr("A") + &arr("A2") + &res("R"),
            Some(("A", "R")),
        ),
    ];
    for (union, classes, refused) in &unions {
        for call in calls {
            for (body, is_unused) in [(unused, true), (used, false)] {
                let call = call.replace("FOR", body);
                let src = format!("{pre}{classes}def go(u: {union}) -> Int\n  {call}\nend\n");
                let out = common::diagnostics(&src);
                match refused.filter(|_| is_unused) {
                    None => assert!(out.is_empty(), "{union}\n{call}\n{out:?}"),
                    Some((l, c)) => {
                        assert_eq!(out.len(), 1, "{union}\n{call}\n{out:?}");
                        assert!(out[0].contains(&forms(l, c)), "{union}\n{call}\n{out:?}");
                    }
                }
            }
        }
    }
    // A `for` inside a `for` whose source is the union itself (the
    // outer one's `each` form is the union call).
    let mixed = arr("A") + &res("R");
    let body = "def go(u: Array[Array[Int]] | Array[Result[Int, String]])\n  for x in u\n    for j in x\n      puts j\n    end\n  end\nend\n";
    let out = common::diagnostics(&format!("{pre}{body}"));
    assert_eq!(out.len(), 1, "{out:?}");
    assert!(
        out[0].contains(&forms("Array[Array[Int]]", "Array[Result[Int, String]]")),
        "{out:?}"
    );
    // (With a guard a `Result` has no comprehension: that member's own
    // error, alone.)
    let body = "def go(u: A | R) -> Int\n  u.e { |xs|\n    for j in xs when j > 1\n      puts j\n    end\n    1\n  }\nend\n";
    let out = common::diagnostics(&format!("{pre}{mixed}{body}"));
    assert_eq!(out.len(), 1, "{out:?}");
    assert!(
        out[0].contains("undefined method `filter` for Result[Int, String]"),
        "{out:?}"
    );
    // A member whose comprehension does not check has its own error,
    // and no reading to compare.
    let src = format!(
        "{pre}{}{}def go(u: A | R) -> Int\n  u.e {{ |xs|\n    for x in xs, j in x\n      puts j\n    end\n    1\n  }}\nend\n",
        member("A", "Array[Array[Int]]", "[[7]]"),
        member("R", "Array[Result[Int, String]]", "[ok(5)]")
    );
    let out = common::diagnostics(&src);
    assert_eq!(out.len(), 1, "{out:?}");
    assert!(
        out[0].contains("block returns Result[Nil, String]"),
        "{out:?}"
    );
    // A `for` one member never reaches (its source is `Nothing` there
    // after the test) is still read as a loop by that member's check,
    // and refused beside the member that reaches it as a comprehension:
    // more than the rule needs, on the refusing side (`case xs in
    // Result[Int, String]` is the way to write it).
    let src = format!(
        "{pre}{}{}def go(u: A | R) -> Int\n  u.e {{ |xs|\n    if xs\n      for j in xs\n        puts j\n      end\n    end\n    1\n  }}\nend\n",
        member("A", "Nil", "nil"),
        member("R", "Result[Int, String] | Nil", "ok(5)")
    );
    let out = common::diagnostics(&src);
    let errors: Vec<&String> = out.iter().filter(|d| d.contains(": error: ")).collect();
    assert_eq!(errors.len(), 1, "{out:?}");
    assert!(errors[0].contains(&forms("A", "R")), "{out:?}");
    // Narrowed: each member's `for` is written apart.
    let src = format!(
        "{pre}{}{}def go(u: A | R) -> Int\n  case u\n  in A then u.e {{ |xs|\n    {unused}\n  }}\n  in R then u.e {{ |xs|\n    {unused}\n  }}\n  end\nend\n",
        arr("A"),
        res("R")
    );
    let out = common::diagnostics(&src);
    assert!(out.is_empty(), "{out:?}");
}

/// #1728, (ii): `&:name` on a union whose undecided member has no method
/// of the name but a bounded extension's keeps it, deciding the member's
/// type as the call does: a later decision to another type is refused
/// (with the member's own to fall back on, the fixture
/// `symbol_proc_undecided_member_1728`, it is given up instead).
#[test]
fn a_symbol_procs_only_bounded_method_decides_an_undecided_member() {
    let src = "module D\n  extension Array[T <: Int]\n    def dbl -> Int = size\n  end\nend\nclass Foo\n  def initialize; end\n  def dbl -> Int = 7\nend\nusing D\nc = []\nx = true ? Foo.new : c\nputs [x].map(&:dbl)\nc = c.push(\"y\")\n";
    let out = common::diagnostics(src);
    assert_eq!(out.len(), 1, "{out:?}");
    assert!(
        out[0]
            .contains(":14:5: error: cannot assign Array[Int | String] to `c` of type Array[Int]"),
        "{out:?}"
    );
}

/// #585: a `super` that would take a method of an extension reaching its
/// own back (no order between them) is an error at the `super`: two
/// top-level extensions, two scoped ones whose modules `using` each other,
/// and two extensions of one class in the same module (siblings).
#[test]
fn super_between_extensions_reaching_each_other_is_refused() {
    for src in ["class A\n  def initialize; end\nend\nextension A\n  def f(x: Int) -> String = \"T1/\" + super(x, x)\nend\nextension A\n  def f(x: Int, y: Int) -> String = \"T2/\" + super(x)\nend\nputs A.new.f(1, 2).size\n", "class A\n  def initialize; end\n  def f(x: Int) -> String = \"A\"\nend\nmodule Y\n  using X\n  extension A\n    def f(x: Int) -> String = \"Y/\" + super(x)\n  end\nend\nmodule X\n  using Y\n  extension A\n    def f(x: Int) -> String = \"X/\" + super(x)\n  end\nend\nmodule Z\n  using X\n  def self.go -> String = A.new.f(1)\nend\nputs Z.go.size\n"] {
        let out = common::diagnostics(src);
        assert!(
            out.iter().any(|d| d.contains("which reaches this one back: there is no order between them")),
            "{src}\n{out:?}"
        );
    }
    let sib = "class A\n  def initialize; end\n  def f(x: Int) -> String = \"A\"\nend\nmodule Both\n  extension A\n    def f(x: Int) -> String = \"E1/\" + super(x)\n  end\n  extension A\n    def f(x: Int) -> String = \"E2\"\n  end\nend\nmodule Z\n  using Both\n  def self.go -> String = A.new.f(1)\nend\n";
    let out = common::diagnostics(sib);
    assert!(
        out.iter()
            .any(|d| d.contains("which reaches this one back")),
        "{out:?}"
    );
}

/// #585: extensions in one cycle hide none of each other (three in a
/// cycle, all reached by a fourth: no order, the ambiguity), and a cycle's
/// candidate tied with another (a sibling and an unordered other) makes
/// the `super` an error rather than being left out.
#[test]
fn cycles_hide_nothing_and_ties_with_them_are_errors() {
    let out = common::diagnostics("# Y -> W -> V -> Y (a cycle, each reaching the next directly only);\n# X reaches all three and is outside the cycle.\nclass A\n  def initialize; end\n  def f(x: Int) -> String = \"A\"\nend\nmodule Y\n  using W\n  extension A\n    def f(x: Int) -> String = \"Y\"\n  end\nend\nmodule W\n  using V\n  extension A\n    def f(x: Int) -> String = \"W\"\n  end\nend\nmodule V\n  using Y\n  extension A\n    def f(x: Int) -> String = \"V\"\n  end\nend\nmodule X\n  using Y\n  using W\n  using V\n  extension A\n    def f(x: Int) -> String = \"X/\" + super(x)\n  end\nend\nmodule Z\n  using X\n  def self.go -> String = A.new.f(1)\nend\nputs Z.go\n");
    assert!(
        out.iter()
            .any(|d| d.contains("the call of `f` is ambiguous")),
        "{out:?}"
    );
    let out = common::diagnostics("class A\n  def initialize; end\n  def f(x: Int) -> String = \"A\"\nend\nmodule V\n  extension A\n    def f(x: Int) -> String = \"V\"\n  end\nend\nmodule N\n  extension A\n    def f(x: Int) -> String = \"Y\"\n  end\n  using V\n  extension A\n    def f(x: Int) -> String = \"X/\" + super(x)\n  end\nend\nmodule Z\n  using N\n  def self.go -> String = \"ok\"\nend\nputs Z.go\n");
    assert!(
        out.iter()
            .any(|d| d.contains("which reaches this one back")),
        "{out:?}"
    );
}

/// #1838: the run-time table's assumption (a conditional extension's
/// bound taken as met where a generic subclass reaches the target at its
/// own parameters) is that table's alone: statically, a generic subclass,
/// a variant, a scoped extension's subclass and the approximation's class
/// are no members of the module at bare arguments (a `K <: M` bound on a
/// `K` only in `Type[K]`, where #1868 lets it be bare; `Type[M]`, an `M`
/// local; a class-level bound is not reached, the bare class at `new`
/// being refused first, #1868), constants resolve as
/// before, and the approximation's class is refused at `is_a?` (`H[T] <
/// AG2[T, String]`, a member of the table though no `H` is an `M`,
/// quarz#1847). The programs of quarz-lean's review of #1848.
#[test]
fn a_generic_subclass_stays_out_of_a_conditional_module_statically_1838() {
    let cases: [(&str, &str); 11] = [
        ("module M\n  abstract def k -> Int\n  def twice -> Int = k * 2\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\nextension AG[T <: Int]\n  include M\n  def k -> Int = mv\nend\nclass AT[T] < AG[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\ndef f[K <: M](k: Type[K]) -> String = k.name\nputs f(AT)\n", "type argument AT for `K` does not satisfy the bound M"),
        ("module M\n  abstract def k -> Int\n  def twice -> Int = k * 2\nend\nenum Opt[T]\n  variant Som(v: T)\n  variant Non\nend\nextension Opt[T <: Int]\n  include M\n  def k -> Int\n    case self\n    in Opt::Som(v: a) then a\n    else 0\n    end\n  end\nend\ndef f[K <: M](k: Type[K]) -> String = k.name\nputs f(Opt::Som)\n", "type argument Opt::Som for `K` does not satisfy the bound M"),
        ("module M\n  abstract def k -> Int\n  def twice -> Int = k * 2\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\nextension AG[T <: Int]\n  include M\n  def k -> Int = mv\nend\nclass AT[T] < AG[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nclass Holder[K <: M]\n  @v: K\n  def initialize(k: Type[K], @v: K); end\n  def go -> Int = @v.twice\nend\nputs Holder.new(AT, AT.new(\"s\")).go\nks: Array[Type[M]] = [AT]\ndef mk[K <: M](k: Type[K]) -> Array[K] = []\nxs = mk(AT) + [AT.new(\"s\")]\nputs xs.map { |e| e.twice }.sum\n", "`K` cannot be `AT` here, a generic class written without its type arguments, since `K` is the parameter of the class made: write them (as `AT[String]`)"),
        ("module M\n  abstract def k -> Int\n  def twice -> Int = k * 2\nend\nclass Box[T]\n  @v: T\n  def initialize(@v: T); end\n  def v -> T = @v\nend\nclass Sub[T] < Box[T]\nend\nmodule Scope\n  extension Box[T <: Int]\n    include M\n    def k -> Int = v\n  end\nend\nusing Scope\ndef f[K <: M](k: Type[K]) -> String = k.name\nputs f(Sub)\n", "type argument Sub for `K` does not satisfy the bound M"),
        ("module M\n  abstract def k -> Int\n  def twice -> Int = k * 2\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\nextension AG[T <: Int]\n  include M\n  def k -> Int = mv\nend\nclass AX[T] < AG[Array[T]]\n  @x: Array[T]\n  def initialize(@x: Array[T]); end\n  def mv -> Array[T] = @x\nend\nputs AX <= M\ndef f[K <: M](k: Type[K]) -> String = k.name\nputs f(AX)\n", "type argument AX for `K` does not satisfy the bound M"),
        ("module M\n  include Comparable[M]\n  abstract def k -> Int\n  def <=>(o: M) -> Int = k <=> o.k\n  def hello -> String = \"hello #{k}\"\nend\nclass G[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nextension G[T <: Int]\n  include M\n  def k -> Int = mv\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\nextension AG[T <: Int]\n  include M\n  def k -> Int = mv\nend\nclass AT[T] < AG[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nclass AI < AG[Int]\n  def mv -> Int = 3\nend\nclass AS < AG[String]\n  def mv -> String = \"s\"\nend\nk: Type[M] = AT\nputs k\n", "cannot assign Type[AT] to `k` of type Type[M]"),
        ("module M\n  include Comparable[M]\n  abstract def k -> Int\n  def <=>(o: M) -> Int = k <=> o.k\n  def hello -> String = \"hello #{k}\"\nend\nclass G[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nextension G[T <: Int]\n  include M\n  def k -> Int = mv\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\nextension AG[T <: Int]\n  include M\n  def k -> Int = mv\nend\nclass AT[T] < AG[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nclass AI < AG[Int]\n  def mv -> Int = 3\nend\nclass AS < AG[String]\n  def mv -> String = \"s\"\nend\ndef g(k: Type[M]) -> String = k.to_s\nputs g(AT)\n", "argument `k` of g(k: Type[M]) -> String expects Type[M] but found Type[AT]"),
        ("module M\n  include Comparable[M]\n  abstract def k -> Int\n  def <=>(o: M) -> Int = k <=> o.k\n  def hello -> String = \"hello #{k}\"\nend\nclass G[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nextension G[T <: Int]\n  include M\n  def k -> Int = mv\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\nextension AG[T <: Int]\n  include M\n  def k -> Int = mv\nend\nclass AT[T] < AG[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nclass AI < AG[Int]\n  def mv -> Int = 3\nend\nclass AS < AG[String]\n  def mv -> String = \"s\"\nend\nxs: Array[Type[M]] = [AT, AI]\nputs xs.size\n", "array elements have type Type[AT] | Type[AI] but Type[M] was expected"),
        ("module M\n  abstract def k -> Int\n  def twice -> Int = k * 2\nend\nenum Opt[T]\n  variant Som(v: T)\n  variant Non\nend\nextension Opt[T <: Int]\n  include M\n  def k -> Int\n    case self\n    in Opt::Som(v: a) then a\n    else 0\n    end\n  end\nend\nx: M = Opt::Non\nputs x.twice\n", "cannot assign Opt::Non to `x` of type M"),
        ("module M\n  LIMIT = 2\n  abstract def k -> Int\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\nextension AG[T <: Int]\n  include M\n  def k -> Int = mv\nend\nclass AT[T] < AG[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\n  def lim2 -> Int = LIMIT\nend\nputs AT.new(\"s\").lim2\nputs AT::LIMIT\nputs AG::LIMIT\n", "unknown constant `LIMIT`"),
        ("module M\n  abstract def k -> Int\n  def hello -> String = \"hello #{k}\"\nend\nabstract class AG2[A, B]\n  abstract def a -> A\n  abstract def b -> B\nend\nextension AG2[A <: Int, B <: Int]\n  include M\n  def k -> Int = a + b\nend\nclass H[T] < AG2[T, String]\n  @x: T\n  def initialize(@x: T); end\n  def a -> T = @x\n  def b -> String = \"b\"\nend\nx: H[Int] = H.new(4)\nputs x.is_a?(M)\n", "`is_a?` cannot check at run time that a value of type H[Int] is a M"),
    ];
    for (src, want) in cases {
        let out = common::diagnostics(src);
        assert!(out.iter().any(|d| d.contains(want)), "{src}\n{out:?}");
    }
}

/// #1838 (a), decided 2026-12-15: a conditional extension's include is
/// held to every class the run-time table makes a member of what it
/// brings by assuming its bounds (`World::reached_by_assumption`): a
/// generic subclass at its own parameters, a class between, a subclass of
/// it, a generic enum's variant, the approximation's class (`AX[T] <
/// AG[Array[T]]`). Such a class may have no other conformance to a module
/// the include brings: its own `include` (of the module, of one the
/// extension's module includes, of one that includes it) or its own
/// unconditional extension, on either side; each pair in both orders of
/// declaration, one error each. A class's own conditional extension is
/// that extension's error (#1340), reported once. The target's own
/// include counts where the extension declares a method of the module's
/// name and side (T2, #1850): its own method, an abstract one the class
/// implements, a class method, another signature. An abstract method of
/// the module whose only implementation is a brought module's, for a
/// concrete subclass of an abstract target: refused as not implemented
/// (main too). The accepted cells are the fixture
/// `conditional_reached_classes_1838.qz`; two files and another cog are
/// tests/cogs.rs `a_conditional_extension_holds_the_classes_it_reaches_across_cogs_1838`.
#[test]
fn a_conditional_extension_holds_the_classes_it_reaches_1838() {
    let pre = "module N\n  def hi -> String = \"N#hi\"\nend\nmodule N2\n  include N\nend\nmodule M\n  include N\n  abstract def k -> Int\n  override def hi -> String = \"M#hi #{k + 1}\"\nend\nmodule MM\n  include M\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\n";
    let ext = "extension AG[T <: Int]\n  include M\n  def k -> Int = mv\nend\n";
    let cells: [(&str, &str); 7] = [
        ("class AT[T] < AG[T]\n  include N\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\n", "`AT` already conforms to `N` through its own `include`: a top-level `extension AG` cannot bring it (`M` brings it), as it reaches `AT` below its target"),
        ("class AT[T] < AG[T]\n  include N2\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\n", "`AT` already conforms to `N` through its own `include`: a top-level `extension AG` cannot bring it (`M` brings it), as it reaches `AT` below its target"),
        ("class AT[T] < AG[T]\n  include MM\n  def k -> Int = 0\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\n", "`AT` already conforms to `M` through its own `include`: a top-level `extension AG` cannot bring it, as it reaches `AT` below its target"),
        ("class AT[T] < AG[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nextension AT[T]\n  include N\nend\n", "`AT` already conforms to `N` through a top-level `extension AT`: a top-level `extension AG` cannot bring it (`M` brings it), as it reaches `AT` below its target"),
        ("class AB[T] < AG[T]\n  include N\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nclass AT[T] < AB[T]\n  def initialize(x: T); super(x); end\nend\n", "`AB` already conforms to `N` through its own `include`: a top-level `extension AG` cannot bring it (`M` brings it), as it reaches `AB` below its target"),
        ("class AT[T] < AG[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nclass AU[T] < AT[T]\n  include N\n  def initialize(x: T); super(x); end\nend\n", "`AU` already conforms to `N` through its own `include`: a top-level `extension AG` cannot bring it (`M` brings it), as it reaches `AU` below its target"),
        ("class AX[T] < AG[Array[T]]\n  include N\n  @x: Array[T]\n  def initialize(@x: Array[T]); end\n  def mv -> Array[T] = @x\nend\n", "`AX` already conforms to `N` through its own `include`: a top-level `extension AG` cannot bring it (`M` brings it), as it reaches `AX` below its target"),
    ];
    for (class, want) in cells {
        for src in [format!("{pre}{ext}{class}"), format!("{pre}{class}{ext}")] {
            let out = common::diagnostics(&src).join("\n");
            assert!(out.contains(want), "{src}\n{out}");
            assert_eq!(out.matches("error:").count(), 1, "{src}\n{out}");
        }
    }
    let whole: [(&str, &str); 8] = [
        ("module N\n  def hi -> String = \"N#hi\"\nend\nmodule M\n  include N\n  abstract def k -> Int\n  override def hi -> String = \"M#hi #{k + 1}\"\nend\nenum Opt[T]\n  variant Som(v: T)\n  variant Non\nend\nextension Opt[T <: Int]\n  include M\n  def k -> Int = 1\nend\nextension Opt::Som[T]\n  include N\nend\n", "`Opt::Som` already conforms to `N` through a top-level `extension Opt::Som`: a top-level `extension Opt` cannot bring it (`M` brings it), as it reaches `Opt::Som` below its target"),
        ("module N\n  def self.tag -> String = \"N.tag\"\n  def hi -> String = \"N#hi\"\nend\nmodule M\n  include N\n  abstract def k -> Int\n  override def self.tag -> String = \"M.tag\"\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\nextension AG[T <: Int]\n  include M\n  def k -> Int = mv\nend\nclass AT[T] < AG[T]\n  include N\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\n", "`AT` already conforms to `N` through its own `include`: a top-level `extension AG` cannot bring it (`M` brings it), as it reaches `AT` below its target"),
        ("module N\n  def hi -> String = \"N#hi\"\nend\nmodule M\n  include N\n  abstract def k -> Int\n  override def hi -> String = \"M#hi #{k + 1}\"\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\nextension AG[T <: Int]\n  include M\n  def k -> Int = mv\nend\nclass AT[T] < AG[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\ndef n(x: N) -> String = x.hi\nextension AT[T <: String]\n  include N\nend\n", "`AT` already conforms to `N` through a top-level `extension AG`: a conditional extension cannot include it again"),
        ("module M\n  def hello -> String = \"M#hello\"\nend\nmodule M2\n  include M\nend\nclass G[T]\n  include M\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nextension G[T <: Int]\n  include M2\n  def hello -> String = \"ext #{mv + 1}\"\nend\n", "`G` already conforms to `M` through its own `include`: a conditional extension cannot include it again (`M2` brings it)"),
        ("module M\n  abstract def k -> Int\n  def hello -> String = \"M#hello #{k}\"\nend\nmodule M2\n  include M\nend\nclass G[T]\n  include M\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\n  def k -> Int = 0\nend\nextension G[T <: Int]\n  include M2\n  def k -> Int = mv + 1\nend\n", "`G` already conforms to `M` through its own `include`: a conditional extension cannot include it again (`M2` brings it)"),
        ("module M\n  def self.tag -> String = \"M.tag\"\n  def hello -> String = \"M#hello\"\nend\nmodule M2\n  include M\nend\nclass G[T]\n  include M\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nextension G[T <: Int]\n  include M2\n  def self.tag -> String = \"ext.tag\"\nend\n", "`G` already conforms to `M` through its own `include`: a conditional extension cannot include it again (`M2` brings it)"),
        ("module M\n  def hello(n: Int) -> String = \"M#hello\"\nend\nmodule M2\n  include M\nend\nclass G[T]\n  include M\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nextension G[T <: Int]\n  include M2\n  def hello(s: String) -> String = \"ext #{mv + 1}\"\nend\n", "`G` already conforms to `M` through its own `include`: a conditional extension cannot include it again (`M2` brings it)"),
        ("module X\n  abstract def name -> String\n  def greet -> String = \"hi #{name}\"\nend\nmodule M2\n  include X\n  def name -> String = \"M2\"\nend\nabstract class G[T]\n  include X\n  abstract def mv -> T\nend\nextension G[T <: Int]\n  include M2\nend\nclass GS[T] < G[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\n", "`GS` must implement `name` (abstract in `X`)"),
    ];
    // After round two: a reached class's membership answers `<=` and
    // `in M` where the type's arguments are inside the bounds; it is not
    // a type a test can narrow to from outside them.
    let whole: Vec<(&str, &str)> = whole
        .into_iter()
        .chain([
            (
                "module N\n  def hi -> String = \"N#hi\"\nend\nmodule M\n  include N\n  abstract def k -> Int\n  override def hi -> String = \"M#hi #{k + 1}\"\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\nextension AG[T <: Int]\n  include M\n  def k -> Int = mv\nend\nclass AT[T] < AG[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\ndef f(x: Object) -> String\n  case x\n  in M then x.hi\n  else \"other\"\n  end\nend\n",
                "`in` cannot check at run time that a value of type AT[T] is a M",
            ),
            (
                "module N\n  def hi -> String = \"N#hi\"\nend\nmodule M\n  include N\n  abstract def k -> Int\n  override def hi -> String = \"M#hi #{k + 1}\"\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\nextension AG[T <: Int]\n  include M\n  def k -> Int = mv\nend\nclass AT[T] < AG[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\ndef h[K <: M](c: Type[K]) -> Int = 1\nc: Type[Object] = AT[String]\nif c <= M\n  puts h(c)\nend\n",
                "type argument AT[String] for `K` does not satisfy the bound M",
            ),
        ])
        .collect();
    // Two includes of the extension bringing the same module: one error.
    let whole: Vec<(&str, &str)> = whole
        .into_iter()
        .chain([(
            "module N\n  def hi -> String = \"N#hi\"\nend\nmodule M\n  include N\n  abstract def k -> Int\n  override def hi -> String = \"M#hi #{k + 1}\"\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\nmodule MB\n  include N\n  def other -> Int = 1\nend\nextension AG[T <: Int]\n  include M\n  include MB\n  def k -> Int = mv\nend\nclass AT[T] < AG[T]\n  include N\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\n",
            "`AT` already conforms to `N` through its own `include`: a top-level `extension AG` cannot bring it (`MB` brings it), as it reaches `AT` below its target",
        )])
        .collect();
    for (src, want) in whole {
        let out = common::diagnostics(src).join("\n");
        assert!(out.contains(want), "{src}\n{out}");
        assert_eq!(out.matches("error:").count(), 1, "{src}\n{out}");
    }
}

/// #1864 (decided 2026-12-15, option 1): an appended conditional extension
/// (here scoped; a library's extension of another cog's class is tests/cogs.rs
/// `an_appended_conditional_extension_holds_the_classes_it_reaches_across_cogs_1864`)
/// is held, below its target, to an appended unconditional extension's
/// conformance: both in one scope module (the issue's reproducer, which
/// faults on main), in two, of a class between, through a module that
/// includes the other's; whatever the extension declares (only a
/// requirement of its module, only another method, a class method), a
/// generic enum's variant (main prints the extension's method for a
/// `String` payload), and a class-side call through `Type[K]`. One error
/// each, at the conditional extension. The accepted cells are the fixture
/// `conditional_appended_extension_1864.qz`.
#[test]
fn an_appended_conditional_extension_holds_the_classes_it_reaches_1864() {
    for (src, want) in [
        ("module N\n  def hi -> String = \"N#hi\"\nend\nmodule M\n  include N\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\nclass AT[T] < AG[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nmodule Scope\n  extension AG[T <: Int]\n    include M\n    def hi -> String = \"ext#hi #{mv + 1}\"\n  end\n  extension AT[T]\n    include N\n  end\nend\nusing Scope\ndef n(x: N) -> String = x.hi\nputs n(AT.new(1))\nputs n(AT.new(\"s\"))\n", "`AT` already conforms to `N` through `extension AT` in `Scope`: `extension AG` in `Scope` cannot bring it (`M` brings it), as it reaches `AT` below its target"),
        ("module N\n  def hi -> String = \"N#hi\"\nend\nmodule M\n  include N\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\nclass AT[T] < AG[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nmodule S1\n  extension AG[T <: Int]\n    include M\n    def hi -> String = \"ext#hi #{mv + 1}\"\n  end\nend\nmodule S2\n  extension AT[T]\n    include N\n  end\nend\nusing S2\ndef n(x: N) -> String = x.hi\nputs n(AT.new(1))\nputs n(AT.new(\"s\"))\n", "`AT` already conforms to `N` through `extension AT` in `S2`: `extension AG` in `S1` cannot bring it (`M` brings it), as it reaches `AT` below its target"),
        ("module N\n  def hi -> String = \"N#hi\"\nend\nmodule M\n  include N\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\nabstract class AM[T] < AG[T]\nend\nclass AT[T] < AM[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nmodule Scope\n  extension AG[T <: Int]\n    include M\n    def hi -> String = \"ext#hi #{mv + 1}\"\n  end\n  extension AM[T]\n    include N\n  end\nend\nusing Scope\ndef n(x: N) -> String = x.hi\nputs n(AT.new(1))\nputs n(AT.new(\"s\"))\n", "`AM` already conforms to `N` through `extension AM` in `Scope`: `extension AG` in `Scope` cannot bring it (`M` brings it), as it reaches `AM` below its target"),
        ("module N\n  def hi -> String = \"N#hi\"\nend\nmodule M\n  include N\nend\nmodule N2\n  include N\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\nclass AT[T] < AG[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nmodule Scope\n  extension AG[T <: Int]\n    include M\n    def hi -> String = \"ext#hi #{mv + 1}\"\n  end\n  extension AT[T]\n    include N2\n  end\nend\nusing Scope\ndef n(x: N) -> String = x.hi\nputs n(AT.new(1))\nputs n(AT.new(\"s\"))\n", "`AT` already conforms to `N` through `extension AT` in `Scope`: `extension AG` in `Scope` cannot bring it (`M` brings it), as it reaches `AT` below its target"),
        ("module N\n  def hi -> String = \"N#hi\"\nend\nmodule M\n  include N\n  abstract def v -> Int\n  override def hi -> String = \"M#hi #{v}\"\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\nclass AT[T] < AG[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nmodule Scope\n  extension AG[T <: Int]\n    include M\n    def v -> Int = mv + 1\n  end\n  extension AT[T]\n    include N\n  end\nend\nusing Scope\ndef n(x: N) -> String = x.hi\nputs n(AT.new(1))\nputs n(AT.new(\"s\"))\ndef m(x: M) -> String = x.hi\nputs m(AT.new(1))\n", "`AT` already conforms to `N` through `extension AT` in `Scope`: `extension AG` in `Scope` cannot bring it (`M` brings it), as it reaches `AT` below its target"),
        ("module N\n  def hi -> String = \"N#hi\"\nend\nmodule M\n  include N\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\nclass AT[T] < AG[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nmodule Scope\n  extension AG[T <: Int]\n    include M\n    def other -> String = \"ext#other #{mv + 1}\"\n  end\n  extension AT[T]\n    include N\n  end\nend\nusing Scope\ndef n(x: N) -> String = x.hi\nputs n(AT.new(1))\nputs n(AT.new(\"s\"))\n", "`AT` already conforms to `N` through `extension AT` in `Scope`: `extension AG` in `Scope` cannot bring it (`M` brings it), as it reaches `AT` below its target"),
        ("module N\n  def self.tag -> String = \"N.tag\"\n  def hi -> String = \"N#hi\"\nend\nmodule M\n  include N\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\nclass AT[T] < AG[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nmodule Scope\n  extension AG[T <: Int]\n    include M\n    def self.tag -> String = \"ext.tag\"\n  end\n  extension AT[T]\n    include N\n  end\nend\nusing Scope\ndef n(x: N) -> String = x.hi\nputs n(AT.new(1))\nputs n(AT.new(\"s\"))\nputs AT.tag\n", "`AT` already conforms to `N` through `extension AT` in `Scope`: `extension AG` in `Scope` cannot bring it (`M` brings it), as it reaches `AT` below its target"),
        ("module N\n  def hi -> String = \"N#hi\"\nend\nmodule M\n  include N\nend\nenum Opt[T]\n  variant Som(v: T)\n  variant Non\nend\nmodule Scope\n  extension Opt[T <: Int]\n    include M\n    def hi -> String = \"ext#hi\"\n  end\n  extension Opt::Som[T]\n    include N\n  end\nend\nusing Scope\ndef n(x: N) -> String = x.hi\nputs n(Opt::Som.new(1))\nputs n(Opt::Som.new(\"s\"))\n", "`Opt::Som` already conforms to `N` through `extension Opt::Som` in `Scope`: `extension Opt` in `Scope` cannot bring it (`M` brings it), as it reaches `Opt::Som` below its target"),
        ("module N\n  def self.tag -> String = \"N.tag\"\n  def hi -> String = \"N#hi\"\nend\nmodule M\n  include N\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\nclass AT[T] < AG[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nmodule Scope\n  extension AG[T <: Int]\n    include M\n    def self.tag -> String = \"ext.tag\"\n  end\n  extension AT[T]\n    include N\n  end\nend\nusing Scope\ndef tag_of[K <: N](c: Type[K]) -> String = c.tag\nputs tag_of(AT[Int])\nputs tag_of(AT[String])\n", "`AT` already conforms to `N` through `extension AT` in `Scope`: `extension AG` in `Scope` cannot bring it (`M` brings it), as it reaches `AT` below its target"),
    ] {
        let out = common::diagnostics(src).join("\n");
        assert!(out.contains(want), "{src}\n{out}");
        assert_eq!(out.matches("error:").count(), 1, "{src}\n{out}");
    }
}

/// #1873 (#1881's review, F2 and F3): a class's include pairs and its
/// `override` word are checked in both views, the class's declaration view
/// (what a call written there runs) and the run-time one (the table, which
/// a scoped extension anywhere may change), refusing if either does. With
/// a scoped `extension Foo; include Showy` making `AF < AG[Foo]` an `M` at
/// run time, `class C < AF; include M` keeps main's two refusals (x09), and
/// `override def k` in `AF` main's third (x07); `AF#get` against the
/// conditional module's `get`, which only the run-time view pairs, is
/// refused (v07), on the class side too (z03).
#[test]
fn a_classs_include_pairs_are_checked_in_both_views_1873() {
    let x09 = r##"module Showy
  def show -> String = "showy"
end
module M
  def k -> Object = "a string from M#k"
end
abstract class AG[T]
  abstract def mv -> T
end
extension AG[T <: Showy]
  include M
end
class Foo
  def initialize; end
end
module S
  extension Foo
    include Showy
  end
end
class AF < AG[Foo]
  def initialize; end
  def mv -> Foo = Foo.new
  def k -> Int = 7
end
class C < AF
  include M
  def initialize; end
end
def viaaf(x: AF) -> Int = x.k + 1
def viac(x: C) -> String = "#{x.k}"
def viam(x: Object) -> String
  case x
  in M then "m #{x.k}"
  else "other"
  end
end
def inside(x: C) -> Int
  using S
  x.k + 1
end
class E < C
  def initialize; end
end
puts viaaf(C.new), viac(C.new), viam(C.new), inside(C.new), viac(E.new), inside(E.new)
"##;
    let x07 = r##"module Showy
  def show -> String = "showy"
end
module M
  def k -> Object = "a string from M#k"
end
abstract class AG[T]
  abstract def mv -> T
end
extension AG[T <: Showy]
  include M
end
class Foo
  def initialize; end
end
module S
  extension Foo
    include Showy
  end
end
class AF < AG[Foo]
  def initialize; end
  def mv -> Foo = Foo.new
  override def k -> Int = 7
end
class C < AF
  include M
  def initialize; end
end
def viaaf(x: AF) -> Int = x.k + 1
puts viaaf(AF.new)
puts viaaf(C.new)
"##;
    let v07 = r##"module Showy
  def show -> String = "showy"
end
module Getter
  abstract def get -> Int
end
abstract class AG[T]
  abstract def mv -> T
end
extension AG[T <: Showy]
  include Getter
  def get -> Int = 1
end
class Foo
  def initialize; end
end
module S
  extension Foo
    include Showy
  end
end
class AF < AG[Foo]
  def initialize; end
  def mv -> Foo = Foo.new
  def get -> String = "str"
end
def a(x: AG[Foo]) -> Int
  using S
  b: Getter = x
  b.get + 1
end
def o(x: Object) -> String
  case x
  in Getter then "getter #{x.get + 1}"
  else "other"
  end
end
puts a(AF.new)
puts o(AF.new)
"##;
    let z03 = r##"module Showy
  def show -> String = "showy"
end
module M
  abstract def self.tag -> String
  def self.twice -> String = "#{tag}#{tag}"
end
abstract class AG[T]
  abstract def mv -> T
end
extension AG[T <: Showy]
  include M
  def self.tag -> String = "ext.tag"
end
class Foo
  def initialize; end
end
module S
  extension Foo
    include Showy
  end
end
class AF < AG[Foo]
  def initialize; end
  def mv -> Foo = Foo.new
  def self.tag -> Int = 7
end
class AI < AG[Int]
  def initialize; end
  def mv -> Int = 1
end
def t(x: Type[Object]) -> String
  case x
  in Type[M] then "M: #{x.tag} #{x.twice}"
  else "not M"
  end
end
def u(x: Object) -> String
  c = x.class
  if c.is_a?(Type[M])
    "M: #{c.tag}"
  else
    "not M"
  end
end
puts t(AF), t(AI), t(Foo)
puts u(AF.new), u(AI.new)
def inside -> String
  using S
  k: Type[M] = AF
  "#{k.tag} #{k.twice}"
end
puts inside
"##;
    let ret =
        "`k` returns Object but `AF#k`, which it overrides in `C`, which includes `M`, returns Int";
    let body = "`include M` makes `M#k` replace `AF#k`, which has a body: a module's method does not replace a superclass's";
    let word = "`override def k`, but `AF` inherits no method `k` to replace";
    for (src, wants) in [
        (x09, vec![ret, body]),
        (x07, vec![ret, body, word]),
        (
            v07,
            vec!["`get` returns String but `Getter#get`, which it overrides, returns Int"],
        ),
        (
            z03,
            vec!["`tag` returns Int but `M.tag`, which it overrides, returns String"],
        ),
    ] {
        let out = common::diagnostics(src).join("\n");
        for want in &wants {
            assert!(out.contains(want), "{src}\n{out}");
        }
        assert_eq!(out.matches("error:").count(), wants.len(), "{src}\n{out}");
    }
}

/// #515: a run-time test of a module an extension with bounds brings is
/// refused wherever the value may be of a class whose answer depends on
/// type arguments the run time does not see: each written form, a call
/// on a union, `!` on a union; a subclass seen through its superclass. (A
/// test that holds statically, `D[Int]` a `B` through `C[T <: Int]`, is
/// accepted since #1838: the run-time table carries `B` to `D`, and
/// answers true.)
#[test]
fn runtime_tests_the_class_does_not_answer_are_refused() {
    let base = "module Num\n  def n -> Int = 1\n  def ! -> Bool = true\nend\nmodule N2\n  def n -> Int = 2\n  def ! -> Bool = false\nend\nclass Box[T]\n  include N2\n  @v: T\n  def initialize(@v: T); end\nend\nextension Box[T <: Int]\n  include Num\nend\n";
    let cases = [
        (
            "def f(x: Object) -> Bool = x.is_a?(Num)\n",
            "`is_a?` cannot check at run time",
        ),
        (
            "def f(x: Object) -> Num = x.as(Num)\n",
            "`as` cannot check at run time",
        ),
        (
            "def f(x: Object) -> Num? = x.as?(Num)\n",
            "`as?` cannot check at run time",
        ),
        (
            "def f(x: Object) -> Int\n  case x\n  when Num then 1\n  else 0\n  end\nend\n",
            "`when` cannot check at run time",
        ),
        (
            "def f(x: Object) -> Int\n  case x\n  in Num then 1\n  else 0\n  end\nend\n",
            "`in` cannot check at run time",
        ),
        (
            "def f(x: Num | N2) -> Int = x.n\n",
            "a call on a union cannot check at run time",
        ),
        (
            "def f(x: Num | N2) -> Bool = !x\n",
            "cannot check at run time",
        ),
    ];
    for (body, want) in cases {
        let src = format!("{base}{body}");
        let out = common::diagnostics(&src);
        assert!(
            out.iter()
                .any(|d| d.contains(want) && d.contains("the run time sees only the class `Box`")),
            "{src}\n{out:?}"
        );
    }
    // Statically true, and the run time answers so since #1838: `D` is a
    // member of `B` in the bare table, as `C` is.
    let d = "module B\n  def it -> String = \"B\"\nend\nclass C[T]\n  def initialize; end\nend\nextension C[T <: Int]\n  include B\nend\nclass D[T] < C[T]\n  def initialize; end\nend\ndef f(x: D[Int]) -> Bool = x.is_a?(B)\n";
    let out = common::diagnostics(d);
    assert!(out.is_empty(), "{out:?}");
    // A subclass outside the bound, which the bare table now holds a
    // member too: refused, as its target is (#1838).
    for ty in ["D[String]", "D[String] | Int"] {
        let src = d.replace("x: D[Int]", &format!("x: {ty}"));
        let out = common::diagnostics(&src);
        assert!(
            out.iter().any(|m| m.contains(
                "a value of type D[String] is a B: the run time sees only the class `D`"
            )),
            "{src}\n{out:?}"
        );
    }
    // (Dropped since rule B: a module type whose arguments fix the answer
    // through `extension Seq[T <: Int]; include Num`; an extension of a
    // module cannot include.)
    // An abstract target: a value typed `AG[String]` is of a subclass,
    // answered exactly (false) while no generic subclass was a member;
    // refused since #1838 made `AT` one (each written form; `as?` would
    // hand out an `M`).
    let abs = "module M\n  def tag -> String = \"m\"\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\nextension AG[T <: Int]\n  include M\nend\nclass AT[T] < AG[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\n";
    for (form, word) in [
        ("x.is_a?(M)", "is_a?"),
        ("case x\n  in M then true\n  else false\n  end", "in"),
        ("x.as?(M).nil?", "as?"),
    ] {
        let src = format!("{abs}def f(x: AG[String]) -> Bool\n  {form}\nend\n");
        let out = common::diagnostics(&src);
        assert!(
            out.iter().any(
                |m| m.contains(&format!("`{word}` cannot check at run time"))
                    && m.contains("is a M: the run time sees only the class")
            ),
            "{src}\n{out:?}"
        );
    }
    // A subclass whose arguments the static type does not fix.
    let sub = "module Num\n  def n -> Int = 1\nend\nclass Base\nend\nclass Sub[T] < Base\n  @v: T\n  def initialize(@v: T); end\nend\nextension Sub[T <: Int]\n  include Num\nend\ndef f(x: Base) -> Bool = x.is_a?(Num)\n";
    let out = common::diagnostics(sub);
    assert!(
        out.iter()
            .any(|m| m.contains("a value of type Sub[T] is a Num")),
        "{out:?}"
    );
}

/// #515, from the review: a module an extension with bounds brings through
/// an extension of a module it includes; a module type only an extension
/// with bounds brings (its classes are values of it); the elements a test
/// checks (`as?(Array[Num])`); a class value's test (`Type[Num]`): each
/// refused, as each would answer wrongly at run time.
#[test]
fn runtime_tests_through_extensions_elements_and_class_values_are_refused() {
    // (Dropped since rule B: one program whose module an extension of a
    // module brought; an extension of a module cannot include.)
    // (A module target's extension declares the requirement it brings
    // `abstract`: an extension completes the conformance it makes, R0.)
    for src in ["# a module type K a conditional extension brings: classes_a_value_may_hold misses Box\nmodule K\nend\nmodule Num\n  abstract def n -> Int\nend\nclass Box[T]\n  @v: T\n  def initialize(@v: T); end\n  def v -> T = @v\nend\nextension Box[T <: Int]\n  include K\nend\nextension Box[T <: String]\n  include Num\n  def n -> Int = v.size\nend\ndef f(x: K) -> Int\n  if x.is_a?(Num)\n    x.n\n  else\n    -1\n  end\nend\nputs f(Box.new(5))\n", "# element tests: Array[Num], tuple, against a module a conditional extension brings\nmodule Num\n  abstract def n -> Int\nend\nclass Box[T]\n  @v: T\n  def initialize(@v: T); end\n  def v -> T = @v\nend\nextension Box[T <: Int]\n  include Num\n  def n -> Int = v + 1\nend\no: Object = [Box.new(\"s\")]\na = o.as?(Array[Num])\nputs a ? a[0].n : -1\n", "# class objects against a module a conditional extension brings\nmodule Num\n  def self.tag -> String = \"num\"\nend\nclass Box[T]\n  @v: T\n  def initialize(@v: T); end\nend\nextension Box[T <: Int]\n  include Num\nend\nclass Other\nend\no: Object = Box\nputs o.is_a?(Type[Num])\nk = o.as?(Type[Num])\nputs k ? k.tag : \"nil\"\no2: Object = Other\nputs o2.is_a?(Type[Num])\n"] {
        let out = common::diagnostics(src);
        assert!(
            out.iter().any(|d| d.contains("cannot check at run time that a value of type")),
            "{src}\n{out:?}"
        );
    }
}

/// #515, from #596's second review: a covariant static type holding a
/// subclass with other arguments (`Box[Object]` holding a `D[Int]`), a
/// union argument (`Box[Int | String]`), and a generic module type whose
/// arguments fail the bound (`K[String]`): each would answer wrongly at
/// run time, and is refused.
#[test]
fn runtime_tests_through_variance_unions_and_generic_modules_are_refused() {
    // (Dropped since rule B: one program whose module an extension of a
    // module brought; an extension of a module cannot include.)
    // (As above: `K`'s extension implements the `n` it brings, R0.)
    for src in ["# skip of a concrete-argument class under covariance: D[U] < Box[Int], D[U <: String] brings Num\nmodule Num\n  abstract def n -> Int\nend\nclass Box[out T]\n  @v: T\n  def initialize(@v: T); end\n  def v -> T = @v\nend\nclass D[U] < Box[Int]\n  @u: U\n  def initialize(@u: U); super(1); end\n  def u -> U = @u\nend\nextension D[U <: String]\n  include Num\n  def n -> Int = u.size\nend\ndef f(x: Box[Object]) -> Int\n  y = x.as?(Num)\n  y ? y.n : -1\nend\nputs f(D.new(\"abc\"))\nputs f(D.new(7))\n", "module Num\n  abstract def n -> Int\nend\nclass Box[out T]\n  def initialize; end\nend\nclass D[U] < Box[Int]\n  @u: U\n  def initialize(@u: U); end\n  def u -> U = @u\nend\nextension D[U <: String]\n  include Num\n  def n -> Int = u.size\nend\ndef f(x: Box[Int | String]) -> Bool = x.is_a?(Num)\nputs f(D.new(7))\n"] {
        let out = common::diagnostics(src);
        assert!(
            out.iter().any(|d| d.contains("cannot check at run time that a value of type")),
            "{src}\n{out:?}"
        );
    }
}

/// #515, from quarz-manager's review of #596: the elements' static type is
/// the static type's only when every member of it is that collection (a
/// tuple of that arity); a union with another member (`Array[Int] |
/// Enumerable[Box[String]]`, a tuple beside an `Array`) tests elements of
/// any type, so a test of a module an extension with bounds brings is
/// refused.
#[test]
fn element_tests_through_another_member_are_refused() {
    for src in ["module Num\n  def n -> Int = 1\nend\nclass Box[T]\n  @v: T\n  def initialize(@v: T); end\n  def v -> T = @v\nend\nextension Box[T <: Int]\n  include Num\n  def n -> Int = v + 1\nend\nclass SI < Box[Int]\n  def initialize; super(1); end\nend\n# element test through a non-Array member of the static type\ndef f(x: Array[Int] | Enumerable[Box[String]]) -> Int\n  a = x.as?(Array[Num])\n  a ? a.map { |e| e.n }.sum : -1\nend\np f([Box.new(\"s\")])\n", "module Num\n  abstract def n -> Int\nend\nclass Box[T]\n  @v: T\n  def initialize(@v: T); end\n  def v -> T = @v\nend\nextension Box[T <: Int]\n  include Num\n  def n -> Int = v + 1\nend\ndef g(x: [Int, Int] | Array[Box[String] | Int]) -> Int\n  case x\n  in [Num => a, Int] then a.n\n  else -1\n  end\nend\np g([Box.new(\"s\"), 1])\n"] {
        let out = common::diagnostics(src);
        assert!(
            out.iter().any(|d| d.contains("cannot check at run time that a value of type")),
            "{src}\n{out:?}"
        );
    }
}

#[test]
fn a_class_conforms_to_a_module_once() {
    // #517: a second extension of a class including a module the class
    // already conforms to through another extension is an error at the
    // later one, naming the other: on both sides, whatever the bounds,
    // wherever declared, directly or through a module it includes.
    let refused: &[(&str, &str, &str)] = &[
        (
            "class side (the issue's reproducer)",
            r#"module Parsable
  def self.describe -> String = "Parsable"
end
class Same
end
module X
  extension Same
    include Parsable
    def self.describe -> String = "X"
  end
end
module Y
  extension Same
    include Parsable
    def self.describe -> String = "Y"
  end
  def self.direct -> String = Same.describe
  def self.t -> Type[Parsable] = Same
end
"#,
            "13:13: error: `Same` already conforms to `Parsable` through another extension (`extension Same` in `X`): this extension cannot include it again; a class conforms to a module once",
        ),
        (
            "instance side",
            r#"module Named
  abstract def name -> String
end
class Same
  def initialize; end
end
module X
  extension Same
    include Named
    def name -> String = "X"
  end
end
module Y
  extension Same
    include Named
    def name -> String = "Y"
  end
end
"#,
            "14:13: error: `Same` already conforms to `Named` through another extension (`extension Same` in `X`)",
        ),
        (
            "top-level, then scoped",
            r#"module Named
  abstract def name -> String
end
class C
  def initialize; end
end
extension C
  include Named
  def name -> String = "top"
end
module Y
  extension C
    include Named
    def name -> String = "Y"
  end
end
"#,
            "12:13: error: `C` already conforms to `Named` through another extension (a top-level `extension C`)",
        ),
        (
            "scoped, then top-level",
            r#"module Named
  abstract def name -> String
end
class C
  def initialize; end
end
module Y
  extension C
    include Named
    def name -> String = "Y"
  end
end
extension C
  include Named
  def name -> String = "top"
end
"#,
            "13:11: error: `C` already conforms to `Named` through another extension (`extension C` in `Y`)",
        ),
        (
            "conditional, disjoint bounds",
            r#"module Named
  abstract def name -> String
end
class Box[T]
  @v: T
  def initialize(@v: T)
  end
  def v -> T = @v
end
extension Box[T <: Int]
  include Named
  def name -> String = (v + 1).to_s
end
extension Box[T <: String]
  include Named
  def name -> String = v
end
"#,
            "14:11: error: `Box` already conforms to `Named` through another extension (a top-level `extension Box`)",
        ),
        (
            "through a module it includes",
            r#"module Named
  abstract def name -> String
end
module Wrap
  include Named
end
class C
  def initialize; end
end
extension C
  include Named
  def name -> String = "top"
end
module Y
  extension C
    include Wrap
  end
end
"#,
            "15:13: error: `C` already conforms to `Named` through another extension (a top-level `extension C`): this extension cannot bring it again through `Wrap`",
        ),
    ];
    for (label, src, want) in refused {
        let out = common::diagnostics(src).join("\n");
        assert!(out.contains(want), "{label}: {out}");
        assert_eq!(out.matches("error:").count(), 1, "{label}: {out}");
    }
    // A superclass's conformance through an extension does not count: a
    // subclass may conform on its own.
    let out = common::diagnostics(
        r#"module Named
  abstract def name -> String
end
class Base
  def initialize; end
end
class Sub < Base
end
extension Base
  include Named
  def name -> String = "base"
end
extension Sub
  include Named
  def name -> String = "sub"
end
"#,
    )
    .join("\n");
    assert!(!out.contains("error:"), "{out}");
}

#[test]
fn enumerables_select_is_typed_as_an_enumerable() {
    // #622: `Enumerable#select` (and `filter`, `reject`, `find_all`)
    // returns `Enumerable[T]`: through `Enumerable` the result may be a
    // `Set` (whose `select` returns a `Set`), so array methods on it are
    // refused.
    let out = common::diagnostics(
        "def firsts(e: Enumerable[Int]) -> Int\n  a = e.select { |x| x > 0 }\n  a[0]\nend\nputs firsts(Set[3, 1, 2])\n",
    )
    .join("\n");
    assert!(
        out.contains("3:3: error: undefined method `[]` for Enumerable[Int]"),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 1, "{out}");
}

#[test]
fn a_hashs_include_tests_a_pair() {
    // #622: `include?`/`member?` on a `Hash` or `Hash::Builder` test
    // whether a pair is an element; an argument that cannot be a pair is
    // refused, pointing at `key?`.
    let refused = [
        ("h = {\"a\" => 1}\np h.include?(\"a\")\n", "2:3"),
        ("h = {\"a\" => 1}\np h.member?(\"a\")\n", "2:3"),
        ("h = {\"a\" => 1}\np h.include?(value: \"a\")\n", "2:3"),
        (
            "b = Hash::Builder[String, Int].new\np b.include?(\"a\")\n",
            "2:3",
        ),
        (
            "def f(h: Hash[Symbol, Int], k: Symbol) -> Bool = h.include?(k)\n",
            "1:50",
        ),
    ];
    for (src, at) in refused {
        let out = common::diagnostics(src).join("\n");
        assert!(
            out.contains(&format!(
                "{at}: error: a Hash's `{}` tests whether a pair is an element; use `key?` for a key",
                if src.contains("member?") { "member?" } else { "include?" }
            )),
            "{src}\n{out}"
        );
        assert_eq!(out.matches("error:").count(), 1, "{src}\n{out}");
    }
    // A pair, or anything that may be one, is accepted.
    let accepted = [
        "h = {\"a\" => 1}\np h.include?([\"a\", 1])\n",
        "h = {\"a\" => 1}\no: Object = [\"a\", 1]\np h.include?(o)\n",
        "def f[X](h: Hash[String, Int], x: X) -> Bool = h.include?(x)\n",
        "def f(h: Hash[String, Int], x: [String, Int] | String) -> Bool = h.include?(x)\n",
        "h = {\"a\" => 1}\np h.key?(\"a\"), h.has_key?(\"a\")\n",
    ];
    for src in accepted {
        let out = common::diagnostics(src).join("\n");
        assert!(!out.contains("error:"), "{src}\n{out}");
    }
}

#[test]
fn an_extension_completes_the_conformance_it_makes() {
    // R0 (the user's rule on #555, 2026-11-13): an extension that includes
    // a module implements each of its abstract methods where it is
    // declared, from the extension's own methods, the modules its includes
    // bring, or the target's own side (own methods, own includes,
    // superclasses; an `abstract def` there counts); otherwise an error at
    // the extension, whatever its bounds.
    let named = "module Named\n  abstract def label -> String\nend\n";
    let msg = "this extension includes `Named` but nothing here implements `label`";
    let refused = [
        // #600: nothing implements it.
        format!("{named}class B\n  def initialize; end\nend\nmodule Sc\n  extension B\n    include Named\n  end\nend\n"),
        // Only another extension's module gives it (#522's witness part).
        format!("{named}module Giver\n  def label -> String = \"g\"\nend\nclass B\n  def initialize; end\nend\nmodule S1\n  extension B\n    include Named\n  end\nend\nmodule S2\n  extension B\n    include Giver\n  end\nend\n"),
        // An `abstract def` on the target of another signature only.
        format!("{named}abstract class B\n  abstract def label(x: Int) -> String\nend\nclass C < B\n  def initialize; end\n  def label(x: Int) -> String = \"c\"\nend\nextension B\n  include Named\nend\n"),
        // A prelude class (no conformance check of its own): nothing, or
        // only an overload of another arity, implements it.
        format!("{named}extension Int\n  include Named\nend\n"),
        format!("{named}extension Int\n  include Named\n  def label(x: Int) -> String = \"i\"\nend\n"),
        // Only an overload of another parameter type.
        "module M\n  abstract def m(x: String) -> String\nend\nmodule N\n  def m(x: Int) -> String = \"n\"\nend\nclass B\n  def initialize; end\nend\nextension B\n  include M\n  include N\nend\n".to_string(),
    ];
    for src in &refused {
        let out = common::diagnostics(src).join("\n");
        let want = if src.contains("module M\n") {
            "nothing here implements `m`"
        } else {
            msg
        };
        assert!(out.contains(want), "{src}\n{out}");
    }
    // #555: a conditional extension too, whatever its bound.
    let out = common::diagnostics(
        "module EM\n  abstract def m(x: Int) -> String\nend\nabstract class Box[T]\n  def initialize; end\nend\nextension Box[T <: Int]\n  include EM\nend\nclass Sub[U] < Box[U]\n  def initialize; end\nend\n",
    )
    .join("\n");
    assert!(
        out.contains("this extension includes `EM` but nothing here implements `m`"),
        "{out}"
    );
    let accepted = [
        // (1) The extension's own method, written after its `include` (the
        // check runs once the extension's body is declared).
        format!("{named}class B\n  def initialize; end\nend\nmodule Sc\n  extension B\n    include Named\n    def label -> String = \"e\"\n  end\nend\n"),
        // (2) A module the same extension includes.
        format!("{named}module Giver\n  def label -> String = \"g\"\nend\nclass B\n  def initialize; end\nend\nextension B\n  include Named\n  include Giver\nend\n"),
        // (3) The target's own method, own include, and an `abstract def`
        // of the target (its concrete subclass implements it).
        format!("{named}class B\n  def initialize; end\n  def label -> String = \"b\"\nend\nextension B\n  include Named\nend\n"),
        format!("{named}module Giver\n  def label -> String = \"g\"\nend\nclass B\n  include Giver\n  def initialize; end\nend\nextension B\n  include Named\nend\n"),
        format!("{named}abstract class B\n  abstract def label -> String\nend\nclass C < B\n  def initialize; end\n  def label -> String = \"c\"\nend\nextension B\n  include Named\nend\n"),
        // (3) A method the target inherits from a superclass: accepted by
        // the rule, recorded as the witness and dispatched for the receiver
        // (#632).
        format!("{named}class A\n  def initialize; end\n  def label -> String = \"a\"\nend\nclass B < A\n  def initialize; end\nend\nmodule Sc\n  extension B\n    include Named\n  end\nend\n"),
    ];
    for src in &accepted {
        let out = common::diagnostics(src).join("\n");
        assert!(!out.contains("error:"), "{src}\n{out}");
    }
}

#[test]
fn r0s_refusal_names_the_nearest_candidate() {
    // #682: with no overload of the extension's own (#751's note), R0's
    // refusal names the nearest method of the requirement's name and side,
    // the first in the order R0 searches after the extension (its modules,
    // then the target's own side), and the conjunct of `takes_place_of` it
    // fails: its result, seen from the target, or its calls.
    let msg = |src: &str| common::diagnostics(src).join("\n");
    // A superclass's, by its result (the issue's reproducer).
    let out = msg("module M\n  abstract def get -> Int\nend\nclass Base[T]\n  @v: T\n  def initialize(@v: T); end\n  def get -> T = @v\nend\nclass B < Base[String]\n  def initialize; super(\"s\"); end\nend\nextension B\n  include M\nend\n");
    assert!(
        out.contains("error: this extension includes `M` but nothing here implements `get` (`Base#get() -> T` does not take the place of `M#get() -> Int`: it returns String for `B`): define it in the extension or in `B`"),
        "{out}"
    );
    // The class's own, by a parameter.
    let out = msg("module M\n  abstract def put(x: Int) -> Int\nend\nclass B\n  def initialize; end\n  def put(x: String) -> Int = 1\nend\nextension B\n  include M\nend\n");
    assert!(
        out.contains("error: this extension includes `M` but nothing here implements `put` (`B#put(x: String) -> Int` does not take the place of `M#put(x: Int) -> Int`: it does not take every call)"),
        "{out}"
    );
    // A module the extension includes.
    let out = msg("module M\n  abstract def get -> Int\nend\nmodule G\n  def get -> String = \"g\"\nend\nclass B\n  def initialize; end\nend\nextension B\n  include G\n  include M\nend\n");
    assert!(
        out.contains("error: this extension includes `M` but nothing here implements `get` (`G#get() -> String` does not take the place of `M#get() -> Int`: it returns String for `B`)"),
        "{out}"
    );
    // A method of the name another extension's module gives, which R0's
    // search does not take (#555): not named, the error as before.
    let out = msg("module M\n  abstract def get -> Int\nend\nmodule G\n  def get -> Int = 7\nend\nclass B\n  def initialize; end\nend\nextension B\n  include G\nend\nmodule X\n  extension B\n    include M\n  end\nend\n");
    assert!(
        out.contains("error: this extension includes `M` but nothing here implements `get`: define it in the extension or in `B`"),
        "{out}"
    );
    // No method of the name: the error as before.
    let out = msg("module M\n  abstract def get -> Int\nend\nclass B\n  def initialize; end\nend\nextension B\n  include M\nend\n");
    assert!(
        out.contains("error: this extension includes `M` but nothing here implements `get`: define it in the extension or in `B`"),
        "{out}"
    );
}

#[test]
fn a_near_miss_in_a_conforming_extension_is_said_once() {
    // #751 (option (a)): an extension's own method of an abstract
    // requirement's name that takes its calls by arity but not by type in
    // its parameters is another overload, not an override: the one error
    // says the requirement is missing and names it (on the instance side
    // R0's, on the class side the extension's must-implement). A method of
    // the requirement's parameters with another result takes its calls:
    // it stays refused as an override, beside R0's error, as before.
    let cells = [
        (
            "module M\n  abstract def greet(x: Int) -> String\nend\nclass C1\nend\nextension C1\n  include M\n  def greet(x: String) -> String = \"s\"\nend\n",
            "6:11: error: this extension includes `M` but nothing here implements `greet` (`greet(x: String) -> String` here does not take the place of `M#greet(x: Int) -> String`: another overload): define it in the extension or in `C1`",
        ),
        (
            "module M\n  abstract def self.make(x: Int) -> String\nend\nclass C1\nend\nextension C1\n  include M\n  def self.make(x: String) -> String = \"s\"\nend\n",
            "6:11: error: `C1` must implement `self.make` (abstract in `M`, which this extension includes; `make(x: String) -> String` here does not take the place of `M.make(x: Int) -> String`: another overload): define `def self.make` in the extension or in `C1`",
        ),
    ];
    for (src, want) in cells {
        let out = common::diagnostics(src).join("\n");
        assert!(out.contains(want), "{src}\n{out}");
        assert_eq!(out.matches("error:").count(), 1, "{src}\n{out}");
        assert!(!out.contains("which it overrides"), "{src}\n{out}");
    }
    // A generic module: the near miss of `M[T]#greet(x: T)` is named, a
    // method taking `T` implements it; on both sides. A parameter and a
    // result both differing: another overload, one error. Two near misses:
    // both named, one error.
    let near = "here does not take the place of";
    let both = "here do not take the place of";
    for (src, want) in [
        (
            "module M[T]\n  abstract def greet(x: T) -> String\nend\nclass Box[T]\n  def initialize; end\nend\nextension Box[T]\n  include M[T]\n  def greet(x: String) -> String = \"s\"\nend\n",
            near,
        ),
        (
            "module M[T]\n  abstract def self.make(x: T) -> String\nend\nclass Box[T]\nend\nextension Box[T]\n  include M[T]\n  def self.make(x: String) -> String = \"s\"\nend\n",
            near,
        ),
        (
            "module M\n  abstract def greet(x: Int) -> String\nend\nclass C1\nend\nextension C1\n  include M\n  def greet(x: String) -> Int = 1\nend\n",
            "`greet(x: String) -> Int` here does not take the place of `M#greet(x: Int) -> String`: another overload",
        ),
        (
            "module M\n  abstract def self.make(x: Int) -> String\nend\nclass C1\nend\nextension C1\n  include M\n  def self.make(x: String) -> Int = 1\nend\n",
            "`make(x: String) -> Int` here does not take the place of `M.make(x: Int) -> String`: another overload",
        ),
        (
            "module M\n  abstract def greet(x: Int) -> String\nend\nclass C1\nend\nextension C1\n  include M\n  def greet(x: String) -> String = \"s\"\n  def greet(x: Bool) -> String = \"b\"\nend\n",
            both,
        ),
        (
            "module M\n  abstract def self.make(x: Int) -> String\nend\nclass C1\nend\nextension C1\n  include M\n  def self.make(x: String) -> String = \"s\"\n  def self.make(x: Bool) -> String = \"b\"\nend\n",
            both,
        ),
    ] {
        let out = common::diagnostics(src).join("\n");
        assert!(out.contains(want), "{src}\n{out}");
        assert_eq!(out.matches("error:").count(), 1, "{src}\n{out}");
    }
    for ok in [
        "module M[T]\n  abstract def greet(x: T) -> String\nend\nclass Box[T]\n  def initialize; end\nend\nextension Box[T]\n  include M[T]\n  def greet(x: T) -> String = \"t\"\nend\n",
        "module M[T]\n  abstract def self.make(x: T) -> String\nend\nclass Box[T]\nend\nextension Box[T]\n  include M[T]\n  def self.make(x: T) -> String = \"t\"\nend\n",
        // A method of the class implements it on the instance side; the
        // extension's near miss is another overload there.
        "module M\n  abstract def greet(x: Int) -> String\nend\nclass C1\n  def initialize; end\n  def greet(x: Int) -> String = \"c\"\nend\nextension C1\n  include M\n  def greet(x: String) -> String = \"s\"\nend\n",
    ] {
        let out = common::diagnostics(ok).join("\n");
        assert!(!out.contains("error:"), "{ok}\n{out}");
    }
    // On the class side, the extension's own method is the witness before
    // the class's (#669): with a class method of the name that fits, the
    // near miss is refused as an override, as on main.
    let out = common::diagnostics(
        "module M\n  abstract def self.make(x: Int) -> String\nend\nclass C1\n  def self.make(x: Int) -> String = \"c\"\nend\nextension C1\n  include M\n  def self.make(x: String) -> String = \"s\"\nend\n",
    )
    .join("\n");
    assert!(
        out.contains("`make` takes String for `x` but `M.make`, which it overrides, is given Int"),
        "{out}"
    );
    assert_eq!(out.matches("error:").count(), 1, "{out}");
    // Where the class side's check does not give its named error (it
    // refuses the include first), the near miss left to it is checked as
    // before (`check_class_near_misses_said`): main's override error, never
    // none.
    for src in [
        // A module with `static def`s: the include is refused.
        "module M\n  abstract def self.make(x: Int) -> String\n  static def self.s -> Void\n  end\nend\nclass C\nend\nextension C\n  include M\n  def self.make(x: String) -> String = \"e\"\nend\n",
        // A second extension's include of the same module is refused.
        "module M\n  abstract def self.make(x: Int) -> String\nend\nclass C\nend\nextension C\n  include M\n  def self.make(x: String) -> String = \"e1\"\nend\nextension C\n  include M\n  def self.make(x: Bool) -> String = \"e2\"\nend\n",
    ] {
        let out = common::diagnostics(src).join("\n");
        assert!(
            out.contains("which it overrides, is given Int: an override takes what the method it overrides does"),
            "{src}\n{out}"
        );
    }
    let out = common::diagnostics(
        "module M\n  abstract def greet(x: Int) -> String\nend\nclass C1\nend\nextension C1\n  include M\n  def greet(x: Int) -> Int = 1\nend\n",
    )
    .join("\n");
    assert!(
        out.contains("this extension includes `M` but nothing here implements `greet`: define it"),
        "{out}"
    );
    assert!(
        out.contains("`greet` returns Int but `M#greet`, which it overrides, returns String"),
        "{out}"
    );
}

#[test]
fn a_requirement_r0_refused_is_not_reported_again_at_the_classes() {
    // R0's error at the extension says it once; the target and the classes
    // under it do not repeat "must implement" for the same requirement.
    let named = "module Named\n  abstract def label -> String\nend\n";
    let out = common::diagnostics(&format!(
        "{named}class B\n  def initialize; end\nend\nclass C < B\n  def initialize; end\nend\nextension B\n  include Named\nend\n"
    ))
    .join("\n");
    assert!(
        out.contains("this extension includes `Named` but nothing here implements `label`"),
        "{out}"
    );
    assert!(!out.contains("must implement"), "{out}");
    // An `abstract def` of the target completes it for R0, which leaves it
    // to the concrete classes: one that lacks it is told so.
    let out = common::diagnostics(&format!(
        "{named}abstract class B\n  abstract def label -> String\nend\nclass C < B\n  def initialize; end\nend\nextension B\n  include Named\nend\n"
    ))
    .join("\n");
    assert!(!out.contains("nothing here implements"), "{out}");
    assert!(
        out.contains("`C` must implement `label` (abstract in `Named`)"),
        "{out}"
    );
}

#[test]
fn an_own_includes_requirement_is_implemented_on_the_class_side() {
    // Rule A (the user's decision, 2026-11-13): an abstract method from a
    // class's own side (a module it includes itself, or a superclass) is
    // implemented by the class's own methods, own includes or superclasses;
    // an extension's method is not its implementation (#605, #607, #608).
    let named = "module Named\n  abstract def label -> String\nend\n";
    let refused = [
        // A top-level extension's method.
        format!("{named}class B\n  include Named\n  def initialize; end\nend\nextension B\n  def label -> String = \"e\"\nend\n"),
        // A conditional extension's method (#607).
        format!("{named}class K[T]\n  include Named\n  @v: T\n  def initialize(@v: T); end\n  def v -> T = @v\nend\nextension K[T <: Int]\n  def label -> String = \"int#{{v + 1}}\"\nend\n"),
        // An extension of a superclass (#608).
        "module M\n  abstract def get -> Int\nend\nclass Base[T]\n  @v: T\n  def initialize(@v: T); end\n  def v -> T = @v\nend\nextension Base[T]\n  def get -> T = v\nend\nclass A < Base[Int]\n  include M\n  def initialize; super(1); end\nend\n".to_string(),
        // A superclass's method is the witness by type, and the class's own
        // extension (before it) has a method of the shape: refused as on
        // main (the user's decision of 2026-11-15 on #720), whatever that
        // method returns.
        "module M\n  abstract def m -> Int\nend\nclass G\n  def m -> Int = 1\nend\nclass A < G\n  include M\nend\nextension A\n  def m -> Int = 2\nend\n".to_string(),
        "module M\n  abstract def m -> Int\nend\nclass G\n  def m -> Int = 1\nend\nclass A < G\n  include M\nend\nextension A\n  def m -> String = \"s\"\nend\n".to_string(),
    ];
    for src in &refused {
        let out = common::diagnostics(src).join("\n");
        assert!(out.contains(" from the module `"), "{src}\n{out}");
        assert!(out.contains("so it is implemented in `"), "{src}\n{out}");
    }
    // A superclass's abstract method too: the class's own side implements
    // it, an extension's method does not.
    let out = common::diagnostics(
        "abstract class Base\n  abstract def f -> String\nend\nclass C < Base\n  def initialize; end\nend\nextension C\n  def f -> String = \"e\"\nend\n",
    )
    .join("\n");
    assert!(
        out.contains("`C` has `Base#f` from its superclass `Base`, so it is implemented in `C`"),
        "{out}"
    );
    let out = common::diagnostics(
        "abstract class Base\n  abstract def f -> String\nend\nclass C < Base\n  def initialize; end\n  def f -> String = \"c\"\nend\n",
    )
    .join("\n");
    assert!(!out.contains("error:"), "{out}");
    // A scoped extension's method is no implementation either: the class
    // must implement it (the contract's own error).
    let out = common::diagnostics(&format!(
        "{named}class B\n  include Named\n  def initialize; end\nend\nmodule Sc\n  extension B\n    def label -> String = \"e\"\n  end\nend\n"
    ))
    .join("\n");
    assert!(out.contains("`B` must implement `label`"), "{out}");
    let accepted = [
        // The class's own method, an own include's, a superclass's.
        format!("{named}class B\n  include Named\n  def initialize; end\n  def label -> String = \"b\"\nend\n"),
        format!("{named}module Giver\n  def label -> String = \"g\"\nend\nclass B\n  include Named\n  include Giver\n  def initialize; end\nend\n"),
        format!("{named}class A\n  def label -> String = \"a\"\nend\nclass B < A\n  include Named\n  def initialize; end\nend\n"),
        // An extension that includes the module itself implements it (R0).
        format!("{named}class B\n  def initialize; end\nend\nextension B\n  include Named\n  def label -> String = \"e\"\nend\n"),
    ];
    for src in &accepted {
        let out = common::diagnostics(src).join("\n");
        assert!(!out.contains("error:"), "{src}\n{out}");
    }
}

#[test]
fn an_extension_of_a_module_cannot_include() {
    // Rule B (the user's decision, 2026-11-13): an extension whose target
    // is a module may add methods to it but cannot include a module; the
    // classes including the target would conform through it, away from both
    // (#609, #610).
    let refused = [
        // #609, through a second extension.
        ("N", "module M\n  def abs -> String = \"M\"\n  def show -> String = abs + \"!\"\nend\nmodule N\nend\nextension N\n  include M\nend\nextension Int\n  include N\nend\n"),
        // #609's second form: a std module.
        ("Comparable", "module M[T]\n  def between?(min: T, max: T) -> String = \"M\"\nend\nextension Comparable[T]\n  include M[T]\nend\n"),
        // #610: a conditional extension of a module.
        ("N", "module Named\nend\nmodule M[T]\n  def m(x: T) -> String = \"M\"\nend\nmodule N[T]\nend\nextension N[T <: Named]\n  include M[T]\nend\n"),
        // Scoped.
        ("N", "module M\n  def m -> String = \"M\"\nend\nmodule N\nend\nmodule Sc\n  extension N\n    include M\n  end\nend\n"),
    ];
    for (target, src) in refused {
        let out = common::diagnostics(src).join("\n");
        assert!(
            out.contains(&format!(
                "an extension of the module `{target}` cannot include"
            )),
            "{src}\n{out}"
        );
    }
    // Methods added to a module by an extension are fine.
    let out = common::diagnostics(
        "module N\n  def n -> Int = 1\nend\nextension N\n  def twice -> Int = n * 2\nend\nclass C\n  include N\n  def initialize; end\nend\nputs C.new.twice\n",
    )
    .join("\n");
    assert!(!out.contains("error:"), "{out}");
}

#[test]
fn an_extension_does_not_redefine_a_module_method_that_overrides() {
    // Rule E (the user's decision, 2026-11-13, #603): an extension does not
    // define a method that a module it includes gives with a body when that
    // module's method overrides an ancestor's; calls through the module and
    // through the ancestor would run different methods.
    let msg = "this extension defines `m`, which `M` (included here) gives over an ancestor's";
    let refused = [
        // #603: `M#m` over `Base#m` for `C < Base`.
        "class Base\n  def initialize; end\n  def m -> String = \"Base\"\nend\nmodule M\n  def m -> String = \"M\"\nend\nclass C < Base\n  def initialize; end\nend\nextension C\n  include M\n  def m -> String = \"ext\"\nend\n",
        // A module's method over a module it includes (the override table).
        "module M0\n  def m -> String = \"M0\"\nend\nmodule M\n  include M0\n  override def m -> String = \"M\"\nend\nclass C\n  def initialize; end\nend\nextension C\n  include M\n  def m -> String = \"ext\"\nend\n",
    ];
    for src in refused {
        let out = common::diagnostics(src).join("\n");
        assert!(out.contains(msg), "{src}\n{out}");
    }
    // The same method where the module's overrides nothing: fine.
    let out = common::diagnostics(
        "module M\n  def m -> String = \"M\"\nend\nclass C\n  def initialize; end\nend\nextension C\n  include M\n  def m -> String = \"ext\"\nend\n",
    )
    .join("\n");
    assert!(!out.contains("error:"), "{out}");
    // Rule E is the instance side's (#761, the user's decision of
    // 2026-11-16). On the class side, an extension's own class method is
    // the witness of every class method of its name that its includes
    // bring. Where the class reaches the ancestor's class method on its
    // own side (`B` includes `O`, which includes `R`), `Type[R]` runs
    // `B.label` and `Type[N]` the extension's: accepted, deliberately.
    // (The kind where the same method runs through every type,
    // `witness_matrix_class`'s `sub_own_ext/nmod` cells, runs there.)
    common::expect("module R\n  abstract def self.label -> String\nend\nmodule N\n  include R\n  def self.label -> String = \"N\"\nend\nmodule O\n  include R\nend\nclass B\n  include O\n  def self.label -> String = \"B\"\nend\nextension B\n  include N\n  def self.label -> String = \"ext\"\nend\ndef via(t: Type[R]) -> String = t.label\ndef vn(t: Type[N]) -> String = t.label\nputs via(B) + \" \" + vn(B)\n", "B ext\n");
    // A name on the other side runs in no such method's place (#770): an
    // extension's class method of the name of the module's instance
    // method, and its instance method of the name of the module's class
    // method. `K.new.label` dispatches through the top-level extension's
    // `N`, over the `R` it includes; `K.label` is the extension's own,
    // bound statically where it is active; through the reverse, `K.label`
    // finds `N`'s, over its `R`'s, and `K.new.label` the extension's own.
    // (`B` has no `label`: a module's method over a superclass's with a
    // body is refused at the include, #1533.)
    common::expect(
        "module R\n  def label -> String = \"R\"\nend\nclass B\nend\nmodule N\n  include R\n  override def label -> String = \"N\"\nend\nclass K < B\nend\nextension K\n  include N\n  def self.label -> String = \"ext\"\nend\nputs K.new.label\nputs K.label\n",
        "N\next\n",
    );
    common::expect(
        "class B\n  def initialize; end\nend\nmodule R\n  def self.label -> String = \"R\"\nend\nmodule N\n  include R\n  override def self.label -> String = \"N\"\nend\nclass K < B\n  def initialize; end\nend\nextension K\n  include N\n  def label -> String = \"ext\"\nend\nputs K.label\nputs K.new.label\n",
        "N\next\n",
    );
}

#[test]
fn a_class_side_witness_comes_from_r0s_candidates() {
    // D (#601, the user's decision on #536): an own include's class method
    // is a witness for an extension's conformance, as on the instance side.
    let ok = common::diagnostics(
        "module Named\n  abstract def self.label -> String\nend\nmodule Lab\n  def self.label -> String = \"Lab\"\nend\nclass B\n  include Lab\n  def initialize; end\nend\nmodule Sc\n  extension B\n    include Named\n  end\n  def self.t -> Type[Named] = B\nend\nputs 1\n",
    )
    .join("\n");
    assert!(!ok.contains("error:"), "{ok}");
    // One of another result type is refused at the extension, checked as
    // an override of the module's.
    let out = common::diagnostics(
        "module Named\n  abstract def self.label -> String\nend\nmodule Lab\n  def self.label -> Int = 1\nend\nclass B\n  include Lab\n  def initialize; end\nend\nmodule Sc\n  extension B\n    include Named\n  end\nend\nputs 1\n",
    )
    .join("\n");
    assert!(
        out.contains(
            "error: `label` returns Int but `Named.label`, which it overrides, returns String"
        ),
        "{out}"
    );
}

#[test]
fn an_extensions_new_is_checked_for_every_class_it_reaches() {
    // #526 (decided 2026-11-13): a `new` in an extension's class method is
    // checked, with no excuse, against the target and every class a call of
    // it can reach; a class method of the class's own does not replace an
    // extension's, which is bound statically.
    let msg = "does not take the arguments of `new` in the extension's";
    for src in [
        // The reproducer: a subclass with its own `build`.
        "class C\nend\nmodule X\n  extension C\n    def self.make -> Self = build\n    def self.build -> Self = new\n  end\n  def self.go -> Sub = Sub.make\nend\nclass Sub < C\n  @x: Int\n  def initialize(@x: Int); end\n  def self.build -> Self = new(2)\n  def x -> Int = @x\nend\nputs X.go.x + 1\n",
        // A module's extension and a class including the module.
        "module N\nend\nextension N\n  def self.make -> Self = new\nend\nclass K\n  include N\n  def self.make -> Self = new(41)\n  def initialize(x: Int); @x = x; end\n  @x: Int\n  def x -> Int = @x\nend\ndef mk(t: Type[N]) -> N = t.make\np mk(K).as(K).x + 1\n",
        // A subclass conforming on its own, reached through `Type[A]` (the
        // hole the fixture `extension_own_include_of_owner` had on main:
        // `via_a(B)` built `B` with a nil `String` field).
        "module M\n  abstract def self.make -> Self\nend\nmodule N\n  include M\nend\nclass A\n  def initialize; end\nend\nextension A\n  include N\n  def self.make -> Self = new\nend\nclass B < A\n  include M\n  @s: String\n  def initialize(@s: String); end\n  def self.make -> Self = new(\"b\")\n  def s -> String = @s\nend\ndef via_a(k: Type[A]) -> A = k.make\nputs via_a(B).as(B).s.size\n",
    ] {
        let out = common::diagnostics(src).join("\n");
        assert!(out.contains(msg), "{src}\n{out}");
    }
}

#[test]
fn a_modules_new_is_checked_for_data_types_and_variants() {
    // #527: the inherited-constructor check covers a `data` type and an
    // enum's variant (made by their generated `initialize`), as a class.
    let msg = "does not take the arguments of `new` in `M.make`";
    for src in [
        "module M\n  def self.make -> Self = new\nend\ndata Pt(x: Int)\n  include M\nend\ndef f[T <: M](t: Type[T]) -> T = t.make\nputs f(Pt).x + 1\n",
        "module M\n  def self.make -> Self = new\nend\nenum Color\n  include M\n  variant Red\n  variant Rgb(r: Int)\nend\ndef f[T <: M](t: Type[T]) -> T = t.make\np f(Color::Rgb).as(Color::Rgb).r + 1\n",
    ] {
        let out = common::diagnostics(src).join("\n");
        assert!(out.contains(msg), "{src}\n{out}");
    }
    // A `data` type whose fields all have defaults is built by `new`.
    let out = common::diagnostics(
        "module M\n  def self.make -> Self = new\nend\ndata Pt(x: Int = 0)\n  include M\nend\ndef f[T <: M](t: Type[T]) -> T = t.make\nputs f(Pt).x + 1\n",
    )
    .join("\n");
    assert!(!out.contains("error:"), "{out}");
}

#[test]
fn super_under_a_method_level_using_of_the_same_class_is_refused() {
    // #593 (decided 2026-11-13): a `super` in an extension's method whose
    // body has a `using` of a module that extends the same class is an
    // error; written at the declaration level, the `using` is ordered by
    // #585's rule.
    let msg = "`super` in an extension's method under a `using` of another extension of `A`";
    let looped = "class A\n  def initialize; end\n  def f(x: Int) -> String = \"A\"\nend\nmodule Y\n  extension A\n    def f(x: Int) -> String\n      using X\n      \"Y/\" + super(x)\n    end\n  end\nend\nmodule X\n  extension A\n    def f(x: Int) -> String\n      using Y\n      \"X/\" + super(x)\n    end\n  end\nend\nmodule Z\n  using X\n  def self.go -> String = A.new.f(1)\nend\nputs Z.go.size\n";
    let out = common::diagnostics(looped).join("\n");
    assert_eq!(out.matches(msg).count(), 2, "{out}");
    // A `using` of a module extending another class, or a `super` with no
    // such `using`: fine.
    for ok in [
        "class A\n  def initialize; end\n  def f(x: Int) -> String = \"A\"\nend\nclass B\nend\nmodule W\n  extension B\n    def g -> Int = 1\n  end\nend\nmodule Y\n  extension A\n    def f(x: Int) -> String\n      using W\n      \"Y/\" + super(x)\n    end\n  end\nend\nputs 1\n",
        "class A\n  def initialize; end\n  def f(x: Int) -> String = \"A\"\nend\nmodule Y\n  extension A\n    def f(x: Int) -> String = \"Y/\" + super(x)\n  end\nend\nputs 1\n",
    ] {
        let out = common::diagnostics(ok).join("\n");
        assert!(!out.contains("error:"), "{ok}\n{out}");
    }
}

#[test]
fn a_test_against_a_type_parameters_class_value_is_checked() {
    // #598 (decided 2026-11-13): `x.is_a?(k)` and `when k` with `k: Type[T]`
    // are refused where `T` may be a module the class alone cannot answer
    // for, as for a written module (#596), over every module `T`'s bounds
    // admit.
    let lib = "module Num\n  def n -> Int = 1\nend\nclass Box[T]\n  @v: T\n  def initialize(@v: T); end\nend\nextension Box[T <: Int]\n  include Num\nend\n";
    for (test, op) in [
        ("def narrow[T](x: Object, k: Type[T]) -> Bool = x.is_a?(k)\np narrow(Box.new(\"s\"), Num)\n", "`is_a?`"),
        ("def w[T](x: Object, k: Type[T]) -> Bool\n  case x\n  when k then true\n  else false\n  end\nend\np w(Box.new(\"s\"), Num)\n", "`when`"),
        // A union of class values, one of them a type parameter's.
        ("class Animal\nend\ndef u[T, Q <: Animal](x: Object, k: Type[Q] | Type[T]) -> Bool = x.is_a?(k)\nputs 1\n", "`is_a?`"),
    ] {
        let out = common::diagnostics(&format!("{lib}{test}")).join("\n");
        assert!(
            out.contains(&format!("{op} against `Type[T]` cannot be checked at run time: `T` may be the module")),
            "{out}"
        );
    }
    // A class bound admits no module; a module bound admitting only modules
    // no conditional extension brings is answered by the class alone.
    for ok in [
        "class Animal\nend\ndef f[T <: Animal](x: Object, k: Type[T]) -> Bool = x.is_a?(k)\nputs 1\n",
        "module Named\n  def label -> String = \"n\"\nend\ndef f[T <: Named](x: Object, k: Type[T]) -> Bool = x.is_a?(k)\nputs 1\n",
    ] {
        let out = common::diagnostics(&format!("{lib}{ok}")).join("\n");
        assert!(!out.contains("error:"), "{ok}\n{out}");
    }
}
