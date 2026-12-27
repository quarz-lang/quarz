//! The checker must accept correct programs and reject incorrect ones with
//! the expected message.

use quarz_syntax::{parse, parse_with_bases};
use quarz_types::load::unit_base;
use quarz_types::{check, PRELUDE_SOURCE};

fn diagnostics(src: &str) -> Vec<String> {
    let prelude = parse(PRELUDE_SOURCE);
    assert!(
        prelude.diagnostics.is_empty(),
        "prelude: {:?}",
        prelude.diagnostics
    );
    let base = unit_base(0);
    let parsed = parse_with_bases(src, base, base);
    let errors: Vec<_> = parsed.diagnostics.iter().filter(|d| d.is_error()).collect();
    assert!(errors.is_empty(), "parse errors for {src:?}: {errors:?}");
    let (_, diags) = check(&prelude.program, &parsed.program);
    diags
        .into_iter()
        .filter(|(file, d)| *file == 1 && d.is_error())
        .map(|(_, d)| d.message)
        .collect()
}

/// `src` passes the declarer and the checker (`quarz_types::check`) with
/// no error: the checker's verdict, not the command's. `quarz check`,
/// `run` and `build` also run the witness net over the rows the lowering
/// builds (`quarz_lower::net_errors`), which quarz-types cannot call, so a
/// program `ok` passes may still be refused (#774: one was, #759). A test
/// that pins whether a program is accepted goes in quarz-cli
/// (`tests/diagnostics.rs` or a fixture), where the whole pipeline runs.
fn ok(src: &str) {
    let errs = diagnostics(src);
    assert!(
        errs.is_empty(),
        "unexpected errors for {src:?}:\n{}",
        errs.join("\n")
    );
}

/// The warnings `src` gets (`diagnostics` gives the errors only).
fn warnings(src: &str) -> Vec<String> {
    let prelude = parse(PRELUDE_SOURCE);
    let base = unit_base(0);
    let parsed = parse_with_bases(src, base, base);
    let (_, diags) = check(&prelude.program, &parsed.program);
    diags
        .into_iter()
        .filter(|(file, d)| *file == 1 && !d.is_error())
        .map(|(_, d)| d.message)
        .collect()
}

fn no_warnings(src: &str) {
    let prelude = parse(PRELUDE_SOURCE);
    let base = unit_base(0);
    let parsed = parse_with_bases(src, base, base);
    let (_, diags) = check(&prelude.program, &parsed.program);
    let diags: Vec<String> = diags
        .into_iter()
        .filter(|(file, _)| *file == 1)
        .map(|(_, d)| d.message)
        .collect();
    assert!(
        diags.is_empty(),
        "unexpected diagnostics for {src:?}:\n{}",
        diags.join("\n")
    );
}

fn warns(src: &str, expected: &str) {
    let prelude = parse(PRELUDE_SOURCE);
    let base = unit_base(0);
    let parsed = parse_with_bases(src, base, base);
    let (_, diags) = check(&prelude.program, &parsed.program);
    let warnings: Vec<String> = diags
        .into_iter()
        .filter(|(file, d)| *file == 1 && !d.is_error())
        .map(|(_, d)| d.message)
        .collect();
    assert!(
        warnings.iter().any(|w| w.contains(expected)),
        "expected a warning containing {expected:?} for {src:?}, got:\n{}",
        warnings.join("\n")
    );
}

fn err(src: &str, expected: &str) {
    let errs = diagnostics(src);
    assert!(
        errs.iter().any(|e| e.contains(expected)),
        "expected an error containing {expected:?} for {src:?}, got:\n{}",
        errs.join("\n")
    );
}

/// An error containing `expected`, reported on line `line` (1-based).
fn err_at(src: &str, expected: &str, line: usize) {
    let prelude = parse(PRELUDE_SOURCE);
    let base = unit_base(0);
    let parsed = parse_with_bases(src, base, base);
    let (_, diags) = check(&prelude.program, &parsed.program);
    let lines: Vec<usize> = diags
        .iter()
        .filter(|(file, d)| *file == 1 && d.is_error() && d.message.contains(expected))
        .map(|(_, d)| src[..(d.span.start - base) as usize].matches('\n').count() + 1)
        .collect();
    assert_eq!(lines, vec![line], "{expected:?} for {src:?}");
}

#[test]
fn prelude_checks_cleanly() {
    let prelude = parse(PRELUDE_SOURCE);
    let empty = parse("");
    let (checked, diags) = check(&prelude.program, &empty.program);
    let errors: Vec<_> = diags.iter().filter(|(_, d)| d.is_error()).collect();
    assert!(errors.is_empty(), "{errors:?}");
    assert!(checked.is_some());
}

/// #933: a `def` with a body in the prelude's `module Kernel` is refused at
/// its declaration (only `native def`s there): no call would find it.
/// An instance `def` and a `def self.` alike; a `native def` added beside
/// them is accepted.
#[test]
fn prelude_kernel_takes_only_native_defs() {
    let at = PRELUDE_SOURCE
        .find("\nmodule Kernel\n")
        .expect("module Kernel")
        + "\nmodule Kernel\n".len();
    let with = |added: &str| format!("{}{added}{}", &PRELUDE_SOURCE[..at], &PRELUDE_SOURCE[at..]);
    let empty = parse("");
    for (added, name) in [
        ("  def Twice(n: Int) -> Int = n * 2\n", "Twice"),
        (
            "  def self.thrice(n: Int) -> Int\n    n * 3\n  end\n",
            "thrice",
        ),
    ] {
        let source = with(added);
        let prelude = parse(&source);
        assert!(prelude.diagnostics.is_empty(), "{:?}", prelude.diagnostics);
        let (_, diags) = check(&prelude.program, &empty.program);
        let want = format!(
            "`{name}` has a body in the prelude's `module Kernel`, which takes only `native def`s"
        );
        let errors: Vec<_> = diags.iter().filter(|(_, d)| d.is_error()).collect();
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert!(errors[0].1.message.contains(&want), "{errors:?}");
        // At the declaration, in the prelude.
        let span = errors[0].1.span;
        assert_eq!(errors[0].0, 0);
        assert!(
            source[span.start as usize..].starts_with(added.trim_start()),
            "{}",
            &source[span.start as usize..][..40]
        );
    }
    let source = with("  native def Twice(n: Int) -> Int\n");
    let prelude = parse(&source);
    let (_, diags) = check(&prelude.program, &empty.program);
    assert!(
        !diags
            .iter()
            .any(|(_, d)| d.message.contains("module Kernel")),
        "{diags:?}"
    );
}

/// #1198: a program declares no `native def`: the runtime binds a native
/// by its key whoever declares it, so a program's would run a standard
/// native under the program's own types (here `Int#to_s`, a `String`,
/// typed `Int`). A class's, a function's and an extension's alike.
#[test]
fn a_program_declares_no_native_def() {
    let refused = "`native def` is for the standard library: a method of a program or a cog is written in Quarz, with a body";
    for src in [
        "extension Int\n  native def to_s(base: Int, extra: Int) -> Int\nend\np 255.to_s(16, 0) + 1\n",
        "class Foo\n  native def bar(x: Int) -> Int\nend\n",
        "class Foo\n  native def self.make -> Foo\nend\n",
        "native def twice(n: Int) -> Int\n",
    ] {
        err(src, refused);
    }
}

/// #1224: the standard library's own `__` methods (declared in the
/// prelude or a standard module) are not for programs, called or named:
/// with a receiver, through `&:`, through `obj.:`. A program's own
/// `__`-named methods are its own, through each form alike.
#[test]
fn a_program_uses_no_standard_double_underscore_method() {
    let refused = "is the standard library's own: its `__` methods are not for programs";
    for src in [
        "t = Task.__spawn_service { 1 }\np t.await\n",
        "p Task.__contain(nil) { 1 }\n",
        "f = -> { 1 }\ng = f.__snapshot\n",
        "f = -> { 1 }\ng = f.:__copy_captures\n",
        "fs = [-> { 1 }]\ngs = fs.map(&:__snapshot)\n",
        // By other roads, each ending where a resolved call ends
        // (`finish_call`): safe navigation, a union receiver, a narrowed
        // one, and a generic method's body, reported once.
        "f: Proc? = -> { 1 }\ng = f&.__snapshot\n",
        "f = -> { 1 }\nh = -> { 2 }\nk = (Random.rand(2) == 0 ? f : h).__snapshot\n",
        "f: Proc | Nil = -> { 1 }\nif f\n  g = f.__snapshot\nend\n",
    ] {
        err(src, refused);
    }
    let generic = diagnostics("def snap[T](x: T, f: Proc) -> Proc = f.__snapshot\np snap(1, -> { 1 })\np snap(\"a\", -> { 1 })\n");
    assert_eq!(
        generic.iter().filter(|d| d.contains(refused)).count(),
        1,
        "{generic:?}"
    );
    ok("class W\n  def __mine -> Int = 1\n  def go -> Int = __mine + self.__mine\nend\np W.new.go\n");
    ok("class W\n  def __mine -> Int = 1\nend\np [W.new].map(&:__mine)\nm = W.new.:__mine\np m.call\n");
    ok("class W\n  def __mine -> Int = 1\nend\nclass V < W\n  override def __mine -> Int = super + 1\nend\np V.new.__mine\n");
}

/// `World::user_method` (what a value is compared and hashed by, and so
/// whether a `data` type is held in place, #809) walks the classes' own
/// tables only: the runtime's lookup tries the prelude's extensions
/// first, and that is the same only while none of them defines `==`,
/// `!=` or `hash`. One that does needs `user_method` to look at them.
#[test]
fn no_prelude_extension_defines_equality() {
    let prelude = parse(PRELUDE_SOURCE);
    let (state, _) = quarz_types::prelude_state(&prelude.program);
    let world = &state.world;
    for e in &world.extensions {
        for name in ["==", "!=", "hash"] {
            assert!(
                !e.methods.contains_key(name),
                "a prelude extension of `{}` defines `{name}`: `World::user_method` must then try the prelude's extensions first, as `Interp::find_method` does",
                world.class(e.target).name
            );
        }
    }
}

#[test]
fn locals_and_literals() {
    ok("x = 1\ny = x + 2\nputs y");
    ok("s = \"a\" + \"b\"\nputs s.size");
    err(
        "x = 1\nx = \"s\"",
        "cannot assign String to `x` of type Int",
    );
    err("\"a\" + 1", "expects String but found Int");
    err("nil.foo", "undefined method `foo` for Nil");
    err(
        "puts undefined_thing",
        "undefined local variable or method `undefined_thing`",
    );
    ok("xs = [1, 2, 3]\nputs xs.map { |x| x * 2 }.sum");
    ok("h = { a: 1, b: 2 }\nputs h[:a] + h.fetch(:c, 0)");
    err(
        "xs = [1, 2]\nxs << 3",
        "undefined method `<<` for Array[Int]",
    );
    err(
        "h = { a: 1 }\nh[:b] = 2",
        "undefined method `[]=` for Hash[Symbol, Int]",
    );
    ok("xs: Array[Int] = []\nxs = xs.push(1)");
    ok("xs = []\nxs = xs.push(1)\nputs xs.size");
    ok("acc = [1, 2].reduce({}) { |h, x| h.put(x, x.to_s) }\nputs acc[1]");
    ok("t = 1.0 + 2\nf: Float = 3\nputs t + f");
}

#[test]
fn nil_safety_and_narrowing() {
    err("x: Int? = nil\nx + 1", "undefined method `+` for Nil");
    ok("x: Int? = nil\nif x\n  puts x + 1\nend");
    ok("x: Int? = nil\nputs x + 1 unless x.nil?");
    ok("def f(x: Int?) -> Int\n  return 0 unless x\n  x + 1\nend");
    ok("def f(x: Int?) -> Int\n  return 0 if x.nil?\n  x * 2\nend");
    ok("def f(x: Int?) -> Int = x || 0");
    ok("def f(x: Int?) -> Int\n  y = x || raise ArgumentError, \"nil\"\n  y + 1\nend");
    ok("def f(x: Int | String) -> String\n  if x.is_a?(Int)\n    (x + 1).to_s\n  else\n    x.upcase\n  end\nend");
    ok("def f(x: Int | String) -> Int\n  case x\n  in Int => n then n\n  in String => s then s.size\n  end\nend");
    err(
        "def f(x: Int | String) -> Int\n  case x\n  in Int => n then n\n  end\nend",
        "does not cover: String",
    );
    // A member not yet known where the `case` is checked (a block's
    // parameter whose type the block's result decides) may be left
    // uncovered: a warning, as for an open type (#2085). With an `else`
    // or an arm that takes anything there is nothing to say.
    let h = "def h[T](&b: (T?) -> T) -> Array[T]\n  v = b.call(nil)\n  [v, b.call(v)]\nend\n";
    let unknown = "`case` may not cover a type not yet known here";
    warns(
        &format!("{h}h {{ |i|\n  case i\n  in nil then p 0\n  end\n  \"s\"\n}}"),
        unknown,
    );
    no_warnings(&format!(
        "{h}h {{ |i|\n  case i\n  in nil then p 0\n  else p 1\n  end\n  \"s\"\n}}"
    ));
    no_warnings(&format!(
        "{h}h {{ |i|\n  case i\n  in nil then p 0\n  in v then p v\n  end\n  \"s\"\n}}"
    ));
    // (Not judged again once the type is known: the arms here cover it.)
    warns(
        &format!(
            "{h}h {{ |i|\n  case i\n  in nil then p 0\n  in String then p 1\n  end\n  \"s\"\n}}"
        ),
        unknown,
    );
    ok("x: String? = nil\ny = x&.size\nputs y || 0");
    // `&.` on a receiver that cannot be nil is an error (#1553, decided
    // 2026-12-06); a type parameter may stand for a nilable type; checked
    // more than once, it is refused only if every check finds so.
    let k = "class K\n  var @v: Int = 0\n  def initialize; end\n  def tag -> Int = 1\nend\n";
    let never = "`&.` on a receiver that cannot be nil: write `.`";
    err(&format!("{k}k = K.new\np k&.tag\n"), never);
    err(&format!("{k}k = K.new\nk&.v += 1\n"), never);
    err(&format!("{k}k = K.new\nk&.v = 2\n"), never);
    ok(&format!("{k}k: K? = nil\np k&.tag\nk&.v += 1\n"));
    ok("def h[T](x: T) -> String? = x&.to_s\np h(1)\n");
    ok(&format!(
        "{k}def pick(c: Bool) -> Array[K?] | Array[K] = c ? [K.new, nil] : [K.new]\npick(true).each {{ |x| p x&.tag }}\n"
    ));
    err(
        &format!("{k}def pick(c: Bool) -> Array[K] | Set[K] = c ? [K.new] : Set[K].new\npick(true).each {{ |x| p x&.tag }}\n"),
        never,
    );
    ok("x: Int? = nil\nputs(x && x + 1)");
    ok("lines = [\"a\", \"bb\"]\ni = 0\nwhile (line = lines[i]?)\n  puts line.size\n  i += 1\nend");
    err("line: String? = \"a\"\nwhile (line = line.size > 3 ? nil : line + \"b\")\n  puts line\nend", "undefined method `size` for Nil");
}

/// #905: a statement `a || EXIT` leaves `a`'s truthy side for what
/// follows, `a && EXIT` its falsy side, as `EXIT unless a` and `EXIT if
/// a` do, and an assignment in `a` narrows the variable assigned.
/// Without an exit nothing changes.
#[test]
fn a_safe_navigation_comparison_narrows_only_where_it_ran() {
    // #1545: `c&.==(x)` and `c&.!=(x)` narrow `c` by the comparison only
    // where the call ran; a nil `c` skips it, the condition is false, and
    // the false branch holds the nil `c`.
    let c = "enum Color = Red | Green\ndef pc(i: Int) -> Color? = i == 0 ? nil : Color::Red\nc = pc(0)\n";
    err(
        &format!("{c}if c&.!=(Color::Red)\n  puts 1\nelse\n  d: Color = c\n  p d\nend\n"),
        "cannot assign Color::Red? to `d` of type Color",
    );
    err(
        &format!("{c}unless c&.==(Color::Red)\n  d: Color = c\n  p d\nend\n"),
        "cannot assign Color::Green? to `d` of type Color",
    );
    err(
        &format!("{c}p(c&.==(Color::Red) ? 1 : (d: Color = c))\n"),
        "cannot assign Color::Green? to `d` of type Color",
    );
    // Where the call ran, its facts hold of `c` not nil.
    ok(&format!("{c}if c&.==(Color::Red)\n  d: Color::Red = c\n  p d\nend\nif c&.!=(Color::Red)\n  e: Color::Green = c\n  p e\nend\n"));
    // Against `nil`: the false branch of `c&.!=(nil)` is the nil `c`.
    ok(&format!(
        "{c}if c&.!=(nil)\n  d: Color = c\n  p d\nelse\n  n: Nil = c\n  p n\nend\n"
    ));
}

#[test]
fn a_safe_navigation_type_test_may_skip_on_a_nil_receiver() {
    // #1544: `k&.as(K)`, `k&.as?(K)` and `k&.is_a?(K)` skip the test on a
    // nil `k`, as every `&.` form (`note_safe_nav`): the result may be
    // nil, and `is_a?`'s false branch holds the nil `k`.
    let k = "class K\n  @v: Int = 1\n  def initialize; end\n  def v -> Int = @v\nend\ndef mk(f: Bool) -> K? = f ? K.new : nil\nk = mk(false)\n";
    err(
        &format!("{k}p k&.as(K).v\n"),
        "undefined method `v` for Nil",
    );
    err(
        &format!("{k}b: Bool = k&.is_a?(K)\n"),
        "cannot assign Bool? to `b` of type Bool",
    );
    err(
        &format!("{k}if k&.is_a?(Object)\n  p 1\nelse\n  j: K = k\n  p j.v\nend\n"),
        "cannot assign Nil to `j` of type K",
    );
    // What may be nil is read with `&.` again; a receiver that cannot be
    // nil is refused as for any `&.`.
    ok(&format!(
        "{k}p k&.as(K)&.v, k&.as?(K)&.v\nif k&.is_a?(K)\n  p k.v\nend\n"
    ));
    err(
        &format!("{k}j = K.new\np j&.is_a?(K)\n"),
        "`&.` on a receiver that cannot be nil",
    );
}

#[test]
fn and_or_with_an_exit_narrow_after_them() {
    let pre = "class Foo\n  def name -> String = \"foo\"\nend\ndef maybe(n: Int) -> Foo? = n > 0 ? Foo.new : nil\n";
    for exit in ["return \"none\"", "raise ArgumentError, \"none\""] {
        for form in [
            "(z = maybe(n)) || EXIT",
            "z = maybe(n)\n  z || EXIT",
            "z = maybe(n)\n  (z.nil?) && EXIT",
        ] {
            let body = form.replace("EXIT", exit);
            ok(&format!(
                "{pre}def f(n: Int) -> String\n  {body}\n  z.name\nend\nputs f(1)"
            ));
        }
        ok(&format!(
            "{pre}def f(n: Int) -> String\n  z = maybe(n)\n  z && {}\n  w: Nil = z\n  \"none\"\nend\nputs f(0)",
            exit.replace("\"none\"", "\"some\"")
        ));
    }
    // `next` and `break` in a block and a loop.
    ok(&format!(
        "{pre}[1, 0].each do |n|\n  (z = maybe(n)) || next\n  puts z.name\nend"
    ));
    ok(&format!(
        "{pre}n = 1\nwhile true\n  (z = maybe(n)) || break\n  puts z.name\n  n -= 1\nend"
    ));
    ok(&format!(
        "{pre}[1, 0].each do |n|\n  z = maybe(n)\n  z && next\n  w: Nil = z\nend"
    ));
    // The facts of a method test and of a negation go through the same
    // two paths.
    for exit in ["return \"\"", "raise ArgumentError, \"\""] {
        ok(&format!(
            "{pre}def f(n: Int) -> String\n  z = maybe(n)\n  z.nil? || {exit}\n  w: Nil = z\n  \"\"\nend\nputs f(0)"
        ));
        ok(&format!(
            "{pre}def f(n: Int) -> String\n  z = maybe(n)\n  !z && {exit}\n  z.name\nend\nputs f(1)"
        ));
    }
    // A right operand that does not exit narrows nothing after it.
    err(
        &format!(
            "{pre}def f(n: Int) -> String\n  z = maybe(n)\n  z || puts(\"none\")\n  z.name\nend"
        ),
        "undefined method `name` for Nil",
    );
    err(
        &format!("{pre}def f(n: Int) -> String\n  z = maybe(n)\n  z && puts(\"some\")\n  w: Nil = z\n  \"\"\nend"),
        "cannot assign Foo? to `w` of type Nil",
    );
}

#[test]
fn code_that_may_run_later_reads_a_maybe_unassigned_local_as_nilable() {
    // #1536: a local declared on one branch may be unassigned where a
    // lambda, a block or a loop's body is made; code there that may run
    // later reads it as nilable, as a statement there would, whatever is
    // assigned after (`widen_local`).
    let c = "def t(c: Bool) -> Int\n  c ? (z := 5) : 0\n";
    let nil_plus = "undefined method `+` for Nil";
    // The issue's lambda, and one called after the assignment (refused as
    // a statement where it is made would be).
    err(
        &format!("{c}  f = -> {{ z + 1 }}\n  r = f.call\n  z = 7\n  r\nend\nputs t(false)\n"),
        nil_plus,
    );
    err(
        &format!("{c}  f = -> {{ z + 1 }}\n  z = 7\n  f.call\nend\nputs t(false)\n"),
        nil_plus,
    );
    // A loop's next pass, and a block's.
    err(&format!("{c}  i = 0\n  r = 0\n  while i < 2\n    r = z + 1\n    z = 7\n    i += 1\n  end\n  r\nend\nputs t(false)\n"), nil_plus);
    err(&format!("{c}  r = 0\n  [1, 2].each do |x|\n    r = z + x\n    z = 7\n  end\n  r\nend\nputs t(false)\n"), nil_plus);
    // Tested first, it is read at its type; one assigned on both branches
    // is assigned.
    ok(&format!(
        "{c}  f = -> {{ z.nil? ? 0 : z + 1 }}\n  z = 7\n  f.call\nend\nputs t(false)\n"
    ));
    ok("def t(c: Bool) -> Int\n  c ? (w := 1) : (w = 2)\n  g = -> { w + 1 }\n  w = 3\n  g.call\nend\nputs t(false)\n");
}

#[test]
fn definite_initialization() {
    // Every path assigns a required field.
    ok("class C\n  var @x: Float\n  def initialize(n: Int)\n    if n > 0\n      @x = 1.0\n    else\n      @x = 2.0\n    end\n  end\nend\nC.new(1)");
    err(
        "class C\n  var @x: Float\n  def initialize(n: Int)\n    if n > 0\n      @x = 1.0\n    end\n  end\nend",
        "field `@x` is not assigned on every path through `initialize`",
    );
    err(
        "class C\n  var @x: Float\n  def initialize(n: Int)\n    while n > 0\n      @x = 1.0\n    end\n  end\nend",
        "field `@x` is not assigned on every path",
    );
    err(
        "class C\n  var @x: Float\n  def initialize(n: Int)\n    return if n > 0\n    @x = 1.0\n  end\nend",
        "field `@x` is not assigned when `initialize` returns",
    );
    // Raising before the assignment is fine: no object comes out.
    ok("class C\n  @x: Int\n  def initialize(n: Int)\n    raise ArgumentError, \"neg\" if n < 0\n    @x = n\n  end\nend\nC.new(1)");
    ok("class C\n  @x: Int\n  def initialize(n: Int)\n    @x = begin\n      n * 2\n    rescue\n      0\n    end\n  end\nend\nC.new(1)");
    // Nilable fields, and fields with defaults, are not required.
    ok("class C\n  var @x: Float?\n  var @y: Int = 0\nend\nC.new");
    // The object is not used before its fields are assigned.
    err(
        "class C\n  var @x: Float\n  def initialize\n    show\n    @x = 1.0\n  end\n  def show -> Void = p(@x)\nend",
        "the object is used before field `@x` is assigned",
    );
    err(
        "class C\n  var @x: Float\n  def initialize\n    p self\n    @x = 1.0\n  end\nend",
        "the object is used before field `@x` is assigned",
    );
    err(
        "class C\n  var @x: Int\n  var @y: Int\n  def initialize\n    @x = @y\n    @y = 1\n  end\nend",
        "field `@y` is read before it is assigned",
    );
    err(
        "class C\n  var @x: Int\n  def initialize(xs: Array[Int])\n    xs.each { |v| show }\n    @x = 1\n  end\n  def show -> Void = nil\nend",
        "the object is used before field `@x` is assigned",
    );
    ok("class C\n  var @xs: Array[Int]\n  def initialize(ys: Array[Int])\n    puts \"making\"\n    @xs = ys.map { |y| y * 2 }\n    show\n  end\n  def show -> Void = p(@xs)\nend\nC.new([1])");
    // A subclass assigns its own fields before `super`.
    ok("class A\n  @a: Int\n  def initialize(@a: Int); end\nend\nclass B < A\n  @b: Int\n  def initialize(@b: Int)\n    super(@b)\n  end\nend\nB.new(1)");
    err(
        "class A\n  @a: Int\n  def initialize(@a: Int); end\nend\nclass B < A\n  @b: Int\n  def initialize(b: Int)\n    super(b)\n    @b = b\n  end\nend",
        "field `@b` must be assigned before `super`",
    );
    err(
        "class A\n  @a: Int\n  def initialize(@a: Int); end\nend\nclass B < A\n  @b: Int\nend",
        "field `@b` has no default and `B` has no `initialize` to assign it",
    );
    // A `next` in a do-while loop skips the rest of the body; a `when`
    // body runs after whichever of its conditions matched.
    err(
        "class C\n  @a: Int\n  def initialize(c: Bool)\n    begin\n      next if c\n      @a = 1\n    end while false\n  end\nend",
        "field `@a` is not assigned on every path",
    );
    ok("class C\n  @a: Int\n  def initialize(c: Bool)\n    begin\n      @a = 1\n    end while c\n  end\nend\nC.new(false)");
    ok("class C\n  @a: Int\n  def initialize(c: Bool)\n    begin\n      @a = 1\n      break if c\n      [1].each { |x| next if x > 0 }\n    end while false\n  end\nend\nC.new(false)");
    err(
        "class C\n  @a: Int\n  def initialize(x: Int)\n    case x\n    in ^@a then puts \"same\"\n    else\n    end\n    @a = 1\n  end\nend",
        "field `@a` is read before it is assigned",
    );
    err(
        "class C\n  @a: Int\n  def initialize(x: Int)\n    case x\n    when 1, (@a = 2)\n      puts @a\n    else\n      @a = 3\n    end\n  end\nend",
        "field `@a` is read before it is assigned",
    );
    ok("class C\n  @a: Int\n  def initialize(x: Int)\n    case (@a = x)\n    when 1, 2\n      puts @a\n    end\n  end\nend\nC.new(1)");
    // What `||=` and `&.` may not evaluate assigns nothing for sure.
    err(
        "class C\n  @b: Int\n  def initialize(t: Bool)\n    x = t\n    x ||= (@b = 1) == 1\n  end\nend",
        "field `@b` is not assigned on every path",
    );
    err(
        "class D\n  def f(x: Bool) -> Void = nil\nend\nclass C\n  @b: Int\n  def initialize(d: D?)\n    d&.f((@b = 1) == 1)\n  end\nend",
        "field `@b` is not assigned on every path",
    );
    // Nor what `x ||= v` and `x &&= v` may skip (#1552): the state after is
    // the join of the states before and after `v`, where `x` may make it
    // skip; where it cannot, `v`'s narrowing holds.
    let ms = "def ms(f: Bool) -> String? = f ? \"a\" : nil\nx = ms(true)\ny: Int | String = 1\n";
    for form in ["x ||= (y = \"s\"; \"t\")", "x &&= (y = \"s\"; \"t\")"] {
        err(
            &format!("{ms}{form}\nn: String = y\n"),
            "cannot assign String | Int to `n` of type String",
        );
    }
    err(
        &format!("{ms}x ||= (z := \"t\")\nw: String = z\n"),
        "cannot assign String? to `w` of type String",
    );
    err(
        "class K\n  var @s: String? = nil\n  def initialize; end\n  def s -> String? = @s\n  def s=(v: String?) -> String? = (@s = v)\nend\nk = K.new\ny: Int | String = 1\nk.s ||= (y = \"s\"; \"t\")\nn: String = y\n",
        "cannot assign String | Int to `n` of type String",
    );
    ok("x: String? = nil\ny: Int | String = 1\nx ||= (y = \"s\"; \"t\")\nn: String = y\n");
    // Through `&.` too, with the reader and the operator calls of their
    // own (#1517).
    err(
        "class K\n  var @v: Int = 0\n  def initialize; end\n  def v -> Int = @v\n  def v=(x: Int) -> Int\n    @v = x\n  end\nend\ndef mk(f: Bool) -> K? = f ? K.new : nil\nk = mk(false)\ny: Int | String = 1\nk&.v ||= (y = \"s\"; 1)\nn: String = y\n",
        "cannot assign String | Int to `n` of type String",
    );
    // Nor narrows nor declares for sure (#1521): after `k&.m(...)` the state
    // is the join of the one before its arguments and the one after them.
    let k = "class K\n  def initialize; end\n  def m(b: String) -> Int = 2\n  def n(b: Int) -> Int = 3\nend\ndef mk(f: Bool) -> K? = f ? K.new : nil\nk = mk(false)\n";
    err(
        &format!("{k}y: Int | String = 1\nk&.m((y = \"s\"))\nn: String = y\n"),
        "cannot assign String | Int to `n` of type String",
    );
    err(
        &format!("{k}k&.m((z = \"s\"))\nw: String = z\n"),
        "cannot assign String? to `w` of type String",
    );
    ok(&format!(
        "{k}y: Int | String = 1\nk&.n((y = 2; 1))\nn: Int = y\n"
    ));
    // Every `&.` form, one join (`safe_nav_skip`): a compound assignment
    // with each operator, its value's declaration, a setter's value.
    let kv = "class K\n  var @v: Int = 0\n  var @s: String? = nil\n  def initialize; end\nend\ndef mk(f: Bool) -> K? = f ? K.new : nil\nk = mk(false)\ny: Int | String = 1\n";
    for form in [
        "k&.v += (y = \"s\"; 1)",
        "k&.s ||= (y = \"s\"; \"t\")",
        "k&.s &&= (y = \"s\"; \"t\")",
    ] {
        err(
            &format!("{kv}{form}\nn: String = y\n"),
            "cannot assign String | Int to `n` of type String",
        );
    }
    err(
        &format!("{kv}k&.v += (z = 2; 1)\nw: Int = z\n"),
        "cannot assign Int? to `w` of type Int",
    );
    err(
        &format!("{kv}x: Int = (k&.v = 1)\n"),
        "cannot assign Int? to `x` of type Int",
    );
    // A receiver that may be nil without `Nil` in its type: a type
    // parameter, `Object`; and no "never nil" warning there.
    err(
        "def f[T](k: T) -> Void\n  y: Int | String = 1\n  k&.==((y = \"s\"))\n  n: String = y\nend\n",
        "cannot assign String | Int to `n` of type String",
    );
    let src = "def f(k: Object) -> Void\n  y: Int | String = 1\n  k&.inspect\nend\n";
    assert!(
        warnings(src).iter().all(|w| !w.contains("never nil")),
        "{:?}",
        warnings(src)
    );
    // A lambda made in a skipped argument that assigns a capture: the
    // closure facts are kept after the join (they only keep `y` from
    // being narrowed), so `y` is not narrowed past a call that may run it.
    err(
        &format!("{k}y: Int | String = 1\npr = -> {{ 1 }}\nk&.n((pr = -> {{ y = \"s\"; 1 }}; 1))\ny = 2\npr.call\nm: Int = y\n"),
        "cannot assign Int | String to `m` of type Int",
    );
    // A receiver that is always nil: the arguments never run.
    err(
        "class K\n  def initialize; end\n  def m(b: String) -> Int = 2\nend\nk: K? = nil\ny: Int | String = 1\nk&.m((y = \"s\"))\nn: String = y\n",
        "cannot assign Int to `n` of type String",
    );
    // A parameter's default runs only when the argument is left out; an
    // index target's operands run before the value.
    err(
        "class C\n  @x: String\n  def initialize(a: Int = (@x = \"s\"; 0))\n  end\nend",
        "field `@x` is not assigned on every path",
    );
    err(
        "class C\n  @a: Int\n  def initialize(@a: Int, b: Int = @a)\n  end\nend",
        "field `@a` is read before it is assigned",
    );
    err(
        "class C\n  @x: String\n  def initialize(b: Array::Builder[Int])\n    b[@x.size] = (@x = \"abc\"; 0)\n  end\nend",
        "field `@x` is read before it is assigned",
    );
    // Defaults run before `initialize`.
    ok("class C\n  var @a: Float = 1.0\n  var @b: Float = @a + 1.0\nend\nC.new");
    err(
        "class C\n  var @a: Float = twice\n  var @b: Float\n  def initialize(@b: Float); end\n  def twice -> Float = @b * 2.0\nend",
        "a field's default cannot use the object",
    );
    // Not even once it has assigned every field itself.
    err(
        "class C\n  var @a: Int = (@a = 1; geta)\n  def geta -> Int = @a\nend",
        "a field's default cannot use the object",
    );
    // `raise` ends a path, as does a call of type `Nothing`.
    ok("class C\n  @x: Int\n  def initialize(v: Int)\n    if v > 0\n      @x = v\n    else\n      abort(\"neg\")\n    end\n    show\n  end\n  def show -> Void = p(@x)\nend\nC.new(1)");
    err("raise(\"a\") { puts 1 }", "`raise` takes no block");
    // Not one `&.` may skip.
    err(
        "class D\n  def die -> Nothing = raise \"x\"\nend\nclass C\n  @x: Int\n  def initialize(d: D?)\n    d&.die\n    show\n  end\n  def show -> Void = p(@x)\nend",
        "the object is used before field `@x` is assigned",
    );
    ok("class C\n  @x: Int\n  def initialize(v: Int)\n    if v > 0\n      @x = v\n    else\n      raise \"neg\"\n    end\n    show\n  end\n  def show -> Void = p(@x)\nend\nC.new(1)");
    // A native method on `self` (an accessor, `inspect`) may read the
    // fields too: only `Kernel` functions are fine before they are set.
    err(
        "class C\n  @x: Int\n  @y: Int\n  attr_reader :y\n  def initialize\n    @x = y + 1\n    @y = 2\n  end\nend",
        "the object is used before field `@x` is assigned",
    );
    err(
        "class C\n  @x: Int\n  def initialize\n    puts inspect\n    @x = 1\n  end\nend",
        "the object is used before field `@x` is assigned",
    );
    // A method of a module the class includes does take `self`.
    err(
        "module Leaky\n  def leak -> String = inspect\nend\nclass C\n  include Leaky\n  @x: Int\n  def initialize\n    puts leak\n    @x = 1\n  end\nend",
        "the object is used before field `@x` is assigned",
    );
}

/// #1560's round-one cells: what the flow state must see as the walk
/// did. A compound assignment reads its field (and `||=`/`&&=` may assign
/// nothing); a union receiver's call keeps every member's checks of its
/// arguments.
#[test]
fn a_compound_assignment_calls_its_operator_as_the_written_out_form() {
    // #1650: `x op= v` calls `op` as `x = x op v` does, through the one
    // call path: a union receiver's members (one class's instantiations,
    // two classes, `Int | Float`), a `Self` result, an overload, an ivar
    // and an index target; the result is then assigned back as written
    // out, against the target's declared type, and narrows it the same;
    // `||=` and `&&=` are their own.
    ok("class D[T]\n  @v: T\n  def initialize(@v: T); end\n  def v -> T = @v\n  def +(o: Int) -> Self = self\nend\nclass P\n  def initialize; end\n  def +(o: Int) -> String = \"P\"\nend\nclass Q\n  def initialize; end\n  def +(o: Int) -> String = \"Q\"\nend\nclass O\n  def initialize; end\n  def +(o: Int) -> String = \"int\"\n  def +(o: Object) -> String = \"obj\"\nend\nclass Grid\n  var @a: Int = 1\n  def initialize; end\n  def [](i: Int) -> Int = @a + i\n  def []=(i: Int, v: Int) -> Void\n    @a = v\n  end\nend\nclass Box\n  var @n: Int | Float = 0\n  var @items: Grid = Grid.new\n  def initialize; end\n  def bump -> Int | Float\n    @n += 1.5\n    @items[0] += 10\n    @n\n  end\n  def first -> Int = @items[0]\nend\ndef union_inst(v: D[Int] | D[String]) -> String\n  x = v\n  x += 1\n  y = v\n  y = y + 1\n  \"#{x.v} #{y.v}\"\nend\ndef two_classes(v: P | Q) -> String\n  x: P | Q | String = v\n  x += 1\n  y: P | Q | String = v\n  y = y + 1\n  \"#{x} #{y}\"\nend\ndef overloaded(o: O) -> String\n  x: O | String = o\n  x += 1\n  y: O | String = o\n  y = y + 1\n  \"#{x} #{y}\"\nend\ndef narrow(n: Int) -> Int\n  x: Int | String = n\n  x += 1\n  x + 0\nend\ndef logical(s: String?) -> String\n  x = s\n  x ||= \"d\"\n  y: String? = \"a\"\n  y &&= y + \"b\"\n  x + (y || \"\")\nend\n");
    // The result checked against the declared type, for a local, an ivar
    // and an index target.
    err(
        "def a(n: Int) -> Int\n  x: Int = n\n  x += 1.5\n  0\nend\n",
        "cannot assign Float to `x` of type Int",
    );
    err(
        "class C\n  var @n: Int = 0\n  def initialize; end\n  def b -> Void\n    @n += 1.5\n  end\nend\n",
        "cannot assign Float to `@n` of type Int",
    );
    err(
        "class G\n  def initialize; end\n  def [](i: Int) -> Int = i\n  def []=(i: Int, v: Int) -> Void\n  end\nend\ndef a(g: G) -> Void\n  g[0] += 1.5\nend\n",
        "expects Int but found Float",
    );
    // No operator: the call's text, as for `x = x - 1`.
    err(
        "def a(n: String) -> String\n  x = n\n  x -= 1\n  x\nend\n",
        "undefined method `-` for String",
    );
    // No overload takes the value: described by its type, as the call's.
    err(
        "def a(x: Int | Float) -> Int\n  y = 10\n  y += x\n  0\nend\n",
        "no overload of `+` on Int matches (Int | Float)",
    );
    // A writer per member refuses the joined result alike in both forms.
    let kl = "class K\n  var @v: Int = 1\n  def initialize; end\n  def v -> Int = @v\n  def v=(x: Int) -> Void\n    @v = x\n  end\nend\nclass L\n  var @v: Float = 1.5\n  def initialize; end\n  def v -> Float = @v\n  def v=(x: Float) -> Void\n    @v = x\n  end\nend\n";
    for form in ["k.v += 1", "k.v = k.v + 1"] {
        err(
            &format!("{kl}def a(k: K | L) -> Void\n  {form}\nend\n"),
            "argument `x` of v=(x: Int) -> Void expects Int but found Int | Float",
        );
    }
}

#[test]
fn a_compound_assignments_value_is_typed_against_the_operators_parameter() {
    // #1656: the value of `x op= v` is the operator call's own argument,
    // typed once by the call against its parameter as in `x = x op v`: a
    // symbol for an enum, an integer literal for `Float` and `Integer`, an
    // untyped lambda; for a local, an ivar, an index, an attribute and a
    // `&.` target, a side effect in the value, a block checked per type.
    ok("enum Color\n  variant Red\n  variant Green\nend\nclass W\n  def initialize; end\n  def +(c: Color) -> String = \"color #{c}\"\n  def -(i: Integer) -> String = \"integer #{i}\"\n  def *(f: (Int) -> Int) -> String = \"proc #{f.call(2)}\"\n  def /(f: Float) -> String = \"float #{f}\"\nend\nclass Meter\n  @d: Float\n  def initialize(@d: Float); end\n  def +(e: Float) -> Meter = Meter.new(@d + e)\n  override def to_s -> String = \"#{@d}m\"\nend\nclass Box\n  var @m: Meter = Meter.new(0.5)\n  def initialize; end\n  def go -> String\n    @m += 2\n    @m.to_s\n  end\nend\nclass G\n  var @xs: Float = 0.0\n  def initialize; end\n  def [](i: Int) -> Float = @xs + i\n  def []=(i: Int, v: Float) -> Void\n    @xs = v\n  end\nend\nclass K\n  var @v: Float = 1.5\n  def initialize; end\n  def v -> Float = @v\n  def v=(x: Float) -> Void\n    @v = x\n  end\nend\ndef sym(w: W) -> String\n  x: W | String = w\n  x += :red\n  y: W | String = w\n  y = y + :red\n  \"#{x} #{y}\"\nend\ndef ints(w: W) -> String\n  x: W | String = w\n  x -= 5\n  y: W | String = w\n  y = y - 5\n  z: W | String = w\n  z /= 1\n  u: W | String = w\n  u = u / 1\n  \"#{x} #{y} #{z} #{u}\"\nend\ndef lam(w: W) -> String\n  x: W | String = w\n  x *= ->(a) { a + 1 }\n  y: W | String = w\n  y = y * ->(a) { a + 1 }\n  \"#{x} #{y}\"\nend\ndef targets(k: K?) -> String\n  g = G.new\n  g[1] += 2\n  k&.v += 1\n  k2 = K.new\n  k2.v += 2\n  \"#{g[0]} #{k&.v} #{k2.v} #{Box.new.go}\"\nend\ndef side(n: Int) -> String\n  x = n\n  x += (y = 2; y * 10)\n  \"#{x} #{y}\"\nend\ndef per_type -> String\n  r = \"\"\n  [1, 2].each { |i| s = i; s += 1; r = r + s.to_s }\n  [1.5].each { |f| s = f; s += 1; r = r + \" \" + s.to_s }\n  r\nend\n");
    // Members whose parameters differ (`Float`, `Int`) with a literal:
    // refused alike in both forms.
    let errors = diagnostics("class A\n  def initialize; end\n  def +(o: Float) -> String = \"A #{o}\"\nend\nclass B\n  def initialize; end\n  def +(o: Int) -> String = \"B #{o}\"\nend\ndef mixed(o: A | B) -> String\n  x: A | B | String = o\n  x += 1\n  y: A | B | String = o\n  y = y + 1\n  \"#{x} #{y}\"\nend\n");
    assert_eq!(
        errors
            .iter()
            .filter(
                |e| e.contains("argument `o` of +(o: Float) -> String expects Float but found Int")
            )
            .count(),
        2,
        "{errors:?}"
    );
    // Members that convert the literal differently (`Integer`, `Int`):
    // refused alike in both forms (#1667's rule, #1668).
    for form in ["q += 1", "q = q + 1"] {
        err(
            &"class A\n  def initialize; end\n  def +(x: Integer) -> String = \"A #{x.class}\"\nend\nclass B\n  def initialize; end\n  def +(x: Int) -> String\n    \"B #{x * 4611686018427387904}\"\n  end\nend\ndef c(v: A | B) -> String\n  q: A | B | String = v\n  q += 1\n  q.to_s\nend\nputs c(B.new)\n".replace("q += 1", form),
            "argument `x` of +(x: Integer) -> String expects Integer but found Int",
        );
    }
    // The value is typed once: its errors, as the written-out form's, once.
    let errors = diagnostics("def a(n: Int) -> Int\n  x = n\n  x += undefined_thing\n  y = n\n  y = y + undefined_thing\n  x + y\nend\ndef b(n: Int) -> Int\n  x = n\n  x += [1].map { |e| e.nope }\n  y = n\n  y = y + [1].map { |e| e.nope }\n  x + y\nend\n");
    for (text, n) in [
        ("undefined local variable or method `undefined_thing`", 2),
        (
            "cannot call `nope` on a value whose type is not yet known",
            2,
        ),
    ] {
        assert_eq!(
            errors.iter().filter(|e| e.contains(text)).count(),
            n,
            "{errors:?}"
        );
    }
}

#[test]
fn definite_initialization_compound_assignments_and_union_calls() {
    let read = "field `@a` is read before it is assigned";
    err_at(
        "class C\n  var @a: Int\n  def initialize(n: Int)\n    @a += n\n  end\nend\np C.new(1)",
        read,
        4,
    );
    let o2 = "class C\n  var @a: Int\n  var @b: Int\n  def initialize(n: Int)\n    @b = 1\n    @a ||= n\n  end\nend\np C.new(1)";
    err_at(o2, read, 6);
    err_at(
        o2,
        "field `@a` is not assigned on every path through `initialize`",
        4,
    );
    err_at(
        "class P\n  @p: Int\n  def initialize(@p: Int); end\nend\nclass C < P\n  var @a: Int\n  def initialize(n: Int)\n    @a += 1\n    super(n)\n  end\nend\np C.new(1)",
        read,
        8,
    );
    let b33 = "class C\n  var @a: String\n  def initialize(xs: Array[Int])\n    @a &&= sz\n    @a = \"s\"\n  end\n  def sz -> Int = @a.size\nend\np C.new([]).sz";
    err_at(b33, read, 4);
    err_at(b33, "the object is used before field `@a` is assigned", 4);
    let members = "class A\n  def initialize; end\n  def m(v: Int) -> Int = v + 1\nend\nclass B\n  def initialize; end\n  def m(v: Int) -> Int = v + 2\nend\ndef pick(f: Bool) -> A | B = f ? A.new : B.new\n";
    err_at(
        &format!("{members}class C\n  @a: Int\n  def initialize(f: Bool)\n    x = pick(f)\n    r = x.m(@a)\n    puts r\n    @a = 1\n  end\nend\nC.new(true)"),
        read,
        14,
    );
    err_at(
        "class A\n  def initialize; end\n  def m(v: C) -> Int = v.size\nend\nclass B\n  def initialize; end\n  def m(v: C) -> Int = v.size + 1\nend\ndef pick(f: Bool) -> A | B = f ? A.new : B.new\nclass C\n  var @a: String\n  def initialize(f: Bool)\n    x = pick(f)\n    puts x.m(self)\n    @a = \"s\"\n  end\n  def size -> Int = @a.size\nend\nC.new(true)",
        "the object is used before field `@a` is assigned",
        14,
    );
    err_at(
        &format!(
            "{members}class C\n  var @b: Int = pick(true).m(@c)\n  var @c: Int = 5\nend\np C.new"
        ),
        "field `@c` is read before it is assigned",
        11,
    );
    // A path ending in an expression of type `Nothing` ends there, as the
    // checker's reachability decides (#1609, the maintainer's (A1)): a
    // call of a `() -> Nothing` procedure, a `loop` or `while true` with
    // no `break`. (The program run interpreted and compiled is the build
    // test `init_nothing_paths_run`; the formal model does not end paths
    // there yet, #1616.)
    for body in [
        "def initialize(f: Bool, l: () -> Nothing)\n    if f\n      @a = 1\n    else\n      l.call\n    end\n  end",
        "def initialize(f: Bool)\n    if f\n      @a = 2\n    else\n      loop { puts \"x\" }\n    end\n  end",
        "def initialize(f: Bool)\n    if f\n      @a = 3\n    else\n      while true\n        puts \"x\"\n      end\n    end\n  end",
    ] {
        ok(&format!("class C\n  @a: Int\n  {body}\n  def a -> Int = @a\nend"));
    }
    // Here a `loop` whose only way out is a `return`: the `return` is
    // still checked.
    let f3 = "class C\n  @a: Int\n  def initialize(f: Bool)\n    if f\n      @a = 1\n    else\n      loop do\n        [1].each { |x| break }\n        return if f == false\n      end\n    end\n  end\n  def a -> Int = @a\nend\np C.new(false).a + 1";
    err_at(
        f3,
        "field `@a` is not assigned when `initialize` returns",
        9,
    );
    let errs = diagnostics(f3);
    assert!(
        !errs
            .iter()
            .any(|e| e.contains("not assigned on every path")),
        "{errs:?}"
    );
}

#[test]
fn the_leave_state_is_part_of_the_checks_flow_state() {
    // #1550: whether the object may have left `initialize` is part of the
    // checker's flow state (`Env::left`, in `Snapshot`), set where the
    // checker decides a leave and read at an assignment to a field
    // without `var`: no second walk mirrors the flow.
    let reg = "class Reg\n  def initialize; end\n  def add(o: Object) -> Void\n  end\n  def addb(o: Object) -> Bool = true\n  def gob(&: () -> Void) -> Bool\n    yield\n    true\n  end\nend\n";
    let left = "field `@a` is assigned after the object may have left `initialize`";
    let c = |sig: &str, body: &str| {
        format!(
            "{reg}class C\n  @a: Int | String | Nil\n  def initialize({sig})\n{body}  end\nend\n"
        )
    };
    // The reproducers: a `for` (its body and its `when`, checked as its
    // `each`), a parameter default, pattern expressions (`case`/`in`, an
    // alternative, a hash pattern, `expr in`).
    err(
        &c(
            "r: Reg",
            "    @a = 10\n    for i in [1, 2] do\n      @a = i\n      r.add(self)\n    end\n",
        ),
        left,
    );
    err(&c("r: Reg", "    for i in [1, 2] when r.gob { @a = (i == 1 ? 10 : \"s\") } do\n      r.add(self)\n    end\n"), left);
    err(
        &c(
            "r: Reg, x: Bool = r.addb(self), y: Bool = r.gob { @a = \"s\" }",
            "",
        ),
        left,
    );
    err(&c("r: Reg", "    @a = 1\n    case [true, true]\n    in [^(r.addb(self)), ^(r.gob { @a = \"s\" })] then p 1\n    else p 2\n    end\n"), left);
    err(&c("r: Reg", "    @a = 1\n    case true\n    in false | ^(r.addb(self) && r.gob { @a = \"s\" }) then p 1\n    else p 2\n    end\n"), left);
    err(&c("r: Reg", "    @a = 1\n    case {k: true}\n    in {k: ^(r.addb(self) && r.gob { @a = \"s\" })} then p 1\n    else p 2\n    end\n"), left);
    err(
        &c(
            "r: Reg",
            "    @a = 1\n    p([true, true] in [^(r.addb(self)), ^(r.gob { @a = \"s\" })])\n",
        ),
        left,
    );
    // Code run again reaches an assignment after a leave its own round
    // made (`Env::pending`): a loop's next round, a block run again, a
    // `begin` a `retry` runs again (the body; a clause), nested loops (the
    // outer round's leave reaches the inner loop's assignment). (The note
    // saying the code runs again: diagnostics.rs.)
    let errors = diagnostics(&c(
        "r: Reg",
        "    i = 0\n    while i < 2\n      @a = i\n      r.add(self)\n      i += 1\n    end\n",
    ));
    assert!(errors.iter().any(|e| e.contains(left)), "{errors:?}");
    err(
        &c(
            "r: Reg",
            "    [1, 2].each do |i|\n      @a = i\n      r.add(self)\n    end\n",
        ),
        left,
    );
    err(&c("r: Reg", "    n = 0\n    begin\n      @a = n\n      r.add(self)\n      n += 1\n      raise \"x\" if n < 2\n    rescue\n      retry\n    end\n"), left);
    err(&c("r: Reg", "    n = 0\n    begin\n      @a = n\n      n += 1\n      raise \"x\" if n < 2\n    rescue\n      r.add(self)\n      retry\n    end\n"), left);
    err(&c("r: Reg", "    i = 0\n    while i < 2\n      j = 0\n      while j < 1\n        @a = j\n        j += 1\n      end\n      r.add(self)\n      i += 1\n    end\n"), left);
    let errors = diagnostics(&format!("{reg}class C\n  @a: Int | String | Nil\n  def initialize(r: Reg)\n    i = 0\n    while i < 2\n      @a = i\n      r.add(self)\n      i += 1\n    end\n  end\nend\n"));
    let joined = errors.join("\n");
    assert!(joined.contains(left), "{joined}");
    // A leave in no round before the assignment: accepted.
    ok(&c(
        "r: Reg",
        "    i = 0\n    while i < 2\n      @a = i\n      i += 1\n    end\n    r.add(self)\n",
    ));
    // The joins: a leave on one path is "may have left" (`merge_with`), a
    // skipped `&.`'s argument too (#1542's join), and a union receiver's
    // members, each checked from the state after the receiver (#1555).
    err(
        &c("r: Reg, k: Bool", "    r.add(self) if k\n    @a = 1\n"),
        left,
    );
    err(
        &c("r: Reg?", "    @a = 0\n    r&.add(self)\n    @a = 1\n"),
        left,
    );
    err("class P\n  def initialize; end\n  def take(o: Object) -> Void\n  end\nend\nclass Q\n  def initialize; end\n  def take(o: Object) -> Void\n  end\nend\nclass C\n  @a: Int | String | Nil\n  def initialize(k: Bool)\n    x = k ? P.new : Q.new\n    @a = 0\n    x.take(self)\n    @a = 1\n  end\nend\n", left);
    // One error for a closure's assignment (the closure's own), at an `@`
    // parameter after a default's leave the parameter's span.
    let errors = diagnostics(&c("", "    @a = 1\n    f = -> { @a = \"s\" }\n    f.()\n"));
    assert_eq!(errors.len(), 1, "{errors:?}");
    err(&format!("{reg}class C\n  @a: Int | String | Nil\n  def initialize(r: Reg, x: Bool = r.addb(self), @a: Int | String = 1)\n  end\nend\n"), left);
    // `ref.get(self)` on a `Meta::FieldRef` is a read of the field, not a
    // leave (decided 2026-12-06, #1550 (a)), in an `initialize` as in a
    // field initializer; every other use of `self` stays one: another
    // argument, a `self` inside a larger argument, `set`, a handle passed
    // on with `self`, and a `get(self)` of a class that is no `FieldRef`.
    let refs = "class Other\n  def initialize; end\nend\nclass G\n  def initialize; end\n  def get(o: Object) -> Int = 1\nend\n";
    let fc = |body: &str| {
        format!("{reg}{refs}class C\n  @a: Int | String | Nil\n  var @n: Int = 3\n  def initialize(@a: Int | String | Nil); end\n  def leak(r: Reg) -> Void\n    r.add(self)\n  end\n  static def self.gen -> Void\n    h = field_ref[Int](:n)\n    def_initialize([:r, :g]) do |r: Reg, g: G|\n{body}      @a = 1\n    end\n  end\nend\n")
    };
    let gen_left =
        "field `@a` is assigned after the object may have left the generated `initialize`";
    ok(&fc("      p h.get(self)\n"));
    err(&fc("      p h.get((leak(r); self))\n"), gen_left);
    err(&fc("      h.set(self, 4)\n"), gen_left);
    err(&fc("      r.add(h)\n      r.add(self)\n"), gen_left);
    err(&fc("      p g.get(self)\n"), gen_left);
    // `raise` ends a path: no leave.
    ok(&c(
        "k: Bool",
        "    @a = 1\n    raise \"no\" if k\n    @a = 2\n",
    ));
    // `object_level`, for `own_self`, `bind_outer_self` and `super`: in a
    // block lifted to the generated `initialize`, a call falling through
    // a receiver block (`instance_exec`) to the object lets it leave.
    let html = "class Html\n  var @n: Int\n  def initialize; @n = 0; end\nend\n";
    err(
        &format!("{reg}{html}class Base\n  @a: Int | String\n  def initialize(@a: Int | String); end\n  def leak(r: Reg) -> Void\n    r.add(self)\n  end\n  static def self.gen -> Void\n    def_initialize(:r) do |r: Reg|\n      @a = 10\n      Html.new.instance_exec {{ leak(r) }}\n      r.gob {{ @a = \"s\" }}\n    end\n  end\nend\n"),
        "field `@a` is assigned after the object may have left the generated `initialize`",
    );
}

#[test]
fn a_generated_initializes_assignment_errors_do_not_rule_its_overload_out() {
    // #1519: the definite assignment of a block given to `def_initialize`
    // is the same for each of its overloads (one block, one class), so
    // its errors do not make the overload search pass the candidate by:
    // each program is refused with exactly them, and no "no overload"
    // (the issue's, a field never assigned, one assigned on one path, in a
    // generic class in a module, and through each of the four forms: no
    // parameters, one, a pair, keywords).
    let cells: &[(&str, &[&str])] = &[
        // r1
        ("class Base\n  @n: Int\n  def initialize(@n: Int); end\n  def helper -> Int = 1\n  static def self.gen_init -> Void\n    def_initialize(:n) do |n: Int|\n      helper\n      @n = n\n    end\n  end\nend\n", &["the object is used before field `@n` is assigned", "field `@n` is assigned after the object may have left the generated `initialize`"]),
        // r2
        ("class Base\n  @n: Int\n  @m: Int\n  def initialize(@n: Int, @m: Int); end\n  static def self.gen_init -> Void\n    def_initialize(:n) do |n: Int|\n      @n = n\n    end\n  end\nend\n", &["field `@m` is not assigned on every path through the generated `initialize`"]),
        // r3
        ("class Base\n  @n: Int\n  def initialize(@n: Int); end\n  static def self.gen_init -> Void\n    def_initialize(:n) do |n: Int|\n      if n > 0\n        @n = n\n      end\n    end\n  end\nend\n", &["field `@n` is not assigned on every path through the generated `initialize`"]),
        // n1
        ("module Outer\n  class Base[T]\n    @n: Int\n    @m: Int\n    def initialize(@n: Int, @m: Int); end\n    static def self.gen_init -> Void\n      def_initialize(:n) do |n: Int|\n        @n = n\n      end\n    end\n  end\nend\n", &["field `@m` is not assigned on every path through the generated `initialize`"]),
        // f0
        ("class F0\n  @n: Int\n  @m: Int\n  def initialize(@n: Int, @m: Int); end\n  static def self.gen_init -> Void\n    def_initialize do\n      @n = 1\n    end\n  end\nend\n", &["field `@m` is not assigned on every path through the generated `initialize`"]),
        // f2
        ("class F2\n  @n: Int\n  @m: Int\n  @k: Int\n  def initialize(@n: Int, @m: Int, @k: Int); end\n  static def self.gen_init -> Void\n    def_initialize([:n, :m]) do |n: Int, m: Int|\n      @n = n\n      @m = m\n    end\n  end\nend\n", &["field `@k` is not assigned on every path through the generated `initialize`"]),
        // fk
        ("class Fk\n  @n: Int\n  @m: Int\n  def initialize(@n: Int, @m: Int); end\n  static def self.gen_init -> Void\n    def_initialize(keywords: [Meta::Keyword.new(:n, Int, true)]) do |h: Hash[Symbol, Object]|\n      @n = 1\n    end\n  end\nend\n", &["field `@m` is not assigned on every path through the generated `initialize`"]),
    ];
    for (src, want) in cells {
        let errors = diagnostics(src);
        assert_eq!(errors.len(), want.len(), "{src}\n{errors:#?}");
        for (e, w) in errors.iter().zip(want.iter()) {
            assert!(e.starts_with(w), "{src}\n{errors:#?}");
        }
    }
    // A block no overload takes (two parameters for one name) is still
    // refused as no overload's, beside its own errors.
    let errors = diagnostics("class Ar\n  @n: Int\n  @m: Int\n  def initialize(@n: Int, @m: Int); end\n  static def self.gen_init -> Void\n    def_initialize(:n) do |n: Int, x: Int|\n      @n = n\n    end\n  end\nend\n");
    assert!(
        errors
            .iter()
            .any(|e| e.starts_with("no overload of `def_initialize`")),
        "{errors:#?}"
    );
}

#[test]
fn the_leave_state_keeps_what_a_rewind_ran() {
    // #1566's first review: programs main refuses (#1518's walk, its
    // `left_since`) that the leave state lost where the checker rewinds
    // its flow state rather than choosing an alternative (a loop's exits,
    // a `rescue` clause's or an `ensure`'s entry, a block's or a loop's
    // `next` and `break` paths, an `else` after a `retry`, a later
    // `case`/`in` arm, a loop's condition), kept by the leave log
    // (`keep_left_since`). Each is refused, as on main.
    for src in [
        // refute1518b/old/d4.qz
        r##"class C
  include Shareable
  @x: Int | String
  def initialize
    @x = 10
    n = 0
    t: Task[Int]? = nil
    begin
      n += 1
      raise "e" if n < 2
    rescue
      t = start
      Task.sleep(20.ms)
      retry
    else
      @x = "s"
    end
    p t&.await
  end
  def start -> Task[Int]
    Task.spawn { go }
  end
  def go -> Int
    if @x.is_a?(Int)
      Task.sleep(60.ms)
      @x + 1
    else
      0
    end
  end
end
C.new
puts "ok"
"##,
        // refute1518c/m/c3/ens_break2.qz
        r##"class Reg
  var @o: C? = nil
  def add(o: C) -> Void
    @o = o
  end
  def addo(o: Object) -> Void
    if o.is_a?(C)
      @o = o
    end
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
end
class H
  def run(&: () -> Void) -> Void = yield
  def keep(&blk: () -> Void) -> Void
  end
end

class C
  @a: Int | String
  var @v: Int = 0
  def initialize(r: Reg)
    @a = 10
    i = 0
    while i < 2
      begin
        break if i == 1
        i += 1
      ensure
        leak(r)
      end
    end
    r.go { @a = "s" }
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts "STALE" unless @a.is_a?(Int)
      puts @a + 1
    end
  end
  def helper -> Int = 1
  def leak(r: Reg) -> Bool
    r.add(self)
    true
  end
  def boom(r: Reg) -> Nothing
    r.add(self)
    raise "e"
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1518c/m/c3/ens_raise_in.qz
        r##"class Reg
  var @o: C? = nil
  def add(o: C) -> Void
    @o = o
  end
  def addo(o: Object) -> Void
    if o.is_a?(C)
      @o = o
    end
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
end
class H
  def run(&: () -> Void) -> Void = yield
  def keep(&blk: () -> Void) -> Void
  end
end

class C
  @a: Int | String
  var @v: Int = 0
  def initialize(r: Reg)
    @a = 10
    begin
      begin
        raise "x"
      ensure
        leak(r)
      end
    rescue
      nil
    end
    r.go { @a = "s" }
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts "STALE" unless @a.is_a?(Int)
      puts @a + 1
    end
  end
  def helper -> Int = 1
  def leak(r: Reg) -> Bool
    r.add(self)
    true
  end
  def boom(r: Reg) -> Nothing
    r.add(self)
    raise "e"
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1518c/m/c3/loop_in_blk.qz
        r##"class Reg
  var @o: C? = nil
  def add(o: C) -> Void
    @o = o
  end
  def addo(o: Object) -> Void
    if o.is_a?(C)
      @o = o
    end
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
end
class H
  def run(&: () -> Void) -> Void = yield
  def keep(&blk: () -> Void) -> Void
  end
end

class C
  @a: Int | String
  var @v: Int = 0
  def initialize(r: Reg)
    @a = 10
    [1, 2].each do |i|
      @a = "s" if i == 2
      j = 0
      while j < 1
        leak(r)
        j += 1
      end
    end
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts "STALE" unless @a.is_a?(Int)
      puts @a + 1
    end
  end
  def helper -> Int = 1
  def leak(r: Reg) -> Bool
    r.add(self)
    true
  end
  def boom(r: Reg) -> Nothing
    r.add(self)
    raise "e"
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1518c/m/c3/nested_loops.qz
        r##"class Reg
  var @o: C? = nil
  def add(o: C) -> Void
    @o = o
  end
  def addo(o: Object) -> Void
    if o.is_a?(C)
      @o = o
    end
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
end
class H
  def run(&: () -> Void) -> Void = yield
  def keep(&blk: () -> Void) -> Void
  end
end

class C
  @a: Int | String
  var @v: Int = 0
  def initialize(r: Reg)
    @a = 10
    i = 0
    while i < 2
      @a = "s" if i == 1
      j = 0
      while j < 1
        leak(r)
        j += 1
      end
      i += 1
    end
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts "STALE" unless @a.is_a?(Int)
      puts @a + 1
    end
  end
  def helper -> Int = 1
  def leak(r: Reg) -> Bool
    r.add(self)
    true
  end
  def boom(r: Reg) -> Nothing
    r.add(self)
    raise "e"
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1518/m/m1_13.qz
        r##"class H
  def run(&: () -> Void) -> Void = yield
  def twice(&: (Int) -> Void) -> Void
    yield 0
    yield 1
  end
  def keep(&blk: () -> Int) -> Int = 1
  def take(f: () -> Int) -> Int = 1
end
class C
  @x: Int | String
  var @v: Int
  def initialize(c: Bool, h: H)
    @v = 0
    @x = 10
    begin
      @v = 1
    ensure
      helper
    end
    @x = "s"
  end
  def helper -> Int = 1
  def self.helper -> Int = 2
  def other(o: Object) -> Int = 1
  def at_once(&: () -> Int) -> Int = yield
  attr_reader :v
end
C.new(true, H.new)
puts "ok"
"##,
        // refute1518/m/m1_51.qz
        r##"class H
  def run(&: () -> Void) -> Void = yield
  def twice(&: (Int) -> Void) -> Void
    yield 0
    yield 1
  end
  def keep(&blk: () -> Int) -> Int = 1
  def take(f: () -> Int) -> Int = 1
end
class C
  @x: Int | String
  var @v: Int
  def initialize(c: Bool, h: H)
    @v = 0
    @x = 10
    i = 0
    while i < 2
      i += 1
      begin
        @x = "s"
      ensure
        helper
      end
    end
  end
  def helper -> Int = 1
  def self.helper -> Int = 2
  def other(o: Object) -> Int = 1
  def at_once(&: () -> Int) -> Int = yield
  attr_reader :v
end
C.new(true, H.new)
puts "ok"
"##,
        // refute1518/m/m2_11.qz
        r##"class H
  def run(&: () -> Void) -> Void = yield
  def twice(&: (Int) -> Void) -> Void
    yield 0
    yield 1
  end
  def keep(&blk: () -> Int) -> Int = 1
  def take(f: () -> Int) -> Int = 1
end
class C
  @x: Int | String
  var @v: Int
  def initialize(c: Bool, h: H)
    @v = 0
    @x = 10
    n = 0
    begin
      n += 1
      raise "e" if n < 3
    rescue
      helper
      retry
    else
      @x = "s"
    end
  end
  def helper -> Int = 1
  def self.helper -> Int = 2
  def other(o: Object) -> Int = 1
  def at_once(&: () -> Int) -> Int = yield
  attr_reader :v
end
C.new(true, H.new)
puts "ok"
"##,
        // refute1518/m/m2_6.qz
        r##"class H
  def run(&: () -> Void) -> Void = yield
  def twice(&: (Int) -> Void) -> Void
    yield 0
    yield 1
  end
  def keep(&blk: () -> Int) -> Int = 1
  def take(f: () -> Int) -> Int = 1
end
class C
  @x: Int | String
  var @v: Int
  def initialize(c: Bool, h: H)
    @v = 0
    @x = 10
    n = 0
    begin
      n += 1
      raise "e" if n < 3
    rescue
      begin
        @x = "s"
      ensure
        helper
      end
      retry
    end
  end
  def helper -> Int = 1
  def self.helper -> Int = 2
  def other(o: Object) -> Int = 1
  def at_once(&: () -> Int) -> Int = yield
  attr_reader :v
end
C.new(true, H.new)
puts "ok"
"##,
        // refute1518/p/d4.qz
        r##"class C
  include Shareable
  @x: Int | String
  def initialize
    @x = 10
    n = 0
    t: Task[Int]? = nil
    begin
      n += 1
      raise "e" if n < 2
    rescue
      t = start
      Task.sleep(20.ms)
      retry
    else
      @x = "s"
    end
    p t&.await
  end
  def start -> Task[Int]
    Task.spawn { go }
  end
  def go -> Int
    if @x.is_a?(Int)
      Task.sleep(60.ms)
      @x + 1
    else
      0
    end
  end
end
C.new
puts "ok"
"##,
        // refute1566/a/j_eachbreak.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    [1].each do |i|
     if r.t
      r.add(self)
      break
     end
    end
    r.go { @a = "s" }
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/a/j_ensure.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    begin
     r.t
    ensure
     r.add(self)
    end
    r.go { @a = "s" }
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/a/j_loopbreak2.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    loop do
     if r.t
      r.add(self)
      break
     end
    end
    r.go { @a = "s" }
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/a/j_nestedloop.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    for i in [1] do
     [1].each { |j| while r.once
     r.add(self)
     end }
    end
    r.go { @a = "s" }
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/a/j_whilenext.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    k = 0
    while k < 2
     k += 1
     next if r.addb(self)
    end
    r.go { @a = "s" }
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/a/j_while.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    while r.once
     r.add(self)
    end
    r.go { @a = "s" }
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/a/p_ensureloop.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    [10, "s", 10].each do |v|
     begin
      r.go { @a = v }
     ensure
      r.add(self)
     end
    end
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/a/p_innerleak.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    [10, "s", 10].each do |v|
     r.go { @a = v }
     while r.once
      r.add(self)
     end
    end
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/a/p_retryensure.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    k = 0
    begin
     begin
      k += 1
      r.go { @a = (k == 1 ? 10 : "s") }
      raise "x" if k < 2
     ensure
      r.add(self)
     end
    rescue
     retry
    end
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/a/p_retrynested.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    k = 0
    begin
     k += 1
     r.go { @a = (k == 1 ? 10 : "s") }
     begin
      raise "x" if k < 2
     rescue
      r.add(self)
      raise "y"
     end
    rescue
     retry
    end
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/a/p_whilecondasg.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    k = 0
    while r.gob { @a = (k == 0 ? 10 : "s") } && k < 2
     k += 1
     r.add(self)
    end
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/b/d_condasg_while.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    k = 0
    while (@a = (k == 0 ? 10 : "s")).is_a?(Int) || k < 3
     k += 1
     r.add(self)
     r.go { nil }
    end
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/b/d_dowhile.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    begin
     r.add(self)
    end while r.f
    r.go { @a = "s" }
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/b/d_eachnextafter.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    [1].each do |v|
     if r.t
      r.add(self)
      next
     end
     r.t
    end
    r.go { @a = "s" }
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/b/d_eachnext.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    [10, "s", 10].each do |v|
     r.go { @a = v }
     if r.t
      r.add(self)
      next
     end
     r.t
    end
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/b/d_ensdirect.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    begin
     r.t
    ensure
     r.add(self)
    end
    @a = "s"
    r.go { nil }
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/b/d_ensloopbreak.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    while true
     begin
      break
     ensure
      r.add(self)
     end
    end
    r.go { @a = "s" }
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/b/d_ensraise.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    begin
     begin
      if r.t
       r.add(self)
       raise "x"
      end
     ensure
      r.go { @a = "s" }
     end
    rescue
     nil
    end
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/b/d_ensret.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    begin
     if r.t
      r.add(self)
      return
     end
    ensure
     r.go { @a = "s" }
    end
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/b/d_rescraise_in.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    begin
     if r.t
      r.add(self)
      raise "x"
     end
    rescue
     r.go { @a = "s" }
    end
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/b/d_rescraise.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    begin
     if r.t
      r.add(self)
      raise "x"
     end
    rescue
     nil
    end
    r.go { @a = "s" }
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/b/d_retryraise.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    k = 0
    begin
     k += 1
     r.go { @a = (k == 1 ? 10 : "s") }
     if k < 2
      r.add(self)
      raise "x"
     end
    rescue
     retry
    end
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/b/d_untilbody.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    until !r.once
     r.add(self)
    end
    r.go { @a = "s" }
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/b/d_untilcondasg.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    k = 0
    until r.gob { @a = (k == 0 ? 10 : "s") } && k >= 2
     k += 1
     r.add(self)
    end
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/b/d_whilebreakcond.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    while r.once
     if r.t
      r.add(self)
      break
     end
    end
    r.go { @a = "s" }
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/b/d_whiledirect.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    while r.once
     r.add(self)
    end
    @a = "s"
    r.go { nil }
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/b/d_whilenext2.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    k = 0
    while k < 2
     k += 1
     r.go { @a = (k == 1 ? 10 : "s") }
     if k == 1
      r.add(self)
      next
     end
    end
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/b/d_whilenext.qz
        r##"def fn_true -> Bool = true
class G
  def get(o: C) -> Int
    o.reg.add(o)
    1
  end
end
class Reg
  var @o: C? = nil
  var @fs: Array[() -> Void] = []
  var @n: Int = 0
  def add(o: C) -> Void
    @o = o
  end
  def addb(o: C) -> Bool
    @o = o
    true
  end
  def addi(o: C) -> Int
    @o = o
    0
  end
  def t -> Bool = true
  def f -> Bool = false
  def i -> Int = 1
  def once -> Bool
    @n += 1
    @n < 3
  end
  def boom -> Void
    raise "boom" if @n < 2
  end
  def bump -> Void
    @n += 1
  end
  def nilr -> Reg? = nil
  def two(a: Bool, b: Bool) -> Void
  end
  def keep(f: () -> Void) -> Void
    @fs = @fs.push(f)
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
  def gob(&: () -> Void) -> Bool
    go { yield }
    true
  end
  def twice(&: () -> Void) -> Void
    yield
    yield
  end
  def ov(&blk: () -> Void) -> Void
    yield
  end
  def ov(f: () -> Int) -> Void
    @fs = @fs.push(-> { f.call; nil })
  end
end
class C
  @a: Int | String
  @reg: Reg
  def reg -> Reg = @reg
  def initialize(r: Reg)
    @reg = r
    @a = 10
    k = 0
    while k < 2
     k += 1
     r.go { @a = (k == 1 ? 10 : "s") }
     if r.t
      r.add(self)
      next
     end
     break
    end
  end
  def leak -> Bool
    @reg.add(self)
    true
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  def self.reg(o: C) -> Void
    o.reg.add(o)
  end
end
C.new(Reg.new)
puts "ok"
"##,
        // refute1566/g/while_blk/lib.qz
        r##"class Reg
  var @o: Base? = nil
  var @n: Int = 0
  def add(o: Base) -> Void
    @o = o
  end
  def t -> Bool = true
  def once -> Bool
    @n += 1
    @n < 3
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
end
class Html
  def div -> Void
  end
end
class Base
  @a: Int | String = 1
  def leak(r: Reg) -> Void
    r.add(self)
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  static def self.gen -> Void

    def_initialize(:r) do |r: Reg|
@a = 10
while r.once
 leak(r)
end
r.go { @a = "s" }
    end
  end
end
"##,
        // refute1566/g/ens_blk/lib.qz
        r##"class Reg
  var @o: Base? = nil
  var @n: Int = 0
  def add(o: Base) -> Void
    @o = o
  end
  def t -> Bool = true
  def once -> Bool
    @n += 1
    @n < 3
  end
  def go(&: () -> Void) -> Void
    o = @o
    if o
      o.peek { yield }
    else
      yield
    end
  end
end
class Html
  def div -> Void
  end
end
class Base
  @a: Int | String = 1
  def leak(r: Reg) -> Void
    r.add(self)
  end
  def peek(&: () -> Void) -> Void
    if @a.is_a?(Int)
      yield
      puts @a + 1
    end
  end
  static def self.gen -> Void

    def_initialize(:r) do |r: Reg|
@a = 10
begin
 r.t
ensure
 leak(r)
end
r.go { @a = "s" }
    end
  end
end
"##,
    ] {
        let errors = diagnostics(src);
        assert!(
            errors.iter().any(|e| e.contains("may have left")),
            "{errors:?}\n{src}"
        );
    }
}

#[test]
fn the_leave_matrix() {
    // #1550's matrix: leave kind × position × field. The verdicts are the
    // rule's (#1423), not a run's: a field with `var` is never refused;
    // one without is refused where an assignment comes after a leave on
    // its path, or where a round of code run again reaches it after a
    // leave of an earlier round; a closure that may run later and uses
    // the object leaves where it is written, and a use inside it is no
    // leave of its own.
    let reg = "class Reg\n  def initialize; end\n  def add(o: Object) -> Void\n  end\n  def keep(&blk: () -> Void) -> Void\n  end\nend\n";
    let kinds: [(&str, &str); 4] = [
        ("self", "r.add(self)"),
        ("call", "touch"),
        ("closure", "r.keep { touch }"),
        ("lambda", "g = -> { touch }"),
    ];
    // (name, the body around a leave `L` and an assignment `A`, whether the
    // assignment follows a leave on some path or in a next round)
    let positions: [(&str, &str, bool); 6] = [
        ("before", "    A\n    L\n", false),
        ("after", "    L\n    A\n", true),
        ("branch", "    L if k\n    A\n", true),
        (
            "other branch",
            "    if k\n      L\n    else\n      A\n    end\n",
            false,
        ),
        (
            "loop, next round",
            "    i = 0\n    while i < 2\n      A\n      L\n      i += 1\n    end\n",
            true,
        ),
        (
            "after a loop that does not leave",
            "    i = 0\n    while i < 2\n      A\n      i += 1\n    end\n    L\n",
            false,
        ),
    ];
    for (kind, leave) in kinds {
        for (pos, body, after) in positions {
            for var in [false, true] {
                let decl = if var {
                    "var @a: Int = 0"
                } else {
                    "@a: Int | String | Nil"
                };
                let body = body.replace('L', leave).replace('A', "@a = 1");
                let src = format!("{reg}class C\n  {decl}\n  def initialize(r: Reg, k: Bool)\n{body}  end\n  def touch -> Int = 1\nend\n");
                let errors = diagnostics(&src);
                let refused = errors
                    .iter()
                    .any(|e| e.contains("is assigned after the object may have left"));
                let want = after && !var;
                assert_eq!(
                    refused, want,
                    "{kind} / {pos} / var: {var}: {errors:?}\n{src}"
                );
            }
        }
    }
}

#[test]
fn no_field_is_assigned_once_the_object_may_have_left_initialize() {
    // A field without `var` is not assigned after the object may have
    // left `initialize` (#1423): a method running meanwhile keeps its
    // narrowing. The body is `initialize`'s.
    let class = |body: &str| {
        format!(
            "class C\n  @x: Int?\n  var @v: Int?\n  def initialize(c: Bool)\n{body}  end\n  def helper -> Int = 1\n  def self.helper -> Int = 2\n  def other(o: Object) -> Int = 1\n  def keep(&blk: () -> Int) -> Int = 1\n  def at_once(&: () -> Int) -> Int = yield\n  def +(n: Int) -> Int = n\n  def [](i: Int) -> Int = i\n  attr_reader :x\nend\np C.new(true)"
        )
    };
    let left = "field `@x` is assigned after the object may have left `initialize`";
    for body in [
        // `self`, in any position.
        "    @x = 1\n    y = self\n    @x = 2\n",
        "    @x = 1\n    other(self)\n    @x = 2\n",
        "    @x = 1\n    self.helper\n    @x = 2\n",
        "    @x = 1\n    q = self + 1\n    @x = 2\n",
        "    @x = 1\n    q = self[1]\n    @x = 2\n",
        "    @x = 1\n    s = \"#{self}\"\n    @x = 2\n",
        "    @x = 1\n    q = self.as(C)\n    @x = 2\n",
        // A call on the implicit receiver, a reader's too.
        "    @x = 1\n    helper\n    @x = 2\n",
        "    @x = 1\n    q = x\n    @x = 2\n",
        "    @x = 1\n    helper\n    @x ||= 3\n",
        "    @x = 1\n    helper\n    @x, z = 2, 3\n",
        // On one path: a branch, a loop's next round, a block's, a rescue
        // clause, and `retry`.
        "    @x = 1\n    if c\n      helper\n    end\n    @x = 2\n",
        "    @x = 1\n    i = 0\n    while i < 2\n      @x = i\n      helper\n      i += 1\n    end\n",
        "    @x = 1\n    [1, 2].each { |i| @x = i; helper }\n",
        "    @x = 1\n    begin\n      helper\n    rescue\n      @x = 2\n    end\n",
        "    @x = 1\n    n = 0\n    begin\n      @x = n\n      raise \"e\" if n == 0\n    rescue\n      helper\n      n += 1\n      retry\n    end\n",
        // A closure that may run later and uses the object.
        "    @x = 1\n    f = -> { @x }\n    @x = 2\n",
        "    @x = 1\n    f = -> { @v = 3; 1 }\n    @x = 2\n",
    ] {
        err(&class(body), left);
    }
    // The inline block: the call lets the object leave before its block
    // runs, which assigns the field while `chk` keeps it narrowed.
    err(
        "class F\n  @x: Int | String\n  var @r: Int\n  def initialize\n    @x = 10\n    @r = 0\n    @r = chk { @x = \"s\"; false }\n  end\n  def chk(&: () -> Bool) -> Int\n    if @x.is_a?(Int)\n      yield\n      @x + 1\n    else\n      0\n    end\n  end\nend\nF.new",
        "field `@x` is assigned after the object may have left `initialize`",
    );
    // A task's block, `super` (with arguments or none), an `@x` parameter
    // after a default that calls a method.
    err(
        "class A\n  include Shareable\nend\nclass Shop\n  include Shareable\n  @x: A?\n  def initialize\n    @x = A.new\n    t = Task.spawn { helper }\n    @x = nil\n    t.await\n  end\n  def helper -> Int = 0\nend\nShop.new",
        "field `@x` is assigned after the object may have left `initialize`",
    );
    err(
        "class B\n  @y: Int?\n  def initialize(x: Int); @y = x; end\nend\nclass S < B\n  @z: Int?\n  def initialize\n    @z = 1\n    super(1)\n    @z = 2\n  end\nend\nS.new",
        "field `@z` is assigned after the object may have left `initialize`",
    );
    err(
        "class C\n  @x: Int?\n  def initialize(a: Int = helper, @x: Int? = 1); end\n  def helper -> Int = 1\nend\nC.new",
        "field `@x` is assigned after the object may have left `initialize`",
    );
    // One error per field, with a note at the first place it may have
    // left; a value the class side computes too is shown there.
    let errors = diagnostics(&class(
        "    @x = 1\n    helper\n    other(self)\n    @x = 2\n    @x = 3\n",
    ));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].contains("`self.class.as(Type[C]).helper`"),
        "{errors:?}"
    );
    let errors = diagnostics(&class("    @x = 1\n    other(self)\n    @x = 2\n"));
    assert!(!errors[0].contains("self.class.as"), "{errors:?}");
    // Not leaving: `self.class` (and a cast of it), a `Kernel` function, a
    // lambda that does not use the object, a block run at once with no
    // leave before, `yield`, a `var` field, `data` types and classes with
    // only `@x` parameters.
    for body in [
        "    @x = 1\n    k = self.class\n    q = self.class.as(Type[C]).helper\n    @x = 2\n",
        "    @x = 1\n    puts \"a\"\n    @x = 2\n",
        "    @x = 1\n    f = -> { 1 }\n    @x = 2\n",
        "    @x = 1\n    [1, 2].each { |i| @x = i }\n",
        "    @x = 1\n    helper\n    @v = 2\n",
        "    @x = 1\n    @x = 2\n    at_once { 1 }\n",
    ] {
        ok(&class(body));
    }
    // `yield`, and a call of the block parameter, do not let the object
    // leave: the block is `new`'s caller's, which cannot name the object,
    // or a subclass's `super` block, which may not use it (decided
    // 2026-12-05, #1423).
    ok("class Mk\n  @v: Int\n  def initialize(&blk: () -> Int)\n    @v = yield\n  end\nend\np Mk.new { 3 }");
    ok("class Y\n  @n: Int\n  def initialize(c: Bool, &blk: () -> Void)\n    blk.call if c\n    @n = 1\n    blk.call\n  end\nend\np Y.new(true) { }");
    // A block given to `super` that uses the object, refused at the block
    // (a field not required, which "used before assigned" does not see),
    // with a note at the use; one that uses only locals and arguments, and
    // `new`'s block passed on, accepted.
    let parent = "class P\n  @n: Int | String | Nil\n  def initialize(&blk: () -> Int)\n    @n = 10\n    @n = yield\n  end\n  def n -> Int | String | Nil = @n\nend\n";
    let errors = diagnostics(&format!(
        "{parent}class C < P\n  def initialize\n    super() {{ n.is_a?(Int) ? 1 : 2 }}\n  end\nend\np C.new"
    ));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].contains("the block given to `super` may run before the parent's `initialize` has finished: it cannot use the object"),
        "{errors:?}"
    );
    ok(&format!("{parent}class C < P\n  def initialize(k: Int)\n    super() {{ k + 5 }}\n  end\nend\np C.new(1)"));
    ok(&format!("{parent}class C < P\n  def initialize(&blk: () -> Int)\n    super(&blk)\n  end\nend\np(C.new {{ 2 }})"));
    // A lambda using the object, made before `super` and passed to it: the
    // object left before `super`.
    err(
        &format!("{parent}class C < P\n  def initialize\n    f = -> {{ n.is_a?(Int) ? 1 : 2 }}\n    super(&f)\n  end\nend"),
        "`super` assigns the inherited fields after the object may have left `initialize`",
    );
    // `super` once the object may have left: the parent assigns the
    // inherited fields then (decided 2026-12-05); on the other branch
    // only, or first, it may.
    let sub = |body: &str| {
        format!(
            "class B\n  @y: Int?\n  def initialize; @y = 1; end\nend\nclass S < B\n  @z: Int?\n  def initialize(c: Bool)\n    @z = 1\n{body}  end\n  def helper -> Int = 1\nend\np S.new(true)"
        )
    };
    let after = "`super` assigns the inherited fields after the object may have left `initialize`";
    err(&sub("    helper\n    super\n"), after);
    err(&sub("    helper if c\n    super\n"), after);
    err(
        &sub("    t = Task.spawn { helper }\n    super\n    t.await\n"),
        after,
    );
    ok(&sub(
        "    if c\n      helper\n    else\n      super\n    end\n",
    ));
    ok(&sub("    super\n    helper\n    p self\n"));
    ok("class B\n  var @y: Int?\n  def initialize; @y = 1; end\nend\nclass S < B\n  @z: Int?\n  def initialize\n    @z = 1\n    helper\n    super\n  end\n  def helper -> Int = 1\nend\np S.new");
    // The keyword form of `instance_exec` on the implicit receiver.
    err(
        "class C\n  @x: Int | String\n  def initialize(f: C.(*, k: Int) -> C)\n    @x = 10\n    me = instance_exec(k: 1, &f)\n    p me.go { @x = \"s\" }\n  end\n  def go(&: () -> Void) -> Int = 0\nend",
        "field `@x` is assigned after the object may have left `initialize`",
    );
    // `retry` runs the rescue clause again after a leave in it.
    err(
        "class C\n  @x: Int | String\n  def initialize\n    @x = 10\n    n = 0\n    begin\n      n += 1\n      raise \"e\" if n < 3\n    rescue\n      @x = \"s\" if n == 2\n      helper if n == 1\n      retry\n    end\n  end\n  def helper -> Int = 1\nend",
        "field `@x` is assigned after the object may have left `initialize`",
    );
    // A call inside a block whose `self` is another object is that
    // object's: not a leave.
    ok("class Html\n  var @n: Int\n  def initialize; @n = 0; end\n  def div\n    @n += 1\n  end\nend\nclass Page\n  @a: Html\n  @b: Int = 0\n  def initialize\n    @a = Html.new\n    @a.instance_exec { div }\n    @b = 1\n  end\nend\np Page.new");
    // The hint only where it type-checks as written: not for a generic
    // class, nor a class-side method of other parameters.
    let errors = diagnostics("class D\n  @x: Int\n  def initialize\n    @x = 1\n    @x = helper\n  end\n  def helper -> Int = 1\n  def self.helper(a: Int) -> Int = 2\nend\nD.new");
    assert!(!errors[0].contains("self.class.as"), "{errors:?}");
    let errors = diagnostics("class D[T]\n  @x: Int\n  def initialize\n    @x = 1\n    @x = helper\n  end\n  def helper -> Int = 1\n  def self.helper -> Int = 2\nend\nD[Int].new");
    assert!(!errors[0].contains("self.class.as"), "{errors:?}");
    ok("class P\n  @x: Int?\n  def initialize(@x: Int?); end\nend\ndata D(a: Int, b: String)\nend\np P.new(1)\np D.new(1, \"s\")");
}

#[test]
fn initialize_reads_what_the_checker_recorded_of_its_object() {
    // #1518's rebuild: `initialize`'s check reads three records the checker
    // decides (`Output::blocks_run_later`, `lexical_self_uses`,
    // `closures_using_self`), not a second computation of its own.
    let left = "field `@x` is assigned after the object may have left `initialize`";
    let c = |members: &str, body: &str| {
        format!("{members}class C\n  @x: Int | String\n  def initialize(u: B | A)\n    @x = 10\n{body}    @x = \"s\"\n  end\nend\n")
    };
    let keeper = "class A\n  def run(&: () -> Int) -> Int = yield\nend\nclass B\n  var @f: (() -> Int)? = nil\n  def run(&blk: () -> Int) -> Int\n    @f = blk\n    0\n  end\nend\n";
    // `blocks_run_later`: a block given to a union receiver one member of
    // which keeps it; a user method that keeps it; a task's block.
    err(&c(keeper, "    u.run { @x.is_a?(Int) ? 1 : 0 }\n"), left);
    err(
        &c(keeper, "    B.new.run { @x.is_a?(Int) ? 1 : 0 }\n"),
        left,
    );
    err(
        "class C\n  include Shareable\n  @x: Int | String\n  def initialize\n    @x = 10\n    t = Task.spawn { @x.is_a?(Int) ? 1 : 0 }\n    @x = \"s\"\n    t.await\n  end\nend",
        left,
    );
    // An `&:` native's block runs only during the call, and one given to
    // a method that yields only (`A#run`).
    ok("class C\n  @x: Int\n  def initialize\n    @x = 1\n    [1, 2].each { |i| @x = i }\n  end\nend\np C.new");
    ok(&c(keeper, "    A.new.run { 1 }\n").replace("u: B | A", "u: A"));
    // `lexical_self_uses`: in a block whose `self` is another object, a
    // call is that object's (R1, R2: a `super` block with a receiver, a
    // lambda typed with one, kept in a field); a call falling through to
    // the method's `self` is the object's.
    let html = "class Html\n  var @n: Int\n  def initialize; @n = 0; end\n  def div -> Void\n    @n += 1\n  end\nend\n";
    ok(&format!("{html}class P\n  def initialize(&blk: Html.() -> Void)\n    h = Html.new\n    h.instance_exec(&blk)\n  end\nend\nclass Q < P\n  @b: Int = 0\n  def initialize\n    @b = 1\n    super() {{ div }}\n  end\nend\np Q.new"));
    ok(&format!("{html}class Page\n  @f: (Html.() -> Void)? = nil\n  @b: Int = 0\n  def initialize\n    @f = -> {{ div }}\n    @b = 1\n  end\nend\np Page.new"));
    err(
        &format!("{html}class Page\n  @x: Int | String\n  def initialize\n    @x = 1\n    Html.new.instance_exec {{ helper }}\n    @x = \"s\"\n  end\n  def helper -> Int = 1\nend"),
        left,
    );
    // Both `super` clauses in a generated `initialize` (Hole 2): a block
    // lifted to a method, checked where `def_initialize` takes it.
    let gen = |body: &str| {
        format!("class Base\n  @n: Int | String\n  def initialize(@n: Int | String); end\n  def helper -> Int = 1\n  static def self.gen -> Void\n    def_initialize(:n) do |n: Int|\n{body}    end\n  end\nend\n")
    };
    err(
        &gen("      helper\n      super(n)\n"),
        "`super` assigns the inherited fields after the object may have left the generated `initialize`",
    );
    err(
        &gen("      super(n) { helper }\n"),
        "the block given to `super` may run before the parent's `initialize` has finished",
    );
    // `retry` after a leave in a clause; a leave only in `else` does not
    // reach the body again (R3).
    let r = |clause: &str, els: &str| {
        format!("class C\n  @x: Int | String\n  def initialize\n    @x = 10\n    n = 0\n    begin\n      n += 1\n      @x = n\n      raise \"e\" if n < 2\n    rescue\n{clause}      retry\n{els}    end\n  end\n  def helper -> Int = 1\nend\np C.new")
    };
    err(&r("      helper\n", ""), left);
    ok(&r("", "    else\n      helper\n"));
    // The class-side hint only for a public class method.
    let errors = diagnostics("class D\n  @x: Int\n  def initialize\n    @x = 1\n    @x = helper\n  end\n  def helper -> Int = 1\n  private def self.helper -> Int = 2\nend\nD.new");
    assert!(
        !errors.iter().any(|e| e.contains("self.class.as")),
        "{errors:?}"
    );
}

/// #2172: a check that is given up (an overload candidate's, the `each`
/// form of a `for`, a pass of a union receiver's members) leaves the
/// leaves' records as it found them, so the kept check reports what it
/// reported. The matrix: where a use of the object stands in the block
/// given to `super` (#1423: directly; in the block of a call with
/// several candidates; in a `for`; in a lambda there; two such calls
/// deep; in the block or an argument of a call on a union whose first
/// pass is given up; the parent's `initialize` itself overloaded), each
/// refused, and the same shapes without the use, accepted; and a closure
/// kept for later whose block uses the object for one candidate only
/// (the candidate kept: refused; the one given up: accepted). The rows
/// marked `main` were accepted before. Skipped: a generated `initialize`
/// (`def_initialize`, which needs a second file).
#[test]
fn a_discarded_check_keeps_the_leaves_records_2172() {
    let before = "the block given to `super` may run before the parent's `initialize` has finished: it cannot use the object";
    let parent = "class P\n  @n: Int | String | Nil\n  def initialize(&blk: () -> Int)\n    @n = 10\n    @n = yield\n  end\n  def n -> Int | String | Nil = @n\n  def ns -> Array[Int | String | Nil] = [@n]\nend\n\
def ov(x: Int, &b: () -> Int) -> Int = b.() + x\ndef ov(x: String, &b: () -> String) -> String = b.() + x\n\
class Ca\n  def initialize; end\n  def m(x: Float, y: Integer, &b: () -> Int) -> Int = b.() + 100\n  def m(x: Object, y: Integer, &b: () -> Int) -> Int = b.() + 200\n  def k(x: Float, y: Integer, z: Int) -> Int = z + 100\n  def k(x: Object, y: Integer, z: Int) -> Int = z + 200\nend\n\
class Cb\n  def initialize; end\n  def m(x: Int, y: Integer, &b: () -> Int) -> Int = b.() + 300\n  def k(x: Int, y: Integer, z: Int) -> Int = z + 300\nend\n";
    let child = |body: &str| {
        format!("{parent}class C < P\n  def initialize(xs: Array[Int], u: Ca | Cb)\n    super() do\n{body}      1\n    end\n  end\nend\np C.new([1, 2], Ca.new).n\n")
    };
    for body in [
        "      w = n\n",
        // main
        "      xs.each { |v| w = n }\n",
        "      xs.each_with_index { |v, i| w = n }\n",
        "      for v in ns\n        p v\n      end\n",
        // main
        "      for v in xs\n        w = n\n      end\n",
        // main
        "      fs = xs.map { |v| -> { n.is_a?(Int) ? v : 2 } }\n",
        // main
        "      t = 0\n      xs.each { |v| xs.each { |q| t += ov(q) { n.is_a?(Int) ? v : q } } }\n",
        // main
        "      u.m(1, 2) { n.is_a?(Int) ? 1 : 2 }\n",
        // main
        "      u.k(1, 2, n.is_a?(Int) ? 1 : 2)\n",
    ] {
        let errors = diagnostics(&child(body));
        assert!(
            errors.iter().any(|e| e.contains(before)),
            "{body}{errors:?}"
        );
    }
    // Reported once where the call has one candidate.
    let errors = diagnostics(&child("      w = n\n"));
    assert_eq!(errors.len(), 1, "{errors:?}");
    for body in [
        "",
        "      xs.each { |v| w = v }\n",
        "      for v in xs\n        p v\n      end\n",
        "      fs = xs.map { |v| -> { v } }\n",
        "      t = 0\n      xs.each { |v| xs.each { |q| t += ov(q) { v + q } } }\n",
        "      u.m(1, 2) { 2 }\n",
        "      u.k(1, 2, 2)\n",
    ] {
        ok(&child(body));
    }
    // The parent's `initialize` overloaded: the block is checked once
    // for each candidate. (main: refused by another rule's message.)
    let two = |block: &str| {
        format!("class P\n  @n: Int | String | Nil\n  def initialize(x: Int, &blk: () -> Int)\n    @n = 10\n    @n = yield\n  end\n  def initialize(x: Object, &blk: () -> Int)\n    @n = 20\n    @n = yield\n  end\n  def n -> Int | String | Nil = @n\nend\nclass C < P\n  def initialize\n    super(1) {block}\n  end\nend\np C.new.n\n")
    };
    let errors = diagnostics(&two("{ n.is_a?(Int) ? 1 : 2 }"));
    assert!(errors.iter().any(|e| e.contains(before)), "{errors:?}");
    ok(&two("{ 3 }"));
    // A closure kept for later (`late_uses`): its block's `self` is the
    // object for one candidate of `with` and another object for the
    // other. Whether the closure uses the object is the kept
    // candidate's to say.
    let with = |ret: &str, field: &str, zero: &str| {
        format!("class Rcv\n  def initialize; end\n  def a -> {ret}\nend\n\
def with(&b: Rcv.() -> Int) -> Int = Rcv.new.instance_exec(&b)\ndef with(&b: () -> String) -> String = b.()\n\
class D\n  @a: {field}\n  @z: {field}\n  def initialize\n    @a = {zero}\n    @z = {zero}\n    g = -> {{ with {{ self.a }} }}\n    @z = g.()\n  end\n  def a -> {field} = @a\n  def z -> {field} = @z\nend\np D.new.z\n")
    };
    // (main: refused, by the record the candidate given up left.)
    ok(&with("Int = 7", "Int", "1"));
    err(
        &with("String = \"r\"", "String", "\"x\""),
        "is assigned after the object may have left `initialize`",
    );
    // A field assigned in a discarded check, in code that runs again:
    // one record of it, and no error.
    ok("class A\n  @x: Int\n  def initialize(xs: Array[Int])\n    @x = 0\n    i = 0\n    while i < 2\n      for v in xs\n        @x = v\n        next 0 if v == 0\n        p v\n      end\n      xs.each { |v| @x = v }\n      i += 1\n    end\n  end\n  def x -> Int = @x\nend\np A.new([1, 2]).x\n");
}

#[test]
fn initialize_only_from_new() {
    // `initialize` runs only from `new` and from `super` in an
    // `initialize` (docs/01 §3).
    let only = "`initialize` is called only by `new` and by `super` in `initialize`";
    let c = "class C\n  @x: Int\n  def initialize(@x: Int); end\n  def initialize\n    @x = 0\n  end\n  def reset(n: Int) -> Void\n    initialize(n)\n    nil\n  end\nend\n";
    err(&format!("{c}C.new(1).initialize(5)"), only);
    err(&format!("{c}c = C.new\nc.initialize"), only);
    err(&format!("{c}C.new(1).reset(2)"), only);
    err(
        "class C\n  @x: Int\n  def initialize(@x: Int); end\n  def again -> Void\n    self.initialize(7)\n    nil\n  end\nend",
        only,
    );
    err(
        "class C\n  @x: Int\n  def initialize(@x: Int)\n    initialize if @x > 100\n  end\n  def initialize\n    @x = 0\n  end\nend",
        only,
    );
    // A superclass's `initialize` cannot re-enter a subclass's: its
    // implicit call is rejected in its own body.
    err(
        "class A\n  def initialize(n: Int)\n    initialize if n > 0\n  end\n  def initialize; end\nend\nclass B < A\n  @s: String\n  def initialize(@s: String)\n    super(1)\n  end\n  def initialize\n    @s = \"x\"\n  end\nend",
        only,
    );
    err(&format!("{c}[C.new(1)].each(&:initialize)"), only);
    err(&format!("{c}f = C.new(1).:initialize\nf.(5)"), only);
    // Reported after a warning too (a single candidate's failure before
    // its arguments are tried was once reported only with no diagnostic
    // so far).
    err(
        "class C\n  @x: Int\n  def initialize(@x: Int); end\nend\nx = 1\nputs x&.to_s\nC.new(1).initialize(5)",
        only,
    );
    err(
        "class C\n  private def secret -> Int = 1\nend\nx = 1\nputs x&.to_s\nC.new.secret",
        "`secret` is private",
    );
    // `new` and `super` (with arguments and bare); a module declares no
    // `initialize`.
    ok("class A\n  @a: Int\n  def initialize(@a: Int); end\n  def initialize(s: String)\n    @a = s.size\n  end\nend\nclass B < A\n  @b: Int\n  def initialize(@b: Int)\n    super(@b)\n  end\nend\nclass D < A\n  def initialize(a: Int)\n    super(...)\n  end\nend\nB.new(1)\nD.new(2)\nA.new(\"ab\")");
    err(
        "module M\n  def initialize\n    puts \"m\"\n  end\nend\nclass C\n  include M\nend\nC.new",
        "a module cannot declare `initialize`",
    );
}

#[test]
fn super_in_initialize_is_direct() {
    // `super` in `initialize` is written in the body, not in a block or
    // lambda that may run again once the object is made (docs/01 §3).
    let direct = "`super` in `initialize` must be called directly, not from a block or lambda";
    let a = "class A\n  @a: Int?\n  def initialize(a: Int?)\n    @a = a\n  end\nend\n";
    err(
        &format!("{a}class B < A\n  var @f: (() -> Void)?\n  def initialize\n    super(1)\n    @f = -> {{ super(nil); nil }}\n  end\nend"),
        direct,
    );
    err(
        &format!("{a}class B < A\n  def initialize\n    super(1)\n    [nil].each {{ |x| super(x) }}\n  end\nend"),
        direct,
    );
    err(
        &format!("{a}class B < A\n  def initialize\n    super(1)\n    [1].each {{ |i| [2].each {{ |j| super(i + j) }} }}\n  end\nend"),
        direct,
    );
    // A bare `super` in a block too; and `super` in another method's block
    // is fine (Ruby).
    err(
        &format!(
            "{a}class B < A\n  def initialize(a: Int?)\n    [1].each {{ |i| super(...) }}\n  end\nend"
        ),
        direct,
    );
    ok("class A\n  def f(x: Int) -> Int = x\nend\nclass B < A\n  override def f(x: Int) -> Int = [x].map { |y| super(y) }.first || 0\nend\nputs B.new.f(1)");
    // Directly in the body, in a branch.
    ok(&format!("{a}class B < A\n  def initialize(c: Bool)\n    if c\n      super(1)\n    else\n      super(nil)\n    end\n  end\nend\nB.new(true)"));
}

#[test]
fn super_chooses_among_overloads() {
    // `super` resolves against all the overloads of the first ancestor
    // that has the method, as a call does (docs/01 §9).
    let base = "class Base\n  @a: Int\n  def initialize(x: Int)\n    @a = x\n  end\n  def initialize(s: String)\n    @a = s.size\n  end\n  def f(x: Int) -> String = \"int\"\n  def f(s: String) -> String = \"str\"\n  def f(x: Int, s: String) -> String = \"both\"\nend\n";
    ok(&format!("{base}class Mid < Base\n  def initialize(s: String)\n    super(s)\n  end\n  def initialize(n: Int)\n    super(n)\n  end\n  override def f(s: String) -> String = \"Mid \" + super(s)\n  override def f(x: Int) -> String = \"Mid \" + super(...)\nend\nMid.new(\"a\")\nMid.new(1)"));
    // A bare `super` forwards the parameters, chosen by their types.
    ok(&format!("{base}class Fwd < Base\n  def initialize(x: Int, s: String)\n    super(s)\n  end\n  def initialize(x: Int)\n    super(...)\n  end\nend\nFwd.new(1, \"a\")"));
    err(
        &format!(
            "{base}class Fwd < Base\n  def initialize(x: Int, s: String)\n    super(...)\n  end\nend"
        ),
        "no overload of `initialize` on Fwd matches",
    );
    // Only the first ancestor with the method: not Base's `f(Int, String)`
    // past Mid's `f(String)`.
    err(
        &format!("{base}class Mid < Base\n  override def f(s: String) -> String = super(s)\nend\nclass Leaf < Mid\n  override def f(s: String) -> String = super(1, s)\nend"),
        "takes 1 positional argument(s)",
    );
    // A tie is the usual error.
    err(
        "class Base\n  def f(x: Int, y: Int? = nil) -> String = \"a\"\n  def f(x: Int, s: String = \"\") -> String = \"b\"\nend\nclass Mid < Base\n  def f(x: Int) -> String = super(x)\nend",
        "the call of `f` is ambiguous",
    );
}

#[test]
fn narrowing_does_not_survive_assignments() {
    // A narrowing of a field (in `initialize`) or a local ends where the
    // variable may be assigned again: in a loop's body, in a `rescue` or
    // `ensure` the body left part way, and on the right of `&&`/`||`.
    let nil_plus = "undefined method `+` for Nil";
    // The loop's body assigns the field after the test before it.
    err(
        "class C\n  @x: Int?\n  def initialize(n: Int)\n    @x = 1\n    if @x.is_a?(Int)\n      i = 0\n      while i < n\n        @x = nil\n        i += 1\n      end\n      puts @x + 1\n    end\n  end\nend",
        nil_plus,
    );
    ok("class C\n  @x: Int?\n  @y: Int?\n  def initialize(n: Int)\n    @x = 1\n    @y = nil\n    if @x.is_a?(Int)\n      i = 0\n      while i < n\n        @y = nil\n        i += 1\n      end\n      puts @x + 1\n    end\n  end\nend\nC.new(1)");
    // The `rescue` runs when the body raised after assigning the field.
    err(
        "class C\n  @x: Int?\n  def initialize(n: Int)\n    @x = 1\n    begin\n      @x = nil\n      raise \"boom\" if n > 0\n    rescue\n      puts @x + 1\n    end\n  end\nend",
        nil_plus,
    );
    // The `ensure` runs when the body raised before narrowing, and the
    // fields it assigns are not narrowed after it.
    err(
        "def f(x: Int?) -> Void\n  begin\n    raise \"x\" unless x.is_a?(Int)\n  ensure\n    puts x + 1\n  end\nend",
        nil_plus,
    );
    err(
        "class C\n  @x: Int?\n  def initialize(n: Int)\n    @x = 1\n    begin\n      puts @x + 1\n    ensure\n      @x = nil if n > 0\n    end\n    puts @x + 1\n  end\nend",
        nil_plus,
    );
    ok("def f(x: Int?) -> Void\n  return if x.nil?\n  begin\n    puts x + 1\n  ensure\n    puts x + 2\n  end\n  puts x + 3\nend\nf(1)");
    ok("class C\n  @x: Int?\n  def initialize(n: Int)\n    @x = 1\n    begin\n      puts @x + 1\n    ensure\n      puts n\n    end\n    puts @x + 1\n  end\nend\nC.new(1)");
    // A fact of `&&`'s left operand about a variable its right assigns,
    // or about an inherited field once it called `super`, is gone.
    err(
        "x: Int? = 1\nx.is_a?(Int) && (x = nil; true) && puts(x + 1)",
        nil_plus,
    );
    err(
        "class C\n  @x: Int?\n  def initialize\n    @x = 1\n    @x.is_a?(Int) && (@x = nil; true) && puts(@x + 1)\n  end\nend",
        nil_plus,
    );
    err(
        "class P\n  @f: Int?\n  def initialize(v: Int?)\n    @f = v\n  end\nend\nclass C < P\n  def initialize(cond: Bool)\n    @f = 1\n    if @f.is_a?(Int) && (super(nil); true)\n      puts @f + 1\n    end\n  end\nend",
        nil_plus,
    );
    ok("x: Int? = 1\ny: Int? = nil\nx.is_a?(Int) && (y = nil; true) && puts(x + 1)\nif x.is_a?(Int) || (y = 2; false)\n  puts x + 1\nend");
    // A `!` method the type lacks rebinds the variable (docs/01 §9).
    err(
        "class Foo\n  def foo -> Bar = Bar.new\nend\nclass Bar\n  def bar -> Int = 1\nend\ndef f(x: Foo | Bar) -> Void\n  x.is_a?(Foo) && (x.foo!; true) && puts(x.foo.bar)\nend",
        "undefined method `foo` for Bar",
    );
    // In a method other than `initialize`, `super` assigns no field: an
    // inherited field keeps its narrowing past it.
    ok("class P\n  @p: Int?\n  def initialize(@p: Int?); end\n  def go(c: Bool) -> Int = 0\n  def go2(c: Bool) -> Int = 0\nend\nclass C < P\n  override def go(c: Bool) -> Int\n    if @p.is_a?(Int)\n      while c\n        super(...)\n        c = false\n      end\n      return @p + 1\n    end\n    0\n  end\n  override def go2(c: Bool) -> Int\n    y = @p.is_a?(Int) && (super(c); true) && @p + 1\n    y.is_a?(Int) ? y : 0\n  end\nend\nC.new(1).go(true)\nC.new(1).go2(true)");
}

#[test]
fn patterns_narrow_object_to_classes_admitting_object_arguments() {
    // `in Box`/`when Box` on an `Object` narrows to `Box[Object]` when every
    // parameter is covariant with bounds `Object` meets, as `is_a?` allows
    // (docs/02 §6, §7); not to a class with a bound `Object` does not meet,
    // nor to one with an invariant parameter.
    let shape = "class Shape\n  def area -> Int = 1\nend\n";
    ok(&format!("{shape}class Box[out T <: Object]\n  @v: T\n  def initialize(@v: T); end\n  def get -> T = @v\nend\ndef f(o: Object) -> String\n  case o\n  in Box then o.get.inspect\n  else \"other\"\n  end\nend\ndef g(o: Object) -> String\n  case o\n  when Box then o.get.inspect\n  else \"other\"\n  end\nend\nputs f(Box.new(1))\nputs g(Box.new(1))"));
    err(
        &format!("{shape}class SBox[out T <: Shape]\n  @v: T\n  def initialize(@v: T); end\n  def get -> T = @v\nend\ndef f(o: Object) -> Int\n  case o\n  in SBox then o.get.area\n  else 0\n  end\nend"),
        "undefined method `get` for Object",
    );
    err(
        "class Cell[T]\n  var @v: T\n  def initialize(@v: T); end\n  def set(v: T) -> Void\n    @v = v\n  end\nend\ndef f(o: Object) -> Void\n  case o\n  in Cell then o.set(\"s\")\n  else nil\n  end\nend",
        "undefined method `set` for Object",
    );
}

#[test]
fn super_in_extension_reaches_the_hidden_method() {
    // `super` in an extension's method calls the method it hides: the
    // class's own (among its overloads), else the ancestors' (docs/01 §7).
    let classes = "class Base\n  def greet(n: Int) -> String = \"base\"\n  def greet(s: String) -> String = \"base\"\nend\nclass Mid < Base\n  override def greet(n: Int) -> String = \"mid\"\n  override def greet(s: String) -> String = \"mid\"\nend\nclass Leaf < Mid\nend\n";
    ok(&format!("{classes}module Loud\n  extension Mid\n    def greet(n: Int) -> String = super(n) + \"!\"\n    def greet(s: String) -> String = super(...) + \"?\"\n  end\n  extension Leaf\n    def greet(n: Int) -> String = \"please, \" + super(...)\n    def greet(s: String) -> String = super(s)\n  end\nend\nusing Loud\nputs Mid.new.greet(1)\nputs Leaf.new.greet(\"a\")"));
    // Also where the extension's module is not `using`-ed (a library's
    // layout: defined in one place, used in others).
    ok(&format!("{classes}module Loud\n  extension Mid\n    def greet(n: Int) -> String = super(n) + \"!\"\n  end\n  extension Leaf\n    def greet(n: Int) -> String = \"please, \" + super(...)\n  end\nend\nclass User\n  using Loud\n  def go -> String = Leaf.new.greet(1)\nend\nputs User.new.go"));
    // The hidden method is the class's own, with its signature.
    err(
        &format!("{classes}module Loud\n  extension Leaf\n    def greet(n: Int) -> String = super(1.5)\n  end\nend\nusing Loud\nputs Leaf.new.greet(1)"),
        "no overload of `greet` on Leaf matches",
    );
    err(
        "class Base\n  def other -> Int = 1\nend\nmodule M\n  extension Base\n    def shout -> String = super\n  end\nend\nusing M\nputs Base.new.shout",
        "no superclass method `shout`",
    );
}

#[test]
fn case_on_self() {
    // `case` on `Self` matches as on the receiver's class.
    no_warnings("enum R[T, E]\n  variant Ok(value: T)\n  variant Err(error: E)\n  def on_ok(&: (T) -> Void) -> Self\n    case self\n    in Ok(value:) then yield(value)\n    in Err then nil\n    end\n    self\n  end\nend");
    // A binding keeps `Self`.
    ok("class S\n  def same -> Self\n    x = self\n    case x\n    in S then x\n    else x\n    end\n  end\n  def bind -> Self\n    case self\n    in s then s\n    end\n  end\nend");
    // In a block with a receiver, `Self` is the method's, not the receiver's.
    err("class B\n  def bonly -> Int = 1\n  def run(&blk: B.() -> Void) -> Void = instance_exec(&blk)\nend\nclass A\n  def go -> Self\n    x: Self = self\n    B.new.run { case x\n    in y then puts(y.bonly)\n    end }\n    self\n  end\nend", "undefined method `bonly` for Self");
    no_warnings("enum R[T, E]\n  variant Ok(value: T)\n  variant Err(error: E)\n  def on_err(&: (E) -> Void) -> Self\n    r: R[T, E] = self\n    case r\n    in Err(error:) then yield(error)\n    in Ok then nil\n    end\n    self\n  end\nend");
}

#[test]
fn overload_resolution() {
    // An integer literal takes its default type first: `x + 1` is
    // `Int#+(Int)`, `1.5 / 2` is `Float#/(Int)`.
    ok("x = 3\ny: Int = x + 1\nputs y");
    ok("z: Float = 1.5 / 2\nputs z");
    // Overloads that fit a call equally make it ambiguous.
    err(
        "def g(*, a: Int, b: Int = 0) -> Int = 1\ndef g(*, a: Int, c: Int = 0) -> Int = 2\ng(a: 1)",
        "the call of `g` is ambiguous",
    );
    // (Keyword-only parameters of the same names and types, in another
    // order, are one signature whichever are optional: a second
    // definition, #1632, as in the same order.)
    err(
        "def g(*, a: Int, b: Int = 0) -> Int = 1\ndef g(*, b: Int, a: Int = 0) -> Int = 2\ng(a: 1, b: 2)",
        "`g` is already defined with the same parameters",
    );
    err(
        "def k(a: Int = 0) -> Int = 1\ndef k(a: Int = 0, b: Int = 0) -> Int = 2\nk",
        "the call of `k` is ambiguous",
    );
    // The more specific wins.
    ok("def h(a: Object) -> Int = 1\ndef h(a: Int) -> String = \"i\"\ns: String = h(1)");
    // Overloads differing only in the block: the one of the block's arity.
    ok("class S\n  def each_m(&: (String) -> Void) -> Int = 1\n  def each_m(&: (String, Int) -> Void) -> String = \"two\"\nend\na: Int = S.new.each_m { |s| }\nb: String = S.new.each_m { |s, i| }");
    // A block with fewer parameters than every overload's takes the
    // fewest.
    ok("class S\n  def each_m(&: (String) -> Void) -> Int = 1\n  def each_m(&: (String, Int) -> Void) -> String = \"two\"\nend\na: Int = S.new.each_m { }");
    ok("puts \"hello world\".gsub(/o/) { \"0\" }");
    // An argument still to be inferred takes the first overload that fits.
    ok("p [].reduce(1) { |a, x| a * x }");
    ok("def f(a: Object) -> String = \"O\"\ndef f(a: Array[Int]) -> String = \"AI\"\nx = []\nputs f(x)\ny: Array[String] = x");
    // An extension's method in scope hides the class's own.
    ok("class C\n  def name -> String = \"own\"\nend\nextension C\n  def name -> String = \"ext\"\nend\nputs C.new.name");
    // Overloads by block type both fitting a block are ambiguous.
    err(
        "class K\n  def run(&blk: (Int) -> Int) -> Int = 1\n  def run(&blk: (Float) -> Float) -> Int = 2\nend\nK.new.run { |x| x }",
        "the call of `run` is ambiguous",
    );
    // A class's own `initialize` hides its ancestors'.
    ok("class A\n  def initialize(s: String = \"a\"); end\nend\nclass B < A\n  def initialize(n: Int = 0, s: String = \"b\"); end\nend\nB.new");
}

/// #1490 (decided 2026-12-05, (ii-b)): a call's arguments are checked in
/// their written order, a literal's elements too; only an argument's shape
/// waits for each overload's parameter.
/// #1557 (decided 2026-12-06): one block parameter at most, the last; one
/// block pass `&…` at most, the last argument, not beside a literal block.
#[test]
fn a_block_parameter_and_a_block_pass_come_last() {
    let g = "def g(b: Array[Int], &blk: () -> Int) -> Int = blk.() + b[0]\npr = -> { 1 }\n";
    ok(&format!("{g}p g([1], &pr)\np g([1]) {{ 2 }}\n"));
    err(
        &format!("{g}p g(&pr, [1])\n"),
        "a block pass `&…` is the last argument",
    );
    err(
        &format!("{g}p g([1], &pr) {{ 9 }}\n"),
        "a call takes a block pass `&…` or a literal block, not both",
    );
    err(
        &format!("{g}p g([1], &pr, &pr)\n"),
        "a call takes one block pass `&…`, not two",
    );
    err(
        "def h(&blk: () -> Int, b: Array[Int]) -> Int = 1\n",
        "a block parameter is the last parameter",
    );
    err(
        "def k(&a: () -> Int, &b: () -> Int) -> Int = 1\n",
        "a parameter list takes one block parameter, not two",
    );
    ok("def ok(a: Int, *r: Int, k: Int = 0, **o: Int, &blk: () -> Int) -> Int = 1\n");
    ok("def anon(a: Int, &: () -> Int) -> Int = yield\n");
    // (A block and a lambda take no block parameter at all, a parse
    // error: #2089, #2080.)
    err(
        "class A\n  def m(x: Int, &blk: () -> Int) -> Int = blk.()\nend\nclass B < A\n  override def m(x: Int, &blk: () -> Int) -> Int = super(&blk, x)\nend\n",
        "a block pass `&…` is the last argument",
    );
    ok("class A\n  def m(x: Int, &blk: () -> Int) -> Int = blk.()\nend\nclass B < A\n  override def m(x: Int, &blk: () -> Int) -> Int = super(x, &blk)\nend\n");
}

/// #1548 (decided 2026-12-06): no variable is declared in an argument of a
/// call on a receiver of several types, each member would declare it at its
/// own type; every declaring form, reported once. A receiver of one type
/// (`&.`), the receiver itself, a block's or lambda's own variables, and an
/// assignment to a variable declared before are not that.
#[test]
fn no_variable_is_declared_in_an_argument_of_a_union_receivers_call() {
    let h = "class A\n  def initialize; end\n  def m(x: Int) -> Int = x\n  def k(f: () -> Int) -> Int = f.()\nend\nclass B\n  def initialize; end\n  def m(x: Int) -> Int = x + 1\n  def k(f: () -> Int) -> Int = f.() + 1\nend\ndef pick(c: Bool) -> A | B = c ? A.new : B.new\n";
    let text = "a variable is not declared in an argument of a call on a receiver of several types (A | B): declare `t` before the call";
    for form in ["(t := 1)", "(t = 1)", "(t: Int = 1)", "(t, u = 1, 2; t)"] {
        err(&format!("{h}p pick(true).m({form})\n"), text);
    }
    assert_eq!(
        diagnostics(&format!("{h}p pick(true).m((t := 1))\n"))
            .iter()
            .filter(|e| e.contains(text))
            .count(),
        1
    );
    ok(&format!(
        "{h}def maybe(c: Bool) -> A? = c ? A.new : nil\na = maybe(true)\np a&.m((t := 1))\np t\n"
    ));
    ok(&format!("{h}p (t := pick(true)).m(1)\np t.m(2)\n"));
    ok(&format!("{h}p pick(false).k(-> {{ t := 5; t + 1 }})\n"));
    ok(&format!("{h}t = 0\np pick(true).m((t = 4))\np t\n"));
}

/// #1482: a call in a block checked once per type that calls a procedure
/// for one type and a method (or a call by name) for another: the
/// procedure check is a member of the node's per-check record
/// (`table_members`), and a node whose members mix the two is refused,
/// whichever check comes first (`call`, `[]`, `===`, a `when` value).
#[test]
fn a_procedure_call_beside_a_method_call_in_a_per_type_block_is_refused() {
    // r1.qz
    err(
        "class Q\n  def initialize; end\n  def call -> Int = 5\nend\ndef pk(c: Bool) -> Array[() -> Int] | Array[Q] = c ? [-> { 1 }] : [Q.new]\npk(true).each { |v| puts v.call }\n",
        "cannot tell at run time whether `",
    );
    // r2.qz
    err(
        "class Q\n  def initialize; end\n  def call -> Int = 5\nend\ndef pk(c: Bool) -> Array[Q] | Array[() -> Int] = c ? [Q.new] : [-> { 1 }]\npk(true).each { |v| puts v.call }\npk(false).each { |v| puts v.call }\n",
        "cannot tell at run time whether `",
    );
    // f1_block_proc_then_union.qz
    err(
        "class Q\n  def initialize; end\n  def call -> Int = 5\nend\nclass Q2\n  def initialize; end\n  def call -> Int = 7\nend\ndef pk(c: Bool) -> Array[() -> Int] | Array[Q | Q2] = c ? [-> { 1 }] : [Q.new, Q2.new]\npk(true).each { |v| puts v.call }\n",
        "cannot tell at run time whether `",
    );
    // f1b_block_proc_then_union_shared_method.qz
    err(
        "class B0\n  def initialize; end\n  def call -> Int = 3\nend\nclass B1 < B0\nend\nclass B2 < B0\nend\ndef pk(c: Bool) -> Array[() -> Int] | Array[B1 | B2] = c ? [-> { 1 }] : [B1.new, B2.new]\npk(true).each { |v| puts v.call }\n",
        "cannot tell at run time whether `",
    );
    // f1c_block_case_eq_then_union.qz
    err(
        "def tp(c: Bool) -> Array[(Int) -> Bool] | Array[Int | String] = c ? [-> (x: Int) { x < 100 }] : [1, \"s\"]\ntp(true).each { |v| p v === 1 }\n",
        "cannot tell at run time whether `",
    );
    // f1d_block_index_then_nilable.qz
    err(
        "def tp(c: Bool) -> Array[(Int) -> Bool] | Array[Int?] = c ? [-> (x: Int) { x < 100 }] : [1, nil]\ntp(true).each { |v| p v === 1 }\n",
        "cannot tell at run time whether `",
    );
    // f2_when_in_block_class_then_proc.qz
    err(
        "class Q\n  def initialize; end\n  override def ===(x: Object) -> Bool = false\nend\ndef bp(c: Bool) -> Array[Q] | Array[(Int) -> Bool] = c ? [-> (x: Int) { x < 100 }] : [Q.new]\nbp(false).each { |v|\n  r = case 1\n  when v then \"y\"\n  else \"n\"\n  end\n  puts r\n}\n",
        "cannot tell at run time whether `",
    );
    // f2b_when_in_block_proc_then_class.qz
    err(
        "class Q\n  def initialize; end\n  override def ===(x: Object) -> Bool = false\nend\ndef pb(c: Bool) -> Array[(Int) -> Bool] | Array[Q] = c ? [-> (x: Int) { x < 100 }] : [Q.new]\npb(true).each { |v|\n  r = case 1\n  when v then \"y\"\n  else \"n\"\n  end\n  puts r\n}\n",
        "cannot tell at run time whether `",
    );
    // f3_block_by_name_then_proc.qz
    err(
        "def tp(c: Int) -> Array[[String, Int]] | Array[[String, Range[Int]]] | Array[[(Int) -> Int, Int]]\n  if c == 0\n    a: Array[[String, Int]] = [[\"abc\", 1]]\n    a\n  elsif c == 1\n    b: Array[[String, Range[Int]]] = [[\"abc\", 0..1]]\n    b\n  else\n    d: Array[[(Int) -> Int, Int]] = [[-> (x: Int) { x + 100 }, 1]]\n    d\n  end\nend\ntp(0).each { |k, v| p k[v] }\n",
        "cannot tell at run time whether `",
    );
    // e07.qz
    err(
        "class Q\n  def initialize; end\n  def call -> Int = 5\n  def [](i: Int) -> Int = 5\n  override def ===(x: Object) -> Bool = false\nend\nclass Q2\n  def initialize; end\n  def call -> Int = 7\n  def [](i: Int) -> Int = 7\nend\ndef pb(c: Bool) -> Array[(Int) -> Bool] | Array[Q] = c ? [-> (x: Int) { x < 100 }] : [Q.new]\ndef bp(c: Bool) -> Array[Q] | Array[(Int) -> Bool] = c ? [-> (x: Int) { x < 100 }] : [Q.new]\ndef tp(c: Bool) -> Array[(Int) -> Int] | Array[Array[Int] | String] = c ? [-> (x: Int) { x + 100 }] : [[1], \"s\"]\n[true, false].each { |c| tp(c).each { |v| p v[0] } }\n",
        "cannot tell at run time whether `",
    );
    // e08.qz
    err(
        "class Q\n  def initialize; end\n  def call -> Int = 5\n  def [](i: Int) -> Int = 5\n  override def ===(x: Object) -> Bool = false\nend\nclass Q2\n  def initialize; end\n  def call -> Int = 7\n  def [](i: Int) -> Int = 7\nend\ndef pb(c: Bool) -> Array[(Int) -> Bool] | Array[Q] = c ? [-> (x: Int) { x < 100 }] : [Q.new]\ndef bp(c: Bool) -> Array[Q] | Array[(Int) -> Bool] = c ? [-> (x: Int) { x < 100 }] : [Q.new]\ndef tp(c: Bool) -> Array[(Int) -> Int] | Array[Q | Q2] = c ? [-> (x: Int) { x + 100 }] : [Q.new, Q2.new]\n[true, false].each { |c| tp(c).each { |v| p v[0] } }\n",
        "cannot tell at run time whether `",
    );
    // One kind for every type: accepted.
    ok("class Q\n  def initialize; end\n  def call -> Int = 5\nend\ndef pk(c: Bool) -> Array[Q] | Array[Q] = [Q.new]\npk(true).each { |v| puts v.call }\n");
    ok("def pk(c: Bool) -> Array[() -> Int] | Array[() -> Int] = [-> { 1 }]\npk(true).each { |v| puts v.call }\n");
    ok("def pk(c: Bool) -> Array[(Int) -> Bool] | Array[(Int) -> Bool] = [->(x: Int) { x > 0 }]\npk(true).each { |v| p(v === 1) }\n");
}

#[test]
fn arguments_are_checked_in_their_written_order() {
    let g = "def g(b: Array[String], s: Object) -> String = b[0]\ndef h(a: Object, b: Array[String], c: Object) -> String = b[0]\ndef kw(*, a: Array[Int], b: Array[String]) -> Int = a[0]\n";
    // A later argument's assignment or narrowing is not seen by an earlier
    // literal's element (a01, a04).
    err(
        &format!("{g}y: Int | String = 1\ng([y], (y = \"s\"))\n"),
        "array elements have type Int but String was expected",
    );
    err(
        &format!("{g}def f(y: Int | String) -> String = g([y.upcase], (y.is_a?(String) ? 1 : raise(\"no\")))\n"),
        "undefined method `upcase` for Int",
    );
    // An earlier argument's is (b01's keywords, in written order).
    ok(&format!(
        "{g}y: Int | String = 1\nputs g([(y = \"s\")], y).upcase\n"
    ));
    err(
        &format!("{g}y: Int | String = 1\nkw(b: [(y = \"s\")], a: [y])\n"),
        "array elements have type String but Int was expected",
    );
    // A variable declared in one argument and assigned in a later one
    // (H1), and a shadowing declaration (H2): each element sees the
    // variable as it is where it is written.
    err(
        &format!("{g}h((t: Int | String = 1; 0), [t], (t = \"s\"; 0))\n"),
        "array elements have type Int but String was expected",
    );
    err(
        &format!("{g}def f -> Int\n  y: Int = 1\n  [1].each do |i|\n    return kw(b: [(y := \"s\")], a: [y + 1])\n  end\n  0\nend\n"),
        "argument `other` of +(other: String) -> String expects String but found Int",
    );
    // A lambda that captures and assigns (H3): its effect applies where it
    // is made, so a later argument does not keep `y` narrowed past a call
    // that may run it.
    err(
        &format!("{g}y: Int | String = 1\ng([(pr = -> {{ y = \"s\" }}; \"a\")], (y.is_a?(Int) ? (pr.call; y + 1) : 0))\n"),
        "argument `other` of +(other: String) -> String expects String but found Int",
    );
    // A lambda reading a capture a later argument assigns: the closure rules.
    ok(&format!(
        "{g}y: Int | String = 1\ng([\"a\"], -> {{ y }})\ng([\"a\"], (y = 3))\n"
    ));
    // An argument alone, and an assignment of the same type (b07, d10).
    ok("def k(b: Array[String]) -> Int = 1\ndef k(b: Array[Int]) -> Int = 2\ny: Int | String = 1\nn: Int = k([(y = 1)]) + y\n");
    // A field assigned outside `initialize`, a read-only test (R1, R2):
    // ordinary.
    ok(&format!(
        "{g}class C\n  var @c: Int = 0\n  def initialize; end\n  def m -> String = g([\"a\"], (@c += 1))\nend\n"
    ));
    ok(&format!(
        "{g}def f(x: String?) -> String\n  return \"n\" if x.nil?\n  g([x], x.nil? ? 0 : 1)\nend\n"
    ));
    // A compound element has no element type to check its literals at.
    err(
        "def fl(b: Array[Float]) -> Float = b[0]\nc = true\nfl([c ? 1 : 2.5])\n",
        "an element other than a literal is typed where it is written",
    );
    // (No hint where no literal of the element would change: a call.)
    let src = "class G\n  def initialize; end\nend\nclass O\n  def initialize; end\nend\ndef gl(b: Array[G]) -> Int = 1\ngl([O.new])\n";
    let errs = diagnostics(src);
    assert!(
        errs.iter().any(
            |e| e.contains("array elements have type O but G was expected")
                && !e.contains("typed where it is written")
        ),
        "{errs:?}"
    );
    ok("def fl(b: Array[Float]) -> Float = b[0]\nc = true\nfl([1, c ? 1.0 : 2.5])\n");
    // No hint where writing the integer literals as `Float`s is not the
    // fix: another element type (`Array[Integer]`), a `nil`, a `String`.
    for src in [
        "def fi(b: Array[Integer]) -> Int = 1\nc = true\nfi([c ? 1 : 2.5])\n",
        "def fs(b: Array[String]) -> Int = 1\nc = true\ns = \"a\"\nfs([c ? nil : s])\n",
        "def fs(b: Array[String]) -> Int = 1\nc = true\nfs([c ? 1 : \"s\"])\n",
    ] {
        let errs = diagnostics(src);
        assert!(
            errs.iter().any(|e| e.contains("array elements have type"))
                && errs
                    .iter()
                    .all(|e| !e.contains("typed where it is written")),
            "{src:?}: {errs:?}"
        );
    }
}

/// #1490's case (7): each overload's check starts from the flow state the
/// arguments run in. A literal typed for a `U >: T` bound
/// (`widen_from_args`) and then for its candidate is typed from that state
/// both times: `[y, (y = "s")]` is an `[Int, String]`, not an
/// `Array[String]` (on main it was accepted, and `upcase` met an Int).
#[test]
fn each_overload_check_starts_from_the_arguments_flow_state() {
    err(
        "y: Int | String = 1\na: Array[Array[String]] = []\nb: Array[Array[String]] = a.push([y, (y = \"s\")])\nputs b[0][0].upcase\n",
        "cannot assign Array[Array[String] | [Int, String]] to `b`",
    );
    // A variable an undone check declared is undone with it: its type
    // held that check's inference variables (on main the next check
    // panicked, "index out of bounds"); `[(x = [])]` fits both equally.
    for decls in [
        "def h(b: Array[Array[Int]]) -> Int = 2\ndef h(b: Array[Array[String]]) -> Int = 1\n",
        "def h(b: Array[Array[String]]) -> Int = 1\ndef h(b: Array[Array[Int]]) -> Int = 2\n",
    ] {
        err(
            &format!("{decls}p h([(x = [])])\nx.push(\"s\")\n"),
            "the call of `h` is ambiguous",
        );
    }
    ok("def h(b: Array[String]) -> Int = 1\ndef h(b: Array[Int]) -> Int = 2\np h([(x = 3)])\nn: Int = x + 1\n");
    // #1522: with a later argument, and a `:=` declaration (was "declared
    // twice").
    err(
        "def h(b: Array[Array[Int]], n: Int) -> Int = 2\ndef h(b: Array[Array[String]], n: Int) -> Int = 1\np h([(z = [])], 1)\n",
        "the call of `h` is ambiguous",
    );
    ok("def h(b: Array[Int]) -> Int = 2\ndef h(b: Array[String]) -> Int = 1\np h([(r := 5)])\nn: Int = r\n");
    // A losing candidate's check that fails inside a block (`n` is no
    // method of that block's `self`) leaves the narrowings of its middle
    // nowhere: the winner's check knows `so` is "x" (warned), and `nq` an
    // `Int?` (not warned; main warned there). rotor's tests showed both.
    let w = "class W\n  def initialize; end\n  def n -> Int = 1\n  def self.w(&f: Quoted[shareable W.() -> Bool]) -> Int = 1\n  def self.w(&f: Quoted[shareable (W) -> Bool]) -> Int = 2\nend\n";
    let ws = warnings(&format!("{w}def t -> Void\n  so: String? = \"x\"\n  p W.w {{ (so ? n : 0) > 1 }}\n  ns: Array[Int?] = [nil]\n  nq = ns[0]\n  p W.w {{ (nq ? nq : n) > 1 }}\nend\n"));
    assert_eq!(
        ws.iter()
            .filter(|w| w.contains("condition is always true"))
            .count(),
        1,
        "{ws:?}"
    );
    warns(
        &format!("{w}def t -> Void\n  so: String? = \"x\"\n  p W.w {{ (so ? n : 0) > 1 }}\nend\n"),
        "condition is always true",
    );
    // `widen_from_args` types the literals in order (#1520's review, e02).
    ok("y: Int | String = 1\na: Array[Array[String]] = []\nb: Array[Array[String]] = a.push([(y = \"s\")], [y])\n");
    // Two overloads, either order: the first tried leaves nothing behind,
    // and the state after the call is the arguments' (`y` a String).
    for decls in [
        "def h(b: Array[String]) -> Int = b[0].size\ndef h(b: Array[Int | String]) -> Int = 2\n",
        "def h(b: Array[Int | String]) -> Int = 2\ndef h(b: Array[String]) -> Int = b[0].size\n",
    ] {
        ok(&format!(
            "{decls}y: Int | String = 1\nn: Int = h([y, (y = \"s\")])\n"
        ));
        err(
            &format!("{decls}y: Int | String = 1\nh([y, (y = \"s\")])\nn: Int = y\n"),
            "cannot assign String to `n` of type Int",
        );
    }
    // A losing check's `break` leaves no state for after the loop (#1527):
    // `y` is what the winner's check assigned, in either declaration order.
    for decls in [
        "def j(b: Array[Array[String]], c: Array[String]) -> Int = 1\ndef j(b: Array[Array[Int]], c: Array[Int]) -> Int = 2\n",
        "def j(b: Array[Array[Int]], c: Array[Int]) -> Int = 2\ndef j(b: Array[Array[String]], c: Array[String]) -> Int = 1\n",
    ] {
        let src = format!("{decls}def k(a: Array[String]) -> String = \"strings\"\ndef k(a: Array[Int]) -> String = \"ints\"\ny: Object = \"o\"\nc = 0\nwhile true\n  j([(z = [])], [(y = z; break if c > 0; 1)])\n  c += 1\nend\nputs k(y)\n");
        ok(&src);
        err(
            &src.replace("puts k(y)", "n: Array[String] = y"),
            "cannot assign Array[Int] to `n` of type Array[String]",
        );
    }
}

#[test]
fn classes_and_fields() {
    // Two definitions of one signature are an error; another signature
    // is an overload.
    err(
        "class C\n  def f -> Int = 1\n  def f -> Int = 2\nend",
        "`f` is already defined with the same parameters",
    );
    err(
        "class C\n  @x: Int\n  attr_reader :x\n  def x -> Int = @x\n  def initialize(@x: Int); end\nend",
        "`x` is already defined with the same parameters",
    );
    ok("class C\n  def g(a: Int) -> Int = a\n  def g(a: String) -> Int = 0\nend\nputs C.new.g(1) + C.new.g(\"s\")");
    err(
        "class C\n  def f[T](x: T) -> T = x\n  def f[U](x: U) -> U = x\nend",
        "`f` is already defined with the same parameters",
    );
    err(
        "class C\nend\nextension C\n  def g -> Int = 2\n  def g -> Int = 3\nend",
        "`g` is already defined with the same parameters",
    );
    // `kw_order_signature` (#1632): keyword-only parameters bind by name,
    // so two definitions differing only in their order are one signature
    // (`World::same_signature`), wherever a method is defined; a name or a
    // type differing is another. Axes: where (a class's method, a class
    // method, a module's method, an extension's, a top-level function)
    // and the keywords (reordered, reordered beside a positional and a
    // `**rest`, with an own type parameter; renamed, retyped). (The hiding
    // of a function by one of its signature, the readers in call
    // resolution, is pinned below; a generated `initialize` in
    // `generate.rs`.)
    let wheres: [(&str, &str, &str); 5] = [
        ("class C\n  def initialize; end\n", "  def ", "end\n"),
        ("class C\n", "  def self.", "end\n"),
        ("module M\n", "  def ", "end\n"),
        ("class C\nend\nextension C\n", "  def ", "end\n"),
        ("", "def ", ""),
    ];
    for (open, def, close) in wheres {
        let two = |a: &str, b: &str| {
            format!("{open}{def}f{a} -> String = \"1\"\n{def}f{b} -> String = \"2\"\n{close}")
        };
        for (a, b) in [
            ("(*, a: Int, b: String)", "(*, b: String, a: Int)"),
            (
                "(x: Int, *, a: Int, b: String, **o: Int)",
                "(x: Int, *, b: String, a: Int, **o: Int)",
            ),
            ("[U](*, a: U, b: Int)", "[V](*, b: Int, a: V)"),
        ] {
            err(
                &two(a, b),
                "`f` is already defined with the same parameters",
            );
        }
        for (a, b) in [
            ("(*, a: Int, b: String)", "(*, b: Int, a: String)"),
            ("(*, a: Int, b: String)", "(*, a: Int, c: String)"),
        ] {
            ok(&two(a, b));
        }
    }
    // A method of `self` beside an extension function of its signature,
    // keywords in either order: accepted (the method is the one found).
    for order in ["b: String, a: Int", "a: Int, b: String"] {
        ok(&format!("extension Kernel\n  def self.kf(*, a: Int, b: String) -> String = \"ext\"\nend\nclass C\n  def initialize; end\n  def kf(*, {order}) -> String = \"own\"\n  def run -> String = kf(a: 1, b: \"s\")\nend\nputs C.new.run"));
    }
    // An override reordering them is accepted as one, as it was
    // (`keywords_accept`).
    ok("class A\n  def initialize; end\n  def f(*, a: Int, b: String) -> String = \"A\"\nend\nclass B < A\n  override def f(*, b: String, a: Int) -> String = \"B\"\nend\ndef g(x: A) -> String = x.f(a: 1, b: \"s\")\nputs g(B.new)");
    // A class method and an instance method of the same signature are no
    // duplicates, in an extension as in a class (#590); two of one side
    // are.
    ok("class K\n  def initialize; end\nend\nextension K\n  def self.q(x: Int) -> String = \"s\"\n  def q(x: Int) -> String = \"i\"\nend\nputs K.q(1) + K.new.q(1)");
    err(
        "class K\nend\nextension K\n  def self.q(x: Int) -> String = \"s\"\n  def self.q(x: Int) -> String = \"t\"\nend",
        "`q` is already defined with the same parameters",
    );
    ok("class C\n  @x: Int\n  attr_reader :x\n  def initialize(@x: Int); end\nend\nputs C.new(1).x");
    // Keyword-only parameters' names are part of the signature.
    ok("class C\n  def f(*, a: Int) -> Int = 1\n  def f(*, b: Int) -> Int = 2\nend\nputs C.new.f(a: 0) + C.new.f(b: 0)");
    err(
        "class C\n  def f(a: Int) -> Int = 1\n  def f(b: Int) -> Int = 2\nend",
        "`f` is already defined with the same parameters",
    );
    // An override replaces the overload of its keyword names only.
    ok("class C\n  def f(*, a: Int) -> Int = a\n  def f(*, b: Int) -> String = \"b\"\nend\nclass D < C\n  override def f(*, b: Int) -> String = \"d\"\nend\nputs D.new.f(a: 1)");
    // A duplicate alias is reported at the alias.
    err_at(
        "class C\n  def f -> Int = 1\n  alias g f\n  alias g f\nend",
        "`g` is already defined with the same parameters",
        4,
    );
    // A data type's generated methods give way to the body's own.
    ok("data P(x: Int)\n  override def to_s -> String = \"P\"\n  def with(*, x: Int) -> P = P.new(x + 1)\n  def to_h -> Hash[Symbol, Object] = {}\n  def x -> Int = 0\nend\nputs P.new(1).with(x: 2).to_s");
    err(
        "data Q(a: Int)\n  def initialize(s: String)\n    @a = s.size\n  end\nend\nputs Q.new(1).a",
        "expects String but found Int",
    );
    err(
        "enum Shape\n  variant Circle(radius: Float)\n  def initialize\n  end\nend",
        "an enum cannot define `initialize`",
    );
    // A class with fields of its own to assign is made only by its own
    // `initialize`: not an ancestor's (a module declares none).
    let m = "module M\nend\n";
    for (src, missing) in [
        ("enum Shape\n  include M\n  variant Circle(radius: Float)\nend\nputs Shape::Circle.new.radius", "radius"),
        ("enum Shape\n  variant Circle(radius: Float)\nend\nextension Shape\n  include M\nend\nputs Shape::Circle.new.radius", "radius"),
        ("data P(x: Float)\n  include M\nend\nputs P.new.x", "x"),
        ("class C\n  include M\n  @x: Float\n  def initialize(@x: Float)\n  end\nend\nC.new", "x"),
        ("class A\n  def initialize\n  end\nend\nclass B < A\n  @x: Float\n  def initialize(@x: Float)\n  end\nend\nB.new", "x"),
    ] {
        err(&format!("{m}{src}"), &format!("is missing the argument `{missing}`"));
    }
    // Nor past a class below with fields to assign, nor a module's in a
    // class with fields anywhere.
    err(
        "class A\n  @x: Float\n  def initialize(@x: Float); end\nend\nclass B < A\n  @y: String\n  def initialize(@y: String)\n    super(1.0)\n  end\nend\nclass C < B\nend\nC.new(2.0)",
        "expects String but found Float",
    );
    err(
        &format!("{m}class A\n  @x: Float\n  def initialize(@x: Float); end\nend\nclass B < A\n  include M\nend\nB.new"),
        "is missing the argument `x`",
    );
    err(
        &format!("{m}class A\n  include M\n  @x: Float\n  def initialize(@x: Float); end\nend\nclass B < A\nend\nB.new"),
        "is missing the argument `x`",
    );
    // A field of a type parameter counts as one to assign.
    err(
        &format!("{m}class G[T]\n  @v: T\n  def initialize(@v: T); end\nend\nclass H < G[Int]\n  include M\nend\nH.new"),
        "is missing the argument `v`",
    );
    err(
        "class A\n  def initialize(s: String); end\nend\nclass B[T] < A\n  @y: T\n  def initialize(@y: T)\n    super(\"a\")\n  end\nend\nclass C < B[Int]\nend\nC.new(\"x\")",
        "expects Int but found String",
    );
    // A field of a type parameter needs assigning, whatever its bound.
    err(
        "class G[T]\n  @v: T\nend",
        "field `@v` has no default and `G` has no `initialize` to assign it",
    );
    err(
        "class G[T <: Object?]\n  @v: T\nend",
        "field `@v` has no default and `G` has no `initialize` to assign it",
    );
    ok("class G[T]\n  @v: T?\nend\nG[Int].new");
    // An extension cannot define `initialize`.
    err(
        "class C\nend\nextension C\n  def initialize\n  end\nend",
        "an extension cannot define `initialize`",
    );
    // `super` assigns the inherited fields: what was narrowed before it
    // is not after; the class's own fields keep theirs.
    err(
        "class P\n  @x: Int?\n  def initialize\n    @x = nil\n  end\nend\nclass C < P\n  def initialize\n    @x = 1\n    super\n    puts(@x + 1)\n  end\nend",
        "undefined method `+` for Nil",
    );
    ok("class P\n  @x: Int?\n  def initialize\n    @x = nil\n  end\nend\nclass C < P\n  @y: Int?\n  def initialize\n    @y = 1\n    super\n    puts(@y + 1)\n  end\nend\nC.new");
    // A nilable field needs no assignment: the superclass's still makes it.
    ok("class E < StandardError\n  @code: Int?\nend\nraise E.new(\"boom\")");
    // Without fields of its own, a class inherits its superclass's.
    ok("class A\n  @x: Int\n  def initialize(@x: Int); end\nend\nclass B < A\nend\nB.new(1)");
    // `initialize` cannot be aliased, either way.
    err(
        "class C\n  @x: Int\n  def initialize(@x: Int); end\n  def init2 -> Void\n  end\n  alias initialize init2\nend",
        "`initialize` cannot be aliased",
    );
    err(
        "class C\n  @x: Int\n  def initialize(@x: Int); end\n  alias reset initialize\nend",
        "`initialize` cannot be aliased",
    );
    // With an `initialize` of other parameters, there is no `with`.
    err(
        "data Q(a: Int)\n  def initialize(s: String)\n    @a = s.size\n  end\nend\nputs Q.new(\"ab\").with(a: 1)",
        "undefined method `with`",
    );
    err(
        "data P(x: Int)\n  def ==(other: P) -> Bool = true\nend",
        "takes one parameter of type `Object`",
    );
    err(
        "class C\n  @x: Int\n  def initialize\n  end\nend",
        "field `@x` is not assigned on every path through `initialize`",
    );
    err(
        "class C\n  @x: Int?\n  def initialize\n  end\nend",
        "field `@x` must be assigned in `initialize`",
    );
    err(
        "class C\n  @x: Int\n  def initialize(@x: Int); end\n  def bump -> Void\n    @x = 2\n  end\nend",
        "field `@x` is immutable",
    );
    ok("class C\n  var @x: Int = 0\n  attr_accessor :x\n  def bump -> Void\n    @x += 1\n  end\nend\nc = C.new\nc.bump\nc.x = 5");
    err(
        "class C\n  @x: Int = 0\n  attr_accessor :x\nend",
        "is immutable; declare it with `var`",
    );
    err("class C\nend\nclass C\nend", "cannot be reopened");
    err(
        "abstract class A\n  abstract def f -> Int\nend\nA.new",
        "cannot instantiate `A`",
    );
    ok("abstract class A\n  abstract def f -> Int\n  def g -> Int = f + 1\nend\nclass B < A\n  def f -> Int = 1\nend\nputs B.new.g");
    err(
        "class P\n  private def secret -> Int = 1\nend\nP.new.secret",
        "is private",
    );
    ok("class P\n  def pub -> Int = secret\n  private def secret -> Int = 1\nend\nputs P.new.pub");
    ok("class V\n  @x: Int\n  def initialize(@x: Int); end\n  def +(o: V) -> V = V.new(@x + o.x)\n  def x -> Int = @x\nend\nputs (V.new(1) + V.new(2)).x");
    err(
        "def f -> Int\n  @x\nend",
        "a function has no `self`, so no fields",
    );
    err(
        "@x",
        "instance variables are not available at the top level",
    );
}

/// #1311: an `@x` parameter of `initialize` stores its value in the field,
/// so its type must be one the field holds, as for `@x = x`: a subtype is
/// accepted, another type refused at the parameter.
#[test]
fn a_field_parameter_takes_a_type_its_field_holds() {
    // The issue's reproducer: a `String` into an `Int` field.
    err_at(
        "class A\n  @x: Int\n  def initialize(@x: String); end\n  def x -> Int = @x\nend\np A.new(\"hi\").x + 1",
        "cannot assign String to `@x` of type Int (the field `A` declares)",
        3,
    );
    // A subtype: `Int` into `Int?`, a subclass into its superclass, a
    // class into a module it includes, a generic class's parameter type.
    ok("module Named\n  def label -> String = \"n\"\nend\nclass Shape\nend\nclass Circle < Shape\n  include Named\nend\nclass A\n  @a: Int?\n  @s: Shape\n  @n: Named\n  def initialize(@a: Int, @s: Circle, @n: Circle); end\nend\nclass Box[T]\n  @v: T\n  @w: Array[T]\n  def initialize(@v: T, @w: Array[T]); end\nend\nA.new(1, Circle.new, Circle.new)\nBox.new(1, [2])");
    // Not a subtype: a wider type, a concrete type for a type parameter.
    err(
        "class N\n  @c: Int\n  def initialize(@c: Int?); end\nend",
        "cannot assign Int? to `@c` of type Int (the field `N` declares)",
    );
    err(
        "class Box[T]\n  @v: T\n  def initialize(@v: Int); end\nend",
        "cannot assign Int to `@v` of type T (the field `Box` declares)",
    );
    // An inherited field, with the superclass's type arguments: the
    // message names the class that declares it.
    ok("class Base\n  @x: Int?\n  def initialize(@x: Int?); end\nend\nclass Sub < Base\n  def initialize(@x: Int); end\nend\nSub.new(3)");
    err(
        "class Base\n  @x: Int\n  def initialize(@x: Int); end\nend\nclass Sub < Base\n  def initialize(@x: String); super(1); end\nend",
        "cannot assign String to `@x` of type Int (the field `Base` declares)",
    );
    ok("class Base[T]\n  @x: T\n  def initialize(@x: T); end\nend\nclass Sub < Base[Int]\n  def initialize(@x: Int); end\nend\nSub.new(3)");
    err(
        "class Base[T]\n  @x: T\n  def initialize(@x: T); end\nend\nclass Sub < Base[Int]\n  def initialize(@x: String); end\nend",
        "cannot assign String to `@x` of type Int (the field `Base` declares)",
    );
    // A parameter without a type takes its default's literal type, which
    // is checked the same way (one with neither is refused already).
    err(
        "class D\n  @s: String\n  def initialize(@s = 3); end\nend",
        "cannot assign Int to `@s` of type String (the field `D` declares)",
    );
}

/// #513: an `@` parameter of `initialize` declares the field when nothing
/// else does; what it may not do, and how the errors name the declaring
/// parameter.
#[test]
fn an_initialize_parameter_declares_its_field() {
    // Declared, read, inherited; `var @x` a mutable one.
    ok("class A\n  def initialize(@x: Int, var @n: Int); end\n  def x -> Int = @x\n  def bump -> Int\n    @n += 1\n    @n\n  end\nend\nclass B < A\n  def initialize(@x, @n, @t: String); end\nend\np A.new(1, 2).x, B.new(1, 2, \"t\").bump");
    // No type and nothing declaring the field.
    err_at(
        "class A\n  def initialize(@x); end\nend",
        "the parameter `@x` declares the field `@x`, which nothing else declares: give it a type (`@x: T`), or declare `@x` in the class body",
        2,
    );
    // `initialize`'s own type parameter.
    err(
        "class A\n  def initialize[U](@x: U); end\nend",
        "the parameter `@x` declares a field, whose type cannot use `initialize`'s own type parameters (U)",
    );
    // `var` on an immutable field, and on a method other than `initialize`.
    err(
        "class A\n  @x: Int\n  def initialize(var @x: Int); end\nend",
        "`var @x`: the field `@x` (declared in `A`) is immutable, and a parameter does not change that",
    );
    err(
        "class A\n  var @x: Int = 0\n  def set(var @x: Int); end\nend",
        "`var @x` declares a mutable field, which only a parameter of `initialize` does: write `@x`",
    );
    ok("class A\n  var @x: Int = 0\n  def initialize(var @x: Int); end\nend\nA.new(1)");
    // Overloads: the first declares; a later wider type is refused, naming
    // the declaring parameter; one without the parameter must assign it.
    err(
        "class A\n  def initialize(@x: Int); end\n  def initialize(@x: Int?, y: Int); end\nend",
        "cannot assign Int? to `@x` of type Int (declared by the `@x` parameter of an earlier `initialize` of `A`, the first to name it); to give the field another type, declare it in the class body: `@x: Int?`",
    );
    // A subclass's parameter of another type: where the field is
    // declared, without the overload's advice (a body declaration there
    // would redeclare it).
    err(
        "class A\n  def initialize(@x: Int); end\nend\nclass B < A\n  def initialize(@x: String); super(1); end\nend",
        "cannot assign String to `@x` of type Int (declared by the `@x` parameter of `A#initialize`)",
    );
    assert!(
        !diagnostics("class A\n  def initialize(@x: Int); end\nend\nclass B < A\n  def initialize(@x: String); super(1); end\nend")
            .iter()
            .any(|e| e.contains("declare it in the class body")),
        "no body advice in a subclass"
    );
    err(
        "class A\n  def initialize(@x: Int); end\n  def initialize(s: String); end\nend",
        "field `@x` is not assigned on every path through `initialize` (declared by the `@x` parameter of an `initialize` of `A`)",
    );
    // A misspelt parameter beside a body field: the hint.
    err(
        "class A\n  @name: String\n  def initialize(@nmae: String); end\nend",
        "field `@name` is not assigned on every path through `initialize`; the parameter `@nmae` declares a new field `@nmae`: did you mean `@name`?",
    );
    // Kinds whose `initialize` declares no field: an `@` parameter naming
    // none is refused as before (#1334's review), and only once for a
    // class (a parameter's literal default giving no type).
    err(
        "data P(x: Int)\n  def initialize(@x: Int, @z: Int); end\nend",
        "no field `@z` to assign",
    );
    err(
        "class A\n  def self.initialize(@z: Int); end\nend",
        "no field `@z` to assign",
    );
    assert_eq!(
        diagnostics("class A\n  def initialize(@c = nil); end\nend").len(),
        1,
        "one error for an `@` parameter declaring nothing"
    );
    // `initialize`'s own type parameter in a keyword of a procedure type.
    err(
        "class A\n  def initialize[U](@f: (Int, *, k: U) -> Void); end\nend",
        "whose type cannot use `initialize`'s own type parameters (U)",
    );
    // The immutable-field errors say where `var` goes.
    err(
        "class A\n  attr_writer :a\n  def initialize(@a: Int); end\nend",
        "`@a` is immutable; write `var @a` on the `@a` parameter of `A#initialize` that declares it to add a writer",
    );
    err(
        "class A\n  def initialize(@a: Int); end\n  def set\n    @a = 2\n  end\nend",
        "field `@a` is immutable; write `var @a` on the `@a` parameter of `A#initialize` that declares it or assign it in `initialize`",
    );
    // What is computed from the fields sees a parameter's: Shareable, and
    // which `initialize` an inherited `new` takes.
    err(
        "class C\n  include Shareable\n  def initialize(var @n: Int); end\nend",
        "`C` must be Shareable, since it includes `Shareable`, but its field `@n` is `var`",
    );
    err(
        "class C\n  include Shareable\n  def initialize(@b: Array::Builder[Int]); end\nend",
        "its field `@b` has the non-shareable type Array::Builder[Int]",
    );
    ok("class C\n  include Shareable\n  def initialize(@n: Int); end\nend\np C.new(1)");
    err(
        "class A\n  def initialize; end\n  def self.make -> Self = new\nend\nclass B < A\n  def initialize(@t: Int); end\nend",
        "`B#initialize` does not take the arguments of `new` in `A.make`, which `B` inherits",
    );
    // A subclass's body field of a name a superclass's parameter declared:
    // the redeclaration refused (#1312).
    err(
        "class A\n  def initialize(@x: Int); end\nend\nclass B < A\n  @x: Int\n  def initialize; super(1); end\nend",
        "field `@x` is already declared in `A`, which this class inherits",
    );
}

/// #1312: a field a class declares that a superclass declares already is
/// an error naming the superclass: an object has one slot per name.
#[test]
fn a_class_cannot_redeclare_an_inherited_field() {
    // The same type, and another.
    err_at(
        "class A\n  @x: Int\n  def initialize(@x: Int); end\nend\nclass B < A\n  @x: Int\n  def initialize(@x: Int); super(x); end\nend",
        "field `@x` is already declared in `A`, which this class inherits",
        6,
    );
    err(
        "class A\n  @x: Int\n  def initialize(@x: Int); end\nend\nclass B < A\n  @x: String\n  def initialize; super(1); end\nend",
        "field `@x` is already declared in `A`, which this class inherits",
    );
    // `var` against an immutable one, the subclass written first.
    err(
        "class B < A\n  var @x: Int\n  def initialize; super(1); @x = 2; end\nend\nclass A\n  @x: Int\n  def initialize(@x: Int); end\nend",
        "field `@x` is already declared in `A`, which this class inherits",
    );
    // From further up, and from a generic superclass (by name, whatever
    // its arguments).
    err(
        "class A\n  @x: Int\n  def initialize(@x: Int); end\nend\nclass B < A\nend\nclass C < B\n  @x: Int\n  def initialize; super(1); end\nend",
        "field `@x` is already declared in `A`, which this class inherits",
    );
    err(
        "class G[T]\n  @v: T\n  def initialize(@v: T); end\nend\nclass H < G[Int]\n  @v: Int\n  def initialize; super(1); end\nend",
        "field `@v` is already declared in `G`, which this class inherits",
    );
    // Another name, and a sibling's field of the same name, are fine.
    ok("class A\n  @x: Int\n  def initialize(@x: Int); end\nend\nclass B < A\n  @y: Int\n  def initialize(@y: Int); super(y); end\nend\nclass C < A\n  @y: String\n  def initialize(@y: String); super(1); end\nend\nB.new(1)\nC.new(\"s\")");
}

/// #1314: an enum has no fields (docs/01 §3): its variants' constructors
/// assign their headers' fields only, so a field in its body would be
/// left unassigned, ahead of theirs. Refused as in a module or `data`.
#[test]
fn an_enum_declares_no_field() {
    err_at(
        "enum E\n  @e: Int\n  variant A(x: Int)\nend",
        "fields can only be declared in classes",
        2,
    );
    // With an initializer, or `var`, alike; and with field-less variants.
    err(
        "enum E\n  @e: Int = 7\n  variant A(x: Int)\nend",
        "fields can only be declared in classes",
    );
    err(
        "enum E\n  var @n: Int = 0\n  variant A(x: Int)\nend",
        "fields can only be declared in classes",
    );
    err(
        "enum E\n  @e: Int = 0\n  variant A\n  variant B\nend",
        "fields can only be declared in classes",
    );
    // The variants' own fields, and methods reading them, are fine.
    ok("enum E\n  variant A(x: Int)\n  variant B\n  def size -> Int\n    case self\n    in A(x:) then x\n    else 0\n    end\n  end\nend\np E::A.new(5).size");
}

#[test]
fn protected_methods() {
    // As in Ruby: callable on another receiver only from an instance of
    // the class (or module) that defines it, or of a descendant.
    let account = "class Account\n  @balance: Int\n  def initialize(@balance: Int); end\n  def richer?(o: Account) -> Bool = balance > o.balance\n  protected def balance -> Int = @balance\nend\n";
    ok(&format!(
        "{account}puts Account.new(2).richer?(Account.new(1))"
    ));
    err(
        &format!("{account}puts Account.new(2).balance"),
        "`balance` is protected",
    );
    // `self.` and an implicit receiver are always allowed.
    ok("class A\n  def f -> Int = self.g + g\n  protected def g -> Int = 1\nend\nputs A.new.f");
    // A subclass may call it on an instance of the class, a sibling's
    // instance included; an unrelated class may not.
    ok(&format!("{account}class Savings < Account\n  def more?(o: Account) -> Bool = balance > o.balance\nend\nputs Savings.new(2).more?(Account.new(1))"));
    err(
        &format!("{account}class Bank\n  def peek(a: Account) -> Int = a.balance\nend\nputs Bank.new.peek(Account.new(1))"),
        "`balance` is protected",
    );
    // A class method's `self` is the class, not an instance.
    err(
        &format!("{account}class Audit < Account\n  def self.peek(a: Account) -> Int = a.balance\nend\nputs Audit.peek(Account.new(1))"),
        "`balance` is protected",
    );
    // Declared in a module: any instance of a class including it.
    ok("module Ranked\n  protected def rank -> Int = 1\n  def above?(o: Ranked) -> Bool = rank > o.rank\nend\nclass X\n  include Ranked\nend\nclass Y\n  include Ranked\nend\nputs X.new.above?(Y.new)");
    // The section form and the form naming methods.
    err(
        "class B\n  protected\n  def h -> Int = 1\nend\nputs B.new.h",
        "`h` is protected",
    );
    err(
        "class B\n  def h -> Int = 1\n  protected :h\nend\nputs B.new.h",
        "`h` is protected",
    );
}

#[test]
fn data_and_enum() {
    ok("data P = (x: Int, y: Int)\np = P.new(1, 2)\nq = p.with(y: 5)\nputs q.x + q.y\np => P(x:, y:)\nputs x");
    err(
        "data P = (x: Int)\nP.new(\"s\")",
        "expects Int but found String",
    );
    ok("data P(x: Int)\n  def double -> P = P.new(x * 2)\nend\nputs P.new(2).double.x");
    ok("enum E = A | B(v: Int)\ndef f(e: E) -> Int\n  case e\n  in E::A then 0\n  in E::B(v:) then v\n  end\nend\nputs f(E::A) + f(E::B.new(3))");
    err(
        "enum E = A | B\ndef f(e: E) -> Int\n  case e\n  in E::A then 1\n  end\nend",
        "does not cover: E::B",
    );
    ok("enum E\n  variant A, B\n  def flip -> E\n    case self\n    in A then B\n    in B then A\n    end\n  end\nend\nputs E::A.flip == E::B");
    ok("enum Shape\n  variant Circle(r: Float)\n  variant Rect(w: Float, h: Float)\n  include Comparable[Shape]\n  def area -> Float\n    case self\n    in Circle(r:) then 3.14 * r * r\n    in Rect(w:, h:) then w * h\n    end\n  end\n  def <=>(o: Shape) -> Int = area <=> o.area\nend\nputs [Shape::Circle.new(1.0), Shape::Rect.new(1.0, 2.0)].sort.first");
    ok("r: Result[Int, String] = Result::Ok.new(1)\ncase r\nin Result::Ok(value:) then puts value + 1\nin Result::Err(error:) then puts error.size\nend");
}

/// #1452: two variants of a generic enum join to the enum only when the
/// enum at one side's arguments holds both (`is_subtype`, as for two
/// class types); otherwise the union keeps each at its own arguments.
#[test]
fn variants_join_to_their_enum_only_at_arguments_that_hold_both() {
    let r = "enum R[T]\n  variant A(x: T)\n  variant B(y: T)\n  def first -> T\n    case self\n    in A(x:) then x\n    in B(y:) then y\n    end\n  end\nend\n";
    // Different arguments: each arm at its own (main took the first
    // side's, and `y + 2` passed on a String).
    err(
        &format!("{r}def f(c: Bool, a: R::A[Int], b: R::B[String]) -> Int\n  v = c ? a : b\n  case v\n  in R::A(x:) then x + 1\n  in R::B(y:) then y + 2\n  end\nend"),
        "argument `other` of +(other: String) -> String expects String but found Int",
    );
    ok(&format!("{r}def f(c: Bool, a: R::A[Int], b: R::B[String]) -> Int\n  v = c ? a : b\n  case v\n  in R::A(x:) then x + 1\n  in R::B(y:) then y.size\n  end\nend"));
    // The enum's method returning `T` on the union is typed per member.
    err(
        &format!("{r}def f(c: Bool, a: R::A[Int], b: R::B[String])\n  v = c ? a : b\n  t: Nil = v.first\nend"),
        "cannot assign Int | String to `t` of type Nil",
    );
    // A variant beside the enum at other arguments stays apart (main
    // gave `R[String]`).
    err(
        &format!("{r}def f(c: Bool, a: R::A[Int], b: R[String]) -> String\n  v = c ? a : b\n  case v\n  in R::A(x:) then x.upcase\n  in R::B(y:) then y\n  end\nend"),
        "undefined method `upcase` for Int",
    );
    // An annotation keeps its members (main made it `R[String]`).
    ok(&format!(
        "{r}def f(v: R::A[Int] | R[String]) -> Int = 0\nputs f(R::A.new(1))"
    ));
    // At the same arguments, the enum: assignable, and its two arms cover it.
    ok(&format!("{r}def f(c: Bool, a: R::A[Int], b: R::B[Int]) -> R[Int]\n  v = c ? a : b\n  v\nend\ndef g(v: R[Int]) -> Int\n  case v\n  in R::A(x:) then x\n  in R::B(y:) then y\n  end\nend"));
    // Undecided arguments (`Ok.new(1)` has `E` open): each arm gets its own
    // field's type (main typed the `Err` side's error as not yet known).
    ok("def f(c: Bool) -> Int\n  x = c ? Result::Ok.new(1) : Result::Err.new(\"e\")\n  case x\n  in Result::Ok(value:) then value + 1\n  in Result::Err(error:) then error.size\n  end\nend");
}

/// #879: a symbol literal given as an argument (or a default) where an
/// enum is expected is that enum's variant without fields, by its name
/// (`:no_key_update` is `NoKeyUpdate`); decided D1–D7.
#[test]
fn a_symbol_argument_is_an_enums_variant() {
    let pre = "enum Format\n  variant Json\n  variant Text\n  variant NoKeyUpdate\n  variant Custom(name: String)\nend\nenum Mode\n  variant Json\n  variant Fast\nend\n";
    let ok_ = |s: &str| ok(&format!("{pre}{s}"));
    let err_ = |s: &str, e: &str| err(&format!("{pre}{s}"), e);
    // Arguments, by position and by keyword, and a default.
    ok_("def f(format: Format) -> Format = format\nf(:json)\nf(:no_key_update)\nf(format: :text)");
    ok_("def g(*, format: Format = :text) -> Format = format\ng\ng(format: :json)");
    ok_("class C\n  @f: Format\n  def initialize(@f: Format); end\nend\nC.new(:json)");
    // D2: `E?`, and `E | F` when one of them has the variant.
    ok_("def n(format: Format?) -> Bool = format.nil?\nn(:json)\nn(nil)");
    ok_("def u(x: Format | Int) -> Bool = x.is_a?(Int)\nu(:text)");
    ok_("def m(x: Format | Mode) -> Bool = true\nm(:fast)\nm(:text)");
    err_(
        "def m(x: Format | Mode) -> Bool = true\nm(:json)",
        "`:json` is ambiguous here: it may be `Format::Json` or `Mode::Json`",
    );
    // `Symbol | E` and a `Symbol` parameter take the symbol.
    ok_("def s(x: Symbol | Format) -> Bool = x.is_a?(Symbol)\ns(:json)");
    // An unknown name, a variant with fields.
    err_(
        "def f(format: Format) -> Format = format\nf(:jsno)",
        "`:jsno` names no variant of `Format` (`Format`: :json, :text, :no_key_update)",
    );
    err_(
        "def f(format: Format) -> Format = format\nf(:custom)",
        "`:custom` would be `Format::Custom`, which carries fields",
    );
    err_(
        "def f(format: Format) -> Format = format\nf(:Json)",
        "`:Json` names no variant of `Format`",
    );
    err_(
        "def g(*, format: Format = :jsno) -> Format = format",
        "the default of `format`: `:jsno` names no variant of `Format`",
    );
    // Only a literal: a `Symbol` value is not converted.
    err_(
        "def f(format: Format) -> Format = format\ns = :json\nf(s)",
        "expects Format but found Symbol",
    );
    // D3: not through a type variable; D4: not inside a collection
    // literal.
    err_(
        "def t[T](x: T) -> T = x\ny: Format = t(:json)",
        "cannot assign Symbol to `y` of type Format",
    );
    err_(
        "def a(xs: Array[Format]) -> Int = xs.size\na([:json])",
        "array elements have type Symbol but Format was expected",
    );
    // D5: a procedure's call and `yield`.
    ok_("pr = ->(x: Format) { x }\npr.call(:json)\npr.(:text)");
    ok_("pr = ->(*, x: Format) { x }\npr.call(x: :json)");
    ok_("def y(&b: (Format) -> Int) -> Int = yield :json\ny { |f| 1 }");
    err_(
        "pr = ->(x: Format) { x }\npr.call(:jsno)",
        "`:jsno` names no variant of `Format`",
    );
    // D6: no conversion in an assignment or a return, with a hint.
    err_(
        "x: Format = :json",
        "cannot assign Symbol to `x` of type Format; a symbol is a variant only as an argument: write `Format::Json`",
    );
    err_(
        "def r -> Format = :text",
        "returns Format but its body has type Symbol; a symbol is a variant only as an argument: write `Format::Text`",
    );
    err_(
        "def r(b: Bool) -> Format\n  return :json if b\n  Format::Text\nend",
        "`return` has type Symbol but the method returns Format; a symbol is a variant only as an argument: write `Format::Json`",
    );
    // D1: two enum overloads with the variant tie, naming both.
    err_(
        "def o(x: Format) -> Int = 1\ndef o(x: Mode) -> Int = 2\no(:json)",
        "(pass arguments of the types of one; `:json` is `Format::Json` or `Mode::Json`)",
    );
    ok_("def o(x: Format) -> Int = 1\ndef o(x: Mode) -> Int = 2\no(:fast)\no(:text)");
    // A `Symbol` overload keeps the symbol (the literal level).
    ok_("def q(x: Symbol) -> Int = 1\ndef q(x: Format) -> Int = 2\nq(:json)");
    // D7: compared with the generated `==`, a warning; not converted.
    warns(
        &format!("{pre}def w(f: Format) -> Bool = f == :json\nw(Format::Json)"),
        "an enum value compared with the symbol `:json` is never equal: write `Format::Json`",
    );
    warns(
        &format!("{pre}def w(f: Format) -> Bool = :text != f\nw(Format::Json)"),
        "an enum value compared with the symbol `:text` is never equal: write `Format::Text`",
    );
    // Only the built-in `==`: an enum's own, which may take a symbol,
    // is not warned about.
    no_warnings("enum Tag\n  variant Red\n  override def ==(other: Object) -> Bool = other == :red\n  override def hash -> Int = 1\nend\ndef w(t: Tag) -> Bool = t == :red\nw(Tag::Red)");
    // The other pair the built-in `==` never finds equal (#884).
    warns(
        "def w(d: Date, t: Time) -> Bool = d == t\nw(Date.new(2026, 1, 1), Time.now)",
        "a `Date` compared with a `Time` is never equal: compare `d == t.to_date` or `d.at(...) == t`",
    );
    warns(
        "def w(d: Date, t: Time) -> Bool = t != d\nw(Date.new(2026, 1, 1), Time.now)",
        "a `Date` compared with a `Time` is never equal",
    );
    // An acronym's variant is named letter by letter, as the mapping is
    // exact: `:h_t_t_p2` is `HTTP2`.
    err(
        "enum Proto\n  variant HTTP2\n  variant Plain\nend\ndef f(p: Proto) -> Proto = p\nf(:http)",
        "`:http` names no variant of `Proto` (`Proto`: :h_t_t_p2, :plain)",
    );
    ok("enum Proto\n  variant HTTP2\n  variant Plain\nend\ndef f(p: Proto) -> Proto = p\nf(:h_t_t_p2)");
}

#[test]
fn a_union_calls_members_convert_an_integer_literal_alike() {
    // #1667: the lowering converts an integer literal once, so the members'
    // checks must convert it alike, to `Integer` as to `Float` (#1433): a
    // literal one member makes an `Integer` and another keeps `Int` is
    // kept `Int`, and the members are checked again under that (main gave
    // `B#m(x: Int)` an `Integer`). A negative literal, and one in an array,
    // a range or a hash.
    let errors = diagnostics("class A\n  def initialize; end\n  def m(x: Integer) -> String = \"A #{x.class}\"\n  def a(x: Array[Integer]) -> String = \"A #{x[0].class}\"\n  def r(x: Range[Integer]) -> String = \"A #{x.first.class}\"\n  def h(x: Hash[String, Integer]) -> String = \"A #{x[\"k\"].class}\"\nend\nclass B\n  def initialize; end\n  def m(x: Int) -> String = \"B #{x.class} #{x * 4611686018427387904}\"\n  def a(x: Array[Int]) -> String = \"B #{x[0].class} #{x[0] * 4611686018427387904}\"\n  def r(x: Range[Int]) -> String = \"B #{x.first.class} #{x.first * 4611686018427387904}\"\n  def h(x: Hash[String, Int]) -> String = \"B #{x[\"k\"].class} #{x[\"k\"] * 4611686018427387904}\"\nend\ndef w1(v: A | B) -> String = v.m(-1)\ndef w2(v: A | B) -> String = v.a([1])\ndef w3(v: A | B) -> String = v.r(1..2)\ndef w4(v: A | B) -> String = v.h({\"k\" => 1})\n");
    for text in [
        "argument `x` of m(x: Integer) -> String expects Integer but found Int",
        "array elements have type Int but Integer was expected",
        "argument `x` of r(x: Range[Integer]) -> String expects Range[Integer] but found Range[Int]",
        "hash has type Hash[String, Int] but Hash[String, Integer] was expected",
    ] {
        assert_eq!(errors.iter().filter(|e| e.contains(text)).count(), 1, "{errors:?}");
    }
    // A generic class's instantiations.
    err("class Bx[T]\n  @v: T\n  def initialize(@v: T); end\n  def add(x: T) -> String = \"#{@v} #{x}\"\nend\ndef gen(v: Bx[Integer] | Bx[Int]) -> String = v.add(5)\n", "argument `x` of add(x: T) -> String expects Integer but found Int");
    // Members that convert alike (both `Integer`, both `Float`), a literal
    // too large for an `Int` (an `Integer` in every member).
    ok("class A\n  def initialize; end\n  def m(x: Integer) -> String = \"A #{x.class} #{x * 4611686018427387904}\"\n  def f(x: Float) -> String = \"A #{x}\"\n  def big(x: Integer) -> String = \"A #{x}\"\nend\nclass C\n  def initialize; end\n  def m(x: Integer) -> String = \"C #{x.class} #{x + 1}\"\n  def f(x: Float) -> String = \"C #{x}\"\n  def big(x: Integer) -> String = \"C #{x}\"\nend\nclass D\n  def initialize; end\n  def m(x: Int) -> String = \"D #{x}\"\n  def f(x: Int) -> String = \"D #{x}\"\n  def big(x: Integer) -> String = \"D #{x}\"\nend\nclass Bx[T]\n  @v: T\n  def initialize(@v: T); end\n  def add(x: T) -> String = \"#{@v} #{x}\"\nend\ndef both(v: A | C) -> String = \"#{v.m(1)} #{v.m(-2)} #{v.f(3)}\"\ndef big(v: A | D) -> String = v.big(100000000000000000000000)\nputs both(A.new)\nputs both(C.new)\nputs big(D.new)\n");
    // A literal the members agree on stays converted when another
    // disagrees: only the literals whose conversion differs are kept
    // `Int` (the review's o1 and o2; main refused o2, #1433's rule).
    ok("class A\n  def initialize; end\n  def m(x: Float, y: Integer) -> String = \"A float #{x} #{y.class}\"\n  def m(x: Object, y: Integer) -> String = \"A object #{x.class} #{y.class}\"\nend\nclass B\n  def initialize; end\n  def m(x: Int, y: Integer) -> String = \"B #{x * 4611686018427387904} #{y.class}\"\nend\ndef w(v: A | B) -> String = v.m(1, 2)\nputs w(A.new)\nputs w(B.new)\n");
    ok("class A\n  def initialize; end\n  def m(x: Float, y: Float) -> String = \"A float #{x} #{y.class}\"\n  def m(x: Object, y: Float) -> String = \"A object #{x.class} #{y.class}\"\nend\nclass B\n  def initialize; end\n  def m(x: Int, y: Float) -> String = \"B #{x * 4611686018427387904} #{y.class}\"\nend\ndef w(v: A | B) -> String = v.m(1, 2)\nputs w(A.new)\nputs w(B.new)\n");
    // The members are checked again until they agree: a member whose
    // overload changes under a literal kept `Int` and converts another
    // literal is compared again (main gave `B#m(y: Int)` a `Float`, and
    // an `Integer`, here): refused, as no overload of `A` takes the two
    // literals as `Int`s.
    for src in ["class A\n  def initialize; end\n  def m(x: Float, y: Object) -> String = \"A1 #{x} #{y}\"\n  def m(x: Object, y: Float) -> String = \"A2 #{x} #{y}\"\nend\nclass B\n  def initialize; end\n  def m(x: Int, y: Int) -> String = \"B #{x} #{y * 4611686018427387904}\"\nend\ndef w(v: A | B) -> String = v.m(1, 2)\nputs w(A.new)\nputs w(B.new)\n", "class A\n  def initialize; end\n  def m(x: Float, y: Object) -> String = \"A1 #{x} #{y}\"\n  def m(x: Object, y: Integer) -> String = \"A2 #{x} #{y.class}\"\nend\nclass B\n  def initialize; end\n  def m(x: Int, y: Int) -> String = \"B #{x} #{y * 4611686018427387904}\"\nend\ndef w(v: A | B) -> String = v.m(1, 2)\nputs w(A.new)\nputs w(B.new)\n"] {
        err(src, "no overload of `m` on A matches (Int, Int)");
    }
    // An `Integer` parameter against an `Object` one: the literal is
    // converted for one member only, refused as a `Float` one is (#1433).
    err("class A\n  def initialize; end\n  def m(x: Integer) -> String = \"A #{x.class}\"\n  def f(x: Float) -> String = \"A #{x.class}\"\nend\nclass B\n  def initialize; end\n  def m(x: Object) -> String = \"B #{x.class}\"\n  def f(x: Object) -> String = \"B #{x.class}\"\nend\ndef w(v: A | B) -> String = v.m(1)\nputs w(A.new)\nputs w(B.new)\n", "argument `x` of m(x: Integer) -> String expects Integer but found Int");
    // A member refused before its arguments checks no literal: the one
    // error, the passes ending (the review's q2, a debug panic).
    let errors = diagnostics("class A\n  def initialize; end\n  def m -> String = \"A\"\nend\nclass B\n  def initialize; end\n  def m(x: Integer) -> String = \"B #{x}\"\nend\ndef w(v: A | B) -> String = v.m(100000000000000000000000)\nputs w(B.new)\n");
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].contains("m() -> String takes 0 positional argument(s)"),
        "{errors:?}"
    );
    // A lazily checked body's literals, converted inside one member's
    // check, are its own (`lazy_literals`).
    ok("class H\n  def self.k -> Integer = 5\n  def self.f -> Float = 2\nend\nclass A\n  def initialize; end\n  def m(x: Int) -> String = \"A #{x + 1} #{H.k} #{H.f}\"\nend\nclass B\n  def initialize; end\n  def m(x: Int) -> String = \"B #{x}\"\nend\ndef c(v: A | B) -> String = v.m(1)\nputs c(A.new)\nputs c(B.new)\n");
}

#[test]
fn a_union_calls_members_convert_a_symbol_argument_alike() {
    // #1539, the maintainer's (b): the lowering converts a symbol argument
    // once, before a union call's class test, so the members' checks must
    // convert it alike. The issue's reproducer, the conversion found in a
    // block's call checked once per member of the outer union.
    err_at(
        "enum E = Json | Xml\nclass A\n  def initialize; end\n  def m(x: E, y: Int) -> String\n    case x\n    in E::Json then \"json\"\n    in E::Xml then \"xml\"\n    end\n  end\nend\nclass B < A\n  def initialize; end\nend\nextension B\n  def m(x: Object, y: Object) -> String = \"B\" + x.inspect\nend\ndef pk(i: Int) -> Array[[A, Int]] | Array[[B, String]]\n  a: Array[[A, Int]] = [[A.new, 1]]\n  b: Array[[B, String]] = [[B.new, \"s\"]]\n  i == 0 ? a : b\nend\npk(1).each { |t| puts t[0].m(:json, t[1]) }\n",
        "this symbol is `E::Json` where `Array[[A, Int]] | Array[[B, String]]` is Array[[A, Int]] and a `Symbol` where it is Array[[B, String]]",
        22,
    );
    // A keyword argument.
    err_at("enum E = Json | Xml\nclass A\n  def initialize; end\n  def m(x: Int, as: E) -> String = as.inspect\nend\nclass B\n  def initialize; end\n  def m(x: Int, as: Object) -> String = as.inspect\nend\ndef pk(i: Int) -> A | B\n  i == 0 ? A.new : B.new\nend\nputs pk(1).m(1, as: :json)\n", "this symbol is `E::Json` where `A | B` is A and a `Symbol` where it is B", 13);
    // One generic method, converting at one type argument and not the
    // other (main gave `G[Symbol]#m` an `E::Json`).
    err_at("enum E = Json | Xml\nclass G[T]\n  def initialize; end\n  def m(x: T) -> String = x.inspect\nend\ndef pk(i: Int) -> G[E] | G[Symbol]\n  i == 0 ? G[E].new : G[Symbol].new\nend\nputs pk(1).m(:json)\n", "this symbol is `E::Json` where `G[E] | G[Symbol]` is G[E] and a `Symbol` where it is G[Symbol]", 9);
    // Members that convert alike: both to the variant, neither.
    ok("enum E = Json | Xml\nclass A\n  def initialize; end\n  def m(x: E, y: Int) -> String\n    case x\n    in E::Json then \"json\"\n    in E::Xml then \"xml\"\n    end\n  end\nend\nclass B < A\n  def initialize; end\nend\nextension B\n  def m(x: E, y: Object) -> String = \"B\" + x.inspect\nend\ndef pk(i: Int) -> Array[[A, Int]] | Array[[B, String]]\n  a: Array[[A, Int]] = [[A.new, 1]]\n  b: Array[[B, String]] = [[B.new, \"s\"]]\n  i == 0 ? a : b\nend\npk(1).each { |t| puts t[0].m(:json, t[1]) }\npk(0).each { |t| puts t[0].m(:json, t[1]) }\n");
    // A constant's initializer checked first inside one member's check
    // converts for good: its conversion is its own, not the call's
    // (`lazy_symbols`, as `lazy_literals`, #1433).
    ok("enum E = Json | Xml\nclass A\n  def initialize; end\n  def m(s: String) -> String = \"A \" + s\nend\nclass B\n  def initialize; end\n  def m(s: Object) -> String = \"B \" + s.to_s\nend\ndef pk(i: Int) -> A | B\n  i == 0 ? A.new : B.new\nend\ndef pick(e: E) -> String = e.inspect\nR0 = pk(0).m(FMT)\nR1 = pk(1).m(FMT)\nFMT = pick(:json)\nputs R0\nputs R1\n");
    // A union of procedures whose parameter types differ is called member
    // by member, as methods are: refused alike.
    err_at("enum AE = Json | Xml\nenum BE = Json | Yaml\ndef pk(i: Int) -> ((AE) -> String) | ((Symbol) -> String)\n  a: (AE) -> String = ->(x: AE) { \"A \" + x.inspect }\n  b: (Symbol) -> String = ->(x: Symbol) { \"B \" + x.inspect }\n  i == 0 ? a : b\nend\nputs pk(0).call(:json)\n", "this symbol is `AE::Json` where `(AE) -> String | (Symbol) -> String` is (AE) -> String and a `Symbol` where it is (Symbol) -> String", 8);
    // A member whose check fails (another argument's type) may stop before
    // the literal: only the members checked without an error are compared,
    // and the call's one error is the real one (#1598's review: g1, v2,
    // and f1, where the integer literal's re-check fails `Float`).
    for (src, errors) in [("enum AE = Json | Xml\nenum BE = Json | Yaml\nclass A\n  def initialize; end\n  def f(x: Int, e: AE) -> String = \"A \" + e.inspect\nend\nclass B\n  def initialize; end\n  def f(x: String, e: AE) -> String = \"B \" + e.inspect\nend\ndef pk(i: Int) -> A | B = i == 0 ? A.new : B.new\nputs pk(1).f(1, :json)\n", 1), ("enum AE = Json | Xml\nclass A\n  def initialize; end\n  def f(x: String, e: AE) -> String = \"A \" + e.inspect\nend\nclass B\n  def initialize; end\n  def f(x: Int, e: AE) -> String = \"B \" + e.inspect\nend\ndef pk(i: Int) -> A | B = i == 0 ? A.new : B.new\nputs pk(1).f(1, :json)\n", 1), ("enum AE = Json | Xml\nenum BE = Json | Yaml\nclass A\n  def initialize; end\n  def f(x: Int | Float, e: AE) -> String = \"A \" + x.inspect + \" \" + e.inspect\nend\nclass B\n  def initialize; end\n  def f(x: Float, e: AE) -> String = \"B \" + x.inspect + \" \" + e.inspect\nend\ndef pk(i: Int) -> A | B = i == 0 ? A.new : B.new\nputs pk(0).f(1, :json)\nputs pk(1).f(1, :json)\n", 2)] {
        let errs = diagnostics(src);
        assert_eq!(errs.len(), errors, "{errs:?}");
        assert!(errs.iter().all(|e| e.contains("expects") && !e.contains("this symbol")), "{errs:?}");
    }
}

/// #1087: a `when` value (or an `in` value or range pattern) whose test is
/// never true is an error, decided by `World::may_equal`, which follows
/// the built-in `==` (`Value::eq`): numbers are one class, a tuple is an
/// array, empty collections are equal whatever their elements, a range
/// by its bounds, a `data` class by its fields, class values by their
/// classes. A class with its own `==` or `===`, a class pattern, `Object`
/// and a type parameter are never refused. The written `==`/`!=` and the
/// built-in searches warn by the same function.
#[test]
fn a_test_never_true_is_refused() {
    let when = |subject: &str, pattern: &str| {
        format!(
            "def f(x: {subject}) -> Int\n  case x\n  when {pattern} then 1\n  else 0\n  end\nend\n"
        )
    };
    let pre = "enum Color = Red | Green\ndata P = (x: Int)\ndata Q = (x: Int)\ndata G[T] = (x: T)\nclass Name\n  override def ==(other: Object) -> Bool = false\n  override def hash -> Int = 0\nend\n";
    // The reproducer: a condition written as a pattern.
    err(
        &when("Int", "x == 1"),
        "this `when` compares `Bool` with the subject, an `Int`: they are never equal, so it is never taken; for conditions write `case` without a subject (`case` / `when x == 1`), or compare the subject (`when 1`)",
    );
    for (subject, pattern, expected) in [
        ("Int", "\"a\"", "this `when` compares `String` with the subject, an `Int`: they are never equal, so it is never taken"),
        ("String", ":a", "this `when` compares `Symbol` with the subject, a `String`: they are never equal"),
        ("Bytes", "\"a\"", "this `when` compares `String` with the subject, a `Bytes`"),
        ("[Int, String]", "[1, 2]", "this `when` compares `Array[Int]` with the subject, a `[Int, String]`"),
        ("P", "Q.new(1)", "this `when` compares `Q` with the subject, a `P`"),
        ("Bool", "nil", "this `when` compares `Nil` with the subject, a `Bool`"),
        ("Array[Int]", "Set.new([1])", "this `when` compares `Set[Int]` with the subject"),
        ("Int", "1.seconds", "this `when` compares `Duration` with the subject, an `Int`"),
        ("String", "1..5", "this `when` tests whether a `Range[Int]` covers the subject, a `String`: its bounds never equal or compare with one, so it is never taken"),
        // (A range pattern tests coverage, not `==`: `(1..2) === (1.0..2.0)` is
        // false.)
        ("Range[Float]", "1..2", "this `when` tests whether a `Range[Int]` covers the subject, a `Range[Float]`"),
        ("Int", "/a/", "this `when` matches a `Regexp` against the subject, an `Int`: a `Regexp` matches only a `String` or `Bytes`, so it is never taken"),
        ("Color", ":red", "this `when` compares `Symbol` with the subject, a `Color`: they are never equal, so it is never taken: write `Color::Red`"),
    ] {
        err(&format!("{pre}{}", when(subject, pattern)), expected);
    }
    // Accepted: the test can be true at run time.
    for (subject, pattern) in [
        ("Float", "1"),
        ("Int", "2.0"),
        ("Array[Int]", "[1, 2]"),
        ("[Int, Int]", "[1.0, 2.0]"),
        ("Array[String]", "[]"),
        ("Color", "Color::Red"),
        ("G[Float]", "G.new(1)"),
        ("Float", "1..2"),
        ("Int?", "nil"),
        ("Int", "Name.new"),
        ("Object", "\"a\""),
        ("Int | String", "\"a\""),
        ("String?", "/a/"),
        ("Int", "Int"),
        ("Type[Array[String]]", "Array[Int]"),
    ] {
        ok(&format!("{pre}{}", when(subject, pattern)));
    }
    // A union pattern is judged member by member (#1414): a range member
    // covers, a regexp member matches, any other equals; never taken only
    // if no member may take it. (Through `in`, a value pattern is a
    // literal and a pin compares by `==`: no union reaches this.)
    let value = |subject: &str, ty: &str| {
        format!(
            "module Mo\nend\ndef f(x: {subject}, r: {ty}) -> Int\n  case x\n  when r then 1\n  else 0\n  end\nend\n"
        )
    };
    for (subject, ty) in [
        ("Int", "Range[Int]?"),
        ("Int", "Range[Int] | String"),
        ("String", "Regexp?"),
        ("Int", "(Range[Int] | Regexp)?"),
        ("Int", "Range[Int] | Mo"),
    ] {
        ok(&value(subject, ty));
    }
    for (subject, ty, expected) in [
        ("String", "Range[Int]?", "this `when` tests `Range[Int]?` against the subject, a `String`: no member of it ever equals, covers or matches one or is its class, so it is never taken"),
        ("String", "Range[Int] | Symbol", "this `when` tests `Range[Int] | Symbol` against the subject, a `String`: no member of it ever equals, covers or matches one"),
        ("Int", "Regexp | Symbol", "this `when` tests `Regexp | Symbol` against the subject, an `Int`: no member of it ever equals, covers or matches one"),
        ("String", "Range[Int]", "this `when` tests whether a `Range[Int]` covers the subject, a `String`: its bounds never equal or compare with one, so it is never taken"),
        ("String", "Int | Symbol", "this `when` compares `Int | Symbol` with the subject, a `String`: they are never equal, so it is never taken"),
    ] {
        err(&value(subject, ty), expected);
    }
    // A union of class values (and `nil`) tests by class, member by
    // member (#1469): the arm holds what some member takes, what is left
    // loses nothing (a class value may be a subclass's), and it is never
    // taken only if no member's class may hold the subject. A mixed union
    // stays a value test, its class members answering by class; a generic
    // member tests by class alone, as `Type[Box[Int]]` does.
    let animals = "class Animal\n  def initialize; end\nend\nclass Dog < Animal\n  def bark -> String = \"woof\"\nend\nclass Box[T]\n  def initialize(@v: T); end\n  def v -> T = @v\nend\n";
    let case_k = |subject: &str, k: &str, arm: &str, then: &str| {
        format!(
            "{animals}def f(x: {subject}, k: {k}) -> Object\n  case x\n  when k then {arm}\n{then}  else 2\n  end\nend\n"
        )
    };
    for (subject, k, arm, then) in [
        ("Animal | Int", "Type[Dog] | Type[Int]", "1", ""),
        ("Animal", "Type[Animal]?", "1", ""),
        (
            "Animal | Int | String",
            "Type[Dog] | Type[Int]",
            "x.to_s",
            "",
        ),
        (
            "Animal | Int",
            "Type[Dog] | Type[Int]",
            "1",
            "  when Animal then 3\n",
        ),
        ("Int", "Type[Dog] | Int", "1", ""),
        ("Object", "Type[Box[Int]] | Type[Int]", "1", ""),
        ("Object", "Type[Box[Int]] | Int", "1", ""),
    ] {
        ok(&case_k(subject, k, arm, then));
    }
    // The arm is `Dog | Int`: `Dog`'s own method is refused on it.
    err(
        &case_k(
            "Animal | Int | String",
            "Type[Dog] | Type[Int]",
            "x.bark",
            "",
        ),
        "undefined method `bark` for Int",
    );
    // No narrowing to a generic member's arguments.
    err(
        &case_k("Object", "Type[Box[Int]] | Type[Int]", "x.v + 1", ""),
        "undefined method `v` for Object",
    );
    err(
        &case_k("String", "Type[Dog] | Type[Int]", "1", ""),
        "this `when` tests `Type[Dog] | Type[Int]` against the subject, a `String`: no member of it ever equals, covers or matches one or is its class, so it is never taken",
    );
    ok("def f[T](x: T) -> Int\n  case x\n  when \"a\" then 1\n  else 0\n  end\nend\n");
    // What the arms before left: after `when String`, an `Int | String`
    // subject is an `Int`.
    err(
        "def f(x: Int | String) -> Int\n  case x\n  when String then 1\n  when \"a\" then 2\n  else 0\n  end\nend\n",
        "this `when` compares `String` with the subject, an `Int`",
    );
    // `case/in` value and range patterns.
    err(
        "def f(x: Int) -> Int\n  case x\n  in \"a\" then 1\n  else 0\n  end\nend\n",
        "this `in` compares `String` with the subject, an `Int`: they are never equal, so it is never taken",
    );
    err(
        "def f(x: Int) -> Int\n  case x\n  in \"a\"..\"b\" then 1\n  else 0\n  end\nend\n",
        "this `in` tests whether a `Range[String]` covers the subject, an `Int`",
    );
    ok("def f(x: Int) -> Int\n  case x\n  in 1.0..2.0 then 1\n  else 0\n  end\nend\n");
    // The written `==`/`!=` and the searches: warnings.
    warns(
        "def w(x: Int) -> Bool = x == \"a\"\nw(1)",
        "`==` compares `Int` with `String`: they are never equal",
    );
    warns(
        "def w(x: Int) -> Bool = x != \"a\"\nw(1)",
        "`!=` compares `Int` with `String`: they are never equal, so it is always true",
    );
    warns("def w(xs: Array[Int]) -> Bool = xs.include?(\"a\")\nw([1])", "`include?` compares `String` with the elements, of type `Int`: they are never equal, so it finds none");
    // A class some subclass may be may be equal to anything (#1410,
    // decided (a)): a subclass may define `==`, on either side. No
    // warning for `==`, `include?` or a tuple of them, and a `when` of one
    // is taken; two classes that can have no subclass (a `data` type, an
    // enum or its variant, a built-in value) are still never equal.
    let open = "class Base\n  def initialize; end\nend\nclass Sub < Base\n  override def ==(o: Object) -> Bool = true\n  override def hash -> Int = 1\nend\nclass Other\n  def initialize; end\nend\n";
    for body in [
        "def eq(a: Base, b: Other) -> Bool = a == b",
        "def inc(a: Array[Base], b: Other) -> Bool = a.include?(b)",
        "def tu(a: Base, b: Other) -> Bool = [a, 1] == [b, 1]",
        "def w(a: Base, b: Other) -> Int\n  case b\n  when a then 1\n  else 0\n  end\nend",
        "data P = (x: Int)\ndef dp(p: P, b: Other) -> Bool = p == b",
        "enum E = A | B\ndef de(e: E, b: Other) -> Bool = e == b",
    ] {
        let src = format!("{open}{body}\n");
        ok(&src);
        let ds = warnings(&src);
        assert!(
            !ds.iter().any(|d| d.contains("never equal")),
            "{body}: {ds:?}"
        );
    }
    let closed = "data P = (x: Int)\ndata Q = (x: Int)\nenum E = A | B\nenum F = X | Y\n";
    warns(
        &format!("{closed}def f(p: P, q: Q) -> Bool = p == q\n"),
        "`==` compares `P` with `Q`: they are never equal",
    );
    warns(
        &format!("{closed}def f(e: E, g: F) -> Bool = e == g\n"),
        "`==` compares `E` with `F`: they are never equal",
    );
    warns(
        &format!("{closed}def f(a: E::A, g: F) -> Bool = a == g\n"),
        "they are never equal",
    );
    err(
        &format!("{closed}def k(p: P, q: Q) -> Int\n  case q\n  when p then 1\n  else 0\n  end\nend\n"),
        "this `when` compares `P` with the subject, a `Q`: they are never equal, so it is never taken",
    );
    // An array literal of an enum's values, typed by its variants, keeps
    // the fix (#915).
    for list in ["[Color::Red]", "[Color::Red, Color::Green]"] {
        warns(
            &format!("{pre}p {list}.include?(:red)"),
            "`include?` compares the symbol `:red` with enum values, which never equal it: write `Color::Red`",
        );
    }
    no_warnings("def w(x: Int) -> Bool = x == 1.0\nw(1)");
    // Class values, in each of their forms (`ClassObject`, `TypeOf`, an
    // instance of `Type` or `Meta::ClassDef`): equal as one class, so
    // they may be unless both name definite, unrelated classes. Run-time
    // results beside each (probed).
    let cls = "class Animal\nend\nclass Dog < Animal\nend\nclass Post\nend\nclass Comment\nend\n";
    for (src, never) in [
        // `K.same?(K)` is true.
        (
            "class K\n  static def self.same?(other: Type[Object]) -> Bool = self == other\nend\n",
            None,
        ),
        (
            "class K\n  static def self.k? -> Bool = self == K\nend\n",
            None,
        ),
        (
            "class K\n  static def self.p?[U](t: Type[U]) -> Bool = self == t\nend\n",
            None,
        ),
        // A `static` statement's `self` is `K` or a subclass: never `Int`.
        (
            "class K\n  static def self.i? -> Bool = self == Int\nend\n",
            Some("`==` compares `Meta::ClassDef[K]` with `Type[Int]`: they are never equal"),
        ),
        (
            "def a(x: Type[Animal], y: Type[Dog]) -> Bool = x == y\n",
            None,
        ),
        (
            "def c(x: Type[Object], y: Type[Int]) -> Bool = x == y\n",
            None,
        ),
        (
            "def e[T](x: Type[T], y: Type[Int]) -> Bool = x == y\n",
            None,
        ),
        (
            "def f(x: Type[Array[Int]], y: Type[Array[String]]) -> Bool = x == y\n",
            None,
        ),
        ("def h(x: Type[Object], o: Object) -> Bool = x == o\n", None),
        (
            "def b(x: Type[Post], y: Type[Comment]) -> Bool = x == y\n",
            Some("`==` compares `Type[Post]` with `Type[Comment]`: they are never equal"),
        ),
        (
            "def g(x: Type[Int], y: Type[Float]) -> Bool = x == y\n",
            Some("`==` compares `Type[Int]` with `Type[Float]`"),
        ),
        (
            "def d(x: Type[Object], n: Int) -> Bool = x == n\n",
            Some("`==` compares `Type[Object]` with `Int`"),
        ),
        (
            "def k(x: Type[Animal], t: [Int]) -> Bool = x == t\n",
            Some("`==` compares `Type[Animal]` with `[Int]`"),
        ),
    ] {
        let src = format!("{cls}{src}");
        match never {
            None => no_warnings(&src),
            Some(w) => warns(&src, w),
        }
    }
}

/// A value pattern of `case/in` narrows and is judged as before the
/// `===` test moved into one function with `when` and pins (#1612): a
/// literal narrows the subject to its class (a number to every number
/// class), a range to its bounds' class, and one never equal to the
/// subject is refused with the same text.
#[test]
fn a_value_pattern_narrows_as_before() {
    let arm = |sig: &str, pat: &str, body: &str, other: &str| {
        format!("def f(x: {sig}\n  case x\n  in {pat} then {body}\n  else {other}\n  end\nend\n")
    };
    ok(&arm("Int | String) -> Int", "1", "x + 1", "0"));
    ok(&arm("Float | String) -> Float", "1", "x + 0.5", "0.0"));
    ok(&arm("Int | String) -> Int", "1..3", "x + 1", "0"));
    ok(&arm("Int | String) -> Int", "\"a\"", "x.size", "0"));
    err(
        &arm("Int | String) -> Int", "1", "x.size", "0"),
        "undefined method `size` for Int",
    );
    let errors = diagnostics(&arm("Int) -> Int", "\"a\"", "1", "0"));
    assert_eq!(
        errors,
        ["this `in` compares `String` with the subject, an `Int`: they are never equal, so it is never taken"],
    );
    let errors = diagnostics(&arm("Int) -> Int", ":s", "1", "0"));
    assert_eq!(
        errors,
        ["this `in` compares `Symbol` with the subject, an `Int`: they are never equal, so it is never taken"],
    );
}

/// A pin `^x` tests `x === v`, as a value pattern and a `when` item do
/// (#1612, decided (a)), and the three narrow by one rule
/// (`case_eq_item`, decided (1)): by `==` only where what `==` finds
/// equal is decided (a closed class with the built-in `==`); a class
/// value by its class; a regexp to a `String` or `Bytes`; anything else
/// not at all.
#[test]
fn a_pin_tests_case_eq_and_narrows_as_when_does() {
    let pin = |sig: &str, pre: &str, pat: &str, body: &str, other: &str| {
        format!("def f(x: {sig}\n  {pre}\n  case x\n  in {pat} then {body}\n  else {other}\n  end\nend\n")
    };
    let when = |sig: &str, pre: &str, pat: &str, body: &str, other: &str| {
        format!(
            "def f(x: {sig}\n  {pre}\n  case x\n  when {} then {body}\n  else {other}\n  end\nend\n",
            pat.trim_start_matches('^')
        )
    };
    // A literal's class narrows, for a pin and a `when` item alike.
    for arm in [pin, when] {
        ok(&arm("Int | String) -> Int", "y = 1", "^y", "x + 1", "0"));
        err(
            &arm("Int | String) -> Int", "y = 1", "^y", "x.size", "0"),
            "undefined method `size` for Int",
        );
        ok(&arm(
            "Float | String) -> Float",
            "y = 1",
            "^y",
            "x + 0.5",
            "0.0",
        ));
        ok(&arm("Int | String) -> Int", "y = /a/", "^y", "x.size", "0"));
        err(
            &arm("Int | String) -> Int", "y = 1..3", "^y", "x + 1", "0"),
            "expects String but found Int",
        );
    }
    ok(&when("Int | String) -> Int", "", "1", "x + 1", "0"));
    // A class some subclass may be narrows nothing (#1410: a subclass's
    // `==` may take an `Other`).
    let open = "class Base\n  def initialize; end\nend\nclass Other\n  def initialize; end\n  def o -> Int = 1\nend\n";
    for arm in [pin, when] {
        let src = format!(
            "{open}{}",
            arm("Base | Other, b: Base) -> Int", "", "^b", "x.o", "0")
        );
        err(&src, "undefined method `o` for Base");
    }
    ok(&format!(
        "{open}{}",
        when("Base | Other, b: Base) -> Int", "", "b", "1", "0")
    ));
    // A class value tests the class and narrows by it.
    let pets = "class Pet\nend\nclass Dog < Pet\n  def bark -> Int = 1\nend\n";
    ok(&format!(
        "{pets}{}",
        pin("Pet, k: Type[Dog]) -> Int", "", "^k", "x.bark", "0")
    ));
    // A procedure is called with the subject.
    ok(&pin(
        "Int) -> Int",
        "t = ->(v: Int) { v > 0 }",
        "^t",
        "1",
        "0",
    ));
    err(
        &pin(
            "Int) -> Int",
            "t = ->(v: Int, w: Int) { v > w }",
            "^t",
            "1",
            "0",
        ),
        "`in` calls the procedure with the subject alone",
    );
    // A generic class narrows by its class alone: the built-in `==`
    // compares elements, entries and fields by value (`[1] == [1.0]`), so
    // the arm keeps the subject's arguments, not the pattern's (#1612's
    // review: `x << 2` ran on a `Float`).
    let boxd = "data Box[T] = (v: T)\n";
    for (sig, pre, use_) in [
        (
            "Array[Float] | String) -> Int",
            "a: Array[Int] = [1]",
            "x[0] << 2",
        ),
        (
            "Hash[String, Float] | String) -> Int",
            "a: Hash[String, Int] = {\"k\" => 1}",
            "x[\"k\"].not_nil! << 2",
        ),
        (
            "Box[Float] | String) -> Int",
            "a = Box.new(v: 1)",
            "x.v << 2",
        ),
        (
            "[Int, Int] | String) -> Int",
            "a: Array[Float] = [1.0, 2.0]",
            "x[0].nan? ? 1 : 0",
        ),
    ] {
        for arm in [pin, when] {
            let src = format!("{boxd}{}", arm(sig, pre, "^a", use_, "0"));
            let errors = diagnostics(&src);
            assert_eq!(errors.len(), 1, "{src}: {errors:?}");
            assert!(errors[0].contains("undefined method"), "{src}: {errors:?}");
        }
    }
    ok(&pin(
        "Array[Float] | String) -> Float",
        "a: Array[Int] = [1]",
        "^a",
        "x[0] + 0.5",
        "0.0",
    ));
    // A pin never true is refused, as a value pattern is.
    let errors = diagnostics(&pin("Int) -> Int", "y = \"a\"", "^y", "1", "0"));
    assert_eq!(
        errors,
        ["this `in` compares `String` with the subject, an `Int`: they are never equal, so it is never taken"],
    );
}

/// #915: a symbol literal searched for in a collection of an enum by the
/// built-in searches that take an `Object` and compare by `==` is never
/// found: the warning `==` gets, naming the variant. A `Hash`'s
/// `value?`, `has_value?` and `key` search its values, a `Hash` builder
/// its keys. Not `-` and `difference` (a collection argument), not a
/// method a program defines, nor a collection of `Symbol`, nor a name
/// no variant has. (A `Range` of an enum needs a `Comparable` enum; its
/// `include?` is covered by the same table.)
#[test]
fn a_symbol_searched_for_in_an_enum_collection_warns() {
    let pre = "enum Format = Json | Text\nfs: Array[Format] = [Format::Json]\nst: Set[Format] = Set.new(fs)\nh: Hash[Symbol, Format] = {a: Format::Json}\nclass Coll\n  include Enumerable[Format]\n  def each(&: (Format) -> Void) -> Void\n    yield Format::Json\n  end\nend\n";
    for (call, method) in [
        ("fs.include?(:json)", "include?"),
        ("fs.index(:json)", "index"),
        ("fs.rindex(:json)", "rindex"),
        ("fs.count(:json)", "count"),
        ("fs.delete(:json)", "delete"),
        ("fs.member?(:json)", "member?"),
        ("fs.find_index(:json)", "find_index"),
        ("st.include?(:json)", "include?"),
        ("st.member?(:json)", "member?"),
        ("st.delete(:json)", "delete"),
        ("h.value?(:json)", "value?"),
        ("h.has_value?(:json)", "has_value?"),
        ("h.key(:json)", "key"),
        ("Coll.new.include?(:json)", "include?"),
        (
            "Array.build { |b: Array::Builder[Format]| p b.include?(:json) }",
            "include?",
        ),
    ] {
        warns(
            &format!("{pre}p {call}"),
            &format!("`{method}` compares the symbol `:json` with enum values, which never equal it: write `Format::Json`"),
        );
    }
    // A symbol no variant names: never equal either, by the general text
    // since #1087 (`World::may_equal`).
    warns(
        &format!("{pre}p fs.include?(:jsno)"),
        "`include?` compares `Symbol` with the elements, of type `Format`: they are never equal, so it finds none",
    );
    for call in [
        "p fs.include?(Format::Json)",
        "p fs - [:json]",
        "p fs.difference([:json])",
        "syms = [:json]\np syms.include?(:json)",
        "class Bag\n  def include?(value: Object) -> Bool = true\nend\np Bag.new.include?(:json)",
    ] {
        no_warnings(&format!("{pre}{call}"));
    }
}

#[test]
fn methods_and_calls() {
    err(
        "def f(a: Int)\nend\nf(1, 2)",
        "takes 1 positional argument(s)",
    );
    err(
        "def f(*, k: Int)\nend\nf(1)",
        "takes 0 positional argument(s)",
    );
    ok("def f(a: Int, *, k: Int = 1, v: Bool = false) -> Int = a + k\nputs f(1) + f(2, k: 3) + f(a: 4, v: true)");
    err("def f(a: Int)\nend\nf(b: 1)", "has no parameter `b`");
    // Return types are declared, not inferred: without one, a method is
    // `-> Void` (it returns nil), and one defined with `=` must have it.
    ok("def f\n  f\nend");
    err(
        "def g\n  5\nend\nx: Int = g",
        "cannot assign Nil to `x` of type Int",
    );
    err(
        "def h\n  return 5 if true\n  nil\nend",
        "`return` gives a Int but the method is `-> Void`, which returns nil",
    );
    ok("def h\n  return if true\n  return nil\nend");
    // An override returns what the overridden method does.
    err("abstract class Shape\n  abstract def area -> Float\nend\nclass Ci < Shape\n  def area\n    2.0\n  end\nend", "`area` returns Void but `Shape#area`, which it overrides, returns Float (a `-> Void` method, as one without a return type, returns nil)");
    err(
        "class Foo\n  override def to_s\n    \"foo\"\n  end\nend",
        "`to_s` returns Void but `Object#to_s`, which it overrides, returns String",
    );
    err(
        "class K\n  include Comparable[K]\n  def <=>(o: K) -> String = \"x\"\nend",
        "`<=>` returns String but `Comparable#<=>`",
    );
    ok("class A\n  def make -> Object = 1\nend\nclass B < A\n  override def make -> Int = 2\nend");
    ok("def fact(n: Int) -> Int = n <= 1 ? 1 : n * fact(n - 1)\nputs fact(5)");
    err(
        "def f(x: Int) -> String\n  x\nend",
        "returns String but its body has type Int",
    );
    ok("def f(x: Int) -> Int\n  x * 2\nend\ny: Int = f(2)");
    err(
        "def f\n  yield\nend",
        "`yield` in a method without a block parameter",
    );
    ok("def twice(&block: (Int) -> Int) -> Int = yield(yield(1))\nputs twice { |x| x + 1 }");
    err(
        "[1].each { |a, b| }",
        "block takes 1 parameter(s) but 2 are declared",
    );
    ok("{ a: 1 }.each { |k, v| puts k.to_s + v.to_s }");
    ok("def apply(f: (Int) -> Int) -> Int = f.call(1)\nputs apply(->(x: Int) { x + 1 })");
    ok("xs = [3, 1, 2]\nputs xs.sort.first\nputs xs.max_by { |x| -x }\nputs xs.map(&:to_s).join(\",\")");
    err("[1, 2].max_by { |x| x }.foo", "undefined method `foo`");
    ok("def g[T](x: T) -> T = x\nputs g(1) + 1\nputs g(\"s\").size");
    ok("def h[T <: Comparable[T]](a: T, b: T) -> T = a > b ? a : b\nputs h(1, 2)");
    err("def h[T <: Comparable[T]](a: T, b: T) -> T = a > b ? a : b\nh(->(x: Int) { x }, ->(x: Int) { x })", "does not satisfy the bound");
    ok("x = [1, 2].first\nputs x + 1 if x");
    ok("puts [1, 2].first?.to_s");
    ok("class A\n  def f(x: Int) -> Int = x\n  def f(x: String) -> String = x\nend\nputs A.new.f(1) + 1\nputs A.new.f(\"s\").size");
}

/// #1430: a constant's initializer is checked once, on its first use,
/// and keeps what it reported even when the check that first reached it
/// is thrown away (a block's first check, an overload trial, nested ones):
/// a refusal reported through `ambiguous`, an error, a warning, and the
/// cycle error. One mechanism with a method body's (`keep_lazy_body`).
#[test]
fn a_constant_keeps_what_its_initializer_reported() {
    let h = "extension Array[T <: Int]\n  def tag -> Int = sum\nend\nextension Array[T <: String]\n  def tag -> Int = join.size\nend\ndef pick(b: Bool) -> Array[Int] | Array[String] = b ? [1, 2] : [\"ab\", \"c\"]\n";
    let refused = "cannot tell at run time which `tag` to call";
    for first in [
        // A block's first check.
        "A = [1].map { |v| R }\n",
        // Nested blocks.
        "A = [1].map { |v| [2].map { |w| R } }\n",
        // An overload trial.
        "def ov(f: () -> String) -> Int = 1\ndef ov(f: () -> Int) -> Int = 2\nA = ov(-> { R.to_s })\n",
        // A block checked once per type.
        "def f(v: Int | String) -> Int = v.then { |x| R }\n",
    ] {
        err(&format!("{h}{first}R = pick(false).tag\np R\n"), refused);
    }
    // Through another constant.
    err(
        &format!("{h}A = [1].map {{ |v| R }}\nR = S\nS = pick(false).tag\np R\n"),
        refused,
    );
    // A plain error is the real one, not only "cannot infer".
    err(
        "def ti(a: Int) -> Int = a\nA = [1].map { |v| R }\nR = ti(\"a\")\np R + 1\n",
        "expects Int but found String",
    );
    // The cycle error.
    err(
        "A = [1].map { |v| R }\nR = S + 1\nS = R + 1\np R\n",
        "refers to itself",
    );
    // A warning too.
    warns(
        "A = [1].map { |v| R }\nR = 1 == \"a\"\np R\n",
        "they are never equal",
    );
    // A union call the run time can choose: accepted.
    ok("class Cat\n  def initialize; end\n  def tag -> Int = 1\nend\nclass Dog\n  def initialize; end\n  def tag -> Int = 2\nend\ndef pet(b: Bool) -> Cat | Dog = b ? Cat.new : Dog.new\nA = [1].map { |v| R }\nR = pet(false).tag + pet(true).tag\np A, R\n");
}

/// #1463: a constant whose type could not be inferred is refused at its
/// definition, and its uses read no variable of the constant's own
/// inference table (main panicked), however it is first reached.
#[test]
fn a_constant_whose_type_could_not_be_inferred_is_refused_without_a_panic() {
    let res = "enum Res[T, E]\n  variant Ok(value: T)\n  variant Err(error: E)\nend\ndef take(r: Res[Int, String]) -> Int = 0\n";
    for (decl, use_) in [
        ("E = []\n", "x: Array[Int] = E\n"),
        ("OKC = Res::Ok.new(1)\n", "take(OKC)\n"),
    ] {
        let name = &decl[..decl.find(' ').unwrap()];
        let refused = format!("cannot infer the type of constant `{name}`");
        for first in [
            // Directly.
            use_.to_string(),
            // A block's first check.
            format!("A = [1].map {{ |v| {} }}\n", use_.trim_end()),
            // An overload trial.
            format!("def ov(f: () -> String) -> Int = 1\ndef ov(f: () -> Int) -> Int = 2\nB = ov(-> {{ {}; 1 }})\n", use_.trim_end()),
            // Another constant.
            format!("C = {name}\n"),
        ] {
            err(&format!("{res}{decl}{first}"), &refused);
        }
    }
}

/// #1430: every memoized check of a body keeps what it reported through
/// one mechanism: a function that marks a method or a constant checked
/// (`checked = true`, a constant's `ty`) calls `keep_lazy_body`. A new
/// memoizing site fails here.
#[test]
fn every_lazily_checked_body_keeps_its_reports() {
    let src =
        std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/src/check.rs")).unwrap();
    let mut f = String::new();
    let mut memo: std::collections::BTreeSet<String> = Default::default();
    for line in src.lines() {
        let t = line.trim_start();
        if line.starts_with("    fn ")
            || line.starts_with("    pub fn ")
            || line.starts_with("    pub(crate) fn ")
        {
            f = t
                .split("fn ")
                .nth(1)
                .unwrap_or("")
                .split(['(', '<'])
                .next()
                .unwrap_or("")
                .to_string();
        }
        if t.contains(".checked = true") || (t.contains("consts[") && t.contains("].ty = Some(")) {
            memo.insert(f.clone());
        }
    }
    let memo: Vec<&str> = memo.iter().map(|s| s.as_str()).collect();
    assert_eq!(memo, ["const_type", "ensure_method_checked"]);
    for name in memo {
        let at = src.find(&format!("fn {name}(")).unwrap();
        let body = &src[at..at + src[at..].find("\n    fn ").unwrap()];
        assert!(
            body.contains("self.keep_lazy_body("),
            "{name} keeps its body's reports"
        );
    }
}

#[test]
fn extensions() {
    err(
        "module M\n  extension Int\n    def double -> Int = self * 2\n  end\nend\n1.double",
        "undefined method `double`",
    );
    ok("module M\n  extension Int\n    def double -> Int = self * 2\n  end\nend\nusing M\nputs 1.double");
    ok("module Describable\n  abstract def describe -> String\nend\nmodule M\n  extension Int\n    include Describable\n    def describe -> String = \"int\"\n  end\nend\nusing M\ndef show(d: Describable) -> Void\n  puts d.describe\nend\nshow(1)");
    err(
        "module Describable\n  abstract def describe -> String\nend\ndef show(d: Describable) -> Void\n  puts d.describe\nend\nshow(1)",
        "expects Describable but found Int",
    );
    err("using Nope", "unknown constant `Nope`");
}

/// A call checked only to see what it resolves to (`probe_call`, #1674:
/// an interpolation's `to_s`, `&:name`, a `!` of a block checked per type)
/// leaves nothing under its own nodes, and a member's entry of a table is
/// recorded once: in blocks checked once per type, with extensions' `to_s`
/// and `!` that the probed calls resolve to.
#[test]
fn a_probed_call_leaves_no_trace_in_the_tables() {
    let src = "class Foo\n  def initialize; end\nend\nclass Bar\n  def initialize; end\nend\nmodule S\n  extension Foo\n    def to_s -> String = \"F\"\n    def ! -> Bool = true\n  end\nend\nusing S\ndef show(xs: Array[Foo | Bar]) -> String\n  r = \"\"\n  xs.each { |x| r = r + \"#{x}\" + (!x).to_s }\n  [Foo.new, 1].each { |y| r = r + \"#{y} #{!y}\" }\n  r + xs.map(&:to_s).join\nend\nputs show([Foo.new, Bar.new])\n";
    let prelude = parse(PRELUDE_SOURCE);
    let base = unit_base(0);
    let parsed = parse_with_bases(src, base, base);
    let (checked, diags) = check(&prelude.program, &parsed.program);
    let errors: Vec<_> = diags.iter().filter(|(_, d)| d.is_error()).collect();
    assert!(errors.is_empty(), "{errors:?}");
    let out = checked.expect("checked").output;
    // (`PROBE_ID` and the `OP_VALUE_ID` nodes of a probe's receiver and
    // arguments, in `load::SYNTH_UNIT`'s range.)
    let probe_nodes = |id: u32| {
        id == u32::MAX - 0x20000 || (u32::MAX - 0x10000 - 4..=u32::MAX - 0x10000).contains(&id)
    };
    assert!(!out.node_types.keys().any(|k| probe_nodes(*k)));
    assert!(!out.calls.keys().any(|k| probe_nodes(*k)));
    assert!(!out.union_calls.keys().any(|k| probe_nodes(*k)));
    assert!(!out.interp_to_s.keys().any(|k| probe_nodes(*k)));
    assert!(!out.not_dispatch.keys().any(|k| probe_nodes(*k)));
    assert!(!out.interp_to_s.is_empty() && !out.not_dispatch.is_empty());
    for entries in out.interp_to_s.values() {
        let mut classes: Vec<_> = entries.iter().map(|(c, _)| *c).collect();
        let n = classes.len();
        classes.sort();
        classes.dedup();
        assert_eq!(
            classes.len(),
            n,
            "an interpolation's class twice: {entries:?}"
        );
    }
    for entries in out.not_dispatch.values() {
        let n = entries.len();
        let mut seen: Vec<_> = entries.iter().map(|(t, _)| format!("{t:?}")).collect();
        seen.sort();
        seen.dedup();
        assert_eq!(seen.len(), n, "a `!` member twice: {entries:?}");
    }
}

#[test]
fn captured_self_in_task_blocks() {
    // `self` is captured like a variable: a mutable object cannot be.
    let counter = "class Counter\n  var @n: Int = 0\n  def bump -> Void\n    @n += 1\n    nil\n  end\n  def run -> Int\n    BODY\n    @n\n  end\nend";
    for (body, msg) in [
        (
            "Task.spawn { bump }.await",
            "calling `bump` uses `self`, which has the non-shareable type Counter",
        ),
        (
            "Task.spawn { @n }.await",
            "`self` (for its instance variables) has the non-shareable type Counter",
        ),
        (
            "Task.spawn { self }.await",
            "`self` has the non-shareable type Counter",
        ),
        (
            "Task.scope { |s| s.spawn { bump } }",
            "calling `bump` uses `self`",
        ),
        ("Task.blocking { @n }", "non-shareable type Counter"),
    ] {
        err(&counter.replace("BODY", body), msg);
    }
    // Immutable objects, `Kernel` methods, top-level methods and a
    // receiver set inside the task are fine.
    ok("class P\n  include Shareable\n  @x: Int\n  def initialize(@x: Int); end\n  def twice -> Int = @x * 2\n  def run -> Int = Task.spawn { twice + @x + self.twice }.await\nend\nputs P.new(2).run");
    ok("class B\n  var @v: Int = 1\n  def run -> Int = Task.spawn { puts \"hi\"; 5 }.await\n  def html -> String\n    Task.spawn do\n      b = String::Builder.new\n      b.instance_exec { self << \"ok\" }\n      b.to_s\n    end.await\n  end\nend\nputs B.new.run");
    ok("def helper(x: Int) -> Int = x + 1\nputs Task.spawn { helper(1) }.await");
    // A method of a module the class includes takes `self`.
    err(
        &format!(
            "module Leaky\n  def leak -> Int = 1\nend\n{}",
            counter
                .replace("class Counter", "class Counter\n  include Leaky")
                .replace("BODY", "Task.spawn { leak }.await")
        ),
        "calling `leak` uses `self`",
    );
    // The same failure through two candidates is reported once.
    let errs = diagnostics(&counter.replace("BODY", "Task.scope { |s| s.spawn { bump } }"));
    assert_eq!(errs[0].matches("calling `bump`").count(), 1, "{errs:?}");
}

#[test]
fn enumerators_stay_in_their_task() {
    // An enumerator has a position, and its receiver may be mutable.
    let counter = "class Counter\n  include Enumerable[Int]\n  var @n: Int = 0\n  def each(&: (Int) -> Void) -> Void\n    @n += 1\n    yield @n\n  end\nend\n";
    err(
        &format!("{counter}e = Counter.new.to_enum\nt = Task.spawn {{ e.next }}"),
        "`e` has the non-shareable type Enumerator[Int]",
    );
    err(
        "c = Channel[Enumerator[Int]].new",
        "type argument Enumerator[Int] for `T` of `Channel` must be Shareable",
    );
    err("E = [1, 2].each", "constant `E` has the non-shareable type");
    ok("e = [1, 2].each\np e.next");
}

#[test]
fn shareable_is_promised_and_inherited() {
    let counter = "class Counter\n  var @n: Int = 0\nend\n";
    // A class is Shareable only when it (or an ancestor) includes
    // `Shareable`; then it and its subclasses must be, by their fields.
    err(
        "class Base\n  def name -> String = \"b\"\nend\ndef run(b: Base) -> Task[Base] = Task.spawn { b }",
        "`b` has the non-shareable type Base",
    );
    ok("class Base\n  include Shareable\n  @x: Int = 1\nend\ndef run(b: Base) -> Task[Base] = Task.spawn { b }");
    err(
        "class Base\n  include Shareable\nend\nclass Mut < Base\n  var @n: Int = 0\nend",
        "`Mut` must be Shareable, since `Base` includes `Shareable`, but its field `@n` is `var`",
    );
    err(
        &format!("{counter}class Holder\n  include Shareable\n  @c: Counter\n  def initialize(@c: Counter); end\nend"),
        "its field `@c` has the non-shareable type Counter",
    );
    // Exceptions cross tasks: `Exception` includes `Shareable`.
    err(
        "class Oops < RuntimeError\n  var @count: Int = 0\nend",
        "`Oops` must be Shareable, since `Exception` includes `Shareable`",
    );
    ok("class Oops < RuntimeError\n  @code: Int = 1\nend");
    // Built-in value classes have no subclasses.
    err(
        "class MyRange < Range[Int]\n  var @n: Int = 0\nend",
        "cannot inherit from the built-in class `Range`",
    );
    // Nor has a class with a native `self.new` of its own (#1417, #1620,
    // decided (1)): its `new` makes its own object, never a subclass's.
    // Once, at the superclass; a class refused before stays refused once.
    for src in [
        "class MyR < Random\nend",
        "class RB < Random\n  override def rand(max: Float) -> Float = 1000.0\nend\nr = RB.new\np r.rand(1.5)",
    ] {
        let errors = diagnostics(src);
        assert_eq!(errors.len(), 1, "{src}: {errors:?}");
        assert!(errors[0].contains("cannot inherit from the built-in class `Random`"), "{errors:?}");
    }
    // (std's such classes, which a `require` brings: diagnostics.rs.)
    // (A subclass of `IO`, which has no `self.new`, is declared as before.)
    ok("class MyIO < IO\nend");
    let errors = diagnostics("class MyRe < Regexp\nend");
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].contains("cannot inherit from the built-in class `Regexp`"),
        "{errors:?}"
    );
    // Each kind that cannot be inherited from says so by name.
    err(
        "module N\n  data P = (x: Int)\nend\nclass C < N::P\nend",
        "cannot inherit from data type `N::P`: a data type cannot be subclassed (include a module to share behaviour)",
    );
    err(
        "enum E = A | B(x: Int)\nclass C < E\nend",
        "cannot inherit from enum `E`: its variants are the ones it declares",
    );
    err(
        "enum E = A | B(x: Int)\nclass C < E::B\nend",
        "cannot inherit from enum variant `E::B`",
    );
    err(
        "module M\nend\nclass C < M\nend",
        "cannot inherit from module `M`: include it instead",
    );
    // A module that includes `Shareable` holds its includers to it,
    // also through an extension.
    let marked = "module Marked\n  include Shareable\nend\n";
    err(
        &format!("{marked}class Counter\n  include Marked\n  var @n: Int = 0\nend"),
        "`Counter` must be Shareable, since `Marked` includes `Shareable`",
    );
    err(
        &format!(
            "{marked}module M\n  extension Array::Builder[Int]\n    include Marked\n  end\nend"
        ),
        "`Array::Builder` cannot include `Marked`, which is Shareable: it is Unshareable",
    );
    // An enum is Shareable when all its variants are.
    err(
        &format!("{counter}enum Holder\n  variant Some(c: Counter)\n  variant Empty\nend\ndef run(h: Holder) -> Task[Holder] = Task.spawn {{ h }}"),
        "`h` has the non-shareable type Holder",
    );
    // A generic data type is Shareable with Shareable type arguments.
    ok("data Box[T] = (v: T)\nb = Box.new(1)\nt = Task.spawn { b.v }\np t.await");
    ok("r: Result[Int, String] = Result::Ok.new(1)\np Task.spawn { r }.await");
    err(
        &format!("{counter}data Box[T] = (v: T)\nb = Box.new(Counter.new)\nt = Task.spawn {{ b }}"),
        "`b` has the non-shareable type Box[Counter]",
    );
}

/// #1833 (decided 2026-12-14): an extension that includes a module
/// promising `Shareable` holds its target to it as the class's own include
/// would, its parameters by the extension's bounds, and every class below
/// the target too: a value of any of them is a value of the module, which
/// a task may share. Axes: the extension (unbounded, bounded, under
/// `using`); where the module reaches (the target, a subclass with a `var`
/// field, a generic subclass); what the field holds (a parameter, a
/// mutable class, nothing). Another cog's class and subclass:
/// quarz-cli tests/cogs.rs.
#[test]
fn a_shareable_extension_holds_its_target_and_subclasses_1833() {
    let p = "module M\n  include Shareable\nend\nclass Counter\n  var @n: Int = 0\n  def initialize; end\nend\nclass Box[T]\n  @v: T\n  def initialize(@v: T); end\nend\n";
    let param = "`Box` cannot include `M`, which is Shareable: its parameter `T` may be a non-Shareable type (its field `@v` holds one): bound it `T <: Shareable`";
    // The issue's program: a `Box[Counter]` would be an `M`.
    err(
        &format!("{p}extension Box[T]\n  include M\nend\nx: M = Box.new(Counter.new)\n"),
        param,
    );
    // Under `using`: the promise is global at run time.
    err(
        &format!("{p}module Scope\n  extension Box[T]\n    include M\n  end\nend\n"),
        param,
    );
    // Bounded by the extension: Shareable whatever reaches it.
    ok(&format!(
        "{p}extension Box[T <: Shareable]\n  include M\nend\nx: M = Box.new(1)\n"
    ));
    // An extension's own parameter name in the advice.
    err(
        &format!("{p}extension Box[U]\n  include M\nend\n"),
        "its parameter `U` may be a non-Shareable type (its field `@v` holds one): bound it `U <: Shareable`",
    );
    // Without parameters: its fields, as before.
    err(
        &format!("{p}class Plain\n  var @c: Int = 0\n  def initialize; end\nend\nextension Plain\n  include M\nend\n"),
        "`Plain` cannot include `M`, which is Shareable: its field `@c` is `var`",
    );
    // An enum: its variants with it, by the extension's arguments (a
    // variant is not a class below the target judged by its own bounds).
    let e = "enum E[T]\n  variant V(x: T)\n  variant W\nend\n";
    ok(&format!(
        "{p}{e}extension E[T <: Shareable]\n  include M\nend\n"
    ));
    err(
        &format!("{p}{e}extension E[T]\n  include M\nend\n"),
        "`E` cannot include `M`, which is Shareable: its variant `V`: its parameter `T` may be a non-Shareable type (its field `@x` holds one): bound it `T <: Shareable`",
    );
    // A class below the target: its values are values of the module too.
    let base = "class Base\n  def initialize; end\nend\nextension Base\n  include M\nend\n";
    err(
        &format!("{p}{base}class Sub < Base\n  var @c: Counter = Counter.new\n  def initialize; end\nend\n"),
        "`Base` (through its subclass `Sub`) cannot include `M`, which is Shareable: its field `@c` is `var`",
    );
    err(
        &format!("{p}{base}class Gen[U] < Base\n  @u: U\n  def initialize(@u: U); end\nend\n"),
        "`Base` (through its subclass `Gen`) cannot include `M`, which is Shareable: its parameter `U` may be a non-Shareable type",
    );
    ok(&format!(
        "{p}{base}class Fine[U <: Shareable] < Base\n  @u: U\n  def initialize(@u: U); end\nend\n"
    ));
    // One cause, one error: a subclass inheriting the target's `var`
    // field is not reported again; each Shareable module the extension
    // includes is (as a class's own includes are).
    let cascade = format!("{p}class Base\n  var @n: Int = 0\n  def initialize; end\nend\nclass Sub < Base\nend\nclass Sub2 < Sub\nend\nextension Base\n  include M\nend\n");
    assert_eq!(
        diagnostics(&cascade).len(),
        1,
        "{:?}",
        diagnostics(&cascade)
    );
    let two = format!("{p}module N\n  include Shareable\nend\nclass Base\n  var @n: Int = 0\n  def initialize; end\nend\nextension Base\n  include M\n  include N\nend\n");
    let d = diagnostics(&two);
    assert!(
        d.len() == 2 && d[0].contains("include `M`") && d[1].contains("include `N`"),
        "{d:?}"
    );
    // Two extensions of one target: each holds it.
    err(
        &format!("{p}module N\n  include Shareable\nend\nextension Box[T <: Shareable]\n  include M\nend\nextension Box[U]\n  include N\nend\n"),
        "`Box` cannot include `N`, which is Shareable: its parameter `U` may be a non-Shareable type",
    );
    // An enum under a partly bounded extension, and variants that take
    // only some of its parameters.
    let e2 = "enum P[A, B]\n  variant L(a: A)\n  variant R(b: B)\nend\n";
    err(
        &format!("{p}{e2}extension P[A <: Shareable, B]\n  include M\nend\n"),
        "`P` cannot include `M`, which is Shareable: its variant `R`: its parameter `B` may be a non-Shareable type",
    );
    ok(&format!(
        "{p}{e2}extension P[A <: Shareable, B <: Shareable]\n  include M\nend\n"
    ));
    // (The approximation, quarz#1841: a subclass whose instantiation the
    // extension's bounds exclude is refused too.)
    err(
        &format!("{p}extension Box[T <: Shareable]\n  include M\nend\nclass Holder < Box[Counter]\n  def initialize\n    super(Counter.new)\n  end\nend\n"),
        "`Box` (through its subclass `Holder`) cannot include `M`, which is Shareable: its field `@v` has the non-shareable type Counter",
    );
}

/// A type parameter bounded by a class no class can extend is a value of
/// that class, Shareable when it is (#1783): the bound is read through
/// `World::has_no_subclass`, plus an enum, whose variants share its
/// shareability.
#[test]
fn a_parameter_bounded_by_a_closed_class_is_shareable_as_it() {
    let defs = "class Sh[T <: Shareable]\n  def initialize; end\nend\nenum E\n  variant A(n: Int)\n  variant B\nend\ndata D = (n: Int)\n";
    let shareable = |bound: &str| format!("{defs}def f[T <: {bound}](x: T) -> Sh[T]? = nil\n");
    // A variant: newly read as closed.
    ok(&shareable("E::A"));
    // As before: a `data` type, an enum, a value class, and `Integer`
    // (closed, and also promised).
    for bound in ["D", "E", "Int", "String", "Integer"] {
        ok(&shareable(bound));
    }
    // Closed but not Shareable (`Random`, with a native `self.new`, holds
    // a generator's state), and `Type`, which has subclasses (#1778):
    // refused as before.
    for bound in ["Random", "Type[Object]"] {
        err(&shareable(bound), "must be Shareable");
    }
    // A variant whose field is not Shareable stays refused; its Shareable
    // sibling is accepted, and so is a generic variant holding none of its
    // enum's parameter.
    let box_ = "class Box\n  var @n: Int = 0\n  def initialize; end\nend\n";
    err(
        &format!("{defs}{box_}enum F\n  variant A(b: Box)\nend\ndef f[T <: F::A](x: T) -> Sh[T]? = nil\n"),
        "must be Shareable",
    );
    ok(&format!("{defs}{box_}enum F\n  variant A(n: Int)\n  variant B(b: Box)\nend\ndef f[T <: F::A](x: T) -> Sh[T]? = nil\n"));
    ok(&format!("{defs}{box_}enum G[X]\n  variant A(n: Int)\n  variant B(x: X)\nend\ndef f[T <: G::A[Box]](x: T) -> Sh[T]? = nil\n"));
}

#[test]
fn task_results_are_shareable() {
    // A task's result passes to the task that awaits it.
    let counter = "class Counter\n  var @n: Int = 0\nend\n";
    for body in [
        "t = Task.spawn { Counter.new }",
        "Task.scope { |s| s.spawn { Counter.new } }",
        "x = Task.blocking { Counter.new }",
        "t = Task.spawn { [Counter.new] }",
    ] {
        err(
            &format!("{counter}{body}"),
            "a task block returns the non-shareable type",
        );
    }
    ok("t = Task.spawn { [1, 2] }\np t.await");
    ok("t = Task.spawn { puts \"hi\" }\nt.await");
    ok("x = Task.blocking { \"done\" }\nputs x");
}

#[test]
fn void_and_strict_nil() {
    // `-> Void` discards the body's value; callers see `Nil`.
    ok("def f(x: Int) -> Void\n  x + 1\nend\ny: Nil = f(1)");
    ok("def f(x: Int) -> Void = x + 1\np f(1)");
    err(
        "def f -> Void = 1\nx: Int = f",
        "cannot assign Nil to `x` of type Int",
    );
    // `-> Nil` is strict, as any other type.
    err(
        "def f(x: Int) -> Nil\n  x + 1\nend",
        "method `f` returns Nil but its body has type Int; to discard the body's value, write `-> Void`",
    );
    ok("def f(x: Int) -> Nil\n  p x\n  nil\nend");
    ok("def f -> Nil = nil");
    ok("def g(x: Int?) -> Nil = x.nil? ? nil : nil");
    // Blocks and lambdas alike.
    err(
        "def each(&: (Int) -> Nil) -> Void = yield(1)\neach { |x| x + 1 }",
        "block returns Int but Nil was expected",
    );
    ok("def each(&: (Int) -> Nil) -> Void = yield(1)\neach { |x| nil }");
    ok("def each(&: (Int) -> Void) -> Void = yield(1)\neach { |x| x + 1 }");
    err(
        "l = ->(x: Int) -> Nil { x }",
        "lambda returns Int but Nil was expected",
    );
    ok("l = ->(x: Int) -> Void { x }\ny: Nil = l.call(1)");
    ok("h: (Int) -> Void = ->(x: Int) { x + 1 }\nh.call(1)");
    err(
        "h: (Int) -> Nil = ->(x: Int) { x + 1 }",
        "lambda returns Int but Nil was expected",
    );
    // `yield` and `f.call` of a `Void` procedure give `Nil`.
    err(
        "def run(&: () -> Void) -> Int\n  x: Int = yield\n  x\nend",
        "cannot assign Nil to `x` of type Int",
    );
    // `Void` is only a result.
    for src in [
        "x: Void? = nil",
        "def f(x: Void) -> Int = 1",
        "x: Array[Void] = []",
        "def f -> Int | Void = 1",
        "class C\n  @v: Void\nend",
        "def f(t: Task[Void]) -> Void = nil",
        "def f[T <: Void](x: T) -> Void = nil",
        "type V = Void\nx: V = nil",
    ] {
        err(src, "`Void` is only a result type");
    }
    ok("type Handler = (Int) -> Void\nh: Handler = ->(x: Int) { x }\nh.call(1)");
    ok("f: shareable () -> Void = -> { 1 }\nf.call");
    // `(Int) -> Void` and `(Int) -> Nil` are the same type.
    ok("v: (Int) -> Void = ->(x: Int) -> Nil { nil }\nn: (Int) -> Nil = v\nv = n");
    err(
        "i: (Int) -> Int = ->(x: Int) { x }\nv: (Int) -> Void = i",
        "cannot assign (Int) -> Int to `v` of type (Int) -> Void",
    );
    // A procedure's type argument is never `Void`: callers see `Nil`.
    ok("def f -> Void = 1\ng = ->() -> Void { 1 }\nxs = [1].map { |x| g.call }\nys: Array[Nil] = xs");
    // Overrides: `-> Void` and `-> Nil` replace each other.
    ok("class A\n  def f -> Nil = nil\n  def g -> Void = 1\nend\nclass B < A\n  override def f -> Void = 2\n  override def g -> Nil = nil\nend");
    ok("abstract class A\n  abstract def f(&: (Int) -> Nil) -> Void\nend\nclass B < A\n  def f(&: (Int) -> Void) -> Void = yield(1)\nend\nB.new.f { |x| nil }");
    // `return` in a `Void` method gives no value.
    ok("def f(x: Int) -> Void\n  return if x > 0\n  x\nend");
    err(
        "def f(x: Int) -> Void\n  return x if x > 0\nend",
        "the method is `-> Void`",
    );
    err(
        "l = ->(x: Int) -> Void { return x }",
        "the lambda is `-> Void`",
    );
    // The top level is `-> Void` too.
    err(
        "[1, 2].each do |x|\n  return 5 if x > 1\nend",
        "the method is `-> Void`",
    );
    // Overloads differing only by `Void`/`Nil` are the same.
    err(
        "def f(x: (Int) -> Void) -> Int = 1\ndef f(x: (Int) -> Nil) -> Int = 2",
        "already defined with the same parameters",
    );
    err(
        "class C\n  def v -> Void = 1\nend\nxs: Array[Int] = [C.new].map(&:v)",
        "`&:v` returns Nil but Int was expected",
    );
}

#[test]
fn void_followups() {
    // `Self`, `Void` and `Nothing` cannot name a declared type.
    for (src, name) in [
        ("class Void\nend", "Void"),
        ("module Nothing\nend", "Nothing"),
        ("data Void = (x: Int)", "Void"),
        ("enum Nothing = A | B", "Nothing"),
        ("type Void = Int", "Void"),
        ("class M\nend\nclass M::Nothing\nend", "Nothing"),
        ("def f[Void](x: Int) -> Int = x", "Void"),
        ("class Box[Nothing]\nend", "Nothing"),
        ("def f[Self](x: Int) -> Int = x", "Self"),
    ] {
        err(src, &format!("`{name}` is reserved"));
    }
    // `&:name` where a `Void` result is expected discards the call's
    // value, as `{ |x| x.name }` does.
    ok("[1, 2].each(&:to_s)");
    ok("def run(&: (Int) -> Void) -> Void\n  x: Nil = yield 1\nend\nrun(&:succ)");
    err(
        "def run(&: (Int) -> Nil) -> Void = yield(1)\nrun(&:succ)",
        "`&:succ` returns Int but Nil was expected",
    );
    // A union's members cannot disagree on discarding it.
    err(
        "class A\n  def run(&: (Int) -> Void) -> Void = yield(5)\nend\nclass B\n  def run(&: (Int) -> Int) -> Int = yield(5)\nend\ndef pick(n: Int) -> A | B = n > 0 ? A.new : B.new\npick(1).run(&:succ)",
        "cannot tell at run time whether `&:succ` gives the value",
    );
    err(
        "class B\n  def run(&: (Int) -> Int) -> Int = yield(5)\nend\nclass A\n  def run(&: (Int) -> Void) -> Void = yield(5)\nend\ndef pick(n: Int) -> B | A = n > 0 ? A.new : B.new\npick(1).run(&:succ)",
        "cannot tell at run time whether `&:succ` gives the value",
    );
    // `next value` in a `Void` block is an error; a bare `next` is not.
    err(
        "[1, 2].each { |x| next x if x > 1 }",
        "`next` gives a Int but the block's result is `Void`",
    );
    ok("[1, 2].each { |x| next if x > 1\n  p x }");
    ok("[1, 2].each { |x| next nil if x > 1\n  p x }");
    ok("p [1, 2].map { |x| next 0 if x > 1\n  x }");
}

#[test]
fn falsy_type_parameters() {
    let bx = |bound: &str, body: &str| {
        format!("class Box[T{bound}]\n  @v: T\n  def initialize(v: T)\n    @v = v\n  end\n  def m -> Int\n    {body}\n  end\nend")
    };
    // `T` may be `Bool` or `Int?`: the falsy side keeps it.
    err(
        &bx("", "if @v then 1 else @v.size end"),
        "undefined method `size` for T",
    );
    err(
        &bx("", "unless @v\n      return @v.size\n    end\n    1"),
        "undefined method `size` for T",
    );
    err(
        &bx("", "!@v ? @v.size : 1"),
        "undefined method `size` for T",
    );
    err(
        &bx("", "x = @v || 3\n    x.size"),
        "undefined method `size` for T",
    );
    ok(&format!(
        "{}\np Box[Int?].new(nil).m, Box[Bool].new(false).m",
        bx("", "if @v then 1 else\n      x: T = @v\n      0\n    end")
    ));
    // The truthy side is as before.
    ok(&bx(
        " <: Comparable[T]",
        "if @v then (@v <=> @v) else 0 end",
    ));
    // A bound that holds neither nil nor false rules them out.
    ok(&bx(" <: Int", "if @v then @v else @v.size end"));
    // One naming the parameter does not.
    err(
        &bx(" <: Comparable[T]", "if @v then 1 else @v.size end"),
        "undefined method `size` for T",
    );
}

#[test]
fn nil_results_and_lambda_annotations() {
    // A lambda's declared result is checked like a method's.
    err(
        "l = ->(x: Int) -> String { x }",
        "lambda returns Int but String was expected",
    );
    ok("l = ->(x: Int) -> Int | String { x }\nputs l.call(1)");
    ok("l = ->(x: Int) -> Void { x }\nl.call(1)");
    // An exception caught as a union can be raised again.
    ok("begin\n  raise IOError, \"x\"\nrescue IOError, SystemCallError => e\n  raise e\nend");
    // `*keys: K` is shown with its element type.
    err("h = {1 => 2}\nh.values_at(\"a\", 3)", "values_at(*keys: K)");
    // Pushing other types widens the element type.
    ok("xs = [1]\nys: Array[Int | String] = xs.push(\"a\", \"b\", 3)");
    err("p [3, 1].sort_pairs", "`sort_pairs` is private");
}

#[test]
fn tuple_inference() {
    // Elements of different types make a tuple, with nothing expected.
    ok("pairs = [\"pear\", \"fig\"].map { |w| [w, w.size] }\np pairs.sort_by { |pr| pr[1] }\npairs.each { |w, n| puts w.upcase, n + 1 }");
    ok("t = [1, \"a\"]\nputs t[0] + 1, t[1].upcase");
    // The variable is an array narrowed to the tuple: it can be
    // reassigned an array, and a loop sees the array.
    ok("x = [1, \"a\"]\nx = x.push(2)\np x");
    err(
        "t = [1, \"a\"]\nwhile t.size < 3\n  y: Int = t[0]\n  t = t.push(3)\nend",
        "cannot assign Int | String to `y` of type Int",
    );
    // A common type still makes an array.
    ok("class A\n  def x -> Int = 1\nend\nclass B < A\nend\nitems = [A.new, B.new]\np items.map(&:x)");
    ok("enum S\n  variant C, D\nend\nxs = [S::C, S::D]\np xs.size");
    ok("xs = [1, 2]\nxs = xs.push(3)\np xs");
    // A tuple pattern of the right shape covers the tuple.
    ok("t: [Int, String] = [1, \"a\"]\ncase t\nin [a, b] then p a\nend");
    ok("u: [Int, String, Bool] = [1, \"x\", true]\ncase u\nin [a, *rest] then p rest\nend");
    // Uncovered values of an open element type are a run-time error; a
    // tuple of closed types must be covered.
    warns(
        "t: [Int, String] = [1, \"a\"]\ncase t\nin [Int => a, \"b\"] then p a\nend",
        "a NoMatchingPatternError is raised at run time",
    );
    err(
        "t: [Bool, Bool] = [true, false]\ncase t\nin [true, b] then p b\nend",
        "does not cover",
    );
    // Tuples of comparable elements are comparable, element by element.
    ok("xs = [[2, \"b\"], [1, \"z\"]]\np xs.sort, xs.max\np [[\"x\", 2]].sort_by { |pr| [pr[1], pr[0]] }");
    err(
        "class A\nend\nxs = [[1, A.new], [2, A.new]]\np xs.sort",
        "`T <: Comparable[T]`: `[Int, A]` is not a `Comparable[[Int, A]]`",
    );
    // ... and with the comparison operators, as are arrays of one
    // comparable element type.
    ok("t = [1, \"b\"]\nu = [1, \"c\"]\np t < u, t <=> u, u >= t\np [1, 2] < [1, 3], [1].between?([0], [2])");
    err(
        "class A\nend\nt = [1, A.new]\np t < [1, A.new]",
        "cannot compare A with A using `<=>`",
    );
    err(
        "p [1, \"a\"] < [1]",
        "cannot compare [Int, String] with Array[Int] using `<`",
    );
}

/// #1351 (decided 2026-12-02): a tuple to any class but a tuple-comparable
/// is the `Array` of its members' union (`World::is_subtype`, `coerce`).
/// Targets: `Array`, `Enumerable`, a module `Array` gets by extension,
/// `Comparable`, `Object`, `Shareable`; members: equal, one a subtype,
/// unrelated, mixed with a built-in class.
#[test]
fn a_tuple_is_the_array_of_its_members() {
    let decls = "class A\nend\nclass B < A\nend\nclass C\nend\nmodule Sz[T]\n  abstract def sz -> Int\nend\nextension Array[T]\n  include Sz[T]\n  def sz -> Int = size\nend\nclass Ctr\n  var @n: Int\n  def initialize\n    @n = 0\n  end\nend\n";
    let fine = |t: &str, target: &str| ok(&format!("{decls}def f(t: {t}) -> {target} = t\n"));
    let refused = |t: &str, target: &str| {
        err(
            &format!("{decls}def f(t: {t}) -> {target} = t\n"),
            &format!("returns {target} but its body has type {t}"),
        )
    };
    for target in ["Array", "Enumerable", "Sz"] {
        let of = |x: &str| format!("{target}[{x}]");
        fine("[A, A]", &of("A"));
        fine("[B, A]", &of("A"));
        refused("[A, B]", &of("B"));
        refused("[A, C]", &of("A"));
        fine("[A, C]", &of("A | C"));
        // (`Sz[T]` is invariant: an `Sz[A | C]` is no `Sz[Object]`.)
        if target == "Sz" {
            refused("[A, C]", &of("Object"));
        } else {
            fine("[A, C]", &of("Object"));
        }
        refused("[A, Int]", &of("A"));
        fine("[A, Int]", &of("A | Int"));
    }
    // Element by element for a tuple-comparable; another `Comparable` as
    // the `Array` (#1360).
    fine("[Int, String]", "Comparable[[Int, String]]");
    fine("[Int, Int]", "Comparable[Array[Int]]");
    refused("[Int, Int]", "Comparable[Int]");
    refused("[Int, Int]", "Comparable[String]");
    // Every tuple is an `Object`; a `Shareable` with Shareable members.
    fine("[A, C]", "Object");
    fine("[Int, String]", "Shareable");
    refused("[Int, Ctr]", "Shareable");
    // The reproducers (#1351): `[Int, Int]` is no `Enumerable[String]`,
    // `[Int, String]` no `Enumerable[Int]`.
    err(
        "def up(t: [Int, Int]) -> Enumerable[String] = t\ndef tot(e: Enumerable[String]) -> Int = e.map { |s| s.size }.sum\nputs tot(up([1, 2]))\n",
        "returns Enumerable[String] but its body has type [Int, Int]",
    );
    err(
        "def up(t: [Int, Int]) -> Enumerable[Int] = t\ndef up2(t: [Int, String]) -> Enumerable[Int | String] = t\ndef up3(t: [Int, String]) -> Enumerable[Int] = t\n",
        "returns Enumerable[Int] but its body has type [Int, String]",
    );
}

/// #1355's review: a tuple's run-time test is its `Array`'s (of the
/// members' join), which a bounded extension may make a `Tot` or not:
/// refused as for an `Array[Int | String]`, in every form (`is_a?`, `in`,
/// `as`, `as?`, nilable, beside another member). (The "never" warnings
/// narrowing gives beside some are the narrowing issue's, filed apart.) A
/// tuple is the `Array` of its members' join (`[Ci, Sq]` an `Sz[Sh]`), and
/// `Comparable[T]` given tuples is as on main.
/// #1360 (decided 2026-12-02): what `Comparable` a tuple is, from
/// `World::tuple_reading`. Lengths equal or not × members equal, one a
/// subtype, unrelated, comparable only through a superclass × the target
/// (a tuple, an `Array`, an inference variable, a union of shapes) × the
/// use (`<`, `sort`/`max`, a generic bound). Expected from the rule: member
/// by member against a tuple of its length; else as the `Array` of the
/// members' join, which `Array`'s rule makes a `Comparable` when the join
/// is one of itself.
#[test]
fn a_tuple_compares_member_by_member_or_as_its_array() {
    let decls = "class A\n  include Comparable[A]\n  @n: Int\n  def initialize(n: Int)\n    @n = n\n  end\n  def n -> Int = @n\n  def <=>(other: A) -> Int = @n <=> other.n\nend\nclass B < A\nend\ndef d[T](a: Comparable[T], b: T) -> Bool = a < b\ndef mx[T <: Comparable[T]](a: Enumerable[T]) -> T? = a.max\n";
    let run = |body: &str| format!("{decls}{body}");
    // Same length, member by member: equal, a subtype (`B` beside `A`, each
    // a `Comparable[A]`), unrelated but each comparable (`Int`, `String`).
    for body in [
        "t: [Int, Int] = [1, 2]\nx = t < [1, 3]\n",
        "t: [Int, String] = [1, \"a\"]\nx = t < [1, \"b\"]\n",
        "t: [A, A] = [A.new(1), B.new(2)]\nx = t < [A.new(1), B.new(3)]\n",
        // (A direct `<` of members comparable through a superclass: `B`'s
        // `<=>` takes an `A`. Only a `Comparable[B]` bound refuses them,
        // #1362.)
        "t: [A, B] = [A.new(1), B.new(2)]\nx = t < [A.new(1), B.new(3)]\n",
        "xs: Array[[Int, String]] = [[2, \"b\"], [1, \"a\"]]\ny = xs.sort\nz = xs.max\n",
        "xs: Array[[Int, String]] = [[2, \"b\"]]\ny = mx(xs)\n",
        "t: [Int, String] = [1, \"a\"]\nx = d(t, t)\n",
        "t: [Int, Int] = [1, 2]\nar: Array[Int] = [1]\nx = d(t, ar)\n",
        "x = [1, 2.0] <=> [1, 2]\n",
    ] {
        ok(&run(body));
    }
    // Lengths differing, as the `Array`: one element type compares; a
    // union of shapes is not a `Comparable` of itself, with the hint.
    // (A tuple's own `<` takes its own shape, as before: a different
    // length is compared through `Comparable[T]`, `d(t, ar)` above.)
    err(
        &run("t: [Int, Int] = [1, 2]\nx = t < [1, 2, 3]\n"),
        "cannot compare [Int, Int] with Array[Int]",
    );
    err(
        &run("t: [Int, Int] = [1, 2]\nv: [Int, Int, Int] = [1, 2, 3]\nys = [t, v].sort\n"),
        "tuples of different lengths compare only as arrays: type the elements `Array[Int]`",
    );
    // Members whose join is no `Comparable` of itself: unrelated (`Int |
    // String` against another shape), or comparable only through a
    // superclass (`B`, a `Comparable[A]`), refused as arrays of them are.
    err(
        &run("xs = [[1, \"a\"], [\"b\", 2]]\ny = xs.max\n"),
        "is not a `Comparable[[Int, String] | [String, Int]]`",
    );
    err(
        &run("u: [[Int, String], [String, Int]] = [[1, \"a\"], [\"b\", 2]]\ny = mx(u)\n"),
        "does not satisfy the bound",
    );
    // (Through `Comparable[T]` too, members comparable only through a
    // superclass are refused, as `Array[[B, B]]#sort` is, #1362.)
    err(
        &run("t: [B, B] = [B.new(1), B.new(2)]\nx = d(t, t)\n"),
        "expects Comparable",
    );
    err(&run("t: [Int, Int] = [1, 2]\nx = t < \"s\"\n"), "");
    // (#1364's review.) The hint only where the bound is a `Comparable`;
    // generics over tuples of bounded parameters compare them, directly,
    // through `T <: Comparable[T]`, `Array#max` and `Comparable[T]`.
    let ds = diagnostics(&run(
        "t: [Int, Int] = [1, 2]\nv: [Int, Int, Int] = [1, 2, 3]\ny = [t, v].sum\n",
    ));
    assert!(
        !ds.is_empty() && !ds.iter().any(|d| d.contains("compare only as arrays")),
        "{ds:?}"
    );
    ok(&run("def m[T <: Comparable[T]](a: T, b: T) -> T = a < b ? b : a\ndef pair_max[X <: Comparable[X], Y <: Comparable[Y]](a: [X, Y], b: [X, Y]) -> [X, Y] = a < b ? b : a\ndef pm2[X <: Comparable[X], Y <: Comparable[Y]](a: [X, Y], b: [X, Y]) -> [X, Y] = m(a, b)\ndef pm3[X <: Comparable[X], Y <: Comparable[Y]](a: [X, Y], b: [X, Y]) -> [X, Y]? = [a, b].max\ndef pm4[X <: Comparable[X], Y <: Comparable[Y]](a: [X, Y], b: [X, Y]) -> Bool = d(a, b)\nx = [pair_max([1, \"a\"], [1, \"b\"]), pm2([1, \"a\"], [1, \"b\"])]\ny = pm3([1, \"a\"], [1, \"b\"])\nz = pm4([1, \"a\"], [1, \"b\"])\n"));
}

/// #1365 (decided 2026-12-03, (a)): `coerce` takes a type parameter to
/// an expected type holding inference variables through its bounds, as
/// `is_subtype`'s parameter arm does, binding them. The inference matrix:
/// - bounds: a class including `Comparable[A]` (and its subclass), a
///   generic class (`Array[Int]`), a module, two bounds (`A & Named`), a
///   parameter bounded by another;
/// - expected: `Comparable[U]`, `Enumerable[U]`, `Array[U]`, a union
///   with a variable (`Array[U]?`);
/// - results: the variable bound to the bound's argument (`U` = `A`, not
///   `X`), seen through the result's declared type;
/// - overloads: a generic overload now applies to a bounded parameter as
///   to a value of its bound (main took `Object`'s for `X`, the generic
///   for `B`), and a call ambiguous for the bound is ambiguous for the
///   parameter too (main took the concrete overload for `X <: B`);
/// - refused as before: a bound that is no instance of the expected
///   class, a parameter without bounds, a result typed narrower than the
///   bound's argument.
#[test]
fn a_bounded_parameter_is_inferred_through_its_bounds() {
    let decls = "class A\n  include Comparable[A]\n  @n: Int\n  def initialize(n: Int)\n    @n = n\n  end\n  def n -> Int = @n\n  def <=>(other: A) -> Int = @n <=> other.n\nend\nclass B < A\nend\nmodule Named\n  def name -> String = \"n\"\nend\nclass C < A\n  include Named\nend\ndef unc[U](c: Comparable[U]) -> U? = nil\ndef firstof[U](xs: Enumerable[U]) -> U? = xs.first\ndef head[U](xs: Array[U]) -> U? = xs.first\ndef headn[U](xs: Array[U]?) -> U? = xs&.first\ndef named[U](x: U) -> String = \"any\"\ndef pick[U](c: Comparable[U]) -> U? = nil\ndef pick(x: Object) -> String = \"object\"\ndef best[U](c: Comparable[U]) -> String = \"generic\"\ndef best(c: B) -> String = \"b\"\n";
    let run = |body: &str| format!("{decls}{body}");
    for body in [
        // Comparable through a class bound, and a subclass's.
        "def g[X <: A](x: X) -> A? = unc(x)\n",
        "def g[X <: B](x: X) -> A? = unc(x)\n",
        "def g[X <: A](x: X) -> Int = unc(x)&.n || 0\n",
        // Enumerable and Array through a generic class bound.
        "def g[X <: Array[Int]](x: X) -> Int? = firstof(x)\n",
        "def g[X <: Array[Int]](x: X) -> Int? = head(x)\n",
        "def g[X <: Array[Int]](x: X) -> Int? = headn(x)\n",
        // `Array[Int]` is a `Comparable[Array[Int]]` (by its extension).
        "def g[X <: Array[Int]](x: X) -> Array[Int]? = unc(x)\n",
        // Two bounds: the one that fits.
        "def g[X <: A & Named](x: X) -> A? = unc(x)\n",
        // A parameter bounded by another, bounded by a class.
        "def g[Y <: A, X <: Y](x: X) -> A? = unc(x)\n",
        // A variable alone still binds to the parameter itself.
        "def g[X <: A](x: X) -> String = named(x)\n",
        // Overloads: the generic one applies (result `U?` = `A?`).
        "def g[X <: A](x: X) -> A? = pick(x)\n",
        // The tuple rule it serves (#1365).
        "def f[X <: A](a: [X, Int], b: [B, Int]) -> Bool = a < b\n",
    ] {
        ok(&run(body));
    }
    for (body, msg) in [
        // The result is the bound's argument, not the parameter.
        (
            "def g[X <: A](x: X) -> X? = unc(x)\n",
            "returns X? but its body has type A?",
        ),
        (
            "def g[X <: A](x: X) -> B? = unc(x)\n",
            "returns B? but its body has type A?",
        ),
        // No bound, or a bound that is no `Comparable`.
        (
            "def g[X](x: X) -> Object? = unc(x)\n",
            "expects Comparable[?",
        ),
        (
            "def g[X <: Named](x: X) -> Object? = unc(x)\n",
            "expects Comparable[?",
        ),
        (
            "def g[X <: Array[Named]](x: X) -> Object? = unc(x)\n",
            "expects Comparable[?",
        ),
        // `pick`'s generic overload chosen: its result is no `String`.
        (
            "def g[X <: A](x: X) -> String = pick(x)\n",
            "returns String but its body has type A?",
        ),
        // As ambiguous as for its bound: `best(B.new(1))` is on main too
        // (main took `best(c: B)` for `X`, the generic not applying).
        (
            "def g[X <: B](x: X) -> String = best(x)\n",
            "the call of `best` is ambiguous",
        ),
        ("x = best(B.new(1))\n", "the call of `best` is ambiguous"),
    ] {
        err(&run(body), msg);
    }
}

/// #1365 (decided 2026-12-02): a direct comparison of tuples compares
/// member pairs by the relation the run time goes by, `lt <:
/// Comparable[rt]` (a tuple member through `World::tuple_reading`), or two
/// numbers (`World::numeric_class`), whose shared native compares them.
/// Members: equal, a subtype, unrelated, nilable, nested tuples, numbers
/// mixed, a `<=>` outside `Comparable` (main panicked: the run time's
/// gated comparison never calls it); literal and typed, `<` and `<=>`.
#[test]
fn a_tuple_comparison_compares_its_members_as_comparables() {
    let decls = "class A\n  include Comparable[A]\n  @n: Int\n  def initialize(n: Int)\n    @n = n\n  end\n  def n -> Int = @n\n  def <=>(other: A) -> Int = @n <=> other.n\nend\nclass B < A\nend\nclass D\nend\nclass C\n  def <=>(o: D) -> Int = -1\nend\n";
    let run = |body: &str| format!("{decls}{body}");
    for body in [
        "x = [1, \"a\"] < [1, \"b\"]\n",
        "t: [Int, String] = [1, \"a\"]\nx = t <=> [2, \"b\"]\n",
        "x = [1, 2.0] <=> [1, 2]\n",
        "t: [Int, Float] = [1, 2.0]\nu: [Int, Float] = [1, 1.5]\nx = t < u\n",
        "t: [A, B] = [A.new(1), B.new(2)]\nx = t < [A.new(1), B.new(3)]\n",
        "t: [[Int, String], Int] = [[1, \"a\"], 1]\nx = t < [[1, \"b\"], 2]\n",
        // Nested tuples of one length, member by member as the outer pair
        // (#1377's review): numbers mixed (`b34`, `h10`), a subclass
        // inheriting its comparison (`c01`).
        "def f(t: [[Int, Float], Int], u: [[Float, Int], Int]) -> Bool = t < u\n",
        "t: [[Int, Integer], Int] = [[5, 5], 1]\nu: [[Integer, Int], Int] = [[5, 5], 2]\nx = t < u\n",
        "def f(t: [[B, B], Int], u: [[B, B], Int]) -> Bool = t < u\n",
        // A parameter bounded by a number class is a number (`c29`–`c31`).
        "def f[X <: Int, Y <: Float](t: [X, Y], u: [Y, X]) -> Bool = t < u\n",
        "def f[X <: Int](t: [X, Int], u: [Float, Int]) -> Bool = t < u\n",
        "def f[X <: Int](t: [Float, Int], u: [X, Int]) -> Bool = t < u\n",
    ] {
        ok(&run(body));
    }
    for body in [
        "a: [[Int, String], Int] = [[1, \"a\"], 1]\nb: [[String, Int], Int] = [[\"a\", 1], 1]\nx = a < b\n",
        "x: [Int?, Int] = [nil, 1]\ny: [Int?, Int] = [3, 1]\nz = [x, 1] < [y, 1]\n",
        "t: [C, Int] = [C.new, 1]\nu: [D, Int] = [D.new, 1]\nx = t < u\n",
        "x = [C.new, 1] <=> [D.new, 1]\n",
        "t: [A, Int] = [A.new(1), 1]\nu: [A, Int] = [A.new(2), 2]\nx = [t, 1] < [[A.new(1), 1], 1]\ny = [t] <=> [1]\n",
        // Kept refused (costs, #1377's review): nested tuples of other
        // lengths whose join does not compare (`b33`, #1360's reading), an
        // `Array[B]` with `B` comparable through `A` only (`b39`, #1362).
        "def f(t: [[Int, String], Int], u: [[Int, String, Int], Int]) -> Bool = t < u\n",
        "def f(t: [Array[B], Int], u: [Array[B], Int]) -> Bool = t < u\n",
    ] {
        err(&run(body), "cannot compare");
    }
}

/// #1358 (decided 2026-12-02): narrowing by a run-time test decides a
/// tuple member as its `Array` and a procedure member as a `Proc`
/// (`World::runtime_reading`), the member as written kept in the branch.
/// Each tuple cell has the verdict of its `Array` twin; targets: a closed
/// class, an open generic module `Array` gets by extension, `Object`;
/// forms: `is_a?`, `case`/`in`, `as`, `as?`, `case`/`when`. No "never"
/// warning for a member a test may let in.
#[test]
fn a_test_narrows_a_tuple_or_a_procedure_as_the_run_time_sees_it() {
    let decls = "module Sz[T]\n  abstract def one -> T\nend\nextension Array[T]\n  include Sz[T]\n  def one -> T = self[0]\nend\nmodule Cl\n  abstract def cl -> Int\nend\nextension Proc\n  include Cl\n  def cl -> Int = 3\nend\nclass Us\n  include Sz[Int]\n  include Cl\n  @n: Int\n  def initialize(n: Int)\n    @n = n\n  end\n  def one -> Int = 9\n  def cl -> Int = 4\n  def only -> Int = @n + 1\nend\n";
    let bodies = [
        // (The branch reaches a method `Us` has and an `Array` lacks:
        // refused when the member may be there.)
        "def g(v: MEMBER | Us) -> Int\n  if v.is_a?(TARGET)\n    v.only\n  else\n    0\n  end\nend\n",
        "def g(v: MEMBER | Us) -> Int\n  case v\n  in TARGET then v.only\n  else 0\n  end\nend\n",
        "def g(v: MEMBER | Us) -> Int\n  case v\n  when TARGET then v.only\n  else 0\n  end\nend\n",
        // (A method both have: accepted.)
        "def g(v: MEMBER | Us) -> Int\n  case v\n  in TARGET then 1\n  else 0\n  end\nend\n",
        "def g(v: MEMBER) -> Int\n  y = v.as?(TARGET)\n  y ? 1 : 0\nend\n",
        "def g(v: MEMBER) -> Object = v.as(TARGET)\n",
    ];
    for target in ["Array", "Sz", "Object"] {
        for body in bodies {
            let tuple = format!(
                "{decls}{}",
                body.replace("MEMBER", "[Int, Int]")
                    .replace("TARGET", target)
            );
            let twin = format!(
                "{decls}{}",
                body.replace("MEMBER", "Array[Int]")
                    .replace("TARGET", target)
            );
            let (dt, dw) = (diagnostics(&tuple), diagnostics(&twin));
            let errors = |ds: &[String]| ds.iter().filter(|d| !d.contains("warning")).count() > 0;
            assert_eq!(errors(&dt), errors(&dw), "{tuple}\n{dt:?}\n{dw:?}");
            // (No "never" warning for a member a test may let in: the
            // warnings, which `diagnostics` leaves out.)
            let wt = warnings(&tuple);
            assert!(!wt.iter().any(|d| d.contains("never")), "{tuple}\n{wt:?}");
        }
    }
    // A procedure, as a `Proc`: `Cl` (which `Proc` includes by
    // extension) lets it in, so the branch cannot call `Us`'s own method.
    err(
        &format!("{decls}def g(v: ((Int) -> Int) | Us) -> Int\n  if v.is_a?(Cl)\n    v.only\n  else\n    0\n  end\nend\n"),
        "undefined method `only` for (Int) -> Int",
    );
    ok(&format!("{decls}def g(v: ((Int) -> Int) | Us) -> Int\n  if v.is_a?(Cl)\n    v.cl\n  else\n    0\n  end\nend\n"));
    // (Every procedure is a `Proc` at run time, so `in Proc` takes it and
    // the `else` branch holds only `Us`: what a class test covers is
    // read as its narrowing is, #1370.)
    ok(&format!("{decls}def g(v: ((Int) -> Int) | Us) -> Int\n  case v\n  in Proc then 1\n  else v.only\n  end\nend\n"));
}

/// #1368's review: the run-time reading applies where the target is a
/// class or a module (a test the run time decides by class); a tuple-type,
/// procedure-type or union-alias target is decided on the member as
/// written, as on main, a union alias per alternative. Expected values
/// from main for those targets; from the `Array` twin for class targets.
#[test]
fn a_test_against_a_tuple_or_procedure_type_narrows_as_before() {
    let decls = "class Us\n  @n: Int\n  def initialize(n: Int)\n    @n = n\n  end\n  def only -> Int = @n + 1\nend\ntype W = [Object, Object]\ntype P = [Int, String]\ntype PN = [Int, String] | Nil\ntype FU = ((Int) -> Int) | Nil\n";
    // A tuple-type target: the member that is one is in the branch.
    err(
        &format!("{decls}def g(v: [Int, String] | Us) -> Int\n  if v.is_a?(W)\n    v.only\n  else\n    7\n  end\nend\n"),
        "undefined method `only` for [Int, String]",
    );
    // Its `else` branch narrows the tuple away, as on main.
    ok(&format!("{decls}def g(v: [Int, String] | String) -> String\n  if v.is_a?(P)\n    \"t\"\n  else\n    v.upcase\n  end\nend\n"));
    ok(&format!("{decls}def g(v: [Int, String]?) -> Int\n  if v.is_a?(P)\n    1\n  else\n    v.nil? ? 0 : 2\n  end\nend\n"));
    // A union alias, per alternative: the tuple alternative takes the
    // tuple, `Nil` the nil.
    err(
        &format!("{decls}def g(v: [Int, String] | Us | Nil) -> Int\n  if v.is_a?(PN)\n    v.only\n  else\n    0\n  end\nend\n"),
        "undefined method `only` for",
    );
    err(
        &format!("{decls}def g(v: ((Int) -> Int) | Us | Nil) -> Int\n  if v.is_a?(FU)\n    v.only\n  else\n    0\n  end\nend\n"),
        "undefined method `only` for",
    );
    // No false "never": `as` to a union alias the member is.
    let ws = warnings(&format!(
        "{decls}def g(v: [Int, String]) -> Object = v.as(PN)\n"
    ));
    assert!(!ws.iter().any(|d| d.contains("never")), "{ws:?}");
    // `Hash#include?` of a pair, and a `Const[...]` pattern, as on main.
    ok("def g(h: Hash[String, Int?], pr: [String, Int]) -> Bool = h.include?(pr)\n");
    ok("module Sz[T]\n  abstract def one -> T\nend\nextension Array[T]\n  include Sz[T]\n  def one -> T = self[0]\nend\nclass Us2\n  include Sz[Int]\n  @n: Int\n  def initialize(n: Int)\n    @n = n\n  end\n  def one -> Int = 9\nend\ndef g(v: [Int, Int] | Us2) -> Int\n  case v\n  in Sz[Int] then 1\n  else 0\n  end\nend\n");
    // (Decided 2026-12-03, on #1358: a module only the other member
    // includes lets the tuple in by the "may overlap via a module" rule,
    // refused as its `Array` twin is, until #1371's exact rule; main
    // accepted the tuple form.)
    err(
        "module Named\n  def tag -> String = \"n\"\nend\nclass User\n  include Named\n  def initialize; end\n  def email -> String = \"u\"\nend\ndef label(v: [String, Int] | User) -> String\n  if v.is_a?(Named)\n    v.email\n  else\n    v[0]\n  end\nend\n",
        "undefined method `email` for Named",
    );
}

/// #1372 (decided 2026-12-03): a member and the target of a run-time test
/// that may hold one value (`World::may_equal`) put the target on the
/// "yes" side, though neither is a subtype of the other: the run time
/// tests the elements, and an empty collection passes any element test.
/// Axes: member (`Array`, `Hash`, tuple, through an alias); target
/// (`Array[B]`, `Hash[K, V]`, tuple type, alias); relation (overlapping
/// elements, element-disjoint, tuples of another length, unrelated
/// classes); form (`is_a?` and its negation, `as`; `in C[...]` is a
/// deconstruction pattern, decided by shape). The branch calls a method
/// only `Us` has: refused where the member may be there. (`when C[args]`
/// tests by class alone, #1370's note; #1359's `tb8` is the empty-array
/// case.)
#[test]
fn a_test_lets_in_a_member_whose_elements_may_pass_it() {
    let decls = "class Us\n  @n: Int\n  def initialize(n: Int)\n    @n = n\n  end\n  def only -> Int = @n + 1\nend\ntype W = [Object, Object]\ntype Q = [Int, Object]\ntype I2 = [Int, Int]\ntype I3 = [Int, Int, Int]\ntype PF = (Int) -> Int\nclass Pt\n  def initialize; end\n  override def ==(o: Object) -> Bool = true\nend\n";
    let forms = [
        "def g(v: MEMBER | Us) -> Int\n  if v.is_a?(TARGET)\n    v.only\n  else\n    0\n  end\nend\n",
        "def g(v: MEMBER | Us) -> Int\n  unless v.is_a?(TARGET)\n    return 0\n  end\n  v.only\nend\n",
    ];
    // (member, target, may hold one value)
    let cells = [
        ("Array[Int | String]", "Array[Int | Symbol]", true),
        ("Array[String]", "Array[Int]", true),
        ("Array[[Object, Int]]", "Array[[Int, Object]]", true),
        (
            "Hash[String, Int | String]",
            "Hash[String, Int | Symbol]",
            true,
        ),
        ("Hash[String, String]", "Hash[String, Int]", true),
        ("[Object, Object]", "Array[Int]", true),
        ("W", "Array[Int]", true),
        ("[Object, Int]", "Q", true),
        ("Array[Int]", "I2", true),
        ("[Int, Int]", "I3", false),
        ("[String, Int]", "I2", false),
        ("Array[Int]", "Hash[Int, Int]", false),
        // Never an `Array` at run time, whatever `may_equal` says of what
        // it does not know (#1378's review `s1`–`s3`): a procedure, a
        // class with its own `==`; a tuple against a procedure alias.
        ("PF", "I2", false),
        ("Pt", "I2", false),
        ("[Int, Int]", "PF", false),
    ];
    for (member, target, may) in cells {
        for form in forms {
            let src = format!(
                "{decls}{}",
                form.replace("MEMBER", member).replace("TARGET", target)
            );
            if may {
                err(&src, "undefined method `only`");
            } else {
                ok(&src);
            }
        }
    }
    // The true "`as` will always raise" stays for a member that is never
    // an `Array` (`s5`, `o2`).
    for (member, target) in [("Pt", "I2"), ("Set[Int]", "I2")] {
        let ds = warnings(&format!(
            "{decls}def g(v: {member}) -> Object = v.as({target})\n"
        ));
        assert!(
            ds.iter().any(|d| d.contains("always raise")),
            "{member} {target}: {ds:?}"
        );
    }
    // No false "`as` will always raise" for a member that may pass.
    for (member, target) in [("W", "Array[Int]"), ("Array[String]", "Array[Int]")] {
        let ds = warnings(&format!(
            "{decls}def g(v: {member}) -> Object = v.as({target})\n"
        ));
        assert!(
            !ds.iter().any(|d| d.contains("always raise")),
            "{member} {target}: {ds:?}"
        );
    }
    // The yes side is the target alone (decided 2026-12-03, #1372): a value
    // used at its declared type inside the branch is refused; bind the
    // value before the test (#1378's review `n5`, `n7`–`n9`; main typed
    // the branch `Nothing`).
    for (src, msg) in [
        ("def g(v: [Object, Object]) -> [Object, Object]\n  if v.is_a?(Array[Int])\n    return v\n  end\n  v\nend\n", "`return` has type Array[Int] but the method returns [Object, Object]"),
        ("def first(v: [Object, Object]) -> Object = v[0]\ndef g(v: [Object, Object]) -> Object\n  if v.is_a?(Array[Int])\n    first(v)\n  else\n    v[1]\n  end\nend\n", "expects [Object, Object] but found Array[Int]"),
        ("def cnt(h: Hash[String, Int | String]) -> Int = h.size\ndef g(h: Hash[String, Int | String]) -> Int\n  if h.is_a?(Hash[String, Int | Symbol])\n    cnt(h) * 10\n  else\n    cnt(h)\n  end\nend\n", "expects Hash[String, Int | String] but found"),
        ("def keep(v: Array[Int | String]) -> Array[Int | String]\n  if v.is_a?(Array[Int | Symbol])\n    return v\n  end\n  v\nend\n", "`return` has type Array[Int | Symbol]"),
    ] {
        err(src, msg);
    }
    // #1359: an empty `Array[String]` passes `is_a?(Array[Int])`; the branch
    // destructuring it as a tuple is refused (main: a QIR fact at run time).
    err(
        "def f(v: [Int, Int] | Array[String]) -> Int\n  if v.is_a?(Array[Int])\n    a, b = v\n    a + b\n  else\n    v.size\n  end\nend\n",
        "cannot destructure [Int, Int] | Array[Int]",
    );
}

/// #1380: `World::may_equal` answers "may" for two class values a class may
/// be both (one inherits from the other, or one is a module a subclass may
/// include, `World::classes_may_meet`). Its readers here: `==`'s "never
/// equal", `as`'s "always raise", and a test's yes side (`split_by_type`).
/// (`when` does not judge a class-value pattern, `never_taken`. Ranges are
/// #1418's.)
#[test]
fn class_values_meeting_in_a_subclass_may_be_equal() {
    let decls = "module M\nend\nmodule N\nend\nmodule Lone\nend\nclass C\n  def initialize; end\nend\nclass D < C\n  include M\nend\nclass E\n  def initialize; end\nend\nclass Us\n  def initialize; end\n  def only -> Int = 1\nend\n";
    let never = "they are never equal";
    // (left, right, may hold one value)
    for (a, b, may) in [
        ("Type[M]", "Type[C]", true),
        ("Type[C]", "Type[D]", true),
        ("Type[M]", "Type[N]", true),
        // Open-world: a module no class includes with `C` still may.
        ("Type[Lone]", "Type[C]", true),
        ("Type[C]", "Type[E]", false),
    ] {
        let ds = warnings(&format!("{decls}def eq(a: {a}, b: {b}) -> Bool = a == b\n"));
        assert_eq!(
            !ds.iter().any(|d| d.contains(never)),
            may,
            "{a} == {b}: {ds:?}"
        );
    }
    // A test's yes side keeps the member (#1380's `t1`): refused.
    err(
        &format!("{decls}type TC = [Type[C], Int]\ndef g(v: [Type[M], Int] | Us) -> Int\n  if v.is_a?(TC)\n    v.only\n  else\n    0\n  end\nend\n"),
        "undefined method `only` for [Type[C], Int]",
    );
    // No false "`as` will always raise" (`t3`).
    let ds = warnings(&format!(
        "{decls}type TC = [Type[C], Int]\ndef g(v: [Type[M], Int]) -> Object = v.as(TC)\n"
    ));
    assert!(!ds.iter().any(|d| d.contains("always raise")), "{ds:?}");
}

#[test]
fn a_tuple_is_tested_as_its_array() {
    let tot = "module Tot\n  abstract def tot -> Int\nend\nextension Array[T <: Int]\n  include Tot\n  def tot -> Int = self.sum\nend\n";
    let refused = "cannot check at run time that a value of type Array[T] is a Tot";
    for body in [
        "def g(v: [Int, String] | Tot) -> Int\n  if v.is_a?(Tot)\n    v.tot\n  else\n    0\n  end\nend\n",
        "def g(v: [Int, String] | Tot) -> Int\n  case v\n  in Tot then v.tot\n  else 0\n  end\nend\n",
        "def g(v: [Int, String] | Int) -> Bool = v.is_a?(Tot)\n",
        "def g(v: [Int, String]) -> Int\n  case v\n  in Tot then v.tot\n  else 0\n  end\nend\n",
        "def g(v: [Int, String]?) -> Bool = v.is_a?(Tot)\n",
        "def g(v: [Int, String]) -> Int = v.as(Tot).tot\n",
        "def g(v: [Int, String]) -> Tot? = v.as?(Tot)\n",
    ] {
        let src = format!("{tot}{body}");
        err(&src, refused);
    }
    ok("def d[T](a: Comparable[T], b: T) -> Bool = a < b\nt: [Int, String] = [1, \"a\"]\nx = d(t, t)\n");
    ok("enum Sh\n  variant Ci(r: Int)\n  variant Sq(s: Int)\nend\nmodule Sz[T]\n  abstract def at0 -> T\nend\nextension Array[T]\n  include Sz[T]\n  def at0 -> T = self[0]\nend\ndef f(s: Sz[Sh]) -> Sh = s.at0\nt: [Sh::Ci, Sh::Sq] = [Sh::Ci.new(r: 1), Sh::Sq.new(s: 2)]\nx = f(t)\n");
}

#[test]
fn self_type_positions() {
    // `Self` where the method hands a value out is fine.
    ok("module M\n  def ok1(&: (Self) -> Void) -> Self = self\n  def ok2 -> Array[Self] = [self]\n  def ok3(f: (Self) -> Int) -> Int = f.call(self)\n  def ok4 -> Self? = nil\nend");
    // Where the caller hands one in, a subclass would get its parent's.
    for src in [
        "module M\n  abstract def cmp(other: Self) -> Int\nend",
        "module M\n  def a(&: () -> Self) -> Void = nil\nend",
        "module M\n  def b(x: Array[Self]) -> Void = nil\nend",
        "class C\n  def c(f: ((Self) -> Int) -> Int) -> Int = 0\nend",
    ] {
        err(
            src,
            "`Self` cannot be the type of a value the caller passes in",
        );
    }
    // The name is reserved.
    err("class Self\nend", "`Self` is reserved");
    err("Self = 1", "`Self` is reserved");
    err("class C\n  data Self = (x: Int)\nend", "`Self` is reserved");
}

#[test]
fn self_occurs_only_covariantly_matrix() {
    // `Self` may appear in an overridable method's signature only where
    // values come out (#1765, #1767, decided 2026-12-12): one function,
    // `World::self_occurs_contravariantly`, over resolved types. The
    // cells come from the rule: a parameter and the block at -1, the
    // result at 1, a bound anywhere (bare `U >: Self` aside); an `in` or
    // unmarked argument flips or freezes the polarity, an `out` one and
    // `Type[T]` keep it, a procedure's parameters flip it.
    let param = "`Self` cannot be the type of a value the caller passes in";
    let result = "`Self` cannot be where the result takes values in";
    let bound = "`Self` cannot be in a type parameter's bound";
    let defs = "class FnSink[in T]\n  def initialize; end\nend\nclass Cell[T]\n  def initialize; end\nend\nclass Box[out T]\n  def initialize; end\nend\n";
    // The result: a procedure's parameter (quarz-lean's r1), an `in`
    // argument (r4), an unmarked one (k2), inside a union or a `?`.
    for (ret, why) in [
        ("(Self) -> String", result),
        ("FnSink[Self]", result),
        ("Cell[Self]", result),
        ("Cell[Self]?", result),
        ("Box[Self] | Cell[Self]", result),
        ("() -> (Self) -> Int", result),
        ("Box[(Self) -> Int]", result),
        ("Box[Cell[Self]]", result),
    ] {
        err(
            &format!("{defs}abstract class Foo\n  abstract def f -> {ret}\nend\n"),
            why,
        );
    }
    // Where it comes out: fine.
    for ret in [
        "Self",
        "Self?",
        "Box[Self]",
        "Box[Box[Self]]",
        "() -> Self",
        "((Self) -> Int) -> Int",
        "FnSink[(Self) -> Int]",
        "FnSink[FnSink[Self]]",
        "Type[Self]",
    ] {
        ok(&format!(
            "{defs}abstract class Foo\n  abstract def f -> {ret}\nend\n"
        ));
    }
    // A parameter and the block (j1, k1; the rest of r11 is in
    // `self_type_positions`): `Self` only where the method hands one out.
    for sig in [
        "g(v: FnSink[FnSink[Self]]) -> Int",
        "g(v: Cell[Self]) -> Int",
        "g(v: Box[Self]) -> Int",
        "g(&b: (FnSink[Self]) -> String) -> Int",
        "g(&b: (Cell[Self]) -> Void) -> Int",
        "g(*vs: Self) -> Int",
        "g(*, k: Self) -> Int",
        "g(v: Type[Self]) -> Int",
    ] {
        err(
            &format!("{defs}abstract class Foo\n  abstract def {sig}\nend\n"),
            param,
        );
    }
    for sig in [
        "g(v: FnSink[Self]) -> Int",
        "g(&b: (Box[Self]) -> Void) -> Int",
        "g(v: (Box[Self]) -> Void) -> Int",
        "g(v: Box[FnSink[Self]]) -> Int",
    ] {
        ok(&format!(
            "{defs}abstract class Foo\n  abstract def {sig}\nend\n"
        ));
    }
    // Through an alias, resolved first (#1765): of `Self`, of `Self | Nil`,
    // nested, in a union, in a bound, an aliased procedure both ways.
    let aliases = "  type Me = Self\n  type MaybeMe = Self | Nil\n  type Nested = MaybeMe\n  type Taker = (Self) -> Void\n  type Giver = () -> Self\n";
    for (sig, why) in [
        ("a(v: Me) -> Int", param),
        ("b(v: MaybeMe) -> Int", param),
        ("c(v: Me | Int) -> Int", param),
        ("d(v: Nested) -> Int", param),
        ("e(v: Giver) -> Int", param),
        ("f[U <: Me](v: U) -> Int", bound),
        ("g -> Taker", result),
    ] {
        err(
            &format!("abstract class Foo\n{aliases}  abstract def {sig}\nend\n"),
            why,
        );
    }
    for sig in [
        "h(v: Taker) -> Int",
        "i -> Giver",
        "j -> Me",
        "k[U >: Me](v: U) -> U",
    ] {
        ok(&format!(
            "abstract class Foo\n{aliases}  abstract def {sig}\nend\n"
        ));
    }
    // A bound at 0 (#1761 (C)), as before, now over resolved types.
    err(
        &format!("{defs}abstract class Foo\n  abstract def f[U <: Box[Self]](v: U) -> Int\nend\n"),
        bound,
    );
    err(
        &format!("{defs}abstract class Foo\n  abstract def f[U >: Box[Self]](v: U) -> Int\nend\n"),
        bound,
    );
    // The result is under the rule only where an override may run: a
    // `data` type's and a variant's methods are out, a module's in; so
    // is a class no subclass can have (`World::has_no_subclass`, #1771:
    // `Random`, with a native `self.new`), its bounds too. An enum's
    // `Self` may be a variant: in. (A parameter stays under it
    // everywhere, as before #1761.)
    ok(&format!("{defs}extension Random\n  def f -> Cell[Self]? = nil\n  def g -> FnSink[Self]? = nil\n  def h[U <: Self](u: U) -> Int = 0\n  def k[A <: Type[Self]](a: A) -> Int = 0\nend\n"));
    err(
        &format!("{defs}enum E\n  variant A(n: Int)\n  def f -> Cell[Self]? = nil\nend\n"),
        result,
    );
    err(
        &format!("{defs}enum E\n  variant A(n: Int)\n  def h[U <: Self](u: U) -> Int = 0\nend\n"),
        bound,
    );
    err(
        &format!("{defs}extension Random\n  def p(v: Cell[Self]) -> Int = 0\nend\n"),
        param,
    );
    ok(&format!(
        "{defs}data D(n: Int)\n  def f -> Cell[Self] = Cell[Self].new\nend\n"
    ));
    err(
        &format!("{defs}module M\n  abstract def f -> Cell[Self]\nend\n"),
        result,
    );
    err(&format!("{defs}class C\n  def initialize; end\nend\nextension C\n  def f -> FnSink[Self]? = nil\nend\n"), result);
    // A writer of a field whose type has `Self` (quarz-lean's s1): the
    // writer's parameter. A reader alone hands it out.
    err(
        "class Foo\n  var @peer: Self? = nil\n  attr_accessor :peer\n  def initialize; end\nend\n",
        "`attr_writer :peer`: the field's type has `Self` where the writer takes a value in",
    );
    err(
        "class Foo\n  var @peer: Self? = nil\n  attr_writer :peer\n  def initialize; end\nend\n",
        "`attr_writer :peer`: the field's type has `Self`",
    );
    ok("class Foo\n  var @peer: Self? = nil\n  attr_reader :peer\n  def initialize; end\nend\n");
    // The reader hands the field's type out: asked as a result (#1780).
    let reader = "`attr_reader :slot`: the field's type has `Self` where the reader's result takes values in";
    for ty in ["Cell[Self]?", "FnSink[Self]?", "((Self) -> Int)?"] {
        for decl in ["attr_reader", "attr_accessor"] {
            let var = if decl == "attr_accessor" { "var " } else { "" };
            err(
                &format!("{defs}class Foo\n  {var}@slot: {ty} = nil\n  {decl} :slot\n  def initialize; end\nend\n"),
                reader,
            );
        }
    }
    // (Nested: an `out` argument keeps an invariant one's position.)
    err(
        &format!("{defs}class Foo\n  @slot: Box[Cell[Self]]? = nil\n  attr_reader :slot\n  def initialize; end\nend\n"),
        reader,
    );
    for ty in ["Array[Self]?", "Box[Self]?", "(() -> Self)?"] {
        ok(&format!("{defs}class Foo\n  @slot: {ty} = nil\n  attr_reader :slot\n  def initialize; end\nend\n"));
    }
    // An `@x` parameter typed from such a field takes the field's type in.
    err(
        "class Foo\n  var @peer: Self? = nil\n  def initialize; end\n  def link(@peer)\n  end\nend\n",
        param,
    );
    // `Self` given to a superclass or an included module reaches their
    // methods with the argument substituted (#1765): refused where it
    // lands where a value goes in, through a further ancestor too.
    let base = "class Base[T]\n  def initialize; end\n  def take(v: T) -> String = \"b\"\nend\n";
    err(
        &format!("{base}class Foo < Base[Self]\nend\n"),
        "`Self` in `Base[Self]` reaches where `Base#take` takes a value in",
    );
    err(
        "module M[T]\n  def take(v: T) -> String = \"m\"\nend\nclass Foo\n  include M[Self]\n  def initialize; end\nend\n",
        "`Self` in `M[Self]` reaches where `M#take` takes a value in",
    );
    err(
        &format!("{base}class Mid[U] < Base[U]\nend\nclass Foo < Mid[Self]\nend\n"),
        "`Self` in `Mid[Self]` reaches where `Base#take` takes a value in",
    );
    err(
        "module M[T]\n  def make -> Hash[T, Int] = {}\nend\nclass Foo\n  include M[Self]\n  def initialize; end\nend\n",
        "`Self` in `M[Self]` reaches where `M#make` takes a value in",
    );
    // The class side too: a class method reached as `Foo.take`.
    err(
        "module M[T]\n  def self.take(v: T) -> String = \"m\"\nend\nclass Foo\n  include M[Self]\n  def initialize; end\nend\n",
        "`Self` in `M[Self]` reaches where `M.take` takes a value in",
    );
    err(
        "class Base[T]\n  def initialize; end\n  def self.take(v: T) -> String = \"b\"\nend\nclass Foo < Base[Self]\nend\n",
        "`Self` in `Base[Self]` reaches where `Base.take` takes a value in",
    );
    // Each method once (an overloaded `clamp` too).
    let errors = diagnostics("class Foo\n  include Comparable[Self]\n  def initialize; end\n  def <=>(o: Foo) -> Int = 0\nend\n");
    assert!(
        errors
            .iter()
            .any(|e| e.contains("`Comparable#between?`, `Comparable#clamp` take a value in")),
        "{errors:?}"
    );
    // Where it only comes out, fine; and the class itself is fine.
    ok("module M[T]\n  abstract def make -> T\nend\nclass Foo\n  include M[Self]\n  def initialize; end\n  def make -> Self = self\nend\n");
    ok(&format!("{base}class Foo < Base[Foo]\nend\n"));
    ok("module M[T]\n  def take(v: T) -> String = \"m\"\nend\ndata D(n: Int)\n  include M[Self]\nend\n");
}

#[test]
fn self_in_a_class_without_subclasses_is_checked_for_variance() {
    // In a class no subclass can have, `Self` is the class applied to its
    // own parameters, and `check_variance` reads it so (#1777): where a
    // written `D[T]` would put `T` against its variance, `Self` does too.
    let defs = "class Cell[T]\n  def initialize; end\nend\nclass Box[out T]\n  def initialize; end\nend\nclass FnSink[in T]\n  def initialize; end\nend\nmodule M[T]\nend\n";
    let out_refused = [
        "  def f -> Cell[Self] = Cell[Self].new\n",
        "  def f -> FnSink[Self] = FnSink[Self].new\n",
        "  def f -> (Self) -> Int = ->(s: Self) { 0 }\n",
        "  include M[Self]\n",
    ];
    for body in out_refused {
        err(
            &format!("{defs}data D[out T](x: T)\n{body}end\n"),
            "`T` appears in",
        );
    }
    err(
        &format!("{defs}data D[out T](x: T, slot: Cell[Cell[Self]?])\nend\n"),
        "`T` appears in a result position of the field `@slot`",
    );
    let out_ok = [
        "  def f -> Self = self\n",
        "  def f -> Array[Self] = [self]\n",
        "  def f -> Box[Self] = Box[Self].new\n",
        "  def f(g: (Self) -> Int) -> Int = g.call(self)\n",
    ];
    for body in out_ok {
        ok(&format!("{defs}data D[out T](x: T)\n{body}end\n"));
    }
    // `in`: `Self` (`D[T]`) flips once more.
    for body in [
        "  def f -> Cell[Self] = Cell[Self].new\n",
        "  def f -> FnSink[Self] = FnSink[Self].new\n",
        "  def f -> (Self) -> Int = ->(s: Self) { 0 }\n",
    ] {
        err(
            &format!("{defs}data D[in T](g: (T) -> Int)\n{body}end\n"),
            "`T` appears in",
        );
    }
    for body in [
        "  def f -> Self = self\n",
        "  def f -> Box[Self] = Box[Self].new\n",
        "  def f(g: (Self) -> Int) -> Int = g.call(self)\n",
    ] {
        ok(&format!("{defs}data D[in T](g: (T) -> Int)\n{body}end\n"));
    }
    // Unmarked: nothing to check, as before.
    for body in out_refused.iter().chain(&out_ok) {
        ok(&format!("{defs}data D[T](x: T)\n{body}end\n"));
    }
    // An extension's method is not the class's own: its `T` is bound per
    // call, like a generic function's.
    for target in ["Array[T]", "Set[T]", "Hash[K, T]", "Task[T <: Shareable]"] {
        ok(&format!(
            "{defs}extension {target}\n  def stash -> Cell[Self]? = nil\nend\n"
        ));
    }
    // An enum's variant has no subclass either (#1777's review): its
    // fields are read so. The message says where `T` came from.
    err(
        &format!("{defs}enum E[out T]\n  variant A(x: T, slot: Cell[Cell[Self]?])\n  variant B\nend\n"),
        "`T` appears in a result position of the field `@slot` (through `Self`, which is `E::A[T]` here)",
    );
    err(
        &format!("{defs}enum E[out T]\n  variant V(x: T, k: (Self) -> Int)\nend\n"),
        "`T` appears in a result position of the field `@k` (through `Self`",
    );
    // #1777's reproducer, and its control with `D[T]` written.
    let cell = "class Cell[T]\n  var @value: T\n  attr_accessor :value\n  def initialize(@value: T)\n  end\nend\n";
    for me in ["Self", "D[T]"] {
        let src = format!(
            "{cell}data D[out T](x: T, slot: Cell[Cell[{me}]?])\n  def stash -> Cell[{me}]\n    c = Cell[{me}].new(self)\n    slot.value = c\n    c\n  end\nend\n"
        );
        let errors = diagnostics(&src);
        assert!(
            errors
                .iter()
                .any(|e| e.contains("`T` appears in a result position of the field `@slot`"))
                && errors
                    .iter()
                    .any(|e| e.contains("`T` appears in an invariant position of `stash`")),
            "{me}: {errors:?}"
        );
    }
}

#[test]
fn class_methods_and_self() {
    // `Self` in a class method is an instance of the receiving class.
    ok("class S\n  def self.build -> Self = new\nend\nclass C < S\n  def area -> Int = 1\nend\nputs C.build.area");
    // A body can return as `Self` only what is one: `self`, a call on it
    // that returns `Self`, `new` on a class method's receiver.
    ok("class S\n  def me -> Self = self\n  def twin -> Self = dup\n  def t -> Self = tap { |x| x }\n  def self.make -> Self = new\n  def self.again -> Self = make\nend");
    err(
        "class S\n  def copy -> Self = S.new\nend",
        "returns Self but its body has type S",
    );
    err(
        "class S\n  def self.make -> Self = S.new\nend",
        "returns Self but its body has type S",
    );
    // A subclass that inherits a class method calling `new` must take its
    // arguments, or override the method.
    err(
        "class S\n  def self.build -> Self = new\nend\nclass C < S\n  @r: Float\n  def initialize(@r: Float); end\nend",
        "`C#initialize` does not take the arguments of `new` in `S.build`",
    );
    ok("class S\n  def self.build -> Self = new\nend\nclass C < S\n  @r: Float\n  def initialize(@r: Float); end\n  override def self.build -> Self = new(1.0)\nend");
    ok("class S\n  @n: Int\n  def initialize(@n: Int); end\n  def self.one -> Self = new(1)\nend\nclass C < S\n  @m: Int = 0\n  def initialize(@n: Int, @m: Int = 2); end\nend");
}

#[test]
fn not_on_unions() {
    let defs = "class Cond\n  def !() -> String = \"c\"\nend\nclass Flag\n  def !() -> String = \"f\"\nend\n";
    ok(&format!(
        "{defs}def f(x: Cond | Flag) -> String = !x\nputs f(Cond.new)"
    ));
    ok(&format!("{defs}def f(x: Int | Nil) -> Bool = !x"));
    ok(&format!(
        "{defs}def f(u: Cond | Nil) -> String = u.nil? ? \"nil\" : !u"
    ));
    // Where only some members define `!`, each value uses its member's.
    ok(&format!("{defs}def f(u: Cond | Nil) -> String | Bool = !u"));
    ok(&format!(
        "{defs}def f(u: Cond | Nil)\n  if !u then 1 else 2 end\nend"
    ));
    err(
        &format!("{defs}def f(u: Cond | Nil) -> String = !u"),
        "returns String but its body has type Bool | String",
    );
}

#[test]
fn logical_operator_methods() {
    let defs = "class Cond\n  def &&(&rhs: () -> Cond) -> String = \"and\"\n  def ||(&rhs: () -> Cond) -> String = \"or\"\nend\n";
    // On a type that defines it, `a && b` is the call `a.&&() { b }`.
    ok(&format!("{defs}def f(c: Cond) -> String = c && Cond.new"));
    ok(&format!("{defs}def f(c: Cond) -> String = c || Cond.new"));
    ok(&format!("{defs}def f(c: Cond) -> String = c.&&() {{ c }}"));
    err(
        &format!("{defs}def f(c: Cond) -> String = c && 1"),
        "block returns Int but Cond was expected",
    );
    // On a union, Bool or Nil it is the built-in operator.
    ok(&format!(
        "{defs}def f(c: Cond?) -> Int? = c && 1
def g(b: Bool) -> Bool = b && !b"
    ));
    // The method takes the right operand as its only, parameterless block.
    for src in [
        "class C\n  def &&(x: Int) -> Int = x\nend",
        "class C\n  def ||(&b: (Int) -> Int) -> Int = 0\nend",
        "class C\n  def &&(x: Int, &b: () -> Int) -> Int = 0\nend",
    ] {
        err(src, "takes only a block with no parameters");
    }
    err(
        "extension Bool\n  def &&(&b: () -> Bool) -> Bool = true\nend",
        "cannot be defined on Bool or Nil",
    );
}

#[test]
fn concurrency_rules() {
    ok("t = Task.spawn { 1 + 1 }\nputs t.await");
    ok("x = 1\nt = Task.spawn { x + 1 }\nputs t.await");
    err(
        "b = Array::Builder[Int].new\nTask.spawn { b << 1 }",
        "non-shareable type Array::Builder[Int]",
    );
    err(
        "total = 0\nTask.spawn { total += 1 }",
        "cannot assign to `total` from a task block",
    );
    ok("n = Atom.new(0)\nTask.spawn { n.update { |v| v + 1 } }.await\nputs n.value");
    err("Channel[Array::Builder[Int]].new", "must be Shareable");
    err("B = Array::Builder[Int].new", "non-shareable type");
    ok("ch = Channel[Int].new\nTask.scope do |scope|\n  scope.spawn { ch.send(1) }\n  puts ch.receive\nend");
    ok("class Counter\n  var @n: Int = 0\n  def bump -> Void\n    @n += 1\n  end\nend\nc = Counter.new\nc.bump");
    err(
        "class Counter\n  var @n: Int = 0\nend\nc = Counter.new\nTask.spawn { c }",
        "non-shareable type Counter",
    );
    ok("data P = (x: Int)\np = P.new(1)\nTask.spawn { p.x }.await");
}

#[test]
fn shareable_receiver_block_self_is_not_a_capture() {
    // The receiver of a `T.() -> R` block is given at each call: calls on
    // it, implicit or through `self`, capture nothing, even when `T` is
    // mutable (docs/02 §9).
    let foo = "class Foo\n  var @x: Int = 1\n  def x -> Int = @x\n  def self.run(&b: shareable Foo.() -> Bool) -> Bool = Foo.new.instance_exec(&b)\n  def self.q(&b: Quoted[shareable Foo.() -> Bool]) -> Meta::Expr = b.expr\nend\n";
    ok(&format!("{foo}Foo.run {{ x > 0 }}"));
    ok(&format!("{foo}Foo.run {{ self.x > 0 }}"));
    ok(&format!("{foo}Foo.q {{ x > 0 }}"));
    // A call that falls through to the enclosing `self` captures it.
    err(
        &format!("{foo}class Bar\n  var @n: Int = 0\n  def n -> Int = @n\n  def go -> Bool = Foo.run {{ x > n }}\nend"),
        "calling `n` uses the enclosing `self`, which has the non-shareable type Bar and cannot be captured by a shareable procedure",
    );
    ok(&format!("{foo}class Baz\n  include Shareable\n  def n -> Int = 0\n  def go -> Bool = Foo.run {{ x > n }}\nend"));
    // Also from a receiver block inside a `spawn` block.
    err(
        &format!("{foo}class Bar\n  var @n: Int = 0\n  def n -> Int = @n\n  def go -> Void\n    Task.spawn {{ Foo.new.instance_exec {{ x > n }} }}.await\n  end\nend"),
        "the enclosing `self`, which has the non-shareable type Bar",
    );
}

#[test]
fn quoted_trees_and_shareable_captures_are_shareable() {
    // docs/14 §6: `Meta::Expr` (a `Lit` holds a `Shareable`) and
    // `Meta::MethodRef` are Shareable; a `Quoted[shareable P]`'s
    // `captures` are an `Array[Shareable]`, a plain one's `Array[Object]`.
    let defs = "def take(&q: Quoted[shareable (Int) -> Bool]) -> Quoted[shareable (Int) -> Bool] = q\ndef plain(&q: Quoted[(Int) -> Bool]) -> Quoted[(Int) -> Bool] = q\n";
    ok("TREES = Atom.new(Hash[Meta::Expr, Int].new)\nREFS = Atom.new(Array[Meta::MethodRef].new)");
    ok(&format!("{defs}class Holder\n  include Shareable\n  @q: Quoted[shareable (Int) -> Bool]\n  @c: Array[Shareable]\n  def initialize(@q: Quoted[shareable (Int) -> Bool]); @c = @q.captures; end\nend\nn = 1\nh = Holder.new(take {{ |x| x > n }})\nTask.spawn {{ h }}.await"));
    ok(&format!("{defs}n = 1\nq = take {{ |x| x > n }}\nc = q.captures\nTask.spawn {{ [q.expr, c] }}.await\nall: Array[Object] = q.captures\ns: Int = q.site\nm: Quoted[shareable (Int) -> Bool]? = n > 0 ? q : nil\nsafe: Array[Shareable]? = m&.captures"));
    err(
        &format!("{defs}class Holder\n  include Shareable\n  @c: Array[Shareable]\n  def initialize(q: Quoted[(Int) -> Bool]); @c = q.captures; end\nend"),
        "cannot assign Array[Object] to `@c` of type Array[Shareable]",
    );
    err(
        &format!("{defs}class Holder\n  include Shareable\n  @q: Quoted[(Int) -> Bool]\n  def initialize(@q: Quoted[(Int) -> Bool]); end\nend"),
        "its field `@q` has the non-shareable type Quoted[(Int) -> Bool]",
    );
    err(
        &format!("{defs}n = 1\nc = plain {{ |x| x > n }}.captures\nTask.spawn {{ c }}"),
        "`c` has the non-shareable type Array[Object]",
    );
    // A `Lit` holds each bakeable kind as a `Shareable`.
    ok("data P = (x: Int)\nenum E\n  variant A\n  variant B(n: Int)\nend\nl = [Meta::Expr::Lit.new(nil, 1), Meta::Expr::Lit.new(1.5, 1), Meta::Expr::Lit.new(\"s\", 1), Meta::Expr::Lit.new(:s, 1), Meta::Expr::Lit.new(/a/, 1), Meta::Expr::Lit.new(b\"x\", 1), Meta::Expr::Lit.new(Int, 1), Meta::Expr::Lit.new(E::A, 1), Meta::Expr::Lit.new(E::B.new(1), 1), Meta::Expr::Lit.new(P.new(1), 1), Meta::Expr::Lit.new([1, 2], 1), Meta::Expr::Lit.new({a: 1}, 1), Meta::Expr::Lit.new(1..2, 1)]\nTask.spawn { l }.await");
    err(
        "class C\n  var @n: Int = 0\nend\nMeta::Expr::Lit.new(C.new, 1)",
        "expects Shareable but found C",
    );
    // Field and method handles, which can be baked, are Shareable too.
    ok("class H\n  include Shareable\n  @f: Meta::FieldRef[Object, Int]?\n  @m: Meta::Method[Object, () -> Int]?\n  def initialize(@f: Meta::FieldRef[Object, Int]?, @m: Meta::Method[Object, () -> Int]?); end\nend\nh = H.new(nil, nil)\nTask.spawn { h }.await");
}

#[test]
fn super_in_a_task_block_captures_self() {
    let base =
        "class Base\n  var @m: Int = 0\n  def bump -> Int\n    @m += 1\n    @m\n  end\nend\n";
    err(
        &format!("{base}class Sub < Base\n  override def bump -> Int\n    Task.spawn {{ super }}.await\n  end\nend"),
        "`super` uses `self`, which has the non-shareable type Sub and cannot be captured by",
    );
    // A Shareable `self` may be.
    ok("class B\n  include Shareable\n  def f -> Int = 1\nend\nclass S < B\n  override def f -> Int = Task.spawn { super }.await\nend");
}

#[test]
fn a_procedure_run_in_a_task_must_be_shareable() {
    // As a block literal there (docs/04 §1): a procedure passed with `&`
    // to a method running its block in a task is a `shareable` one.
    let counter =
        "class C\n  var @n: Int = 0\n  def bump -> Int\n    @n += 1\n  end\nend\nc = C.new\n";
    for (call, name) in [
        ("Task.spawn(&f)", "Task.spawn"),
        ("Task.blocking(&f)", "Task.blocking"),
        ("Task.scope { |s| s.spawn(&f) }", "Task::Scope#spawn"),
    ] {
        // Capturing a mutable object, and assigning an outer local.
        err(
            &format!("{counter}f = -> {{ c.bump }}\n{call}\n"),
            &format!("`{name}` runs the block in a task: pass a `shareable () -> Int`"),
        );
        err(
            &format!("n = 0\nf = -> {{ n += 1 }}\n{call}\n"),
            &format!("`{name}` runs the block in a task: pass a `shareable () -> Int`"),
        );
        // A `shareable` one, made where its captures are checked.
        ok(&format!(
            "n = 1\nf: shareable () -> Int = -> {{ n + 1 }}\n{call}\n"
        ));
    }
    // Its result passes to the task that awaits it: Shareable, as a
    // task block's.
    for call in [
        "Task.spawn(&f).await",
        "Task.blocking(&f)",
        "Task.scope { |s| s.spawn(&f).await }",
    ] {
        err(
            &format!("class Box\n  var @n: Int = 0\nend\nf: shareable () -> Box = -> {{ Box.new }}\np {call}\n"),
            "a procedure run in a task returns the non-shareable type Box",
        );
    }
    // #2008: the same when the call has another overload, wherever the
    // task-running method is among them (an extension's own method comes
    // before it, an included module's after): the procedure fits that
    // overload and is refused, and no other overload takes the call. (A
    // class method cannot be given a later overload: an extension has no
    // `extend`.)
    let direct = |class: &str, def: &str| {
        format!("extension {class}\n  def {def}(x: Int) -> Int = x\nend\n")
    };
    let through = "module Sp\n  def spawn(x: Int) -> Int = x\nend\nextension Task::Scope\n  include Sp\nend\n";
    for (other, call, name) in [
        (
            direct("Task::Scope", "spawn"),
            "Task.scope { |s| s.spawn(&f).await }",
            "Task::Scope#spawn",
        ),
        (
            through.to_string(),
            "Task.scope { |s| s.spawn(&f).await }",
            "Task::Scope#spawn",
        ),
        (
            direct("Task[T]", "self.spawn"),
            "Task.spawn(&f).await",
            "Task.spawn",
        ),
        (
            direct("Task[T]", "self.blocking"),
            "Task.blocking(&f)",
            "Task.blocking",
        ),
    ] {
        let errors = diagnostics(&format!("{other}{counter}f = -> {{ c.bump }}\np {call}\n"));
        assert_eq!(errors.len(), 1, "{other}{call}: {errors:?}");
        assert!(
            errors[0].contains(&format!(
                "`{name}` runs the block in a task: pass a `shareable () -> Int`"
            )),
            "{other}{call}: {errors:?}"
        );
        let errors = diagnostics(&format!("{other}class Box\n  var @n: Int = 0\nend\nf: shareable () -> Box = -> {{ Box.new }}\np {call}\n"));
        assert_eq!(errors.len(), 1, "{other}{call}: {errors:?}");
        assert!(
            errors[0].contains("a procedure run in a task returns the non-shareable type Box"),
            "{other}{call}: {errors:?}"
        );
        ok(&format!(
            "{other}n = 1\nf: shareable () -> Int = -> {{ n + 1 }}\np {call}\n"
        ));
        // (The other overload still takes its own calls.)
        ok(&format!(
            "{other}p {}\n",
            call.replace("&f", "1").replace(".await", "")
        ));
        // A literal block there is checked as a task's, as it was.
        err(
            &format!(
                "{other}{counter}p {}\n",
                call.replace("(&f)", " { c.bump }")
            ),
            "no overload of",
        );
    }
    // #2013: a result type not decided yet where the procedure is passed
    // may be decided later as one that is not Shareable: refused, as a
    // task block's is. `Task.blocking` by this rule; the two `spawn`s by
    // the bound of their result, one error each.
    let cell = "class Box\n  def initialize; end\nend\nclass Cell[T]\n  var @v: T? = nil\n  def initialize; end\n  def set(x: T)\n    @v = x\n  end\nend\ndef id[T](g: shareable () -> T) -> shareable () -> T = g\n";
    let undecided = "the type of the result of a procedure run in a task is not yet known here";
    for (made, used) in [
        ("Cell.new", "c.set(Box.new)"),
        ("Cell.new", "c.set(1)"),
        ("[Cell.new]", "c[0].set(Box.new)"),
        ("Cell.new", "p c"),
        ("[]", "zs: Array[Box] = c\np zs"),
        ("[]", "p c.push(Box.new).size"),
    ] {
        let errors = diagnostics(&format!(
            "{cell}f = id(-> {{ {made} }})\nc = Task.blocking(&f)\n{used}\n"
        ));
        assert_eq!(errors.len(), 1, "{made}, {used}: {errors:?}");
        assert!(errors[0].contains(undecided), "{made}, {used}: {errors:?}");
    }
    for call in [
        "Task.spawn(&f).await",
        "Task.scope { |s| s.spawn(&f).await }",
    ] {
        let errors = diagnostics(&format!(
            "{cell}f = id(-> {{ Cell.new }})\nc = {call}\nc.set(Box.new)\n"
        ));
        assert_eq!(errors.len(), 1, "{call}: {errors:?}");
        assert!(
            errors[0].contains("not yet fully known here, but it must be Shareable"),
            "{call}: {errors:?}"
        );
    }
    // (A lambda passed as it is written.)
    let errors = diagnostics(&format!(
        "{cell}c = Task.blocking(&-> {{ Cell.new }})\nc.set(Box.new)\n"
    ));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].contains(undecided), "{errors:?}");
    // (With another candidate, and in the block of an overloaded call:
    // refused once, by the pass that decides no more.)
    let other = "extension Task[T]\n  def self.blocking(x: Int, &b: () -> Int) -> Int = x\nend\n";
    let errors = diagnostics(&format!(
        "{other}{cell}f = id(-> {{ Cell.new }})\nc = Task.blocking(&f)\nc.set(Box.new)\n"
    ));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].contains(undecided), "{errors:?}");
    let errors = diagnostics(&format!("{cell}f = id(-> {{ Cell.new }})\ncs = [1].map {{ |i| Task.blocking(&f) }}\ncs[0].set(Box.new)\n"));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].contains(undecided), "{errors:?}");
    // An empty literal a lambda written at the call ends with is decided
    // as holding nothing, as a task block's is: no variable has held it,
    // so nothing can add to what the task made. (A procedure a variable
    // held is refused, above.) A call with another candidate takes it the
    // same way, and one in the block of an overloaded call.
    ok(&format!(
        "{cell}p Task.blocking(&-> {{ [] }}).size, Task.blocking(&-> {{ {{}} }}).size\n"
    ));
    ok(&format!("{cell}p Task.blocking(&id(-> {{ [] }})).size\n"));
    // (The two `spawn`s bound their result by Shareable, and the bound
    // refuses one not decided, as before.)
    for call in [
        "Task.spawn(&-> { [] }).await",
        "Task.scope { |s| s.spawn(&-> { [] }).await }",
    ] {
        let errors = diagnostics(&format!("p {call}.size\n"));
        assert_eq!(errors.len(), 1, "{call}: {errors:?}");
        assert!(
            errors[0].contains("is an `Array` not yet fully known here, but it must be Shareable"),
            "{call}: {errors:?}"
        );
    }
    ok(&format!("{other}p Task.blocking(&-> {{ [] }}).size\n"));
    ok("p [1].map { |i| Task.blocking(&-> { [] }).size }\n");
    // (Decided where it is passed: accepted, or refused for what it is.)
    ok(&format!(
        "{cell}f = id(-> {{ [1] }})\np Task.blocking(&f).size\n"
    ));
    ok(&format!(
        "{cell}f: shareable () -> Array[Int] = -> {{ [] }}\np Task.blocking(&f).size\n"
    ));
    err(
        &format!("{cell}f = id(-> {{ Cell[Int].new }})\nc = Task.blocking(&f)\n"),
        "a procedure run in a task returns the non-shareable type Cell[Int]",
    );
    // #2016: a procedure whose static type is a type parameter is one of
    // each of the parameter's procedure bounds: its result is the bound's.
    // The three methods, a bound that is `shareable` or not, a result that
    // is Shareable, is not, is a type parameter (bounded by Shareable or
    // not), or `Void`.
    for call in [
        "Task.blocking(&f)",
        "Task.spawn(&f).await",
        "Task.scope { |s| s.spawn(&f).await }",
    ] {
        let program = |shareable: &str, params: &str, result: &str, lambda: &str, given: &str| {
            format!("{cell}def run[{params}F <: {shareable}() -> {result}](f: F) -> {result} = {call}\ng: {shareable}() -> {given} = {lambda}\np run(g)\n")
        };
        ok(&program("shareable ", "", "Int", "-> { 1 }", "Int"));
        ok(&program(
            "shareable ",
            "R <: Shareable, ",
            "R",
            "-> { 1 }",
            "Int",
        ));
        for (params, result) in [("", "Cell[Box]"), ("R, ", "R")] {
            let errors = diagnostics(&program(
                "shareable ",
                params,
                result,
                "-> { Cell[Box].new }",
                "Cell[Box]",
            ));
            assert_eq!(errors.len(), 1, "{call}, {result}: {errors:?}");
            assert!(
                errors[0].contains(&format!(
                    "a procedure run in a task returns the non-shareable type {result}"
                )),
                "{call}, {result}: {errors:?}"
            );
        }
        ok(&format!("def run[F <: shareable () -> Void](f: F)\n  {call}\nend\ng: shareable () -> Void = -> {{ puts \"x\" }}\nrun(g)\n"));
        // (A bound that is not `shareable` does not fit the block at all.)
        for (params, result, lambda, given) in [
            ("", "Int", "-> { 1 }", "Int"),
            ("", "Cell[Box]", "-> { Cell[Box].new }", "Cell[Box]"),
            ("R, ", "R", "-> { 1 }", "Int"),
        ] {
            err(
                &program("", params, result, lambda, given),
                "block argument has type F but shareable () -> ",
            );
        }
    }
    // (Two procedure bounds: one whose result is Shareable is enough, as
    // the value is a procedure of each.)
    ok(&format!("{cell}def run[F <: shareable () -> Object & shareable () -> Int](f: F) -> Int = Task.blocking(&f)\ng: shareable () -> Int = -> {{ 1 }}\np run(g)\n"));
    // (No bound's result Shareable: refused for the first. A bound that
    // is not a procedure type beside it, a chain of parameters, and a
    // class's parameter are read the same way.)
    for (decl, result) in [
        ("def run[F <: shareable () -> Object & shareable () -> Cell[Box]](f: F) -> Object = Task.blocking(&f)", "Object"),
        ("def run[F <: Object & shareable () -> Cell[Box]](f: F) -> Cell[Box] = Task.blocking(&f)", "Cell[Box]"),
        ("def run[F <: shareable () -> Cell[Box], G <: F](f: G) -> Cell[Box] = Task.blocking(&f)", "Cell[Box]"),
        ("class K[F <: shareable () -> Cell[Box]]\n  @f: F\n  def initialize(@f: F); end\n  def run -> Cell[Box]\n    f = @f\n    Task.blocking(&f)\n  end\nend", "Cell[Box]"),
    ] {
        err(
            &format!("{cell}{decl}\n"),
            &format!("a procedure run in a task returns the non-shareable type {result}"),
        );
    }
    // A value that is one of several procedures returns what one of them
    // does: a union's members' results, a type parameter among the
    // members and a parameter bounded by a union included. (A `spawn`
    // needs its type argument written for a union of procedures, and the
    // bound then refuses the written type, #2019.)
    for (call, refusal) in [
        (
            "Task.blocking(&f)",
            "a procedure run in a task returns the non-shareable type Cell[Box] | Int",
        ),
        (
            "Task.spawn[Cell[Box] | Int](&f).await",
            "type argument Cell[Box] | Int for `R` does not satisfy the bound Shareable",
        ),
        (
            "Task.scope { |s| s.spawn[Cell[Box] | Int](&f).await }",
            "type argument Cell[Box] | Int for `T` does not satisfy the bound Shareable",
        ),
    ] {
        for decl in [
            format!("def run(f: (shareable () -> Cell[Box]) | (shareable () -> Int)) -> Cell[Box] | Int = {call}"),
            format!("def run[F <: shareable () -> Cell[Box]](f: F | (shareable () -> Int)) -> Cell[Box] | Int = {call}"),
            format!("type U = (shareable () -> Cell[Box]) | (shareable () -> Int)\ndef run[F <: U](f: F) -> Cell[Box] | Int = {call}"),
        ] {
            let errors = diagnostics(&format!("{cell}{decl}\n"));
            assert_eq!(errors.len(), 1, "{decl}: {errors:?}");
            assert!(errors[0].contains(refusal), "{decl}: {errors:?}");
        }
    }
    ok("def run(f: (shareable () -> String) | (shareable () -> Int)) -> String | Int = Task.blocking(&f)\ng: shareable () -> Int = -> { 1 }\np run(g)\n");
    ok("def run(f: (shareable () -> String) | (shareable () -> Int)) -> String | Int = Task.spawn[String | Int](&f).await\ng: shareable () -> Int = -> { 1 }\np run(g)\n");
    ok("def run(f: (shareable () -> Nothing) | (shareable () -> Int)) -> Int = Task.blocking(&f)\ng: shareable () -> Int = -> { 1 }\np run(g)\n");
    // (A bound that names its own parameter in a union says nothing of a
    // result, and the reading ends: the other bound decides.)
    for call in [
        "Task.blocking(&f)",
        "Task.spawn(&f).await",
        "Task.scope { |s| s.spawn(&f).await }",
    ] {
        ok(&format!("type U[X] = X | (shareable () -> Int)\ndef run[F <: U[F] & shareable () -> Int](f: F) -> Int = {call}\ng: shareable () -> Int = -> {{ 1 }}\np run(g)\n"));
        err(
            &format!("{cell}type U[X] = X | (shareable () -> Int)\ndef run[F <: U[F] & shareable () -> Cell[Box]](f: F) -> Cell[Box] = {call}\n"),
            "a procedure run in a task returns the non-shareable type Cell[Box]",
        );
    }
    // (A member `Nothing` beside a procedure takes nothing from the
    // procedure's result.)
    err(
        &format!("{cell}def run(f: (shareable () -> Cell[Box]) | Nothing) -> Cell[Box] = Task.blocking(&f)\n"),
        "a procedure run in a task returns the non-shareable type Cell[Box]",
    );
    // (An argument that has no value says nothing of a result, and is
    // not refused for the call's own, not decided.)
    ok("def die -> Nothing = raise \"x\"\ndef run\n  Task.blocking(&die)\n  nil\nend\np 1\n");
    // #2019: a type argument written at the call of a `spawn` is held to
    // the method's bound, whatever the procedure returns: one not decided
    // yet (a `Cell` came out), a Shareable one, one that is not (one error,
    // the bound's).
    for (call, param) in [
        ("Task.spawn[Object](&f).await", "R"),
        ("Task.scope { |s| s.spawn[Object](&f).await }", "T"),
    ] {
        for f in ["id(-> { [Cell.new] })", "-> { 1 }"] {
            let errors = diagnostics(&format!(
                "{cell}g: shareable () -> Int = -> {{ 1 }}\nf = {}\nx = {call}\np x\n",
                if f.starts_with("id") { f } else { "g" }
            ));
            assert_eq!(errors.len(), 1, "{call}, {f}: {errors:?}");
            assert!(
                errors[0].contains(&format!(
                    "type argument Object for `{param}` does not satisfy the bound Shareable"
                )),
                "{call}, {f}: {errors:?}"
            );
        }
        let wide = call.replace("[Object]", "[Cell[Box]]");
        let errors = diagnostics(&format!(
            "{cell}f: shareable () -> Cell[Box] = -> {{ Cell[Box].new }}\nx = {wide}\np x\n"
        ));
        assert_eq!(errors.len(), 1, "{wide}: {errors:?}");
        assert!(
            errors[0].contains(&format!(
                "type argument Cell[Box] for `{param}` does not satisfy the bound Shareable"
            )),
            "{wide}: {errors:?}"
        );
        // (A Shareable one, wider than the procedure's result or not.)
        for arg in ["Int", "Int | String"] {
            ok(&format!(
                "f: shareable () -> Int = -> {{ 1 }}\np {}\n",
                call.replace("Object", arg)
            ));
        }
    }
    // (`Task.blocking` bounds nothing: the procedure's result is what
    // passes, whatever type the call names.)
    ok("f: shareable () -> Int = -> { 1 }\np Task.blocking[Object](&f)\n");
    // An extension's own `spawn` or `blocking` on `Task` or `Task::Scope`
    // runs its block itself: no task, so neither refusal, for `&f` and for
    // a literal block. (The fixture `task_named_extension_methods_2008`
    // runs them.)
    let boxc =
        "class Box\n  var @n: Int = 0\n  def bump -> Int\n    @n += 1\n  end\nend\nbx = Box.new\n";
    for (ext, call) in [
        ("extension Task::Scope\n  def spawn(x: Int, &b: () -> Box) -> Int = b.call.bump + x\nend\n", "Task.scope { |s| s.spawn(1, BLOCK) }"),
        ("extension Task[T]\n  def self.spawn(x: Int, &b: () -> Box) -> Int = b.call.bump + x\nend\n", "Task.spawn(1, BLOCK)"),
        ("extension Task[T]\n  def self.blocking(x: Int, &b: () -> Box) -> Int = b.call.bump + x\nend\n", "Task.blocking(1, BLOCK)"),
    ] {
        ok(&format!("{ext}{boxc}f = -> {{ bx }}\np {}\n", call.replace("BLOCK", "&f")));
        ok(&format!("{ext}{boxc}p {}\n", call.replace(", BLOCK)", ") { bx }")));
    }
    // One that passes its block on to the native method is refused there.
    err(
        &format!("extension Task::Scope\n  def spawn(x: Int, &b: () -> Int) -> Int\n    t = spawn(&b)\n    t.await + x\n  end\nend\n{counter}f = -> {{ c.bump }}\nTask.scope {{ |s| s.spawn(1, &f) }}\n"),
        "`Task::Scope#spawn` runs the block in a task: pass a `shareable () -> Int`",
    );
    // (The methods `runs_block_in_task` names are natives, the rows above
    // for three of them; the fourth is the library's own.)
    assert!(PRELUDE_SOURCE.contains("native def self.__spawn_service["));
    // A refusal inside a block does not make the enclosing call's overload
    // unfit (decided 2026-12-22, #2008): the overload whose block gets a
    // procedure that is not `shareable` fits `go(1)`, and the call in the
    // block is refused; with no argument to tell the overloads apart, the
    // call is ambiguous.
    let go = "class C\n  def initialize; end\n  def go(a: Int, &b: (() -> Int) -> Int) -> Int = b.call(-> { 1 })\n  def go(a: Float, &b: (shareable () -> Int) -> Int) -> Int = b.call(-> { 2 })\nend\n";
    let errors = diagnostics(&format!("{go}p C.new.go(1) {{ |x| Task.blocking(&x) }}\n"));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0]
            .contains("`Task.blocking` runs the block in a task: pass a `shareable () -> Int`"),
        "{errors:?}"
    );
    ok(&format!(
        "{go}p C.new.go(1.5) {{ |x| Task.blocking(&x) }}\n"
    ));
    // (With the refusal of the first declared overload's check, which is
    // the one kept: its block would give a `Box` out of the task.)
    let errors = diagnostics(
        "class Box\n  def initialize; end\nend\nclass C\n  def initialize; end\n  def go(&b: (shareable () -> Box) -> Box) -> Int = 1\n  def go(&b: (shareable () -> Int) -> Int) -> Int = 2\nend\np C.new.go { |x| Task.blocking(&x) }\n",
    );
    assert_eq!(errors.len(), 2, "{errors:?}");
    assert!(
        errors[0].contains("the call of `go` is ambiguous"),
        "{errors:?}"
    );
    assert!(
        errors[1].contains("a procedure run in a task returns the non-shareable type Box"),
        "{errors:?}"
    );
    // `Task.timeout` runs its block while the caller waits, on its
    // worker: no Shareable captures, as for a literal there.
    ok(&format!(
        "{counter}f = -> {{ c.bump }}\np Task.timeout(1.second, &f)\n"
    ));
    // A block given where a `shareable` procedure type is expected cannot
    // `return` or `break` (it may run in another task, or after its
    // method has returned); `next` gives its value, and a `shareable`
    // lambda's `return` is its own. A task's keeps its wording.
    let run = "def run(&job: shareable (Int) -> Int) -> Int = job.call(1)\n";
    err(
        &format!("{run}def f -> Int\n  run {{ |x| return 5 }}\nend\n"),
        "`return` cannot leave a shareable block: it may run in another task or after its method has returned; use `next value`",
    );
    err(
        &format!("{run}def g -> Int\n  run {{ |x| break }}\nend\n"),
        "`break` cannot leave a shareable block",
    );
    ok(&format!("{run}def h -> Int = run {{ |x| next x + 1 }}\nl: shareable () -> Int = -> {{ return 3 }}\np h + l.call\n"));
    err(
        "def f -> Int\n  Task.spawn { return 1 }\n  0\nend\n",
        "`return` in a task's block",
    );
    // A parameter of a `shareable` procedure type refuses another.
    err(
        &format!("{counter}def run(&job: shareable () -> Int) -> Int = job.call\nf = -> {{ c.bump }}\np run(&f)\n"),
        "block argument has type () -> Int but shareable () -> Int was expected",
    );
}

#[test]
fn an_at_exit_block_captures_shareable_values() {
    // It runs after the main code, outside every task, while other
    // tasks may still run (docs/04 §1): a shareable block.
    let counter = "class C\n  var @n: Int = 0\n  def bump -> Int\n    @n += 1\n  end\nend\n";
    err(
        &format!("{counter}c = C.new\nat_exit {{ c.bump }}\n"),
        "`c` has the non-shareable type C and cannot be captured by a shareable procedure",
    );
    ok("n = Atom.new(0)\nio = STDOUT\nat_exit { io.puts(n.get.to_s) }\nn.set(3)\n");
    err(
        "def f -> Int\n  at_exit { return }\n  0\nend\n",
        "`return` cannot leave a shareable block",
    );
    err(
        "at_exit { break }\n",
        "`break` cannot leave a shareable block",
    );
}

#[test]
fn shareable_procedures() {
    let run = "def run(&h: shareable () -> Void) -> Void\n  Task.spawn { h.call }.await\nend\n";
    // A block or lambda where one is expected captures by value, like a
    // `spawn` block: Shareable values, no assignment.
    ok(&format!("{run}x = 1\nrun {{ puts x }}"));
    ok(&format!(
        "{run}f: shareable (Int) -> Int = ->(n: Int) {{ n + 1 }}\nTask.spawn {{ f.call(1) }}"
    ));
    ok(&format!(
        "{run}def opt(f: (shareable () -> Void)? = nil) -> (shareable () -> Void)? = f\nopt(f: ->() {{ puts 1 }})"
    ));
    err(
        &format!("{run}n = 0\nrun {{ n += 1 }}"),
        "cannot assign to `n` from a shareable procedure",
    );
    err(
        &format!("{run}b = Array::Builder[Int].new\nrun {{ b << 1 }}"),
        "cannot be captured by a shareable procedure",
    );
    // A shareable procedure is a procedure, not the reverse; only a
    // shareable one crosses to a task.
    ok("f: shareable () -> Int = ->() { 1 }\ng: () -> Int = f");
    err(
        "g = ->() { 1 }\nf: shareable () -> Int = g",
        "cannot assign () -> Int to `f` of type shareable () -> Int",
    );
    err(
        "g = ->() { 1 }\nTask.spawn { g.call }",
        "non-shareable type () -> Int",
    );
}

#[test]
fn a_yield_from_a_task_or_shareable_procedure_needs_a_shareable_block() {
    // `yield` runs the method's block, a capture as `blk.call` is: from a
    // block that may run on another task, only a `shareable` one (#739).
    let fix = "declare it `&blk: shareable () -> Int` to let it";
    for (body, what) in [
        ("Task.spawn { yield }.await", "a `Task.spawn` block"),
        ("Task.blocking { yield }", "a `Task.spawn` block"),
        (
            "h: shareable () -> Int = -> { yield }\n  h.call",
            "a shareable procedure",
        ),
        (
            "Task.spawn { r = 0\n    [1].each { |_x| r = yield }\n    r }.await",
            "a `Task.spawn` block",
        ),
    ] {
        err(
            &format!("def outer(&blk: () -> Int) -> Int\n  {body}\nend\np outer {{ 7 }}\n"),
            &format!(
                "`yield` in {what} runs the method's block, which is not shareable and cannot be captured by {what}; {fix}"
            ),
        );
    }
    // A shareable block passed on: the block of a shareable parameter.
    err(
        "def run(&h: shareable () -> Int) -> Int = h.call\ndef outer(&blk: () -> Int) -> Int = run { yield }\np outer { 7 }\n",
        &format!(
            "`yield` in a shareable procedure runs the method's block, which is not shareable and cannot be captured by a shareable procedure; {fix}"
        ),
    );
    // The issue's: a lambda returned, then called from another task.
    err(
        "def outer(&blk: () -> Int) -> shareable () -> Int\n  -> { yield }\nend\nh = outer { 1 }\np Task.spawn { h.call }.await\n",
        "`yield` in a shareable procedure runs the method's block",
    );
    // An anonymous block: named first, as in any closure that may run
    // later (one error).
    err(
        "def outer(&: () -> Int) -> Int\n  Task.spawn { yield }.await\nend\np outer { 7 }\n",
        "`yield` in a closure that may run later",
    );
    // Even a `shareable` anonymous one: it is not kept past the call.
    err(
        "def outer(&: shareable () -> Int) -> shareable () -> Int\n  -> { yield }\nend\np outer { 7 }.call\n",
        "`yield` in a closure that may run later",
    );
    err(
        "def outer(&: shareable () -> Int) -> Int\n  Task.spawn { yield }.await\nend\np outer { 7 }\n",
        "`yield` in a closure that may run later",
    );
    // A `shareable` block: `yield` is its capture, as `blk.call` is.
    ok("def outer(&blk: shareable () -> Int) -> Int\n  Task.spawn { yield }.await + Task.blocking { yield }\nend\np outer { 7 }\n");
    ok("def outer(&blk: shareable (Int) -> Int) -> shareable () -> Int\n  -> { yield 2 }\nend\np outer { |x| x * 3 }.call\n");
    // Outside such a block, as before.
    ok("def outer(&blk: () -> Int) -> Int\n  [1].map { |_x| yield }.sum\nend\np outer { 7 }\n");
}

#[test]
fn narrowing_after_while() {
    // The loop ends with its condition false: `w` is not nil after it.
    ok("def f -> Int\n  w: Int? = nil\n  i = 0\n  while w.nil?\n    i += 1\n    w = i if i > 2\n  end\n  w\nend");
    // Unless a `break` can leave it first.
    err(
        "def f(n: Int) -> Int\n  w: Int? = nil\n  i = 0\n  while w.nil?\n    i += 1\n    break if i > n\n    w = i if i > 2\n  end\n  w\nend",
        "returns Int but its body has type Int?",
    );
}

#[test]
fn control_flow() {
    ok("x = if true then 1 else 2 end\nputs x + 1");
    ok("def f(b: Bool) -> Int | String\n  if b then 1 else \"s\" end\nend");
    ok("def f(n: Int) -> String\n  case n\n  when 1 then \"one\"\n  when 2, 3 then \"few\"\n  else \"many\"\n  end\nend");
    ok("begin\n  raise ArgumentError, \"x\"\nrescue ArgumentError => e\n  puts e.message\nensure\n  puts \"done\"\nend");
    err("raise 1", "cannot raise Int");
    err("raise String", "`String` is not an exception class");
    // A type parameter bounded by an exception class can be raised.
    ok("def f[E <: Exception](e: E) -> Nothing = raise e");
    ok("extension Result[T, E <: Exception]\n  def get! -> T\n    case self\n    in Result::Ok(value:) then value\n    in Result::Err(error:) then raise error\n    end\n  end\nend");
    ok("class H[E <: Exception]\n  @e: E\n  def initialize(@e: E)\n  end\n  def go -> Nothing = raise @e\nend");
    ok("def f[T](x: T) -> Void\n  case x\n  in IOError then raise x\n  else nil\n  end\nend");
    ok("def f[E <: Exception](e: E, b: Bool) -> Nothing\n  x = b ? e : IOError.new(\"io\")\n  raise x\nend");
    err(
        "def f[E](e: E, b: Bool) -> Nothing\n  x = b ? e : IOError.new(\"io\")\n  raise x\nend",
        "cannot raise",
    );
    err("def f[E](e: E) -> Nothing = raise e", "cannot raise E");
    err(
        "def f[E <: Comparable[E]](e: E) -> Nothing = raise e",
        "cannot raise E",
    );
    err(
        "def f[E <: Exception](e: E) -> Nothing = raise e, \"m\"",
        "`raise` with an exception object takes no second argument",
    );
    ok("i = 0\nwhile i < 3\n  i += 1\n  next if i == 1\n  break if i == 2\nend");
    err("break", "`break` outside of a loop or block");
    ok("loop do\n  break\nend");
    ok("def f -> Nothing\n  loop do\n    puts \"x\"\n  end\nend");
    ok("v = [1, \"a\"]\ncase v\nin [Int => n, String => s] then puts n + s.size\nelse puts \"other\"\nend");
    ok("a, b = 1, 2\nputs a + b");
    ok("def pair -> [Int, String] = [1, \"a\"]\nn, s = pair\nputs n + s.size");
    ok("xs = [1, 2, 3]\nfirst, *rest = xs\nputs first + rest.size");
    ok("x = 5\nputs \"big\" if x > 3");
    ok("s = \"a\"\nmsg = \"value: #{s} #{1 + 2}\"\nputs msg");
}

#[test]
fn module_contracts() {
    // A concrete class must implement the abstract methods it includes.
    err(
        "module M\n  abstract def zero -> Int\nend\nclass A\n  include M\nend",
        "`A` must implement `zero` (abstract in `M`)",
    );
    ok("module M\n  abstract def zero -> Int\nend\nclass A\n  include M\n  def zero -> Int = 0\nend\nputs A.new.zero");
    // ... unless it is abstract itself; its concrete subclasses must.
    ok("module M\n  abstract def zero -> Int\nend\nabstract class A\n  include M\nend\nclass B < A\n  def zero -> Int = 0\nend\nputs B.new.zero");
    err(
        "module M\n  abstract def zero -> Int\nend\nabstract class A\n  include M\nend\nclass B < A\nend",
        "`B` must implement `zero`",
    );
    // Data types and variants too.
    err(
        "module M\n  abstract def zero -> Int\nend\ndata P(x: Int)\n  include M\nend",
        "`P` must implement `zero`",
    );
    // An extension that includes the module supplies the implementation;
    // for a module the class includes itself, the class does (rule A).
    ok("module M\n  abstract def zero -> Int\nend\nclass A\nend\nextension A\n  include M\n  def zero -> Int = 0\nend\nputs A.new.zero");
    err(
        "module M\n  abstract def zero -> Int\nend\nclass A\n  include M\nend\nextension A\n  def zero -> Int = 0\nend\nputs A.new.zero",
        "`A` has `M#zero` from the module `M` it includes itself, so it is implemented in `A`",
    );
    // A module's abstract class methods are class-side contracts of the
    // classes including it.
    err(
        "module M\n  abstract def self.zero -> Int\n  def self.one -> Int = zero + 1\nend\nclass A\n  include M\nend",
        "`A` must implement `self.zero` (abstract in the included module `M`)",
    );
    ok("module M\n  abstract def self.zero -> Int\n  def self.one -> Int = zero + 1\nend\nclass A\n  include M\n  def self.zero -> Int = 5\nend\nputs A.one");
    // Including a namespace of constants and types adds nothing; one
    // with class methods adds them (#494).
    ok("module NS\n  def self.f -> Int = 1\nend\nclass A\n  include NS\nend\nputs A.f");
    warns(
        "module NS\n  X = 1\nend\nclass A\n  include NS\nend",
        "`NS` has no methods, so including it adds nothing",
    );
    // Marker modules are fine.
    ok("module Marker\nend\nclass A\n  include Marker\nend\nputs 1");
}

#[test]
fn deinitialize_declarations() {
    ok("class R\n  def deinitialize\n    puts 1\n  end\nend");
    err(
        "module Cleanup\n  def deinitialize -> Void = nil\nend\nclass R\n  include Cleanup\nend",
        "a module cannot declare `deinitialize`",
    );
    err(
        "class R\n  def deinitialize(x: Int) = nil\nend",
        "`deinitialize` takes no parameters",
    );
    err(
        "data D(x: Int)\n  def deinitialize = nil\nend",
        "`deinitialize` can only be defined in a class (not",
    );
    err(
        "extension String\n  def deinitialize = nil\nend",
        "`deinitialize` can only be defined in a class (not",
    );
}

/// The calls among `src`'s top-level statements (by statement index)
/// whose literal block the checker counts as kept within the call
/// (`Output::block_kept_within_call`, #1292).
fn kept_within_call(src: &str) -> Vec<usize> {
    let prelude = parse(PRELUDE_SOURCE);
    let base = unit_base(0);
    let parsed = parse_with_bases(src, base, base);
    let (checked, diags) = check(&prelude.program, &parsed.program);
    assert!(
        diags.iter().all(|(_, d)| !d.is_error()),
        "errors for {src:?}: {diags:?}"
    );
    let out = checked.expect("checked").output;
    (parsed.program.body.iter().enumerate())
        .filter(|(_, e)| out.block_kept_within_call.contains(&e.id))
        .map(|(i, _)| i)
        .collect()
}

#[test]
fn which_literal_blocks_are_kept_within_their_call() {
    // A method with an anonymous block (`&:`), statically or through
    // dispatch (an override may not name it), and a native that keeps no
    // block: kept. A named block, a task's, a shareable one, and a native
    // not listed: may outlive the call.
    let src = concat!(
        "def yields(&: () -> Int) -> Int = yield\n",
        "def keeps(&blk: () -> Int) -> Int = blk.call\n",
        "def shares(&: shareable () -> Int) -> Int = yield\n",
        "class A\n",
        "  def run(&: () -> Int) -> Int = yield\n",
        "end\n",
        "class B < A\n",
        "  override def run(&: () -> Int) -> Int = yield + 1\n",
        "end\n",
        "LOCAL = Task::Local[Int].new(0)\n",
        "a: A = B.new\n",
        "yields { 1 }\n",
        "keeps { 1 }\n",
        "shares { 1 }\n",
        "a.run { 1 }\n",
        "LOCAL.with(1) { 2 }\n",
        "[1].each { |x| x }\n",
        "Task.spawn { 1 }\n",
    );
    let body_at = |stmt: &str| -> usize {
        src.lines()
            .filter(|l| !l.starts_with(' ') && !l.starts_with("end"))
            .position(|l| l.starts_with(stmt))
            .unwrap_or_else(|| panic!("no {stmt}"))
    };
    let kept = kept_within_call(src);
    for (stmt, expected) in [
        ("yields {", true),
        ("keeps {", false),
        ("shares {", false),
        ("a.run {", true),
        ("LOCAL.with", true),
        ("[1].each", false),
        ("Task.spawn", false),
    ] {
        assert_eq!(kept.contains(&body_at(stmt)), expected, "{stmt}: {kept:?}");
    }
}

/// The records a block's or an argument's check leaves in the tables the
/// lowering reads, for `a_losing_overloads_check_leaves_no_record`.
fn trial_records(src: &str) -> String {
    let prelude = parse(PRELUDE_SOURCE);
    let base = unit_base(0);
    let parsed = parse_with_bases(src, base, base);
    let (checked, diags) = check(&prelude.program, &parsed.program);
    let errors: Vec<_> = diags.iter().filter(|(_, d)| d.is_error()).collect();
    assert!(errors.is_empty(), "errors for {src:?}: {errors:?}");
    let out = checked.expect("checked").output;
    fn sorted<T: std::fmt::Debug>(items: impl Iterator<Item = T>) -> Vec<String> {
        let mut v: Vec<String> = items.map(|x| format!("{x:?}")).collect();
        v.sort();
        v
    }
    format!(
        "bang_assign {:?}\nblock_destructure {:?}\nshareable_procs {:?}\nplain_reads {:?}\nreleased_stmts {:?}\nop_targets {:?}",
        sorted(out.bang_assign.iter()),
        sorted(out.block_destructure.iter()),
        sorted(out.shareable_procs.iter()),
        sorted(out.plain_reads.iter()),
        sorted(out.released_stmts.iter()),
        sorted(out.op_targets.iter()),
    )
}

/// #2005: a call checked with an overload that loses records what it
/// records with that overload out of the way. The loser takes the same
/// first argument as the winner, so that it is tried wherever it is
/// declared, and fails in its block or on a later argument; "out of the
/// way" is the same program with its first parameter a class the argument
/// is not (the same nodes).
#[test]
fn a_losing_overloads_check_leaves_no_record() {
    let pre = "class Zz\nend\nclass Res\n  @n: Int\n  def initialize(@n: Int); end\n  def nn -> Int = @n\n  def deinitialize\n    print \"\"\n  end\nend\ndata Own(r: Res)\n  def add(k: Int) -> Own = Own.new(Res.new(@r.nn + k))\nend\nclass Acc\n  def initialize; end\n  def +(k: Int) -> Acc = self\nend\nclass Bang\n  var @n: Int = 0\n  def initialize; end\n  def add!(k: Int) -> Bang\n    @n += k\n    self\n  end\nend\n";
    // (The record, the winner, the loser, the call.)
    let cases = [
        // `x.add!(5)` assigns on an `Own` and calls on a `Bang`.
        (
            "bang_assign",
            "def go(a: Int, &blk: (Bang) -> Object) -> Int = 1",
            "def go(a: LOSER, b: Int = 0, &blk: (Own) -> String) -> Int = 2",
            "H.new.go(1) { |x| x.add!(5); 1 }",
        ),
        // The statement makes a value nobody reads as a call only.
        (
            "temp_stmts",
            "def go(a: Int, &blk: (Own) -> Object) -> Int = 1",
            "def go(a: LOSER, b: Int = 0, &blk: (Bang) -> String) -> Int = 2",
            "H.new.go(1) { |x| x.add!(5); 1 }",
        ),
        (
            "block_destructure",
            "def go(a: Int, &blk: (Int, Int) -> Object) -> Int = 1",
            "def go(a: LOSER, b: Int = 0, &blk: ([Int, Int]) -> String) -> Int = 2",
            "H.new.go(1) { |k, v| k + v }",
        ),
        (
            "shareable_procs",
            "def go(a: Int, f: () -> Int, b: Int) -> Int = 1",
            "def go(a: LOSER, f: shareable () -> Int, b: String) -> Int = 2",
            "m = 1\nH.new.go(1, -> { m }, 2)",
        ),
        // The read of `x` in `x += 1` is plain where the release of its
        // value is not observed: an `Int`'s, not an `Acc`'s.
        (
            "elem_reads",
            "def go(a: Int, &blk: (Int) -> Object) -> Int = 1",
            "def go(a: LOSER, b: Int = 0, &blk: (Acc) -> String) -> Int = 2",
            "H.new.go(1) { |x| x += 1; 1 }",
        ),
        (
            "op_targets",
            "def go(a: Int, &blk: (Int) -> Object) -> Int = 1",
            "def go(a: LOSER, b: Int = 0, &blk: (Float) -> String) -> Int = 2",
            "H.new.go(1) { |x| x += 1; x }",
        ),
    ];
    for (record, winner, loser, call) in cases {
        for loser_first in [true, false] {
            let program = |first_param: &str| {
                let loser = loser.replace("LOSER", first_param);
                let (a, b) = if loser_first {
                    (loser.as_str(), winner)
                } else {
                    (winner, loser.as_str())
                };
                format!("{pre}class H\n  def initialize; end\n  {a}\n  {b}\nend\n{call}\n")
            };
            assert_eq!(
                trial_records(&program("Int")),
                trial_records(&program("Zz")),
                "{record}, the loser declared {}",
                if loser_first { "first" } else { "last" }
            );
        }
    }
    // A refusal recorded with a candidate's check (#2008's, of a procedure
    // that is not `shareable` given to a task) goes with the trial: the
    // losing overload's block gets such a procedure, the winner's a
    // `shareable` one.
    for (first, second) in [
        (
            "def go(a: Int, b: Int = 0, &blk: (() -> Int) -> String) -> Int = 2",
            "def go(a: Int, &blk: (shareable () -> Int) -> Object) -> Int = 1",
        ),
        (
            "def go(a: Int, &blk: (shareable () -> Int) -> Object) -> Int = 1",
            "def go(a: Int, b: Int = 0, &blk: (() -> Int) -> String) -> Int = 2",
        ),
    ] {
        ok(&format!("class H\n  def initialize; end\n  {first}\n  {second}\nend\np H.new.go(1) {{ |x| Task.blocking(&x) }}\n"));
    }
    // (Alone, the losing overload's block is refused for it.)
    err(
        "class H\n  def initialize; end\n  def go(a: Int, b: Int = 0, &blk: (() -> Int) -> Object) -> Int = 2\nend\np H.new.go(1) { |x| Task.blocking(&x) }\n",
        "`Task.blocking` runs the block in a task: pass a `shareable () -> Int`",
    );
    // The refusals of an abstract class as a class method's receiver and
    // as a `Type[T]` argument are the kept check's alone.
    let abstract_j = "abstract class J\n  def initialize; end\n  def self.run(a: Int) -> J = new\n  def self.run(a: String) -> Int = 1\n  def self.mk -> J = new\nend\nclass A1\n  def initialize; end\n  def bb[T <: J](t: Type[T]) -> Int\n    t.mk\n    1\n  end\nend\nclass A2\n  def initialize; end\n  def bb(t: Object) -> Int = 2\nend\n";
    for (winner, loser, call) in [
        (
            "def go(a: Int, &blk: (String) -> Object) -> Int = 1",
            "def go(a: Int, b: Int = 0, &blk: (Int) -> String) -> Int = 2",
            "p H.new.go(1) { |x| J.run(x) }",
        ),
        (
            "def go(a: Int, &blk: (A2) -> Object) -> Int = 1",
            "def go(a: Int, b: Int = 0, &blk: (A1) -> String) -> Int = 2",
            "p H.new.go(1) { |x| x.bb(J) }",
        ),
    ] {
        ok(&format!(
            "{abstract_j}class H\n  def initialize; end\n  {winner}\n  {loser}\nend\n{call}\n"
        ));
        ok(&format!(
            "{abstract_j}class H\n  def initialize; end\n  {loser}\n  {winner}\nend\n{call}\n"
        ));
        // (Alone, the losing overload's block is refused.)
        assert!(!diagnostics(&format!(
            "{abstract_j}class H\n  def initialize; end\n  {}\nend\n{call}\n",
            loser.replace("-> String)", "-> Object)")
        ))
        .is_empty());
    }
}

/// The top-level variables of `src` whose release may be observed.
fn lexical_vars(src: &str) -> Vec<u32> {
    let prelude = parse(PRELUDE_SOURCE);
    let base = unit_base(0);
    let parsed = parse_with_bases(src, base, base);
    let (checked, diags) = check(&prelude.program, &parsed.program);
    assert!(
        diags.iter().all(|(_, d)| !d.is_error()),
        "errors for {src:?}"
    );
    let out = checked.expect("checked").output;
    let mut slots: Vec<u32> = out
        .lexical_slots
        .iter()
        .filter(|(owner, _)| *owner == quarz_types::SelfOwner::Unit(1))
        .map(|(_, s)| *s)
        .collect();
    slots.sort_unstable();
    slots
}

#[test]
fn lexical_lifetimes_by_type() {
    // Values, collections of values and data of values are released at
    // their last use; objects (any class: a subclass may hold a socket or
    // define `deinitialize`), procedures, and what holds them, at the end
    // of the scope.
    assert_eq!(
        lexical_vars(
            "data P = (x: Int)\ndata Q = (o: Object)\n\
             a = 1\ns = \"x\"\nxs = [1]\np = P.new(1)\n\
             o = Object.new\nf = ->() { 1 }\nos = [Object.new]\nq = Q.new(Object.new)\nh = {a: f}"
        ),
        vec![4, 5, 6, 7, 8]
    );
    // A recursive data type holding nothing observable is not.
    assert_eq!(
        lexical_vars(
            "data Node = (rest: Node?, v: Int)\nn = Node.new(nil, 1)\n\
             enum T = Leaf(v: Int) | Two(l: T, r: T)\nt = T::Leaf.new(1)\n\
             enum U = Hold(o: Object) | Both(l: U, r: U)\nu = U::Hold.new(Object.new)"
        ),
        vec![2]
    ); // A task and a scope hold more than their type arguments say (a
       // failed task its exception, a scope its tasks), and so does what
       // holds them (#1247).
    assert_eq!(
        lexical_vars(
            "data D = (t: Task[Int])\n\
             n = 1\nt = Task.spawn { 1 }\nts = [t]\nd = D.new(t)\n\
             c = Channel[Int].new\na = Atom.new(1)\n\
             r = Task.scope { |sc| sc.spawn { 1 }.await }"
        ),
        vec![1, 2, 3]
    );
    assert_eq!(lexical_vars("x = 1\ns = Task.scope { |sc| sc }"), vec![1]);
}

/// #2081: a reference names the first method of the name that does not
/// require a block, whatever the order of the declarations, and is
/// refused when every one requires a block: the procedure's type cannot
/// say a block and `call` passes none. The accepted cells run in the
/// fixture `method_ref_block_2081`. Rows: the receiver (an instance, a
/// class object, a native's; a union has none), the forms the name has (only the
/// block one; the block one first; the block-less one first; an
/// optional block), the reference alone and given with `&`.
#[test]
fn a_reference_names_a_method_that_needs_no_block_2081() {
    let defs = "class C\n  def only(&: (Int) -> Void)\n    yield 1\n  end\n  def named(&b: (Int) -> Int) -> Int = b.call(1)\n  def self.conly(&: (Int) -> Void)\n    yield 1\n  end\n  def bf(&: (Int) -> Void)\n    yield 1\n  end\n  def bf -> Int = 1\n  def lf -> String = \"s\"\n  def lf(&: (Int) -> Void)\n    yield 1\n  end\n  def opt(&b: ((Int) -> Int)? = nil) -> Int = 0\nend\nclass D\n  def bf(&: (Int) -> Void)\n    yield 1\n  end\nend\n";
    let err = |src: &str, msg: &str| err(&format!("{defs}{src}"), msg);
    let ok = |src: &str| ok(&format!("{defs}{src}"));
    // Every method of the name requires a block.
    err(
        "r = C.new.:only",
        "only(&: (Int) -> Void) -> Void requires a block, which a reference cannot give it (in `.:only`): call it with its block where it is needed",
    );
    err(
        "r = C.new.:named",
        "requires a block, which a reference cannot give it (in `.:named`)",
    );
    err(
        "r = C.:conly",
        "requires a block, which a reference cannot give it (in `.:conly`)",
    );
    err(
        "p [C.new].map(&C.new.:only)",
        "requires a block, which a reference cannot give it (in `.:only`)",
    );
    err(
        "r = [1].:sort_by",
        "requires a block, which a reference cannot give it (in `.:sort_by`)",
    );
    // What refuses the name itself speaks first.
    err(
        "class I\n  def initialize(&b: (Int) -> Int)\n  end\nend\nr = I.new { |x| x }.:initialize",
        "`initialize` is called only by `new` and by `super` in `initialize` (in `.:initialize`)",
    );
    err(
        "class P\n  private def pb(&: (Int) -> Void)\n    yield 1\n  end\nend\nr = P.new.:pb",
        "`pb` is private (in `.:pb`)",
    );
    // The block-less form is the one named, declared first or second.
    ok("x: Int = C.new.:bf.call");
    ok("x: String = C.new.:lf.call");
    err(
        "x: String = C.new.:bf.call",
        "cannot assign Int to `x` of type String",
    );
    // A native's: the type is the block-less form's, an Enumerator.
    ok("e: Enumerator[Int] = [1, 2].:each.call");
    ok("e: Enumerator[Int] = 3.:times.call");
    // An optional block is left out, as in a call without one.
    ok("x: Int = C.new.:opt.call");
    // A union receiver has no reference, as before (the lookup is by
    // one class).
    err(
        "def g(u: C | D) -> Int = u.:bf.call",
        "undefined method `bf` for C | D",
    );
}

/// #2088: a method with a type parameter of its own has no reference: a
/// procedure value is not generic, and the parameter stayed in the
/// reference's type, where no call could meet it. Rows: the receiver (an
/// instance, a class object, a native's, a generic class's), the
/// reference alone and given with `&`; a method that only uses its
/// class's or its extension's parameters keeps its reference.
#[test]
fn a_reference_to_a_method_with_its_own_type_parameter_is_refused_2088() {
    let defs = "class C\n  def id[T](x: T) -> T = x\n  def self.mk[T](x: T) -> Array[T] = [x]\n  def two[A, B](a: A, b: B) -> A = a\n  def plain(x: Int) -> Int = x\nend\nclass G[E]\n  def initialize(@e: E); end\n  @e: E\n  def with[T](x: T) -> T = x\n  def get -> E = @e\nend\nmodule M\n  extension Array[E]\n    def firsts -> Array[E] = self\n  end\nend\nusing M\n";
    let err = |src: &str, msg: &str| err(&format!("{defs}{src}"), msg);
    let ok = |src: &str| ok(&format!("{defs}{src}"));
    err(
        "r = C.new.:id",
        "`id` has a type parameter of its own (`T`), which a reference cannot decide (in `.:id`): write a block that calls it",
    );
    err(
        "r = C.:mk",
        "`mk` has a type parameter of its own (`T`), which a reference cannot decide (in `.:mk`)",
    );
    err(
        "r = C.new.:two",
        "`two` has a type parameter of its own (`A`), which a reference cannot decide (in `.:two`)",
    );
    err(
        "r = G.new(1).:with",
        "`with` has a type parameter of its own (`T`), which a reference cannot decide (in `.:with`)",
    );
    err(
        "r = [9].:concat",
        "`concat` has a type parameter of its own (`U`), which a reference cannot decide (in `.:concat`)",
    );
    // (`push[U >: T]`: the lower bound decides nothing either; the
    // reference was `(U) -> Array[U]`.)
    err(
        "r = [1].:push",
        "`push` has a type parameter of its own (`U`), which a reference cannot decide (in `.:push`)",
    );
    err(
        "p [1].map(&C.new.:id)",
        "`id` has a type parameter of its own (`T`), which a reference cannot decide (in `.:id`)",
    );
    // The class's and the extension's parameters are the receiver's.
    ok("r: (Int) -> Int = C.new.:plain\np r.call(1)");
    ok("r: () -> Int = G.new(1).:get\np r.call");
    ok("r: () -> Array[Int] = [1].:reverse\np r.call");
    ok("r: () -> Array[Int] = [1].:firsts\np r.call");
}

#[test]
fn reraise_block_params_narrowing() {
    ok("begin\n  raise \"x\"\nrescue ArgumentError\n  raise\nend");
    ok("begin\n  raise \"x\"\nrescue => e\n  [1].each { |x| raise }\nend");
    err("raise", "a bare `raise` re-raises only inside `rescue`");
    err(
        "class A\n  private def f -> Int = 1\nend\np [A.new].map(&:f)",
        "`f` is private for A: `&:f` calls only public methods",
    );
    err(
        "class A\n  protected def f -> Int = 1\n  def g(xs: Array[A]) -> Array[Int] = xs.map(&:f)\nend",
        "`f` is protected for A: `&:f` calls only public methods",
    );
    // A method reference follows a call's visibility (#582): a private
    // method only on `self`, a protected one also from an instance of its
    // class.
    err(
        "class C\n  private def secret -> String = \"s\"\nend\nf = C.new.:secret\n",
        "`secret` is private (in `.:secret`): it is referenced only on `self`",
    );
    err(
        "class C\n  protected def p -> Int = 1\nend\nf = C.new.:p\n",
        "`p` is protected (in `.:p`)",
    );
    ok("class C\n  private def secret -> String = \"s\"\n  def own -> () -> String = self.:secret\n  protected def p -> Int = 1\n  def peer(o: C) -> () -> Int = o.:p\nend\n");
    // A built-in function is no method of the element.
    err("[1].each(&:puts)", "undefined method `puts` for Int");
    // `&:name` chooses as a call does: by the bounds of an extension's
    // parameters, and only a method callable with no argument or block.
    ok("p [[1.5]].map(&:sum), [[1]].map(&:sum), [1..3].map(&:size)");
    err(
        "p [\"a\"..\"b\"].map(&:size)",
        "`size` requires T to be Int (found String) (in `&:size`)",
    );
    err(
        "p [(\"a\"..\"b\")].sum(&:size)",
        "`size` requires T to be Int",
    );
    err(
        "p [[\"a\"]].map(&:sum)",
        "`sum` requires T to be Int (found String)",
    );
    err(
        "p(%w[ab].map(&:center))",
        "`center` needs an argument (`&:center` calls it with none)",
    );
    err(
        "p (\"a\"..\"b\").size",
        "`size` requires T to be Int (found String)",
    );
    err("1.puts", "undefined method `puts` for Int");
    warns(
        "xs = [1]\nxs.push(2)\np xs",
        "the result of `push` is discarded; Array is immutable",
    );
    warns(
        "xs = [1]\n[2].each { |x| xs.push(x) }",
        "assign it (`xs = xs.push(...)`, or `xs.push!(...)`)",
    );
    warns(
        "s = \"a\"\ns.upcase\np s",
        "assign it (`s = s.upcase`, or `s.upcase!`)",
    );
    no_warnings("xs = [1]\nxs.push!(2)\nys = xs.push(3)\nxs.each { |x| p x }\np ys");
    err(
        "class B[out T]\n  def put(x: T) -> Void = nil\nend",
        "`T` appears in a parameter position of `put`, against its variance in B",
    );
    err(
        "class B[in T]\n  def get -> T = raise \"x\"\nend",
        "`T` appears in a result position of `get`",
    );
    // The hint follows the variance (#1375): a covariant `T` where values
    // go in takes a `U >: T`, a contravariant one where they come out a
    // `U <: T`, and the form it advises is accepted. (An invariant
    // position takes the same, as `Inv[T]` does.)
    err(
        "class B[out T]\n  def put(x: T) -> Void = nil\nend",
        "against its variance in B (take a method type parameter such as `[U >: T]` instead)",
    );
    ok("class B[out T]\n  def put[U >: T](x: U) -> Void = nil\nend");
    err(
        "class Inv[T]\nend\nclass B[out T]\n  def put(r: Inv[T]) -> Void = nil\nend",
        "`T` appears in an invariant position of `put`, against its variance in B (take a method type parameter such as `[U >: T]` instead)",
    );
    // (An invariant class of its own: `Range[U]` needs `U <: Comparable[U]`,
    // #1514.)
    ok("class Inv[T]\nend\nclass B[out T]\n  def put[U >: T](r: Inv[U]) -> Void = nil\nend");
    err(
        "module C[in T]\n  abstract def cmp(o: T) -> Int\n  def clamp(a: T, b: T) -> Self | T = self\nend",
        "`T` appears in a result position of `clamp`, against its variance in C (take a method type parameter such as `[U <: T]` instead)",
    );
    ok("module C[in T]\n  abstract def cmp(o: T) -> Int\n  def clamp[U <: T](a: U, b: U) -> Self | U = self\nend");
    err(
        "class Inv[T]\nend\nmodule C[in T]\n  def clamp(r: Inv[T]) -> Self = self\nend",
        "`T` appears in an invariant position of `clamp`, against its variance in C (take a method type parameter such as `[U <: T]` instead)",
    );
    ok("class Inv[T]\nend\nmodule C[in T]\n  def clamp[U <: T](r: Inv[U]) -> Self | U = self\nend");
    // The old advice, `[U >: T]` for a contravariant `T`, is refused.
    err(
        "module C[in T]\n  def clamp[U >: T](a: U, b: U) -> Self | U = self\nend",
        "`T` appears in a result position of `clamp`",
    );
    err(
        "class B[out T]\n  var @x: T\n  def initialize(@x: T)\n  end\nend",
        "`T` appears in the `var` field `@x`",
    );
    // A value is one of its superclass and included modules: an upcast to
    // them must be sound.
    err(
        "class B[T]\n  var @x: T\n  def initialize(@x: T)\n  end\nend\nclass C[out T] < B[T]\n  def initialize(x: T)\n    super(x)\n  end\nend",
        "`T` appears in the type arguments of `B`",
    );
    err(
        "module M[T]\nend\nclass C[out T]\n  include M[T]\nend",
        "`T` appears in the type arguments of `M`",
    );
    // An immutable field is read as a result (its reader returns it).
    err(
        "class B[out T]\n  @f: (T) -> Void\n  attr_reader :f\n  def initialize(@f: (T) -> Void)\n  end\nend",
        "`T` appears in a result position of the field `@f`",
    );
    err(
        "class Cell[T]\n  var @v: T\n  def initialize(@v: T)\n  end\nend\nclass B[out T]\n  @c: Cell[T]\n  def initialize(@c: Cell[T])\n  end\nend",
        "`T` appears in a result position of the field `@c`",
    );
    ok("class B[out T]\n  @x: T\n  @f: () -> T\n  def initialize(@x: T, @f: () -> T)\n  end\nend");
    err(
        "class B[in T]\n  @x: T\n  def initialize(@x: T)\n  end\nend",
        "`T` appears in a result position of the field `@x`",
    );
    ok("class B[out T]\n  def each(&: (T) -> Void) -> Void = nil\n  def with[U >: T](x: U) -> Array[U] = [x]\n  private def keep(x: T) -> Void = nil\nend");
    err(
        "class K[U >: Int]\nend",
        "only a method's type parameters take a lower bound",
    );
    ok("xs = [1]\nys: Array[Int | String] = xs.push(\"a\")\nzs: Array[Int?] = xs + [nil]");
    err(
        "arr = [1]\narr << 2",
        "Array is immutable: write `arr = arr.push(value)`, or build it with `Array::Builder`",
    );
    err("h = {1 => 2}\nh[3] = 4", "write `h = h.put(key, value)`");
    ok("enum C = A | B(x: Int)\ndef f(c: C) -> Int\n  c == C::A ? 0 : c.x\nend");
    ok("enum C = A | B(x: Int)\ndef f(c: C) -> Int\n  return 0 unless c != C::A\n  c.x\nend");
    ok("def f(b: Bool?) -> Bool\n  b == true ? b : false\nend");
    err(
        "def f(b: Bool?) -> Bool\n  b != true ? b : false\nend",
        "Bool?",
    );
    ok("def f(&b: ((Int) -> Void)?) -> Void\n  b&.call(1)\nend\nf\nf { |x| p x }");
    err(
        "def f(&b: ((Int) -> Void)?) -> Void\n  yield 1\nend",
        "`yield` cannot run an optional block",
    );
    err(
        "def f(&b: ((Int) -> Void)?) -> Void\n  b.call(1)\nend",
        "Nil",
    );
    err(
        "def f(&b: (Int) -> Void) -> Void\n  b.call(1)\nend\nf",
        "requires a block",
    );
    err(
        "[1].each { |x: String| puts x }",
        "block parameter `x` is annotated String but receives Int",
    );
    err(
        "def f\n  raise\nend",
        "a bare `raise` re-raises only inside `rescue`",
    );
}

#[test]
fn namespaces_are_added_to_not_reopened() {
    err(
        "module M\nend\nmodule M\nend",
        "`M` is already defined; modules cannot be reopened (to add to it from elsewhere, declare `class M::Name` or `module M::Name`)",
    );
    err(
        "class C\nend\nclass C\nend",
        "classes cannot be reopened (use `extension`)",
    );
    // `Date` is built in (#884): a program's own top-level one is refused
    // as any built-in class's name is; one in a namespace is its own.
    err("data Date = (x: Int)", "`Date` is already defined");
    ok("module M\n  class Date\n  end\nend\np M::Date.new");
    ok("module Geo\n  class Point\n  end\nend\nclass Geo::Line\n  @a: Point\n  def initialize(@a: Point); end\nend\nmodule Geo::Util\n  def self.f -> Point = Point.new\nend\np Geo::Line.new(Geo::Util.f)");
    // Declarations are hoisted: a qualified one may come before its
    // namespace.
    ok("class Geo::Line\n  def f -> Point = Point.new\nend\nmodule Geo\n  class Point\n  end\nend\np Geo::Line.new.f");
    ok("class A::B::C\nend\nmodule A\n  module B\n  end\nend\np A::B::C.new");
    err("class Nope::X\nend", "unknown namespace `Nope`");
    // Deferred ones wait for one another, collected in passes; a second
    // declaration is the one reported.
    ok("class M::A::X::B::C\nend\nclass M::A\nend\nmodule M::A::X::B\nend\nmodule M::A::X\nend\nmodule M\nend\np M::A::X::B::C.new");
    err_at(
        "class Geo::Line\nend\nmodule Geo\nend\nclass Geo::Line\nend",
        "`Geo::Line` is already defined",
        5,
    );
    err_at(
        "class Geo::Inner::Line\nend\nmodule Geo::Inner\nend\nclass Geo::Inner::Line\nend\nmodule Geo\nend",
        "`Geo::Inner::Line` is already defined",
        5,
    );
    // A qualified declaration goes at a file's top level.
    err(
        "module A\nend\nmodule M\n  class A::B\n  end\nend",
        "a qualified name is declared at a file's top level",
    );
    err(
        "module M\n  class ::B\n  end\nend",
        "`::B` is declared inside another declaration: a qualified name is declared at a file's top level",
    );
    ok("module A\nend\nclass ::A::B\nend\np A::B");
    // Only to the program's own modules.
    err(
        "class Kernel::Foo\nend",
        "cannot declare in `Kernel`: it is built in",
    );
    err(
        "module Comparable::Foo\nend",
        "cannot declare in `Comparable`: it is built in",
    );
    // Only the first part is looked up outwards.
    err(
        "module B\nend\nmodule Geo\nend\nclass Geo::B::C\nend",
        "unknown namespace `B`",
    );
    // The hint names the module from a file's top level.
    err(
        "module Outer\n  module Inner\n  end\n  module Inner\n  end\nend",
        "declare `class Outer::Inner::Name` or `module Outer::Inner::Name`",
    );
    // Another kind of declaration under a taken name.
    err("module D\nend\ndata D = (x: Int)", "`D` is already defined");
    err("class C\nend\nmodule C\nend", "`C` is already defined");
    err(
        "module Comparable\nend",
        "`Comparable` is already defined; modules cannot be reopened",
    );
}

/// #1105: a bare name found through an ancestor (superclass or included
/// module, of the class or of an enclosing module) and, later in the
/// lookup, as an enclosing scope's own member, is an error naming both,
/// in expressions and in types. A class's own members, two ancestors, the
/// same thing both ways, and the top level are never ambiguous; `::X`,
/// a full name and an extension body are not affected.
#[test]
fn a_name_inherited_and_enclosing_is_ambiguous() {
    let base = "class Base\n  class Help\n  end\n  X = 1\nend\n";
    let both = |body: &str| {
        format!(
            "{base}module M\n  class Help\n  end\n  X = 2\n  class Sub < Base\n{body}  end\nend\n"
        )
    };
    err(
        &both("    def self.h -> String = Help.name\n"),
        "`Help` names two things here: `M::Help`, a member of the enclosing module `M`, and `Base::Help`, inherited from `Base`; write the one you mean in full",
    );
    err(
        &both("    def self.x -> Int = X\n"),
        "`X` names two things here: `M::X`, a member of the enclosing module `M`, and `Base::X`, inherited from `Base`",
    );
    // A type position.
    err(
        &both("    def self.f(h: Help) -> Int = 1\n"),
        "`Help` names two things here",
    );
    // An included module's nested class.
    err(
        "module Mix\n  class Tool\n  end\n  def m -> Int = 1\nend\nmodule M\n  class Tool\n  end\n  class Sub\n    include Mix\n    def self.t -> String = Tool.name\n  end\nend\n",
        "`Tool` names two things here: `M::Tool`, a member of the enclosing module `M`, and `Mix::Tool`, from the included module `Mix`",
    );
    // An enclosing module's ancestor against an outer module's member.
    err(
        "module N\n  class Tool\n  end\nend\nmodule O\n  class Tool\n  end\n  module M\n    include N\n    class Sub\n      def self.t -> String = Tool.name\n    end\n  end\nend\n",
        "`Tool` names two things here: `O::Tool`, a member of the enclosing module `O`, and `N::Tool`, from `N`, an ancestor of the enclosing module `O::M`",
    );
    // The full names.
    ok(&both("    def self.h -> String = M::Help.name + Base::Help.name\n    def self.x -> Int = M::X + Base::X\n"));
    // A class's own member.
    ok(&both(
        "    class Help\n    end\n    def self.h -> String = Help.name\n",
    ));
    // Only inherited: today's answer.
    ok("class Base\n  class Help\n  end\nend\nmodule M\n  class Sub < Base\n    def self.h -> String = Help.name\n  end\nend\n");
    // The enclosing member comes first in the walk (its own level).
    ok("module M\n  class Help\n  end\n  module Inner\n    include Comparable[Int]\n    class Sub\n      def self.h -> String = Help.name\n    end\n  end\nend\n");
    // The same thing both ways: a constant naming the inherited class.
    ok("module Same\n  class Base2\n    class Inner\n    end\n  end\n  Inner = Base2::Inner\n  class S < Base2\n    def self.i -> String = Inner.name\n  end\nend\n");
    // Two ancestors: the method resolution order, not an error.
    ok("module Mix\n  class Help\n  end\n  def m -> Int = 1\nend\nclass Base\n  class Help\n  end\nend\nclass Sub < Base\n  include Mix\n  def self.h -> String = Help.name\nend\n");
    // The top level is the last fallback.
    ok("class Help\nend\nclass Base\n  class Help\n  end\nend\nclass Sub < Base\n  def self.h -> String = Help.name\nend\n");
    // `::X` and a superclass written from the enclosing scope.
    ok("X = 0\nclass Base\n  X = 1\nend\nmodule M\n  X = 2\n  class Sub < Base\n    def self.x -> Int = ::X\n  end\nend\n");
    ok(&format!(
        "{base}module M\n  class Help\n  end\n  class Sub2 < Help\n  end\nend\n"
    ));
    // An extension body sees its enclosing module's names only.
    ok("class Base\n  X = 1\nend\nmodule M\n  X = 2\n  extension Base\n    def x -> Int = X\n  end\nend\n");
}
#[test]
fn variables_assigned_on_some_paths_may_be_nil() {
    // A variable a branch or a loop body declares is nil where it was not
    // assigned.
    err(
        "n = 3\nif n > 5\n  y = n\nend\nputs y + 1",
        "undefined method `+` for Nil",
    );
    err(
        "n = 3\nif n > 5\n  p 0\nelse\n  y = n\nend\nputs y + 1",
        "undefined method `+` for Nil",
    );
    err(
        "n = 0\nwhile n > 5\n  y = n\n  n += 1\nend\nputs y + 1",
        "undefined method `+` for Nil",
    );
    err(
        "n = 0\nunless n > 5\n  y = n\nend\nputs y.abs",
        "undefined method `abs` for Nil",
    );
    err(
        "def f -> Int\n  begin\n    y = 1\n  rescue\n    p 0\n  end\n  y\nend",
        "returns Int but its body has type Int?",
    );
    err(
        "n = 3\nif n > 5\n  y = 1\nelse\n  y.abs\nend",
        "undefined method `abs` for Nil",
    );
    ok("n = 3\nif n > 5\n  y = n\nelse\n  y = 0\nend\nputs y + 1");
    ok("n = 3\nif n > 5\n  y = n\nend\nputs y.to_s\nputs y + 1 if y");
    ok("n = 3\nif n > 5\n  y = n\nelse\n  raise \"no\"\nend\nputs y + 1");
    ok("def f -> Int\n  begin\n    y = 1\n  rescue\n    raise \"no\"\n  end\n  y\nend");
    ok("def f -> Int\n  begin\n    p 0\n  ensure\n    y = 1\n  end\n  y\nend");
    // A `begin ... end while` body runs once, unless it leaves early.
    ok("n = 0\nbegin\n  y = n\n  n += 1\nend while n < 3\nputs y + 1");
    err(
        "n = 0\nbegin\n  break if n > 1\n  y = n\n  n += 1\nend while n < 3\nputs y + 1",
        "undefined method `+` for Nil",
    );
    err(
        "n = 0\nbegin\n  y = 1 if n > 5\n  n += 1\nend while n < 3\np y + 1",
        "undefined method `+` for Nil",
    );
    // A `while true` is left by its breaks only: as they leave it.
    ok("def f(n: Int) -> Int\n  while true\n    y = n * 2\n    break if y > 0\n    n += 1\n  end\n  y + 1\nend");
    err(
        "def f(n: Int) -> Int\n  while true\n    break if n > 0\n    y = n\n  end\n  y + 1\nend",
        "undefined method `+` for Nil",
    );
    // `ensure` runs also when the body raised part way through, and what
    // it assigns holds after it.
    err("def f(s: String) -> Int\n  begin\n    v = Integer(s)\n  ensure\n    p v + 1\n  end\n  0\nend", "undefined method `+` for Nil");
    err(
        "y: Int? = nil\nbegin\n  y = 1\nensure\n  y = nil\nend\np y + 1",
        "undefined method `+` for Nil",
    );
    ok("y: Int? = nil\nbegin\n  p 0\nensure\n  y = 1\nend\np y + 1");
    // A pattern test binds its variables only when it matches.
    err(
        "def f(v: Int | String)\n  if v in Int => n\n    p 0\n  end\n  p n + 1\nend",
        "undefined method `+` for Nil",
    );
    err(
        "def f(v: Int | String)\n  ok = v in Int => n\n  p n + 1\nend",
        "undefined method `+` for Nil",
    );
    ok("def f(v: Int | String)\n  if v in Int => n\n    p n + 1\n  end\nend");
    // A `break` runs the `ensure` it leaves through.
    err("def f -> Int\n  x: Int? = nil\n  while true\n    begin\n      x = 1\n      break\n    ensure\n      x = nil\n    end\n  end\n  x + 1\nend", "undefined method `+` for Nil");
    // After `ensure`, as on the normal path.
    ok("def f(c: Bool) -> Int\n  begin\n    y = 1\n  ensure\n    y = 2 if c\n  end\n  y + 1\nend");
    ok("def f -> Int\n  x: Int? = nil\n  begin\n    x = 1\n  ensure\n    y = x\n  end\n  y || 0\nend");
    ok("def f -> Int\n  x = 0\n  while true\n    begin\n      x = 1\n      break\n    ensure\n      p 0\n    end\n  end\n  x + 1\nend");
    // Pattern bindings and `when` conditions assign too.
    err("def f(v: Int?) -> Int\n  n: Int? = 1\n  i = 0\n  while i < 2\n    p n + 1\n    v in n\n    i += 1\n  end\n  0\nend", "undefined method `+` for Nil");
    // Assignments inside hashes, ranges and index targets widen a loop's
    // variables too.
    err("def f -> Int\n  x: Int? = 1\n  i = 0\n  while i < 2\n    p x + 1 if i > 0\n    x = 1\n    h = {a: (x = nil)}\n    i += 1\n  end\n  0\nend", "undefined method `+` for Nil");
}

#[test]
fn a_do_while_condition_is_checked_after_its_body() {
    // #1606: `begin ... end while c` runs its condition after the body,
    // from the body's end and its `next`s, and leaves with the condition
    // false (true for `until`) or at a `break`: a local the body narrows
    // or declares is so in the condition (the issue's `f` and `g`), as in
    // a nested do-while or a condition that assigns.
    ok("def f(n: Int) -> Int\n  x: Int? = nil\n  begin\n    x = n\n    n -= 1\n  end while x + 1 > 2\n  n\nend\ndef g(n: Int) -> Int\n  begin\n    y = n\n    n -= 1\n  end while y > 2\n  n\nend\n");
    ok("def f(n: Int) -> Int\n  begin\n    n -= 1\n  end while (m = n) > 1\n  m\nend\ndef g(n: Int) -> Int\n  i = 0\n  begin\n    j = 0\n    begin\n      j += 1\n      w = j\n    end while w < 2\n    i += w\n    n -= 1\n  end while n > 0 && w > 0\n  i\nend\n");
    // `break` leaves without the condition's facts; `until` with its
    // true facts; `while true` by its breaks only.
    ok("def f(n: Int) -> Int\n  x: Int? = nil\n  begin\n    n -= 1\n    break if n == 1\n    x = n\n  end while x.nil?\n  x.nil? ? -1 : 1\nend\ndef g(n: Int) -> Int\n  x: Int? = nil\n  begin\n    n -= 1\n    x = n\n  end until x < 1\n  x + 0\nend\ndef h(n: Int) -> Int\n  begin\n    n -= 1\n    z = n\n    break if n < 1\n  end while true\n  z\nend\n");
    // A `next` before the local's assignment reaches the condition.
    err("def f(n: Int, k: Bool) -> Int\n  begin\n    n -= 1\n    next if k\n    y = n\n  end while y > 2\n  n\nend\n", "undefined method `>` for Nil");
    // A field the body assigns, read in the condition of `initialize`
    // (#1560's case); a `next` before it leaves it unassigned.
    ok("class C\n  @a: Int\n  def initialize(n: Int)\n    begin\n      @a = n\n      n -= 1\n    end while @a > 2\n  end\n  def a -> Int = @a\nend\n");
    err(
        "class D\n  @a: Int\n  def initialize(n: Int, k: Bool)\n    begin\n      next if k\n      @a = n\n    end while false\n  end\nend\n",
        "field `@a` is not assigned on every path through `initialize`",
    );
    // Controls, refused on main too: what the body may assign is widened
    // before the condition, so a narrowing from before the loop the body
    // undoes does not reach it.
    err("def f(n: Int) -> Int\n  x: Int? = 1\n  begin\n    n -= 1\n    x = nil if n == 0\n  end while x + 1 > 0 && n > 0\n  n\nend\n", "undefined method `+` for Nil");
    err("class C\n  var @x: Int?\n  def initialize; @x = 1; end\n  def reset -> Void\n    @x = nil\n  end\n  def go -> Int\n    n = 0\n    x = @x\n    if x\n      begin\n        n += 1\n        reset\n      end while x + 1 > 0 && n < 3\n    end\n    n\n  end\n  def go2 -> Int\n    n = 0\n    if @x\n      begin\n        n += 1\n        reset\n      end while @x + 1 > 0 && n < 3\n    end\n    n\n  end\nend\n", "undefined method `+` for Nil");
    // A `break` or `next` through an `ensure` (#1606's review): its
    // narrowings miss what the `ensure` assigns, so the condition and the
    // code after the loop see the widened entry, as on main.
    err("def f(n: Int, k: Bool) -> Int\n  x: Int? = 1\n  begin\n    begin\n      x = 1\n      break if k\n    ensure\n      x = nil\n    end\n    x = 1\n  end while n > 5\n  x + 1\nend\n", "undefined method `+` for Nil");
    err("def f(n: Int) -> Int\n  x: Int? = 1\n  begin\n    n -= 1\n    begin\n      x = 1\n      next\n    ensure\n      x = nil\n    end\n  end while x + 1 > 5\n  n\nend\n", "undefined method `+` for Nil");
    err("def f(n: Int, k: Bool) -> Int\n  x: Int? = 1\n  begin\n    n -= 1\n    begin\n      x = 1\n      next if k\n    ensure\n      x = nil\n    end\n    x = 1\n  end while x + 1 > 5\n  n\nend\n", "undefined method `+` for Nil");
}

#[test]
fn loop_value_from_breaks() {
    // A loop's value is `nil` when its condition ends it, else a break's.
    err(
        "def h(n: Int) -> String?\n  while n > 0\n    break 5 if n == 3\n    n -= 1\n  end\nend",
        "method `h` returns String? but its body has type Int?",
    );
    ok("def f(n: Int) -> Int?\n  x = while n > 0\n    break 5 if n == 3\n    n -= 1\n  end\n  x\nend");
    err(
        "def f(n: Int) -> Int\n  x = while n > 0\n    break 5 if n == 3\n    n -= 1\n  end\n  x\nend",
        "has type Int?",
    );
    err(
        "def f(n: Int) -> Int\n  until n == 0\n    break 5 if n == 3\n    n -= 1\n  end\nend",
        "has type Int?",
    );
    // With no normal exit, only the breaks' types.
    ok("def f(n: Int) -> String\n  while true\n    n += 1\n    break \"s\" if n > 2\n  end\nend");
    ok("def f(n: Int) -> String\n  until false\n    n += 1\n    break \"s\" if n > 2\n  end\nend");
    err(
        "def f(n: Int) -> String\n  while true\n    n += 1\n    break \"s\" if n > 2\n    break if n > 1\n  end\nend",
        "has type String?",
    );
    // A bare `break` gives `nil`.
    ok("def f(n: Int) -> Nil\n  while n > 0\n    break if n == 1\n    n -= 1\n  end\nend");
    err(
        "def f(n: Int) -> Int\n  while n > 0\n    break if n == 1\n    n -= 1\n  end\nend",
        "has type Nil",
    );
    // A `break` in a block leaves the block's call, not the loop.
    ok("def f -> Nil\n  while true\n    [1].each { |x| break 2 }\n    break\n  end\nend");
}

#[test]
fn breaks_inside_expressions_and_blocks() {
    // A `break` in an argument still leaves the loop.
    no_warnings("data V = (x: Int, y: Int)\ndef f(n: Int) -> Int\n  j = 0\n  o = V.new(0, 0)\n  while true\n    j += 1\n    o = V.new(j, j > n ? (break) : 0)\n  end\n  o.x\nend\np f(2)");
    no_warnings(
        "def f(n: Int) -> Int\n  loop do\n    p [n > 1 ? (break) : 0]\n  end\n  n\nend\np f(2)",
    );
    // A `break` in a block leaves the block, not the loop around it.
    warns(
        "def f -> Int\n  while true\n    [1].each { |x| break }\n  end\n  1\nend",
        "unreachable code",
    );
    warns(
        "def f -> Int\n  loop do\n    [1].each { |x| break }\n  end\n  1\nend",
        "unreachable code",
    );
    err(
        "def g(&b: (Int) -> Int) -> Int = b.(1)\ni = 0\nwhile i < 3\n  i += 1\n  g { |x| next \"a\" }\nend",
        "`next` has type String but the block returns Int",
    );
    // A lambda is left by `next`, and `break` does not leave it.
    err(
        "i = 0\nwhile i < 3\n  i += 1\n  f = ->(x: Int) -> Int { next \"a\" }\nend",
        "`next` has type String but the block returns Int",
    );
    err(
        "while true\n  f = ->(x: Int) -> Int { break }\nend",
        "`break` outside of a loop or block",
    );
    // A block's `break` gives the call its value. `loop` ends only by a
    // `break`, never at a StopIteration (#1400): its value is the breaks'.
    ok("x = loop do\n  break 5\nend\np x + 1");
    ok("x = loop do\n  break 5\nend\np x + 1 if x");
    err(
        "x = loop do\n  break 5 if gets?\n  break\nend\np x + 1",
        "undefined method `+` for Nil",
    );
    // Without a `break` it never returns.
    ok("def f(e: Enumerator[Int]) -> Int\n  loop do\n    p e.next\n  end\nend");
    // A `break` in the block of a `foo!` call skips the store.
    // A `break` in the block of a `foo!` call gives the value stored.
    err(
        "xs = [1, 2, 3]\nxs.map! { |v| break \"s\" if v > 1; v }",
        "would assign Array[Int] | String",
    );
    // A real `foo!` assigns nothing: a loop keeps the narrowing.
    ok("def g(b: Array::Builder[Int]?)\n  if b\n    i = 0\n    while i < 2\n      b.map! { |v| v + 1 }\n      i += 1\n    end\n    p b.to_a\n  end\nend");
    err(
        "class A\n  def foo! -> Int = 1\nend\ndef f(x: A?)\n  x.foo!\nend",
        "undefined method `foo!` for Nil",
    );
    // On a union, the variable holds any member's result.
    err("class A\n  def foo -> Int = 1\nend\nclass B\n  def foo -> String = \"s\"\nend\ndef f(x: A | B | Int | String)\n  case x\n  when A, B\n    x.foo!.then! { |v| v }\n    p x.size\n  end\nend", "undefined method `size` for Int");
    err("class A\n  def foo -> Int = 1\nend\nclass B\n  def foo! -> String = \"b\"\n  def foo -> Int = 2\nend\ndef f(x: A | B | Int)\n  case x\n  when A, B\n    x.foo!\n  end\nend", "`foo!` is a method of some members of the union and `foo` of others");
    err("class A\n  def foo -> Int = 1\n  def bar -> Int = 2\nend\nclass C\n  @x: A | Int\n  def initialize\n    @x = A.new\n    @x.foo!\n    p @x.bar\n  end\nend", "undefined method `bar` for Int");
    err("class A\n  def foo -> Int = 1\nend\nclass B\n  def foo -> String = \"s\"\nend\ndef f(x: A | B | Int | String)\n  case x\n  when A, B\n    x.foo!\n    p x.size\n  end\nend", "undefined method `size` for Int");
    err(
        "z = [1, 2].map { |v| break \"s\" if v > 0; v }\np z.first",
        "undefined method `first`",
    );
}

/// #1449: a block given to a call on a union is checked once per member;
/// a statement is unreachable only when every member's check finds it so.
#[test]
fn unreachable_code_in_a_union_receivers_block() {
    let count = |src: &str| {
        warnings(src)
            .iter()
            .filter(|w| w.contains("unreachable code"))
            .count()
    };
    let members = "class A\n  def each(&b: (Int | Nil) -> Void) -> Void\n    b.call(1)\n    b.call(nil)\n  end\nend\nclass B\n  def each(&b: (String | Nil) -> Void) -> Void\n    b.call(\"s\")\n    b.call(nil)\n  end\nend\n";
    let body = |arms: &str| {
        format!("{members}def f(u: A | B) -> Void\n  u.each do |x|\n    i = 0\n    while i < 2\n      i += 1\n      case x\n      {arms}\n      end\n      puts \"str\"\n    end\n  end\nend\nf(A.new)\nf(B.new)\n")
    };
    // Unreachable for `A` only: a `String` reaches it for `B`.
    assert_eq!(
        count(&body("when Nil then break\n      when Int then next")),
        0
    );
    // Unreachable for both.
    assert!(
        count(&body(
            "when Nil then break\n      when Int, String then next"
        )) >= 1
    );
    // Nested: the inner call's statement is reached for `B`; the outer's
    // is unreachable for both.
    let nested = format!("{members}def f(u: A | B, w: A | B) -> Void\n  u.each do |x|\n    w.each do |y|\n      i = 0\n      while i < 1\n        i += 1\n        case y\n        when Nil then break\n        when Int then next\n        end\n        puts \"inner\"\n      end\n    end\n    i = 0\n    while i < 1\n      i += 1\n      case x\n      when Nil, Int, String then break\n      end\n      puts \"never\"\n    end\n  end\nend\nf(A.new, B.new)\n");
    let w = warnings(&nested);
    assert!(
        w.iter().filter(|w| w.contains("unreachable code")).count() >= 1,
        "{w:?}"
    );
    let prelude = parse(PRELUDE_SOURCE);
    let base = unit_base(0);
    let parsed = parse_with_bases(&nested, base, base);
    let (_, diags) = check(&prelude.program, &parsed.program);
    let lines: Vec<usize> = (diags.iter())
        .filter(|(f, d)| *f == 1 && d.message == "unreachable code")
        .map(|(_, d)| {
            nested[..(d.span.start - base) as usize]
                .matches('\n')
                .count()
                + 1
        })
        .collect();
    assert!(lines.iter().all(|&l| l == 32), "{lines:?}");
    // A method body first checked inside one member's check keeps its own.
    assert_eq!(
        count(&format!("{members}def helper -> Int\n  return 1\n  2\nend\ndef f(u: A | B) -> Void\n  u.each do |x|\n    p helper\n  end\nend\nf(A.new)\n")),
        1
    );
    // A member's overload trial given up: its warning goes with it (`A`'s
    // chosen `run` reaches the statement, `B`'s does not).
    assert_eq!(
        count("class A\n  def run(&b: (Nil) -> Int) -> Int = b.call(nil)\n  def run(&b: (String | Nil) -> Void) -> Void\n    b.call(\"s\")\n  end\nend\nclass B\n  def run(&b: (Int | Nil) -> Void) -> Void\n    b.call(1)\n  end\nend\ndef f(u: A | B) -> Void\n  u.run do |x|\n    i = 0\n    while i < 1\n      i += 1\n      case x\n      when Nil then break\n      when Int then next\n      end\n      puts \"reached\"\n    end\n  end\nend\nf(A.new)\n"),
        0
    );
}

/// #1090: a class-value argument (`t: Type[U]`) fixes `U` as written,
/// whatever its place among the arguments: a later `U` argument of a
/// subclass (an enum's variant, `B < A`) does not narrow it first. The
/// arguments were typed in a hash map's order, so `f(n, t, d)` took `d`'s.
#[test]
fn a_class_value_argument_fixes_its_type_parameter_first() {
    let defs = "enum Order = Defined | Random\nclass A; end\nclass B < A; end\n";
    for call in [
        "def f[U](n: Int, t: Type[U], d: U) -> U = d\ny = f(1, Order, Order::Defined)",
        "def f[U](t: Type[U], d: U) -> U = d\ny = f(Order, Order::Defined)",
        "def f[U](n: Int, d: U, t: Type[U]) -> U = d\ny = f(1, Order::Defined, Order)",
        "def f[U](n: Symbol, t: Type[U], *, d: U) -> U = d\ny = f(:o, Order, d: Order::Defined)",
    ] {
        // `y` is an `Order`, not an `Order::Defined`: it takes another.
        ok(&format!("{defs}{call}\ny = Order::Random\np y"));
    }
    ok(&format!(
        "{defs}def f[U](n: Int, t: Type[U], d: U) -> U = d\na: A = f(1, A, B.new)\np a"
    ));
    // A later argument that is no `U` is still refused.
    err(
        &format!("{defs}def f[U](n: Int, t: Type[U], d: U) -> U = d\nf(1, Order, 3)"),
        "expects Order but found Int",
    );
}

#[test]
fn inference_never_binds_a_variable_to_itself() {
    // Found by a generated program: an inference variable bound to a
    // type containing itself made resolving overflow the stack.
    diagnostics("def f(n: Int, x: Array[Int], a: Int?, b: String?) -> Int\n  x.each do |b|\n    unless !c\n      while true\n      end\n      case b\n      in Int => m1\n      end\n      case c\n      in String => s1\n      end\n    end\n    case c\n    in Int => m1\n      begin\n      end\n      case f\n      in String => s1\n        b = b if !c\n      end\n    end\n  end\nend");
    // A type that would contain itself is not a solution.
    err(
        "def h(a: Array[Int]) -> Int\n  a[0] + 1\nend\narr = []\narr = [arr]\np(h(arr))",
        "array elements have type Array[?0] but ?0 was expected",
    );
}

#[test]
fn undecided_types_come_from_uses() {
    // An `if` whose value is unused, and nil joined with an undecided
    // type, do not decide an empty array's element type.
    ok("def f(c: Bool) -> Int\n  arr = []\n  b = arr[0] if c\n  arr = arr.push(5)\n  1\nend");
    ok("def g(c: Bool) -> Int\n  arr = []\n  x = c ? arr[0] : nil\n  arr = arr.push(7)\n  x ? x + 1 : 0\nend");
    err("def g(c: Bool) -> Int\n  arr = []\n  x = c ? arr[0] : nil\n  arr = arr.push(7)\n  x + 1\nend", "undefined method `+` for Nil");
    // A test narrows such a value inside its branch only.
    ok("def f(n: Int) -> Int\n  arr = []\n  r = 0\n  i = 0\n  while i < n\n    case arr[0]\n    in String => s\n      r = r + s.size\n    else\n    end\n    arr = arr.push(\"ab\")\n    i += 1\n  end\n  r\nend");
    ok("def f(c: Bool) -> Int\n  arr = []\n  b = arr[0]\n  if c\n    case b\n    in String => s1\n      p s1.size\n    else\n    end\n  end\n  b = b if c\n  arr = arr.push(5)\n  1\nend");
    // Not by a value or range pattern (`1 === 1.0`), nor to a generic
    // class's unknown arguments (but `Array[Object]`, covariant).
    err("def f -> Int\n  arr = []\n  r = 0\n  case arr[0]\n  in 1..5 => k\n    r = k << 1\n  else\n  end\n  arr = arr.push(2.5)\n  r\nend", "cannot call `<<` on a value whose type is not yet known");
    ok("def f -> Int\n  arr = []\n  r = 0\n  v = arr[0]\n  case v\n  when Array then r += v.size\n  end\n  arr = arr.push([1])\n  r\nend");
    // A narrowing from before `?v` was decided in a later branch does not
    // outlast the branches.
    ok("def takes(v: Int) -> Int = v\ndef f -> Int\n  arr = []\n  r = 0\n  x = arr[0]\n  if x.is_a?(String)\n    r += x.size\n  else\n    arr = arr.push(5)\n  end\n  takes(x)\nend");
    ok("def f(c: Bool, d: Bool) -> Int\n  arr = []\n  if c\n    p 1\n  elsif d\n    arr[0]\n  else\n    \"s\"\n  end\n  arr = arr.push(5)\n  1\nend");
    // A data pattern deconstructs it with unknown (Object) arguments; a
    // method every object has decides nothing.
    ok("data Pair[A, B] = (a: A, b: B)\ndef g -> Int\n  arr = []\n  r = 0\n  case arr[0]?\n  in Pair(a, b)\n    p a\n    r = 1\n  else\n  end\n  arr = arr.push(Pair.new(1, 2))\n  r\nend");
    ok("def f -> Int\n  arr = []\n  x = arr[0]?\n  p x.nil?, x.to_s\n  arr = arr.push(5)\n  1\nend");
    // Not a class whose Object arguments would accept wrong values.
    err("class Cell[T]\n  var @v: T\n  def initialize(v: T)\n    @v = v\n  end\n  def set(v: T) -> Void\n    @v = v\n    nil\n  end\nend\ndef g -> Int\n  arr = []\n  b = arr[0]?\n  case b\n  in Cell(v:)\n    b.set(\"str\")\n  else\n  end\n  arr = arr.push(Cell.new(5))\n  1\nend", "cannot deconstruct a value whose type is not yet known");
    err("data H[A] = (f: (A) -> Int)\ndef g -> Int\n  arr = []\n  case arr[0]?\n  in H(f)\n    f.call(\"oops\")\n  else\n  end\n  arr = arr.push(H.new(->(x: Int) { x + 1 }))\n  1\nend", "cannot deconstruct a value whose type is not yet known");
    // Nor one with a bounded parameter; a recursive `data` is fine.
    err("module Comb\n  abstract def weight -> Int\nend\ndata Acc[T <: Comb](x: T)\n  def plus(y: T) -> Int = x.weight + y.weight\nend\ndata C[A] = (d: Acc[A])\ndef g -> Int\n  arr = []\n  case arr[0]?\n  in C(d)\n    p d.plus(\"str\")\n  else\n  end\n  1\nend", "cannot deconstruct a value whose type is not yet known");
    err("module Comb\n  abstract def weight -> Int\nend\ndata Acc[T <: Comb](x: T)\n  def plus(y: T) -> Int = x.weight + y.weight\nend\ndef g -> Int\n  arr = []\n  case arr[0]?\n  in Acc(x) => a\n    p a.plus(\"str\")\n  else\n  end\n  1\nend", "cannot deconstruct a value whose type is not yet known");
    ok("data Node[A] = (value: A, rest: Node[A]?)\ndef g -> Int\n  arr = []\n  case arr[0]?\n  in Node(value, rest)\n    p value, rest\n  else\n  end\n  arr = arr.push(Node.new(1, nil))\n  1\nend");
    // An empty block leaves no unused-statement mark behind.
    err("def f(c: Bool) -> Int\n  [1].each { |i| }\n  y = begin\n    if c then 3.5 else 2.5 end\n  end\n  (y || 7) * 2\nend", "returns Int but its body has type Float");
    // An unused `if` joins nothing; a `?v | Nil` passed as `T?` makes `?v` a `T`.
    ok("def f(c: Bool) -> Int\n  arr = []\n  if c\n    arr[0]\n  else\n    \"x\"\n  end\n  arr = arr.push(5)\n  1\nend");
    ok("def take(v: Int?) -> Int = v || 0\ndef f(c: Bool) -> Int\n  arr = []\n  x = c ? arr[0] : nil\n  take(x)\n  arr = arr.push(5)\n  arr[0] + 1\nend");
    warns(
        "def f(c: Bool) -> Int\n  if c\n    return 1\n  else\n    return 2\n  end\n  p 3\n  4\nend",
        "unreachable code",
    );
    ok("def f(c: Bool) -> Int\n  arr = []\n  b = arr[0]\n  if c\n    case b\n    in String => s1\n      p s1\n    else\n    end\n  end\n  b = b if c\n  arr = arr.push(5)\n  1\nend");
    no_warnings("arr = []\nb = arr[0]\nok = b in String\narr = arr.push(5)\np ok");
}

#[test]
fn tests_narrow_only_to_what_holds() {
    // `||` on an undecided type decides nothing; using the result does.
    ok("def f -> Int\n  arr = []\n  x = arr[0]? || \"s\"\n  arr = arr.push(5)\n  p x\n  (arr[0]? || 0) + 1\nend");
    // A generic class test without known arguments: an invariant one does
    // not narrow an Object (its setters would take anything).
    err("class Box[T]\n  var @v: T\n  def initialize(@v: T); end\n  def set(v: T) -> Void\n    @v = v\n    nil\n  end\nend\ndef f(o: Object)\n  case o\n  in Box\n    o.set(\"str\")\n  else\n  end\nend", "undefined method `set` for Object");
    ok("def f(o: Object) -> Int\n  case o\n  in Array then o.size\n  else 0\n  end\nend");
    // A union of an undecided type with a decided `Pair` does not take the
    // decided one's arguments.
    err("data Pair[A, B] = (a: A, b: B)\ndef f -> Int\n  arr = []\n  y = [arr[0]?, Pair.new(1, \"s\")]\n  case y[0]\n  in Pair(a, b)\n    a << 1\n  else\n    0\n  end\nend", "undefined method `<<` for Object");
    // A number pattern matches equal numbers of the other classes.
    err(
        "def f(x: Int | Float) -> Int\n  case x\n  in 1 then x << 1\n  else 0\n  end\nend",
        "undefined method `<<` for Float",
    );
    // `== true` does not narrow a value whose `==` a class may define.
    err("class Weird\n  override def ==(o: Object) -> Bool = true\nend\ndef f(x: Object) -> Bool\n  if x == true\n    x & true\n  else\n    false\n  end\nend", "undefined method `&` for Object");
    ok("def f(x: Int | Bool) -> Bool\n  if x == true\n    x & true\n  else\n    false\n  end\nend");
    // A field of type `Self` deconstructs to the value's own type.
    ok("data Node[A] = (v: A, nx: Self?)\nn = Node.new(1, Node.new(2, nil))\ncase n\nin Node(v, nx)\n  p nx.v if nx\nend");
    // A type parameter or a supertype the class test cannot narrow stays.
    err("class Box[T]\n  var @v: T\n  def initialize(@v: T); end\n  def set(v: T) -> Void\n    @v = v\n    nil\n  end\nend\ndef poke[T](x: T) -> Void\n  case x\n  in Box then x.set(\"str\")\n  else\n  end\n  nil\nend", "undefined method `set` for T");
    ok("def f(o: Object) -> Int\n  case o\n  when Hash then o.size\n  when Range then 1\n  else 0\n  end\nend");
    ok("def b[T](x: T) -> Int\n  case x\n  when Hash then x.size\n  when Set then x.size\n  else 0\n  end\nend");
    // Nor `== nil` a value whose class (or a subclass) defines `==`.
    err("class Weird\n  override def ==(o: Object) -> Bool = true\nend\ndef f(x: Weird | Int) -> Int\n  if x == nil\n    n: Nil = x\n    1\n  else\n    0\n  end\nend", "cannot assign Weird | Int to `n` of type Nil");
    ok("class Plain\nend\ndef f(x: Plain?) -> Int\n  if x == nil\n    0\n  else\n    x.hash\n  end\nend");
    err("extension Nil\n  def ==(other: Object) -> Bool = false\nend\ndef g(x: Int?) -> Int\n  if x == nil\n    0\n  else\n    x + 1\n  end\nend", "undefined method `+` for Nil");
    err("class Foo\n  override def !=(o: Object) -> Bool = false\nend\ndef takes(n: Nil) -> Int = 0\ndef f(x: Foo?) -> Int\n  if x != nil\n    1\n  else\n    takes(x)\n  end\nend", "expects Nil but found Foo?");
    ok("def tup(t: [Int, String]?) -> Int\n  if t == nil\n    0\n  else\n    t[0]\n  end\nend\ndef pr(f: ((Int) -> Int)?) -> Int\n  if !f.nil?\n    f.(1)\n  else\n    0\n  end\nend\ndef par[T](x: T?) -> T\n  if x.nil?\n    raise \"none\"\n  else\n    x\n  end\nend");
    // Only types that cannot be subclassed narrow by `==` (a subclass,
    // in a file compiled separately, may define it): not a class, a
    // module, a procedure or a type parameter.
    err("class Plain\n  def foo -> Int = 1\nend\ndef f(x: Plain?) -> Int\n  if x == nil\n    0\n  else\n    x.foo\n  end\nend", "undefined method `foo` for Nil");
    err(
        "def par[T](x: T?) -> T\n  if x == nil\n    raise \"none\"\n  else\n    x\n  end\nend",
        "returns T but its body has type T?",
    );
    ok("data P = (x: Int)\nenum E = A | B(n: Int)\ndef f(p: P?, e: E?) -> Int\n  if p == nil || e == nil\n    0\n  else\n    p.x + (e == E::A ? 1 : 2)\n  end\nend");
    // `?v | Int` used by an operator or under a bound is an `Int`.
    ok("def g -> Int\n  arr = []\n  y = arr[0]? || 2\n  y += 1\n  xs = [y, 2].sort\n  arr = arr.push(4)\n  xs[0]\nend");
    // A bound may name the class's parameters.
    ok("module Addable[T]\n  abstract def add(o: T) -> T\nend\ndata Num(n: Int)\n  include Addable[Num]\n  def add(o: Num) -> Num = Num.new(n + o.n)\nend\ndata Acc[T <: Addable[T]](x: T)\n  def twice -> T = x.add(x)\nend\np Acc.new(Num.new(2)).twice");
}

#[test]
fn checks_the_types_it_cannot_take_on_trust() {
    // `as`/`is_a?` check the elements of built-in collections at run time,
    // and refuse type arguments they cannot check.
    ok("def obj(v: Object) -> Object = v\nxs = obj([1]).as?(Array[String])\np xs");
    err("class Box[T]\n  def initialize(@v: T); end\n  @v: T\nend\ndef f(o: Object) -> Box[Int] = o.as(Box[Int])", "cannot check at run time that a value of type Object is a Box[Int]");
    ok("class Box[T]\n  def initialize(@v: T); end\n  @v: T\nend\ndef f(o: Box[Int]?) -> Box[Int] = o.as(Box[Int])");
    err("class Box[T]\n  var @v: T\n  def initialize(@v: T); end\nend\ndef obj(v: Object) -> Object = v\nobj(Box.new(\"s\")).as(Box[Object])", "cannot check at run time that a value of type Object is a Box[Object]");
    err(
        "def f[T](y: Object) -> Int\n  y.is_a?(Array[T]) ? 1 : 0\nend",
        "cannot check at run time that a value of type Object is a Array[T]",
    );
    err(
        "def obj(v: Object) -> Object = v\ndef f[T](o: Object, z: T) -> T = o.as(T)",
        "cannot check at run time that a value of type Object is a T",
    );
    // `when T` tests the class alone and narrows by the class
    // (`Array[Object]`), where `is_a?` checks the elements and narrows to
    // the type (#536 step 7; fixtures/when_type_arguments).
    err(
        "def f(x: Object) -> Int\n  case x\n  when Array[Int]\n    x.sum\n  else\n    -1\n  end\nend",
        "no overload of `sum` on Array[Object] matches ()",
    );
    ok("def f(x: Object) -> Int\n  x.is_a?(Array[Int]) ? x.sum : -1\nend");
    err("module Addable[T]\n  abstract def add(o: T) -> T\nend\ndata Acc[T <: Addable[T]] = (x: T)\ndef f[U](u: U) -> U = Acc[U].new(u).x", "type argument U for `T` of `Acc` must be Addable[U]");
    // Bounds are checked in annotations too.
    err("module Addable[T]\n  abstract def add(o: T) -> T\nend\ndata Acc[T <: Addable[T]] = (x: T)\nclass Other\nend\np Acc.new(Other.new)", "type argument Other for `T` of `Acc` must be Addable[Other]");
    err("module Addable[T]\n  abstract def add(o: T) -> T\nend\ndata Acc[T <: Addable[T]] = (x: T)\nclass Other\nend\nx: Acc[Other]? = nil", "type argument Other for `T` of `Acc` must be Addable[Other]");
    err("module Addable[T]\n  abstract def add(o: T) -> T\nend\ndata Acc[T <: Addable[T]] = (x: T)\nclass Other\nend\ndef f(a: Acc[Other]) -> Int = 0", "type argument Other for `T` of `Acc` must be Addable[Other]");
    // And in a superclass and the modules included and extended, whose
    // arguments may be the class's parameters, meeting a bound their
    // own bounds imply.
    let shape = "abstract class Shape\n  def name -> String = \"s\"\nend\nclass Sq < Shape\nend\nclass H[T <: Shape]\n  def k(x: T) -> String = x.name\nend\n";
    err(
        &format!("{shape}class G[U] < H[U]\nend"),
        "type argument U for `T` of `H` must be Shape",
    );
    err(
        &format!("{shape}class J < H[Int]\nend"),
        "type argument Int for `T` of `H` must be Shape",
    );
    ok(&format!(
        "{shape}class G[U <: Shape] < H[U]\nend\nclass S2 < H[Sq]\nend\np G[Sq].new.k(Sq.new)"
    ));
    err("class Model\n  def id -> Int = 1\nend\nmodule Gen[T <: Model]\n  def self.run(x: T) -> Int = x.id\nend\nclass NotModel\n  include Gen[NotModel]\nend", "type argument NotModel for `T` of `Gen` must be Model");
    err(
        "class Model\nend\nmodule Gen[T <: Model]\nend\nclass M2\n  include Gen[String]\nend",
        "type argument String for `T` of `Gen` must be Model",
    );
    // An extension's included modules, and the bounds written on type
    // parameters, meet theirs too.
    err("class Model\nend\nmodule Gen[T <: Model]\nend\nclass NotModel\nend\nextension NotModel\n  include Gen[NotModel]\nend", "type argument NotModel for `T` of `Gen` must be Model");
    err(
        &format!("{shape}class G[U <: H[Int]]\nend"),
        "type argument Int for `T` of `H` must be Shape",
    );
    err(
        &format!("{shape}def f[V <: H[Int]](x: V) -> Int = 0"),
        "type argument Int for `T` of `H` must be Shape",
    );
    // A parameter is Shareable when a bound makes every type it admits
    // Shareable: one that promises it (`Int`, a module including
    // `Shareable`), a Shareable `data` type or enum, a parameter that is.
    let boxed = "class Box[T <: Shareable]\nend\n";
    ok(&format!("{boxed}module Sendable\n  include Shareable\nend\nclass B3[U <: Sendable] < Box[U]\nend\nclass B4[U <: Int] < Box[U]\nend\ndata D = (x: Int)\nclass B9[U <: D] < Box[U]\nend\nenum E = A | B\nclass B10[U <: E] < Box[U]\nend\nclass B11[V <: Shareable, U <: V] < Box[U]\nend\ndef g[U <: Int](x: U) -> Int\n  c = Channel[U].new\n  0\nend"));
    err(
        &format!("{boxed}class M\n  var @x: Int = 0\nend\nclass B7[U <: M] < Box[U]\nend"),
        "type argument U for `T` of `Box` must be Shareable",
    );
    // A class Shareable without promising it may have a subclass that is not.
    err(
        &format!("{boxed}class P\n  @x: Int = 1\nend\nclass B8[U <: P] < Box[U]\nend"),
        "type argument U for `T` of `Box` must be Shareable",
    );
    ok("class Cmp[X <: Cmp[X]]\nend\nclass K < Cmp[K]\nend\nmodule Ord[T <: Comparable[T]]\nend\nclass V\n  include Comparable[V]\n  include Ord[V]\n  def <=>(o: V) -> Int = 0\nend");
    // A `T` narrowed by a test is still a `T`.
    ok("def keep[T](x: T) -> T\n  if x.is_a?(String)\n    p x.upcase\n    return x\n  end\n  x\nend");
    ok("data Pair[A, B] = (a: A, b: B)\ndef f[T](x: T) -> T\n  case x\n  in Array then p x.size\n  in Pair(a, b) then p a\n  else\n  end\n  x\nend");
    // It does not leave the branch through inferred types.
    err("class Box[T]\n  def initialize(@v: T); end\n  @v: T\n  def s -> String?\n    @v.is_a?(String) ? @v : nil\n  end\n  def steal(b: Box[String]) -> T? = b.s\nend", "method `steal` returns T? but its body has type String?");
    ok("def f[T](x: T, z: T) -> Array[T]\n  ys = []\n  if x.is_a?(String)\n    ys = ys.push(x)\n  end\n  ys = ys.push(z)\n  ys\nend");
    ok("def f(t: [Int, String] | Array[Int]) -> Int = 1\np f([1, 2])");
    ok("def f[T](t: [Int, String] | T) -> Int = 1\np f([1, 2])");
    // A value of a module type has Object's methods.
    ok("module Named\n  def name -> String = \"n\"\nend\ndef md(x: Named?) -> String\n  if x.nil?\n    \"nil\"\n  else\n    x.name + x.to_s\n  end\nend");
    // A tuple expected among other types.
    ok("def tup(t: [Int, String]?) -> Int = t ? t[0] : 0\np tup([1, \"a\"])");
}

/// #948: `as`, `as?`, `class`, `shareable?` and `frozen?` cannot be
/// defined by a program either, each with its reason, however the method
/// would come to exist: a class's or a module's `def`, a class method, an
/// extension's, an alias, `attr_reader`, a data field (whose message says
/// to name the field otherwise); the prelude's own stay.
#[test]
fn as_class_shareable_and_frozen_are_sealed() {
    let cast =
        "`as` cannot be redefined: `x.as(T)` and `x.as?(T)` are casts, which never call a method";
    let class = "`class` cannot be redefined: it is the value's class, which the runtime knows";
    let knows =
        |n: &str| format!("`{n}` cannot be redefined: it is what the runtime knows of the value");
    err("class A\n  def as(x: Int) -> Int = x\nend", cast);
    err(
        "class A\n  def as?(x: Int) -> Int = x\nend",
        "`as?` cannot be redefined: `x.as(T)` and `x.as?(T)` are casts, which never call a method",
    );
    err(
        "class A\n  override def class -> Type[Object] = Int\nend",
        class,
    );
    err(
        "class A\n  override def shareable? -> Bool = true\nend",
        &knows("shareable?"),
    );
    err(
        "class A\n  override def frozen? -> Bool = true\nend",
        &knows("frozen?"),
    );
    err("module M\n  def class -> Type[Object] = Int\nend", class);
    err(
        "class A\n  def self.frozen? -> Bool = true\nend",
        &knows("frozen?"),
    );
    err(
        "class A\nend\nextension A\n  def shareable? -> Bool = true\nend",
        &knows("shareable?"),
    );
    err(
        "class A\nend\nextension A\n  def self.as(x: Int) -> Int = x\nend",
        cast,
    );
    err(
        "class A\n  def k -> Type[Object] = Int\n  alias class k\nend",
        class,
    );
    err(
        "class A\n  @class: Int = 1\n  attr_reader :class\nend",
        &format!("{class}; name the field otherwise"),
    );
    err(
        "data D = (as: Int)",
        &format!("{cast}; name the field otherwise"),
    );
    err(
        "data D = (frozen?: Bool)",
        &format!("{}; name the field otherwise", knows("frozen?")),
    );
    // The names stay callable: the prelude's own methods.
    ok("o: Object = 1\nk: Type[Object] = o.class\nb: Bool = o.frozen? || o.shareable?");
}

/// #948: `respond_to?` is no special form: a class's own method of the
/// name is an ordinary one, called; where there is none, the
/// undefined-method error says what to write instead.
#[test]
fn respond_to_is_an_ordinary_name() {
    ok("class A\n  def respond_to?(name: Symbol) -> Bool = name == :x\nend\nb: Bool = A.new.respond_to?(:x)");
    err(
        "b: Bool = 1.respond_to?(:even?)",
        "undefined method `respond_to?` for Int; Quarz has no `respond_to?`: test the type (`x.is_a?(T)`, a pattern, a module the class includes), or use `Type#method?` in compile-time code",
    );
}

#[test]
fn nil_p_and_is_a_are_sealed() {
    // Types are narrowed by them: a definition of its own would let a
    // value of another type through.
    err(
        "class Null\n  override def nil? -> Bool = true\nend",
        "`nil?` cannot be redefined",
    );
    err(
        "class Any\n  override def is_a?(c: Class) -> Bool = true\nend",
        "`is_a?` cannot be redefined",
    );
    err(
        "extension String\n  def nil? -> Bool = true\nend",
        "`nil?` cannot be redefined",
    );
    // Nor by an alias, nor as a data field's reader.
    err(
        "class Foo\n  def yes -> Bool = true\n  alias nil? yes\nend",
        "`nil?` cannot be redefined",
    );
    err("data P = (nil?: Bool)", "`nil?` cannot be redefined");
    // `equal?` is identity.
    err(
        "class P\n  override def equal?(o: Object) -> Bool = true\nend",
        "`equal?` cannot be redefined: it is identity",
    );
    err(
        "extension String\n  def equal?(o: Object) -> Bool = true\nend",
        "`equal?` cannot be redefined",
    );
    err("data Q = (equal?: Bool)", "`equal?` cannot be redefined");
    // #948: a class method alike (a class value's `is_a?` is the same
    // form).
    err(
        "class Any\n  def self.is_a?(c: Class) -> Bool = true\nend",
        "`is_a?` cannot be redefined",
    );
    // `&.nil?` may not call it: no narrowing.
    err(
        "x: Int? = nil\nif x&.nil?\n  p 0\nelse\n  p x + 1\nend",
        "undefined method `+` for Nil",
    );
}

#[test]
fn closures_that_may_run_later_end_narrowings() {
    // A lambda that assigns a local: any call may run it, so the local is
    // not narrowed after it is made.
    err(
        "def f(x: Int | String, z: Int | String) -> Int\n  reset = -> { x = z }\n  if x.is_a?(String)\n    reset.call\n    p x.upcase\n  end\n  0\nend",
        "undefined method `upcase` for Int",
    );
    err(
        "def g[T](x: T, z: T) -> Int\n  reset = -> { x = z }\n  if x.is_a?(Int)\n    reset.call\n    return x + 1\n  end\n  0\nend",
        "undefined method `+` for T",
    );
    // Implicit calls run it too (interpolation calls `to_s`).
    err(
        "class C\n  var @r: (() -> Void)? = nil\n  def set(r: () -> Void) -> Void\n    @r = r\n    nil\n  end\n  override def to_s -> String\n    if r = @r\n      r.call\n    end\n    \"c\"\n  end\nend\ndef f(x: Int | String, c: C) -> Int\n  c.set(-> { x = 5; nil })\n  x = \"s\"\n  if x.is_a?(String)\n    s = \"#{c}\"\n    p x.upcase\n  end\n  0\nend",
        "undefined method `upcase` for Int",
    );
    // A lambda made under a narrowing may run after the local changes.
    err(
        "def f(x: Int | String) -> Int\n  r = -> { 0 }\n  if x.is_a?(String)\n    r = -> { p x.upcase; 0 }\n  end\n  x = 5\n  r.call\nend",
        "undefined method `upcase` for Int",
    );
    // A lambda made later in a loop's body may have run by the next turn.
    err(
        "def f(x: Int | String) -> Int\n  r = -> { nil }\n  i = 0\n  while i < 2\n    if x.is_a?(String)\n      r.call\n      p x.upcase\n    end\n    r = -> { x = 5; nil }\n    i += 1\n  end\n  0\nend",
        "undefined method `upcase` for Int",
    );
    // A block given to a method that may keep it (a named `&blk`).
    err(
        "def keep(&blk: () -> Nil) -> Nil = nil\ndef f(x: Int | String) -> Int\n  if x.is_a?(String)\n    keep { p x.upcase; nil }\n  end\n  x = 5\n  0\nend",
        "undefined method `upcase` for Int",
    );
    // A local assigned once keeps its narrowing in a lambda; a block only
    // yielded to does not end narrowings; a block's own locals are new
    // each time it runs.
    ok("def g(s: String?) -> Int\n  x = s\n  if x\n    r = -> { x.size }\n    r.call + x.size\n  else\n    0\n  end\nend\np g(\"abc\")");
    ok("def f(xs: Array[Int]) -> Int\n  found: Int? = nil\n  xs.each { |x| found = x if x > 2 }\n  if found\n    puts found\n    found + 1\n  else\n    0\n  end\nend\np f([1, 5])");
    ok("def f(xs: Array[String?]) -> Int\n  r = -> { 0 }\n  xs.each do |e|\n    y = e\n    if y\n      r = -> { y.size }\n    end\n  end\n  r.call\nend");
    // A local first assigned in a lambda is its own, though the body
    // assigns the name later: narrowed inside and outside.
    ok("def f(c: Channel[Int]) -> Int\n  n = 0\n  l = -> do\n    r = c.try_receive\n    n += r if r\n    nil\n  end\n  l.call\n  r = c.try_receive\n  return 0 unless r\n  n + r\nend");
    // In a loop, before its calls are checked, any block counts as one
    // that may be kept; inside the block an assignment still narrows.
    err(
        "def f(xs: Array[Int]) -> Int\n  i = 0\n  while i < 2\n    last: Int? = nil\n    xs.each { |v| last = v }\n    p last + 1 if last\n    i += 1\n  end\n  0\nend",
        "undefined method `+` for Nil",
    );
    ok("x: String? = nil\n[\"foo\", \"bar\"].each do |i|\n  x = i\n  p x + \"123\"\nend");
    // A block's own locals are new each time it runs: the iterator idiom
    // works inside another block.
    ok("def f(xs: Array[String?]) -> Int\n  t = 0\n  [1].each do |_|\n    found: String? = nil\n    xs.each { |x| found = x if x }\n    if found\n      t += found.size\n    end\n  end\n  t\nend");
    // A closure made later in a block may change the block's own local
    // before a lambda that tested it runs.
    err(
        "def f(s: String) -> Int\n  t = 0\n  [1].each do |i|\n    y: String? = s\n    k = -> { 0 }\n    a = -> do\n      if y\n        k.call\n        y.size\n      else\n        0\n      end\n    end\n    k = -> { y = nil; 0 }\n    t += a.call\n  end\n  t\nend",
        "undefined method `size` for Nil",
    );
    // A block's own `y`, though the loop assigns another `y` after it.
    ok("def f(xs: Array[String?]) -> Int\n  i = 0\n  t = 0\n  while i < 2\n    xs.each do |v|\n      y = v\n      t += y.size if y\n    end\n    y = \"z\"\n    i += 1\n  end\n  t\nend");
}

#[test]
fn an_anonymous_block_is_not_kept() {
    // Only yielded to, or passed on to another anonymous one.
    err(
        "def keep(&blk: () -> Void) -> Void = nil\ndef fwd(&: () -> Void) -> Void = keep(&)",
        "cannot be passed to `keep`, which may keep it",
    );
    err(
        "def wrap(&: () -> Void) -> (() -> Void) = -> { yield }",
        "`yield` in a closure that may run later",
    );
    ok("def anon(&: () -> Void) -> Void = yield\ndef fwd(&: () -> Void) -> Void = anon(&)");
    // Whether a method keeps its block is part of its signature.
    err(
        "class A\n  def run(&: () -> Void) -> Void = yield\nend\nclass B < A\n  override def run(&blk: () -> Void) -> Void = nil\nend",
        "`run` cannot keep its block",
    );
    // A class that keeps the block of the `each` `Enumerable` yields to,
    // with `Enumerable` included by an extension of the class (#1299's
    // review): refused at the extension, which makes the pair (#1322).
    err_at(
        "class C\n  def each(&blk: (Int) -> Void)\n    blk.call(1)\n  end\nend\nextension C\n  include Enumerable[Int]\nend",
        "this extension makes `C#each`, which keeps its block (`&blk`), run for `Enumerable#each` on `C`, which only yields to it (`&:`), and callers rely on that",
        6,
    );
}

/// #1322: a method inherited from a superclass that keeps its block is
/// refused as the implementation of a `&:` method that only the class's
/// own ancestors bring (a module it includes), at the class: the pairing
/// is made there. General over every `&:` method, `Enumerable#each` or a
/// module of the program's.
#[test]
fn an_inherited_method_keeping_its_block_implements_no_anonymous_one() {
    let keeps = "class A\n  def each(&blk: (Int) -> Void)\n    blk.call(1)\n  end\nend\n";
    let msg = |c: &str, req: &str, sup: &str| {
        format!("`{c}` gets `{req}#each`, which only yields to its block (`&:`), and its implementation is `{sup}#each`, which keeps it (`&blk`): callers of `{req}#each` rely on that; define `each` in `{c}` without keeping the block")
    };
    // The issue's shape, at the including class's line.
    err_at(
        &format!("{keeps}class B < A\n  include Enumerable[Int]\nend"),
        &msg("B", "Enumerable", "A"),
        6,
    );
    // Two levels up.
    err(
        &format!("{keeps}class M < A\nend\nclass N < M\n  include Enumerable[Int]\nend"),
        &msg("N", "Enumerable", "A"),
    );
    // A generic superclass.
    err(
        "class G[T]\n  def each(&blk: (T) -> Void); end\nend\nclass H < G[Int]\n  include Enumerable[Int]\nend",
        &msg("H", "Enumerable", "G"),
    );
    // A module of the program's, and one that includes it.
    err(
        "module Walk\n  abstract def each(&: (Int) -> Void)\nend\nmodule Walk2\n  include Walk\nend\nclass A\n  def each(&blk: (Int) -> Void)\n    blk.call(1)\n  end\nend\nclass B < A\n  include Walk\nend\nclass C < A\n  include Walk2\nend",
        &msg("B", "Walk", "A"),
    );
    err(
        "module Walk\n  abstract def each(&: (Int) -> Void)\nend\nmodule Walk2\n  include Walk\nend\nclass A\n  def each(&blk: (Int) -> Void)\n    blk.call(1)\n  end\nend\nclass C < A\n  include Walk2\nend",
        &msg("C", "Walk", "A"),
    );
    // A requirement whose block takes `Self`: the same pairing.
    err(
        "module Req\n  abstract def each(&: (Self) -> Void) -> Void\nend\nclass P\n  def each(&blk: (Self) -> Void)\n    blk.call(self)\n  end\nend\nclass T < P\n  include Req\nend",
        &msg("T", "Req", "P"),
    );
    // Accepted: the inherited method yields (`&:`); or a class in between
    // overrides it with one that yields.
    ok("class A\n  def each(&: (Int) -> Void)\n    yield 1\n  end\nend\nclass B < A\n  include Enumerable[Int]\nend\np B.new.to_a");
    ok(&format!("{keeps}class M < A\n  override def each(&: (Int) -> Void)\n    yield 2\n  end\nend\nclass N < M\n  include Enumerable[Int]\nend\np N.new.to_a"));
}

/// #1322's matrix: a method that may keep its block (`&blk`) never runs in
/// the place of one declared `&:`, over the axes the pairs come from:
/// where the keeping method is (the class itself, a superclass, a module
/// the class includes, a superclass's module, a module included through
/// another module, the class's own method under an extension's include)
/// x the `&:` declaration (abstract, concrete) x the side (instance,
/// class). The expected verdict is derived from the order of resolution,
/// not from a run: a concrete `&:` method that comes first is the
/// implementation (accepted); otherwise the keeping method implements it
/// (refused). Skipped here, tested elsewhere: the keeper being the
/// standard library's, a class's or a module's (`diagnostics.rs`,
/// `a_standard_keeper_under_a_programs_anonymous_declaration_is_refused`,
/// which loads a std module); an extension in another
/// cog, and a subclass in another cog (`cogs.rs`,
/// `a_cog_class_keeping_its_block_implements_no_anonymous_method_elsewhere`);
/// a `static`-generated method, which cannot take a block (`def_method`'s
/// signatures have none, docs/14 §5), so cannot keep one.
#[test]
fn kept_block_pairs_matrix() {
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Owner {
        Own,
        Super,
        Module,
        SuperModule,
        Nested,
        Extension,
    }
    use Owner::*;
    for side in ["", "self."] {
        for abstract_decl in [true, false] {
            for owner in [Own, Super, Module, SuperModule, Nested, Extension] {
                let req = if abstract_decl {
                    format!(
                        "module Req\n  abstract def {side}each(&: (Int) -> Void) -> Void\nend\n"
                    )
                } else {
                    format!(
                        "module Req\n  def {side}each(&: (Int) -> Void)\n    yield 1\n  end\nend\n"
                    )
                };
                // (An own method replacing a concrete one says `override`.)
                let kw = if !abstract_decl && matches!(owner, Own | Extension) {
                    "override "
                } else {
                    ""
                };
                let keeper =
                    format!("  {kw}def {side}each(&blk: (Int) -> Void)\n    blk.call(1)\n  end\n");
                let classes = match owner {
                    Own => format!("class T\n  include Req\n{keeper}end\n"),
                    Super => format!("class P\n{keeper}end\nclass T < P\n  include Req\nend\n"),
                    Module => format!("module Keeper\n{keeper}end\nclass T\n  include Req\n  include Keeper\nend\n"),
                    SuperModule => format!("module Keeper\n{keeper}end\nclass P\n  include Keeper\nend\nclass T < P\n  include Req\nend\n"),
                    Nested => format!("module Keeper\n{keeper}end\nmodule K2\n  include Keeper\nend\nclass T\n  include Req\n  include K2\nend\n"),
                    Extension => format!("class T\n{}end\nextension T\n  include Req\nend\n", keeper.replace("override ", "")),
                };
                let src = format!("{req}{classes}");
                // A concrete `&:` method of `T`'s include, before the
                // superclass in the order, is `T`'s implementation itself.
                let refused = abstract_decl || !matches!(owner, Super | SuperModule);
                let errs = diagnostics(&src);
                let flagged = errs
                    .iter()
                    .any(|e| e.contains("only yields to") && e.contains("`&blk`"));
                assert_eq!(
                    flagged, refused,
                    "side {side:?}, abstract {abstract_decl}, {owner:?}:\n{src}\n{errs:?}"
                );
            }
        }
    }
}

#[test]
fn array_literals_take_the_union_member_they_fit() {
    ok("def f(t: [Int, String] | Array[Int]) -> Int = 1\np f([1, \"a\"]), f([1, 2])");
    ok("def g(t: [Int, String] | [Int, Int]) -> Int = 1\np g([1, 2]), g([1, \"x\"])");
    err(
        "def h(t: [Int, String] | [Int, Int]) -> Int = 1\np h([1, 2.0])",
        "expects [Int, String] | [Int, Int]",
    );
}

#[test]
fn closures_that_may_run_later_in_more_places() {
    // A pattern binds as an assignment does.
    err(
        "def f(s: Int | String) -> Int\n  x = s\n  if x.is_a?(String)\n    r = -> { p x.upcase; 0 }\n    0 => x\n    return r.call\n  end\n  0\nend",
        "undefined method `upcase` for Int",
    );
    // A body a rescue retries runs again.
    err(
        "def f(x: Int | String) -> Int\n  r = -> { nil }\n  n = 0\n  begin\n    if x.is_a?(String)\n      r.call\n      p x.upcase\n    end\n    r = -> { x = 5; nil }\n    n += 1\n    raise \"again\" if n < 2\n  rescue RuntimeError\n    retry\n  end\n  0\nend",
        "undefined method `upcase` for Int",
    );
    // A lambda in a parameter's default value.
    err(
        "def f(x: Int | String, r: () -> Void = -> { x = 5; nil }) -> Int\n  if x.is_a?(String)\n    r.call\n    p x.upcase\n  end\n  0\nend",
        "undefined method `upcase` for Int",
    );
    // `Channel.select`'s blocks run after its block returns.
    err(
        "def f(x: Int | String) -> Void\n  Channel.select do |s|\n    if x.is_a?(String)\n      s.default { p x.upcase; nil }\n    end\n    x = 5\n  end\nend",
        "undefined method `upcase` for Int",
    );
    // An immutable field cannot be assigned by a closure that may run
    // after `initialize`.
    err(
        "class C\n  @x: Int\n  @r: () -> Void\n  def initialize\n    @x = 1\n    @r = -> { @x = 5; nil }\n  end\nend",
        "a closure that may run later, after `initialize`, cannot assign it",
    );
    // The method's block cannot go to a task unchecked.
    err(
        "def later(&: () -> Void) -> Task[Nil] = Task.spawn(&)",
        "which runs it in a task",
    );
    // A closure that may run later is run after others made later in the
    // body, which may have assigned the local.
    err(
        "def f(x: Int | String) -> Void\n  g = -> { nil }\n  a = -> { if x.is_a?(String)\n    g.call\n    p x.upcase\n  end\n  nil }\n  g = -> { x = 5; nil }\n  a.call\nend",
        "undefined method `upcase` for Int",
    );
    // In `initialize`, a field's narrowing does not reach a closure that
    // may run after the field is assigned again; nor may one assign it,
    // by any form of assignment.
    err(
        "class C\n  @x: Int | String\n  @r: () -> Void\n  def initialize\n    @x = \"s\"\n    @r = -> { nil }\n    if @x.is_a?(String)\n      @r = -> { p @x.upcase; nil }\n    end\n    @x = 5\n  end\nend",
        "undefined method `upcase` for Int",
    );
    err(
        "class C\n  @n: Int\n  @r: () -> Void\n  def initialize\n    @n = 1\n    @r = -> { @n += 1; nil }\n  end\nend",
        "field `@n` is immutable",
    );
    // An overload or a constructor is not an override.
    ok("class P\n  def run(&: () -> Void) -> Void = yield\nend\nclass Q < P\n  def run(n: Int, &blk: () -> Void) -> Void = nil\nend");
    ok("class C\n  def initialize(&: () -> Void)\n    yield\n  end\nend\nclass D < C\n  def initialize(&blk: () -> Void)\n    super(&blk)\n  end\nend");
    // Nor can an extension's method keep a block the one it hides yields.
    err(
        "def keep(b: () -> Void) -> Void = nil\nclass A\n  def run(&: () -> Void) -> Void = yield\nend\nclass C < A\nend\nextension C\n  def run(&blk: () -> Void) -> Void = keep(blk)\nend",
        "`run` cannot keep its block",
    );
}

/// #1399: a body a `retry` runs again is checked as a loop's body: what
/// it and its clauses assign is widened before it. Over where the local is
/// assigned (the body, the clause, an inner `begin`'s `ensure`, a `while`
/// in the body, a field in `initialize`) × where it is read (the body's
/// start, the clause, `else`, `ensure`, after the `begin`), the read
/// `y: Nil = x` is refused wherever an earlier run may have assigned an
/// `A`; without the `retry` the body's start still sees `nil`.
#[test]
fn a_retried_body_widens_what_it_assigns() {
    let assigns = [
        ("x = A.new\n", ""),
        ("", "x = A.new\n"),
        ("begin\np 1\nensure\nx = A.new\nend\n", ""),
        ("m = 0\nwhile m < 1\nm += 1\nx = A.new\nend\n", ""),
    ];
    for (in_body, in_clause) in assigns {
        let prog = |read_start: &str, read_clause: &str, retry: &str| {
            format!(
                "class A\nend\ndef f -> Int\nx: A? = nil\nn = 0\nbegin\nn += 1\n{read_start}{in_body}raise \"e\" if n < 2\nrescue\n{read_clause}{in_clause}{retry}\nend\n0\nend\n"
            )
        };
        let read = "y: Nil = x\n";
        // At the body's start: refused only because of the retry.
        err(&prog(read, "", "retry"), "Nil");
        ok(&prog(read, "", "p 0"));
    }
    // In the clause, after an assignment in the clause on an earlier run.
    err(
        "class A\nend\ndef f -> Int\nx: A? = nil\nn = 0\nbegin\nn += 1\nraise \"e\" if n < 3\nrescue\ny: Nil = x\nx = A.new\nretry\nend\n0\nend\n",
        "Nil",
    );
    ok("class A\nend\ndef f -> Int\nx: A? = nil\nn = 0\nbegin\nn += 1\nraise \"e\" if n < 3\nrescue\ny: Nil = x\nx = A.new\nend\n0\nend\n");
    // In `else`, `ensure` and after the `begin`, assigned only in the
    // clause: a later run's body ends normally with what an earlier
    // clause assigned.
    for (read_else, read_ensure, read_after) in [
        ("y: Nil = x\n", "", ""),
        ("", "y: Nil = x\n", ""),
        ("", "", "y: Nil = x\n"),
    ] {
        let prog = |retry: &str| {
            format!(
                "class A\nend\ndef f -> Int\nx: A? = nil\nn = 0\nbegin\nn += 1\nraise \"e\" if n < 2\nrescue\nx = A.new\n{retry}\nelse\n{read_else}p 1\nensure\n{read_ensure}p 2\nend\n{read_after}0\nend\n"
            )
        };
        err(&prog("retry"), "Nil");
    }
    // `else` without the retry: the clause did not run before it.
    ok("class A\nend\ndef f -> Int\nx: A? = nil\nn = 0\nbegin\nn += 1\nraise \"e\" if n < 2\nrescue\nx = A.new\nelse\ny: Nil = x\nend\n0\nend\n");
    // A field `initialize` assigns, read at the body's start.
    err(
        "class A\nend\nclass C\n  @x: A?\n  def initialize\n    @x = nil\n    n = 0\n    begin\n      n += 1\n      y: Nil = @x\n      @x = A.new\n      raise \"e\" if n < 2\n    rescue\n      retry\n    end\n  end\nend\n",
        "Nil",
    );
    // #1406: the walk sees every assignment, wherever it sits: in a method
    // reference's receiver, a pattern's pin, value or range, `expr in pat`,
    // an assignment target's receiver; a field rebound by a bang. A
    // `retry` hidden there is seen too. The same walk serves loops,
    // blocks, lambdas and what `rescue`/`ensure` see after the body.
    let pre = "class A\n  def take(n: Int) -> String = \"A:#{n}\"\nend\ndef keep(a: A) -> A = a\ndef idb(b: Int, z: Nil) -> Int = b\nclass H\n  var @v: Int = 0\n  attr_accessor :v\nend\ndef hold(a: A) -> H = H.new\n";
    let read = "z = x || 5\ns += z + 1\n";
    let refused = "undefined method `+`";
    for assign in [
        "g = keep(x = A.new).:take\n",
        "case 1\nin ^((x = A.new; 1)) then p :one\nelse p :other\nend\n",
        "ok = 1 in ^((x = A.new; 1))\n",
        "hold(x = A.new).v = 1\n",
        "hold(x = A.new).v, k = 1, 2\n",
    ] {
        // Retried.
        err(
            &format!("{pre}def f -> Int\nx: A? = nil\nn = 0\ns = 0\nbegin\nn += 1\n{read}{assign}raise \"e\" if n < 2\nrescue\nretry\nend\ns\nend\n"),
            refused,
        );
        // A loop's body.
        err(
            &format!("{pre}def f -> Int\nx: A? = nil\nn = 0\ns = 0\nwhile n < 2\nn += 1\n{read}{assign}end\ns\nend\n"),
            refused,
        );
        // A block called again.
        err(
            &format!(
                "{pre}def f -> Int\nx: A? = nil\ns = 0\n2.times do\n{read}{assign}end\ns\nend\n"
            ),
            refused,
        );
        // A rescue clause after the body assigned.
        err(
            &format!("{pre}def f -> Int\nx: A | Int = 1\ns = 0\nbegin\n{assign}raise \"b\"\nrescue\ns += x + 1\nend\ns\nend\n"),
            refused,
        );
    }
    // A `retry` hidden in a method reference's receiver.
    err(
        &format!("{pre}def f -> Int\nx: A? = nil\nn = 0\ns = 0\nbegin\nn += 1\n{read}x = A.new\nraise \"e\" if n < 2\nrescue\ng = idb(1, retry).:to_s\nend\ns\nend\n"),
        refused,
    );
    // A field rebound by a bang, retried and in a loop.
    for (open, close) in [
        ("begin\n", "raise \"e\" if n < 2\nrescue\nretry\nend\n"),
        ("while n < 2\n", "end\n"),
    ] {
        err(
            &format!("extension Int\n  def flip -> Int | String = \"s\"\nend\nclass C\n  @x: Int | String\n  @s: Int\n  def initialize\n    @x = 1\n    n = 0\n    s = 0\n    {open}n += 1\n    s += @x + 1\n    @x.flip!\n    {close}    @s = s\n  end\nend\n"),
            "expects String but found Int",
        );
    }
    // What a `case/in` arm's pattern binds is the arm's own (docs/01
    // §11): it assigns no outer local, so nothing is widened for it.
    // (#1406's review: r04, r06, r07.)
    for arm in [
        "case A.new\nin A => x then p 1\nend\n",
        "case [A.new]\nin [x] then p 1\nelse p 0\nend\n",
        "case {k: A.new}\nin {k: x} then p 1\nelse p 0\nend\n",
    ] {
        ok(&format!("{pre}def f -> Int\nx: A? = nil\nn = 0\ns = 0\nbegin\nn += 1\n{read}{arm}raise \"e\" if n < 2\nrescue\nretry\nend\ns\nend\n"));
    }
    // A lambda's keyword-only parameter default runs when it is called:
    // an assignment there is seen (the one default a procedure may take).
    err(
        &format!("{pre}def f -> Int\nx: A? = nil\ns = 0\n2.times do\n{read}g = ->(*, k: Int = (x = A.new; 1)) {{ k }}\ng.call\nend\ns\nend\n"),
        refused,
    );
    // A field's own `foo!` (its type has it) rebinds nothing, in
    // `initialize` or elsewhere; nor does any bang outside `initialize`,
    // where a field cannot be assigned (#1406's review: g01, g02, g03).
    ok("class Out\n  var @n: Int\n  def initialize; @n = 0; end\n  def write!(s: String) -> Int\n    @n += s.size\n    @n\n  end\n  def n -> Int = @n\nend\nclass Log\n  @out: Out?\n  @items: Array[String]\n  def initialize(out: Out?, items: Array[String])\n    @out = out\n    @items = items\n  end\n  def flush -> Int\n    if @out\n      @items.each { |i| @out.write!(i) }\n      return @out.n\n    end\n    0\n  end\n  def flush2 -> Int\n    return 0 if @out.nil?\n    i = 0\n    while i < @items.size\n      @out.write!(@items[i])\n      i += 1\n    end\n    @out.n\n  end\n  def ok? -> Bool = !@out.nil? && @out.write!(\"x\") > 0 && @out.n > 0\nend\np Log.new(Out.new, [\"a\", \"bc\"]).flush\np Log.new(Out.new, [\"a\", \"bc\"]).flush2\np Log.new(Out.new, [\"a\", \"bc\"]).ok?\np Log.new(nil, [\"a\"]).flush\n");
    ok("class Out\n  var @n: Int\n  def initialize; @n = 0; end\n  def write!(s: String) -> Int\n    @n += s.size\n    @n\n  end\n  def n -> Int = @n\nend\nclass Log\n  @out: Out?\n  def initialize(out: Out?, items: Array[String])\n    @out = out\n    if @out\n      items.each { |i| @out.write!(i) }\n      p @out.n\n    end\n  end\nend\nLog.new(Out.new, [\"a\", \"bc\"])\n");
    ok("class Out\n  var @n: Int\n  def initialize; @n = 0; end\n  def write!(s: String) -> Int\n    @n += s.size\n    @n\n  end\n  def n -> Int = @n\nend\ndef flush(out0: Out?, items: Array[String]) -> Int\n  out = out0\n  return 0 if out.nil?\n  items.each { |i| out.write!(i) }\n  out.n\nend\np flush(Out.new, [\"a\", \"bc\"])\n");
    // The cost, as for a loop: a retried body widens to the declared type,
    // so a nilable local assigned there is nilable at the body's start
    // (declare it `x: A`, or test it before use).
    err(
        "class A\n  def take(n: Int) -> String = \"A:#{n}\"\nend\ndef f -> Int\nx: A? = A.new\nn = 0\nbegin\nn += 1\np x.take(n)\nraise \"e\" if n < 2\nrescue\nx = A.new\nretry\nend\nn\nend\n",
        "undefined method `take` for Nil",
    );
    ok("class A\n  def take(n: Int) -> String = \"A:#{n}\"\nend\ndef f -> Int\nx: A = A.new\nn = 0\nbegin\nn += 1\np x.take(n)\nraise \"e\" if n < 2\nrescue\nx = A.new\nretry\nend\nn\nend\n");
    // A `retry` of an inner `begin` runs the inner body again, not the
    // outer: the outer body's assignment before it is not an earlier run.
    ok("class A\nend\ndef f -> Int\nx: A? = nil\nn = 0\nbegin\ny: Nil = x\nx = A.new\nbegin\nn += 1\nraise \"e\" if n < 2\nrescue\nretry\nend\nend\n0\nend\n");
    err(
        "class A\nend\ndef f -> Int\nx: A? = nil\nn = 0\nbegin\nbegin\nn += 1\ny: Nil = x\nraise \"e\" if n < 2\nrescue\nx = A.new\nretry\nend\nend\n0\nend\n",
        "Nil",
    );
}

#[test]
fn inheritance_cycles_are_errors() {
    err(
        "class A < A; end",
        "superclass cycle: `A` would inherit from itself",
    );
    err(
        "class A < B; end\nclass B < A; end",
        "superclass cycle: `B` would inherit from itself",
    );
    err(
        "class G[T] < H[T]; end\nclass H[T] < G[T]; end",
        "superclass cycle",
    );
    err(
        "module M\n  include M\nend",
        "cyclic include: `M` would include itself",
    );
    err(
        "module M\n  include N\nend\nmodule N\n  include M\nend\nclass A\n  include M\nend",
        "cyclic include: `N` would include itself",
    );
    // Through an extension (with growing type arguments, it used to hang).
    err(
        "module N[T]\nend\nmodule M[T]\n  include N[Array[T]]\nend\nextension N[T]\n  include M[T]\nend",
        "cyclic include: `N` would include itself",
    );
    err(
        "module N\nend\nmodule M\n  include N\nend\nextension N\n  include M\nend",
        "cyclic include: `N` would include itself",
    );
}

#[test]
fn calls_a_class_test_cannot_choose_are_errors() {
    // Members of one class differing only in type arguments.
    err(
        "extension Array[T <: Int]\n  def desc -> String = \"ints\"\nend\nextension Array[T <: String]\n  def desc -> String = \"strs\"\nend\ndef pk(i: Int) -> Array[Int] | Array[String] = i > 0 ? [1] : [\"a\"]\nputs pk(1).desc",
        "cannot tell at run time which `desc` to call for Array[Int] and Array[String]: extension Array[T <: Int]#desc or extension Array[T <: String]#desc",
    );
    // Overloads chosen by an argument's type, in a block checked per type.
    err(
        "class Foo\n  def sub(o: Int) -> Int = 1\n  def sub(o: String) -> Int = 2\nend\ndef pk(i: Int) -> Array[Int] | Array[String] = i > 0 ? [1] : [\"a\"]\nf = Foo.new\npk(1).each { |x| p f.sub(x) }",
        "cannot tell at run time which `sub` to call on Foo: Foo#sub(Int) or Foo#sub(String)",
    );
    // A module and an unrelated member: a value may be both.
    err(
        "module M\nend\nclass A\nend\nextension A\n  def ext -> String = \"A\"\nend\nextension M\n  def ext -> String = \"M\"\nend\ndef pk(i: Int) -> A | M = A.new\nputs pk(1).ext",
        "cannot tell at run time which `ext` to call for A and M",
    );
    // A type parameter member is tested by its bound's class, so a module
    // beside it clashes as beside the bound (#1643: tested by the owner of
    // the method found, `Object` for an `extension Object` method, the
    // pair passed, and a `D[String] < Base` held as `M[String]` ran
    // `Object#tj` through `A`).
    let dm = "module M[X]\n  abstract def x -> X\nend\nclass Base\n  def initialize; end\nend\nclass D[T] < Base\n  include M[T]\n  @v: T\n  def initialize(@v: T); end\n  override def x -> T = @v\nend\nmodule N\nend\nextension Object\n  def tj -> String = \"Obj\"\nend\nextension M[X <: String]\n  def tj -> String = \"Mstr #{self.x.size}\"\nend\n";
    for (sig, between) in [
        ("[A <: Base](v: A | M[String])", " for Base and M[String]"),
        ("[A <: Base](v: M[String] | A)", " for M[String] and Base"),
        // (Related classes: by #1344's test of what `A` may be.)
        (
            "[A <: D[Int]](v: A | M[String])",
            ": a value of type A may be of any class within its bounds",
        ),
        ("[A <: N](v: A | M[String])", " for N and M[String]"),
        // (#1645: one keyed at `Object`, unbounded, bounded by `Object`,
        // down a chain, or by a bound no class test tells, clashes with
        // every module member; each ran `Object#tj` for an `M[String]`.)
        ("[A](v: A | M[String])", " for Object and M[String]"),
        (
            "[A <: Object](v: A | M[String])",
            " for Object and M[String]",
        ),
        ("[A, B <: A](v: B | M[String])", " for Object and M[String]"),
        ("[A](v: M[String] | A)", " for M[String] and Object"),
        (
            "[A <: Object?](v: A | M[String])",
            " for Object and M[String]",
        ),
        (
            "[A <: Base?](v: A | M[String])",
            " for Object and M[String]",
        ),
        (
            "[A <: Base & N](v: A | M[String])",
            " for Object and M[String]",
        ),
        (
            "[A <: Object & N](v: A | M[String])",
            " for Object and M[String]",
        ),
    ] {
        err(
            &format!("{dm}def f{sig} -> String = v.tj\n"),
            &format!("cannot tell at run time which `tj` to call{between}"),
        );
    }
    // A bound below the owner of a tied method: the entry is the bound's
    // class, and #1344's test of the members that may be of it at other
    // type arguments reads the bound's instantiation there too (#1647's
    // review: it looked for the owner's entry and skipped the test).
    err(
        "class P[T]\n  @v: T\n  def initialize(@v: T); end\nend\nextension P[T]\n  def tj -> String = \"P\"\nend\nclass Q[T] < P[T]\nend\nextension Q[T <: Int]\n  def tj -> String = \"Q #{@v + 1}\"\nend\nclass R[T] < Q[T]\nend\ndef upr(q: R[String]) -> P[String] = q\ndef f[A <: R[Int]](v: A | P[String]) -> String = v.tj\nputs f[R[Int]](R.new(1))\nputs f[R[Int]](upr(R.new(\"s\")))\n",
        "may be a R at other type arguments",
    );
    err(
        "module M[X]\n  abstract def x -> X\nend\nclass P[T]\n  @v: T\n  def initialize(@v: T); end\nend\nextension Object\n  def tj -> String = \"O\"\nend\nextension M[X <: Int]\n  def tj -> String = \"M #{self.x + 1}\"\nend\nclass R[T] < P[T]\n  include M[T]\n  override def x -> T = @v\nend\ndef upr(q: R[String]) -> P[String] = q\ndef f[A <: R[Int]](v: A | P[String]) -> String = v.tj\nputs f[R[Int]](R.new(1))\nputs f[R[Int]](upr(R.new(\"s\")))\n",
        "cannot tell at run time which `tj` to call",
    );
    // A bound below the owner whose method is right for every value of
    // it: told apart from the other member by its class (refused when
    // tested by the owner, `D`).
    ok("class D[T]\n  @v: T\n  def initialize(@v: T); end\n  def tj -> String = \"D\"\nend\nextension D[T <: Int]\n  def tj -> String = \"Dint #{@v + 1}\"\nend\nclass E < D[Int]\n  def initialize; super(1); end\nend\ndef f[A <: E](v: A | D[String]) -> String = v.tj\nputs f[E](E.new)\nputs f[E](D.new(\"s\"))\n");
    // Controls: a bound unrelated to no module (a plain class beside
    // `Base`), and one under the module, are told apart by a class test.
    ok(&format!("{dm}class Other\n  def initialize; end\nend\nextension Other\n  def tj -> String = \"O\"\nend\ndef f[A <: Base](v: A | Other) -> String = v.tj\nputs f[Base](Base.new), f[Base](Other.new)\n"));
    ok(&format!("{dm}def f[A <: D[String]](v: A | M[String]) -> String = v.tj\nputs f[D[String]](D.new(\"ab\"))\n"));
    err(
        "extension Array[T <: Int]\n  def to_s -> String = \"ints\"\nend\ndef pk(i: Int) -> Array[Int] | Array[String] = i > 0 ? [1] : [\"a\"]\nputs \"#{pk(1)}\"",
        "cannot tell at run time which `to_s` the interpolation calls for Array",
    );
    // A block checked once per type, the parameter's check first: the
    // stored table holds its entry at `Object`, which clashes as well.
    err(
        &format!("{dm}def g[A](i: Int, a: Array[A], b: Array[M[String]]) -> Void\n  v = i == 0 ? a : b\n  v.each {{ |x| puts x.tj }}\nend\n"),
        "cannot tell at run time which `tj` to call for Object and M[String]",
    );
    // A concrete `Object` member, through a block checked per type (a
    // union of `Object` and a module would be `Object`): its test matches
    // every value too, in either order (#1645, decided (i)).
    let bx = "class Box[T]\n  var @v: T\n  def initialize(@v: T); end\n  def each(&blk: (T) -> Void) -> Void\n    blk.call(@v)\n    nil\n  end\nend\n";
    for u in [
        "Box[Object] | Box[M[String]]",
        "Box[M[String]] | Box[Object]",
    ] {
        err(
            &format!("{dm}{bx}def pk(i: Int) -> {u} = Box[Object].new(1)\npk(1).each {{ |x| puts x.tj }}\n"),
            "cannot tell at run time which `tj` to call",
        );
        err(
            &format!("{dm}{bx}extension M[X <: String]\n  def to_s -> String = \"Ms\"\nend\ndef pk(i: Int) -> {u} = Box[Object].new(1)\npk(1).each {{ |x| puts \"#{{x}}\" }}\n"),
            "cannot tell at run time which `to_s`",
        );
    }
    // An interpolation of one bounded by `Object` beside a module whose
    // extension gives a `to_s`: the same clash (#1645).
    err(
        &format!("{dm}extension M[X <: String]\n  def to_s -> String = \"Ms\"\nend\ndef f[A <: Object](v: A | M[String]) -> String = \"#{{v}}\"\n"),
        "cannot tell at run time which `to_s` the interpolation calls for Object and M",
    );
    err(
        &format!("{dm}extension M[X <: String]\n  def to_s -> String = \"Ms\"\nend\ndef f[A <: Object](v: M[String] | A) -> String = \"#{{v}}\"\n"),
        "cannot tell at run time which `to_s` the interpolation calls for M and Object",
    );
    // With no extension `to_s` on either side, both run the value's own:
    // an `Object` entry beside a module is no clash (#1645, decided (1);
    // #1673's review, round two), through a parameter, a hash's keys, or
    // a block checked per type, in either order, with a class overriding
    // `to_s` or not.
    let pn = "module N\nend\nclass C\n  include N\n  def initialize; end\nend\n";
    ok(&format!("{pn}def g[A <: Object](v: A | N) -> String = \"<#{{v}}>\"\nn: N = C.new\nputs g[Int](1), g[Int](n)\n"));
    ok(&format!("{pn}def pick(i: Int) -> Hash[Object, Int] | Hash[N, Int]\n  a: Hash[N, Int] = {{C.new => 1}}\n  b: Hash[Object, Int] = {{\"s\" => 2}}\n  i == 0 ? b : a\nend\npick(1).each {{ |k, v| puts \"<#{{k}}>\" }}\n"));
    let eo = "class E\n  include M[String]\n  def initialize; end\n  override def x -> String = \"e\"\n  override def to_s -> String = \"E-own\"\nend\n";
    for u in [
        "Box[Object] | Box[M[String]]",
        "Box[M[String]] | Box[Object]",
    ] {
        ok(&format!("{dm}{bx}{eo}def pk(i: Int) -> {u} = i == 0 ? Box[Object].new(E.new) : Box[M[String]].new(E.new)\npk(1).each {{ |x| puts \"#{{x}}\" }}\n"));
    }
    // A module member's `to_s` found as `Object`'s own is the value's own
    // too, beside an unrelated class or a number, in either order (#1675);
    // with `extension Object; include Show` (top-level or scoped),
    // `Object`'s own still stands over `Show`'s (#1533), so as well.
    let dn = "class D\n  def initialize; end\n  override def to_s -> String = \"D-own\"\nend\n";
    for u in ["Int | N", "N | Int", "D | N", "N | D"] {
        ok(&format!(
            "{pn}{dn}def g(v: {u}) -> String = \"<#{{v}}>\"\nn: N = C.new\nputs g(n)\n"
        ));
    }
    let show = "module Show\n  override def to_s -> String = \"Show!\"\nend\n";
    ok(&format!("{show}extension Object\n  include Show\nend\n{pn}{dn}def g(v: D | N) -> String = \"<#{{v}}>\"\n"));
    ok(&format!("{show}module Sc\n  extension Object\n    include Show\n  end\nend\nusing Sc\n{pn}{dn}def g(v: D | N) -> String = \"<#{{v}}>\"\n"));
    // An extension's own `to_s` for the module still clashes with an
    // unrelated member's own.
    err(
        &format!("{pn}{dn}extension N\n  def to_s -> String = \"N-ext\"\nend\ndef g(v: D | N) -> String = \"<#{{v}}>\"\n"),
        "cannot tell at run time which `to_s` the interpolation calls for D and N",
    );
    // An extension `to_s` on the `Object` side, beside a module with its
    // own: the extension's entry clashes as on the module side.
    err(
        "module N\n  override def to_s -> String = \"N-own\"\nend\nclass C\n  include N\n  def initialize; end\nend\nmodule Sc\n  extension Object\n    def to_s -> String = \"ExtObj\"\n  end\nend\nusing Sc\ndef g[A <: Object](v: A | N) -> String = \"<#{v}>\"\n",
        "cannot tell at run time which `to_s` the interpolation calls for Object and N",
    );
    // Class objects, whose tests all see `Class`: one with an extension's
    // `def self.to_s` beside one without, or two extensions', clash, as
    // the call `v.to_s` is refused (#1662); one alone is recorded.
    let fb =
        "class Foo\nend\nclass Bar\nend\nextension Foo\n  def self.to_s -> String = \"E\"\nend\n";
    err(
        &format!(
            "{fb}def u(i: Int) -> Type[Foo] | Type[Bar] = i == 0 ? Foo : Bar\nputs \"#{{u(0)}}\"\n"
        ),
        "cannot tell at run time which `to_s` the interpolation calls for Type[Foo] and Type[Bar] (give",
    );
    err(
        &format!("{fb}extension Bar\n  def self.to_s -> String = \"B\"\nend\ndef u(i: Int) -> Type[Foo] | Type[Bar] = i == 0 ? Foo : Bar\nputs \"#{{u(0)}}\"\n"),
        "cannot tell at run time which `to_s` the interpolation calls for Type[Foo] and Type[Bar] (give",
    );
    ok(&format!(
        "{fb}def u(i: Int) -> Type[Foo] | Int = i == 0 ? Foo : 1\nputs \"#{{u(0)}}\"\n"
    ));
    // A class object's entry, at `Class`, beside one at an ancestor of
    // `Class` (`Object`, `Shareable`, a parameter keyed there): the
    // `Class` test would take the other member's class objects too, `Bar`
    // through `A`, and run `Foo`'s extension on them (#1662, decided
    // (a)). Refused, in either order and through a block checked per
    // type, though the call `v.to_s` there is accepted.
    for (sig, what) in [
        ("[A](v: A | Type[Foo])", "Object and Type[Foo]"),
        ("[A](v: Type[Foo] | A)", "Type[Foo] and Object"),
        (
            "[A <: Shareable](v: A | Type[Foo])",
            "Shareable and Type[Foo]",
        ),
    ] {
        err(
            &format!("{fb}def k{sig} -> String = \"#{{v}}\"\n"),
            &format!("cannot tell at run time which `to_s` the interpolation calls for {what} ("),
        );
    }
    let bx = "class Box[T]\n  var @v: T\n  def initialize(@v: T); end\n  def each(&blk: (T) -> Void) -> Void\n    blk.call(@v)\n    nil\n  end\nend\n";
    for (u, what) in [
        ("Box[Object] | Box[Type[Foo]]", "Object and Type[Foo]"),
        ("Box[Type[Foo]] | Box[Object]", "Type[Foo] and Object"),
    ] {
        err(
            &format!("{fb}{bx}def pk(i: Int) -> {u} = Box[Object].new(Bar)\npk(0).each {{ |x| puts \"#{{x}}\" }}\n"),
            &format!("cannot tell at run time which `to_s` the interpolation calls for {what} ("),
        );
    }
    // Without an extension's `to_s` on either side, both run the value's
    // own: accepted.
    ok("class Foo\nend\ndef k[A](v: A | Type[Foo]) -> String = \"#{v}\"\nputs k(1), k(Foo)\n");
    // An active `extension Object` `to_s` beside a class object of its
    // own `self.to_s`: the parameter's entry, at `Object`, holds the
    // extension, the class object's at `Class` its own; refused, (a).
    err(
        "class Own\n  override def self.to_s -> String = \"Own-own\"\nend\nmodule Sx\n  extension Object\n    def to_s -> String = \"ExtObj\"\n  end\nend\nusing Sx\ndef k[A](v: A | Type[Own]) -> String = \"#{v}\"\n",
        "cannot tell at run time which `to_s` the interpolation calls for Object and Type[Own] (",
    );
    // An unbounded parameter beside a module with an extension's `to_s`:
    // the parameter's entry, keyed at `Object`, clashes with the module's
    // (#1645 (i)), as the call `v.to_s` there is refused; with no
    // extension, accepted.
    let n = "module N\nend\nclass C\n  include N\n  def initialize; end\nend\n";
    err(
        &format!("{n}extension N\n  def to_s -> String = \"N-ext\"\nend\ndef g[A](v: A | N) -> String = \"#{{v}}\"\n"),
        "cannot tell at run time which `to_s` the interpolation calls for Object and N (",
    );
    ok(&format!(
        "{n}def g[A](v: A | N) -> String = \"#{{v}}\"\nputs g(1), g(C.new)\n"
    ));
    // A module's object, `ClassIsA(Class)` taking it as a class's.
    ok("module M\nend\nextension M\n  def self.to_s -> String = \"M-ext\"\nend\ndef m(t: Type[M]) -> String = \"#{t}\"\nputs \"#{M}\", m(M)\n");
    // A class and its subclass, or unrelated classes: tested in order.
    ok("class Foo\nend\nclass Sub < Foo\nend\nextension Foo\n  def ext -> String = \"F\"\nend\nextension Sub\n  def ext -> String = \"S\"\nend\ndef pk(i: Int) -> Array[Foo] | Array[Sub] = [Sub.new]\nclass Box[T]\n  @v: T\n  def initialize(@v: T); end\n  def each(&blk: (T) -> Void) -> Void\n    blk.call(@v)\n    nil\n  end\nend\ndef pb(i: Int) -> Array[Foo] | Box[Sub] = Box.new(Sub.new)\npb(1).each { |x| puts x.ext }");
    // Called by name, natives' overloads and the value's own methods are
    // found; a check thrown away (an overload that does not match)
    // leaves nothing behind.
    ok("def pk(i: Int) -> Array[Int] | Array[Float] = i > 0 ? [1, 2] : [1.5]\np pk(1).map { |x| x + 1 }\npk(0).each { |x| p(1 + x) }");
    ok("module Shape\n  abstract def area -> Float\nend\nclass Sq\n  def area -> Float = 4.0\nend\nclass C\n  include Shape\n  def area -> Float = 3.0\nend\ndef pk(i: Int) -> Sq | Shape = i > 0 ? Sq.new : C.new\np pk(1).area");
    ok("class Foo\n  def sub(o: Int) -> Int = 1\n  def sub(o: String) -> Int = 2\nend\nclass R\n  def run(&blk: (String) -> String) -> String = blk.call(\"s\")\n  def run(&blk: (Int) -> Int) -> Int = blk.call(3)\nend\nf = Foo.new\np R.new.run { |x| f.sub(x); 5 }");
    // Overloads split between a class and its superclass: by name, the
    // subclass's is found for every argument.
    err(
        "class A\n  def foo(o: Int) -> String = \"i\"\nend\nclass B < A\n  def foo(o: String) -> String = o\nend\ndef pk(i: Int) -> Array[Int] | Array[String] = i > 0 ? [1] : [\"a\"]\nb = B.new\npk(1).each { |x| puts b.foo(x) }",
        "cannot tell at run time which `foo` to call on B: A#foo(Int) or B#foo(String)",
    );
    // Class objects whose class methods override no common one: two
    // unrelated included modules', or one of a different signature.
    err(
        "module M\n  def self.k -> Int = 1\nend\nmodule N\n  def self.k -> Int = 2\nend\nclass A\n  include M\nend\nclass B\n  include N\nend\ndef f(t: Type[A] | Type[B]) -> Int = t.k\np f(A)",
        "cannot tell at run time which `k` to call for Type[A] and Type[B]: M.k or N.k",
    );
    // (`B.k(x: Int = 0)` replaces `M.k` by the one pairing rule, an added
    // optional parameter: a common one, #536.)
    ok("module M\n  def self.k -> Int = 1\nend\nclass A\n  include M\nend\nclass B < A\n  override def self.k(x: Int = 0) -> Int = 2\nend\nclass C < A\nend\ndef f(t: Type[B] | Type[C]) -> Int = t.k\np f(C)");
    // `M#k` implements `S.k` on `A`, not on `Z`, which `S.k` does not
    // reach. (`S.k` is abstract: a module's method over a superclass's
    // with a body is refused at the include, #1533.)
    err(
        "module M\n  def self.k -> String = \"M\"\nend\nabstract class S\n  abstract def self.k -> String\nend\nclass A < S\n  include M\nend\nclass T < S\n  override def self.k -> String = \"T\"\nend\nclass Z\n  include M\nend\ndef f(t: Type[T] | Type[Z]) -> String = t.k\np f(Z)",
        "cannot tell at run time which `k` to call for Type[T] and Type[Z]: T.k or M.k",
    );
    // `&:k` on class objects whose class methods override no common one,
    // as the block `{ |c| c.k }`.
    err(
        "class A\n  def self.k -> Int = 1\nend\nclass B\n  def self.k -> Int = 2\nend\nxs: Array[Type[A] | Type[B]] = [A, B]\np xs.map(&:k)",
        "undefined method `k` for Type[A] | Type[B] (in `&:k`)",
    );
    err(
        "class A\n  def self.k -> Int = 1\nend\nclass B\n  def self.k -> Int = 2\nend\nxs: Array[Type[A] | Type[B]] = [A, B]\np xs.map { |c| c.k }",
        "cannot tell at run time which `k` to call for Type[A] and Type[B]",
    );
    // Each member's own result, as the block's: a generic module reached
    // with different arguments, and `Self` in a class method (instances).
    err(
        "module M[T]\n  def self.get -> T = raise \"x\"\nend\nclass A\n  include M[Int]\nend\nclass B\n  include M[String]\nend\nxs: Array[Type[A] | Type[B]] = [A, B]\nys: Array[Int] = xs.map(&:get)",
        "`&:get` returns Int | String but Int was expected",
    );
    err(
        "class S\n  def self.build -> Self = new\nend\nclass A < S\nend\nxs: Array[Type[A]] = [A]\nys: Array[Type[A]] = xs.map(&:build)",
        "`&:build` returns A but Type[A] was expected",
    );
    // (In a module's class method, `Self` is the including class's
    // instances and `self` its class object, #329, #494.)
    err(
        "module M\n  def self.me -> Self = self\nend\nclass A\n  include M\nend",
        "method `me` returns Self but its body has type Type[M]",
    );
    err(
        "module M\n  def self.me -> Self = new\nend\nclass A\n  include M\nend\nxs: Array[Type[A]] = [A]\nys: Array[Type[A]] = xs.map(&:me)",
        "`&:me` returns A but Type[A] was expected",
    );
    ok("class S\n  def self.make -> S? = nil\n  private def self.k -> Int = 0\nend\nclass A < S\n  override def self.make -> A = A.new\n  override def self.k -> Int = 1\nend\nclass B < S\n  override def self.make -> B = B.new\n  override def self.k -> Int = 2\nend\nxs: Array[Type[A] | Type[B]] = [A, B]\nys: Array[A | B] = xs.map(&:make)\np xs.map(&:k)");
    // `&:name` on values of a union, as the block: refused where a class
    // test cannot choose (two extensions of one class), or a member has
    // no such method; each member's visibility; the result any member's.
    err(
        "extension Array[T <: Int]\n  def label -> String = \"ints\"\nend\nextension Array[T <: String]\n  def label -> String = \"strs\"\nend\nxs: Array[Array[Int] | Array[String]] = [[1], [\"a\"]]\np xs.map(&:label)",
        "cannot tell at run time which `label` to call for Array[Int] and Array[String]",
    );
    err(
        "class A\n  def label -> String = \"a\"\nend\nclass B\nend\nxs: Array[A | B] = [A.new]\np xs.map(&:label)",
        "undefined method `label` for A | B (in `&:label`)",
    );
    err(
        "class A\n  def label -> String = \"a\"\nend\nclass B\n  private def label -> String = \"b\"\nend\nxs: Array[A | B] = [A.new]\np xs.map(&:label)",
        "`label` is private for A | B",
    );
    err(
        "class A\n  def label -> String = \"a\"\nend\nclass B\n  def label -> Int = 1\nend\nxs: Array[A | B] = [A.new]\nys: Array[String] = xs.map(&:label)",
        "`&:label` returns String | Int but String was expected",
    );
    // A call on class objects in a block checked once per type: a check on
    // `Type[B] | Type[C]` (common base `A.make`) and one on `Type[D]`,
    // outside A's hierarchy: no class method all of them override.
    err(
        "class A\n  def self.make -> String = \"A\"\nend\nclass B < A\n  override def self.make -> String = \"B\"\nend\nclass C < A\n  override def self.make -> String = \"C\"\nend\nclass D\n  def self.make -> String = \"D\"\nend\ndef pick(i: Int) -> Array[Array[Type[B] | Type[C]]] | Array[Array[Type[D]]] = i > 0 ? [[B, C]] : [[D]]\npick(1).each { |xs| p xs.map { |c| c.make } }",
        "cannot tell at run time which `make` to call for Type[B] and Type[C]",
    );
    // A compound assignment on a union: refused as `o.w = o.w + 1` is,
    // where a member has no writer.
    err(
        "class A\n  var @w: Int = 1\n  def w -> Int = @w\n  def w=(v: Int) -> Int\n    @w = v\n  end\nend\nclass B\n  def w -> Int = 2\nend\ndef pick(i: Int) -> A | B = i > 0 ? A.new : B.new\no = pick(1)\no.w += 1",
        "undefined method `w=` for B",
    );
    // `o.c ||= v` through the value's own `||` on a union whose writers
    // differ: the logical call and the writer have records of their own.
    ok("class Cond\n  def ||(&rhs: () -> Cond) -> Cond = rhs.call\nend\nclass A\n  var @c: Cond = Cond.new\n  def c -> Cond = @c\n  def c=(x: Cond) -> Cond\n    @c = x\n  end\nend\nclass B\n  var @c: Cond = Cond.new\n  def c -> Cond = @c\n  def c=(x: Cond) -> Cond\n    @c = x\n  end\nend\ndef pick(i: Int) -> A | B = i > 0 ? A.new : B.new\no = pick(1)\no.c ||= Cond.new");
    // A compound assignment's writer is checked as the call it is: the
    // value must be what it takes, as for `a.w = a.w`.
    err(
        "class A\n  var @w: Int = 1\n  def w -> Int? = nil\n  def w=(v: Int) -> Int\n    @w = v\n  end\nend\na = A.new\na.w ||= nil",
        "argument `v` of w=(v: Int) -> Int expects Int but found Int?",
    );
    err(
        "class A\n  var @w: Int = 1\n  def [](i: Int) -> Int? = nil\n  def []=(i: Int, v: Int) -> Int\n    @w = v\n  end\nend\na = A.new\na[0] ||= nil",
        "expects Int but found Int?",
    );
    // A block in an index assignment's target is refused (lowering would
    // drop it); an index read takes one.
    for src in ["g[0, &f] = 1", "g[0, &f] += 1", "g[0, &:succ] ||= 2"] {
        err(
            &format!("class G\n  var @n: Int = 0\n  def [](i: Int, &b: (Int) -> Int) -> Int = b.call(@n)\n  def []=(i: Int, v: Int, &b: (Int) -> Int) -> Int\n    @n = b.call(v)\n  end\nend\ng = G.new\nf = ->(x: Int) {{ x + 10 }}\n{src}"),
            "a block cannot be given in an index assignment",
        );
    }
    ok("class G\n  def [](i: Int, &b: (Int) -> Int) -> Int = b.call(i)\nend\ng = G.new\nf = ->(x: Int) { x + 10 }\np g[1, &f]");
    // `x ||= v` in a block checked once per type: a type's own `||` in one
    // check, the built-in operator in another (as `a || b`).
    err(
        "class Cond\n  def ||(&rhs: () -> Cond) -> Cond = rhs.call\nend\ndef pk(i: Int) -> Array[Cond] | Array[Int?] = i > 0 ? [Cond.new] : [nil]\npk(0).each { |x| z = x; z ||= x; p z }",
        "cannot tell at run time whether `||` is a method of",
    );
    // `o&.w += 1`: nil when `o` is nil, so its type has Nil added.
    err(
        "class C\n  var @n: Int = 1\n  def n -> Int = @n\n  def n=(v: Int) -> Int\n    @n = v\n  end\nend\ndef pick(i: Int) -> C? = i > 0 ? C.new : nil\nr: Int = (pick(1)&.n += 4)",
        "cannot assign Int? to `r` of type Int",
    );
    ok("class C\n  var @n: Int = 1\n  def n -> Int = @n\n  def n=(v: Int) -> Int\n    @n = v\n  end\nend\ndef pick(i: Int) -> C? = i > 0 ? C.new : nil\nr: Int? = (pick(1)&.n += 4)\np r");
    // Always nil: nothing is read or written.
    ok("class C\n  var @n: Int = 1\n  def n -> Int = @n\n  def n=(v: Int) -> Int\n    @n = v\n  end\nend\nx = nil\nr = (x&.n += 1)\np r");
    // A compound assignment's operator in a block checked once per type,
    // judged as any call's (`note_block_call`): a type parameter's member
    // too, which a class test cannot tell from `Int` (#1517's review: the
    // other member's method ran alone). A local, through an attribute, in
    // either member order.
    err(
        "class V\n  var @n: Int\n  def initialize(@n: Int); end\n  def n -> Int = @n\n  def +(o: Int) -> Self = self\n  override def to_s -> String = \"V#{@n}\"\nend\nclass V2 < V\nend\ndef g[T <: V](xs: Array[T] | Array[Int]) -> Void\n  xs.each do |x|\n    y = x\n    y += 1\n    puts y.to_s\n  end\nend\ng[V]([V.new(1)])\ng[V2]([V2.new(1)])\ng[V]([5])\n",
        "cannot tell at run time which `+` to call: a value of type T may be a Int",
    );
    err(
        "class V\n  var @n: Int\n  def initialize(@n: Int); end\n  def +(o: Int) -> Self = self\n  override def to_s -> String = \"V#{@n}\"\nend\ndef g[T <: V](xs: Array[Int] | Array[T]) -> Void\n  xs.each do |x|\n    y = x\n    y += 1\n    puts y.to_s\n  end\nend\ng[V]([V.new(1)])\ng[V]([5])\n",
        "cannot tell at run time which `+` to call: a value of type T may be a Int",
    );
    err(
        "class V\n  var @n: Int\n  def initialize(@n: Int); end\n  def n -> Int = @n\n  def +(o: Int) -> Self = self\n  override def to_s -> String = \"V#{@n}\"\nend\nclass Hold[T]\n  var @x: T\n  def initialize(@x: T); end\n  def x -> T = @x\n  def x=(v: T) -> T\n    @x = v\n  end\nend\ndef g[T <: V](xs: Array[Hold[T]] | Array[Hold[Int]]) -> Void\n  xs.each do |h|\n    h.x += 1\n    puts h.x.to_s\n  end\nend\ndef g2[T <: V](xs: Array[Hold[Int]] | Array[Hold[T]]) -> Void\n  xs.each do |h|\n    h.x += 1\n    puts h.x.to_s\n  end\nend\ng[V]([Hold[V].new(V.new(1))])\ng[V]([Hold[Int].new(1)])\ng2[V]([Hold[V].new(V.new(1))])\ng2[V]([Hold[Int].new(1)])\n",
        "cannot tell at run time which `+` to call: a value of type T may be a Int",
    );
    // A compound assignment's reader from two extensions: a call of its
    // own with a table by the receiver's class (#1517), as `o.w` alone is;
    // it was refused when the reader was kept aside and called by name.
    ok(
        "class A\nend\nclass B\nend\nextension A\n  def w -> Int = 1\n  def w=(x: Int) -> Int = x\nend\nextension B\n  def w -> Int = 2\n  def w=(x: Int) -> Int = x\nend\ndef pk(i: Int) -> Array[A] | Array[B] = i > 0 ? [A.new] : [B.new]\npk(1).each { |o| o.w += 1 }",
    );
    // #1453's forms (from #1407's probes): the readers are a generic
    // class's and its subclass's own extension methods, untied, the writer
    // the superclass's; per element type of a union of arrays, through an
    // attribute and an index, in a block, a `for` and a block of a union
    // receiver's methods, each right for every value of its class.
    // Accepted as the call written out is.
    let pq = "class P[T]\n  var @v: T\n  def initialize(@v: T); end\nend\nclass Q[T] < P[T]\nend\nextension P[T]\n  def at -> Int = 0\n  def at=(d: Int) -> Int = d\n  def [](i: Int) -> Int = 0\n  def []=(i: Int, d: Int) -> Int = d\nend\nextension Q[T]\n  def at -> Int = 1\n  def [](i: Int) -> Int = 1\nend\nclass A1\n  @q: Q[Int]\n  def initialize(@q: Q[Int]); end\n  def go(&: (Q[Int]) -> String) -> String = yield @q\nend\nclass B1\n  @p: P[String]\n  def initialize(@p: P[String]); end\n  def go(&: (P[String]) -> String) -> String = yield @p\nend\n";
    for body in [
        "def f(vs: Array[Q[Int]] | Array[P[String]]) -> String = vs.map { |x| (x.at += 1).to_s }[0]",
        "def f(vs: Array[Q[Int]] | Array[P[String]]) -> String = vs.map { |x| (x[0] += 1).to_s }[0]",
        "def f(vs: Array[Q[Int]] | Array[P[String]]) -> String\n  r = \"\"\n  for x in vs\n    r = (x.at += 1).to_s\n  end\n  r\nend",
        "def f(w: A1 | B1) -> String = w.go { |x| (x.at += 1).to_s }",
        "def f(w: A1 | B1) -> String = w.go { |x| (x[0] += 1).to_s }",
    ] {
        ok(&format!("{pq}{body}\n"));
    }
    // And a refused `!=` in such a block is reported once (#1453).
    let ne = "class P[T]\n  var @v: T\n  def initialize(@v: T); end\nend\nclass Q[T] < P[T]\nend\nextension P[T]\n  def ==(d: Object) -> Bool = false\nend\nextension Q[T <: Int]\n  def ==(d: Object) -> Bool = @v + 1 > 0\nend\n";
    for body in [
        "def f(v: Q[Int] | P[String]) -> String = [v].map { |x| (x != 1).to_s }[0]",
        "def f(vs: Array[Q[Int]] | Array[P[String]]) -> String = vs.map { |x| (x != 1).to_s }[0]",
        "def f(vs: Array[Q[Int]] | Array[P[String]]) -> String = vs.map { |x| [1].map { |k| (x != 1).to_s }[0] }[0]",
    ] {
        let errors = diagnostics(&format!("{ne}{body}\n"));
        assert_eq!(errors.len(), 1, "{body}: {errors:?}");
        assert!(errors[0].contains("cannot tell at run time which `==` to call"), "{errors:?}");
    }
    // A method body first checked within a check thrown away keeps what
    // it found (its errors too).
    err(
        "class R\n  def run(&blk: (String) -> String) -> String = blk.call(\"s\")\n  def run(&blk: (Int) -> Int) -> Int = blk.call(3)\nend\ndef caller -> Int\n  R.new.run { |x| helper; x + 1 }\nend\ndef helper\n  y: Int = \"oops\"\n  1\nend\np caller",
        "cannot assign String to `y` of type Int",
    );
    // A module and an unrelated class with their own methods: tested in
    // order, each value finds its own (overloads included).
    ok("module M\n  abstract def foo(o: Int) -> String\nend\nclass A\n  def foo(o: String) -> String = \"A-str\"\n  def foo(o: Int) -> String = \"A-int\"\nend\nclass C\n  include M\n  def foo(o: Int) -> String = \"C-int\"\nend\ndef pk(i: Int) -> A | M = i > 0 ? A.new : C.new\nputs pk(1).foo(1)");
    // User operator overloads in a compound assignment to an attribute.
    err(
        "class V\n  def +(o: Int) -> V = self\n  def +(o: String) -> V = self\nend\nclass H\n  var @v: V = V.new\n  attr_accessor :v\nend\ndef pk(i: Int) -> Array[Int] | Array[String] = i > 0 ? [1] : [\"a\"]\nh = H.new\npk(1).each { |x| h.v += x }",
        "cannot tell at run time which `+` to call",
    );
    // Overloaded `initialize` chosen by an argument's type.
    err(
        "class Foo\n  @s: String\n  def initialize(o: Int)\n    @s = \"int\"\n  end\n  def initialize(o: String)\n    @s = \"str\"\n  end\nend\ndef pk(i: Int) -> Array[Int] | Array[String] = i > 0 ? [1] : [\"a\"]\npk(1).each { |x| Foo.new(x) }",
        "cannot tell at run time which `initialize` to call",
    );
    // A type's own `&&` for one check of a block, the built-in for another.
    err(
        "class Ma\n  def &&(&blk: () -> Bool) -> String = \"Ma&&\"\nend\nclass Mb\nend\ndef u(i: Int) -> Array[Ma] | Array[Mb] = [Ma.new]\nu(0).each { |x| p(x && true) }",
        "cannot tell at run time whether `&&` is a method of",
    );
    // `&:name` resolved to two extensions' methods: a table by the
    // argument's class (#1333), as a call's, never by name, which would
    // not find them.
    ok(
        "class Ma\nend\nclass Mb\nend\nextension Ma\n  def hi -> String = \"ma\"\nend\nextension Mb\n  def hi -> String = \"mb\"\nend\ndef u(i: Int) -> Array[Ma] | Array[Mb] = [Ma.new]\np u(0).map(&:hi)",
    );
    // A module and a class that includes it.
    ok("module M\nend\nclass A\n  include M\nend\nextension A\n  def ext -> String = \"A\"\nend\nextension M\n  def ext -> String = \"M\"\nend\ndef pk(i: Int) -> A | M = A.new\nputs pk(1).ext");
}

/// #1691, decided (a): a type parameter bounded by a class object's type
/// finds what that type finds, so each refusal of the written form holds
/// for the parameter, and each acceptance: matrix `type_bound_lookup`,
/// whose accepted cells run in the fixture `type_bound_lookup.qz`. Each
/// cell is checked written (`Type[Foo]`) and through a parameter
/// (`A <: Type[Foo]`): `new` on a class object not written, an
/// extension not active, two class objects' different class methods (a
/// call's table, (i) at `Class`), an extension's `to_s` beside `Object`
/// (an interpolation's, (iii)), the accepted controls, `!` (alone and
/// beside `Int`), and a class method's `Self` result through a call, a
/// method handle and `&:name` (the bound's instances, never the
/// parameter: #1691's review). Several bounds find no class-side method,
/// as before (`World::class_object_reading`, #1753).
#[test]
fn type_bound_lookup_matrix() {
    let fb = "class Foo\n  def initialize; end\n  def self.mk -> String = \"F\"\nend\nclass Bar\n  def self.mk -> String = \"B\"\nend\nextension Foo\n  def self.to_s -> String = \"Foo-ext\"\nend\nmodule Sc\n  extension Foo\n    def self.sc -> String = \"S\"\n  end\nend\n";
    // (the parameters, the value's type written, then through them)
    let forms = |written: &str, through: &str| -> [String; 2] {
        [written.to_string(), through.to_string()]
    };
    for sig in forms("(v: Type[Foo])", "[A <: Type[Foo]](v: A)") {
        err(
            &format!("{fb}def f{sig} -> Foo = v.new\n"),
            "value: `new` constructs the class that is written (`Foo.new`)",
        );
        err(
            &format!("{fb}def f{sig} -> String = v.sc\n"),
            "undefined method `sc`",
        );
        ok(&format!(
            "{fb}def f{sig} -> String = \"#{{v.mk}} #{{v}} #{{v.name}}\"\nputs f(Foo)\n"
        ));
    }
    for sig in forms(
        "(v: Type[Foo] | Type[Bar])",
        "[A <: Type[Foo], C <: Type[Bar]](v: A | C)",
    ) {
        err(
            &format!("{fb}def f{sig} -> String = v.mk\n"),
            "cannot tell at run time which `mk` to call",
        );
        err(
            &format!("{fb}def f{sig} -> String = \"#{{v}}\"\n"),
            "cannot tell at run time which `to_s` the interpolation calls",
        );
    }
    for sig in forms("[B](v: B | Type[Foo])", "[B, A <: Type[Foo]](v: B | A)") {
        err(
            &format!("{fb}def f{sig} -> String = \"#{{v}}\"\n"),
            "cannot tell at run time which `to_s` the interpolation calls",
        );
        // (A call's table tells class objects apart: no (iii).)
        ok(&format!("{fb}def f{sig} -> String = v.to_s\n"));
    }
    for sig in forms("(v: Type[Foo] | Int)", "[A <: Type[Foo]](v: A | Int)") {
        ok(&format!(
            "{fb}def f{sig} -> String = \"#{{v.to_s}} #{{v}}\"\n"
        ));
        ok(&format!(
            "{fb}extension Foo\n  def self.! -> Bool = true\nend\ndef f{sig} -> Bool = !v\n"
        ));
    }
    // (`Self` in a class method found through the bound: the bound's
    // instances, as on `Type[Foo]`, through a call, a method handle and
    // `&:name`; not the parameter, #1691's review: a `Foo` typed `A`.)
    let bd = "class Foo\n  def self.build -> Self = new\nend\n";
    for sig in forms("(v: Type[Foo])", "[A <: Type[Foo]](v: A)") {
        ok(&format!("{bd}def f{sig} -> Foo = v.build\n"));
        ok(&format!("{bd}def f{sig} -> Foo = v.:build.call\n"));
    }
    for sig in forms("(xs: Array[Type[Foo]])", "[A <: Type[Foo]](xs: Array[A])") {
        ok(&format!("{bd}def f{sig} -> Array[Foo] = xs.map(&:build)\n"));
    }
    for body in ["v.build", "v.:build.call"] {
        err(
            &format!("{bd}def f[A <: Type[Foo]](v: A) -> A = {body}\n"),
            "returns A but its body has type Foo",
        );
    }
    err(
        &format!("{bd}def f[U <: Foo, A <: Type[U]](v: A) -> A = v.build\n"),
        "returns A but its body has type U",
    );
    // (#1753: of the class objects' types in a parameter's bound closure,
    // the least by `is_subtype` reads it, a narrowed `A & Type[Own]` as
    // `Type[Own]`: each cell against the written form after the same
    // test, same verdict. #1691's two holes stay refused: `Self` found
    // through the bound is the least bound's instances, never `A`.)
    let fo = "module M\n  def self.mm -> String = \"M\"\nend\nmodule N\nend\nclass Foo\n  def self.build -> Self = new\n  def self.mk -> String = \"F\"\nend\nclass Own < Foo\n  def hi -> String = \"hi\"\n  def self.ox -> String = \"O\"\nend\nclass Deep < Own\nend\nmodule Sc\n  extension Own\n    def self.sc -> String = \"S\"\n  end\nend\n";
    for (through, written, body, refused) in [
        // (The holes: through `is_a?`, a `Type[U]`, a chain, a double
        // narrowing; `-> A` refused, the value being an `Own`.)
        (
            "[A <: Type[Foo]](v: A) -> A",
            None,
            "if v.is_a?(Type[Own]) then v.build else v end",
            Some("returns A but its body has type Own | A"),
        ),
        (
            "[U <: Foo, A <: Type[U]](v: A) -> A",
            None,
            "if v.is_a?(Type[Own]) then v.build else v end",
            Some("undefined method `build` for A & Type[Own]"),
        ),
        (
            "[A <: Type[Foo], B <: A](v: B) -> B",
            None,
            "if v.is_a?(Type[Own]) then v.build else v end",
            Some("returns B but its body has type Own | B"),
        ),
        (
            "[A <: Type[Foo]](v: A) -> A",
            None,
            "if v.is_a?(Type[Own])\n  if v.is_a?(Type[Deep]) then v.build else v end\nelse\n  v\nend",
            Some("returns A but its body has type Deep | A"),
        ),
        // (`in`: refused before its arm, by the pattern's own rule, as
        // on `Type[Foo]`.)
        (
            "[A <: Type[Foo]](v: A) -> Foo",
            Some("(v: Type[Foo]) -> Foo"),
            "case v\n  in Type[Own] then v.build\n  else Foo.new\n  end",
            Some("cannot deconstruct a value of type"),
        ),
        // (Accepted as on the written type: `-> Self` to the least
        // bound's instances and to a wider class; own, inherited and an
        // active extension's methods; a chain; twice narrowed.)
        (
            "[A <: Type[Foo]](v: A) -> Own",
            Some("(v: Type[Foo]) -> Own"),
            "if v.is_a?(Type[Own]) then v.build else Own.new end",
            None,
        ),
        (
            "[A <: Type[Foo]](v: A) -> Foo",
            Some("(v: Type[Foo]) -> Foo"),
            "if v.is_a?(Type[Own]) then v.build else Foo.new end",
            None,
        ),
        (
            "[A <: Type[Foo]](v: A) -> String",
            Some("(v: Type[Foo]) -> String"),
            "if v.is_a?(Type[Own]) then \"#{v.mk} #{v.ox} #{v.name} #{v}\" else \"\" end",
            None,
        ),
        (
            "[A <: Type[Foo], B <: A](v: B) -> Own",
            Some("(v: Type[Foo]) -> Own"),
            "if v.is_a?(Type[Own]) then v.build else Own.new end",
            None,
        ),
        (
            "[A <: Type[Foo]](v: A) -> Deep",
            Some("(v: Type[Foo]) -> Deep"),
            "if v.is_a?(Type[Own])\n  if v.is_a?(Type[Deep]) then v.build else Deep.new end\nelse\n  Deep.new\nend",
            None,
        ),
        // (Narrowed by a superclass: the bound stays least.)
        (
            "[A <: Type[Own]](v: A) -> Own",
            Some("(v: Type[Own]) -> Own"),
            "if v.is_a?(Type[Foo]) then v.build else Own.new end",
            None,
        ),
        // (A class test on instances, `when Own`, never true of a class
        // object: its arm sees the instance side too, as written; the
        // lookup reads the other bounds for a name the class side lacks.)
        (
            "[A <: Type[Foo]](v: A) -> String",
            Some("(v: Type[Foo]) -> String"),
            "case v\n  when Own then v.hi\n  else \"\"\n  end",
            None,
        ),
        // (A scoped extension, inactive here: not found, as written.)
        (
            "[A <: Type[Foo]](v: A) -> String",
            Some("(v: Type[Foo]) -> String"),
            "if v.is_a?(Type[Own]) then v.sc else \"\" end",
            Some("undefined method `sc`"),
        ),
        // (`new` on the class value: refused as written.)
        (
            "[A <: Type[Foo]](v: A) -> Foo",
            Some("(v: Type[Foo]) -> Foo"),
            "if v.is_a?(Type[Own]) then v.new else Foo.new end",
            Some("`new` constructs the class that is written"),
        ),
        // (Unreadable, an approximation that refuses more: `Type[U]`
        // narrowed by a class, the written one reading `Type[U] & ...`
        // by its own rule; two modules' class objects; a class's beside
        // an unrelated module's.)
        (
            "[U <: Foo, A <: Type[U]](v: A) -> String",
            None,
            "if v.is_a?(Type[Own]) then v.mk else \"\" end",
            Some("undefined method `mk` for A & Type[Own]"),
        ),
        (
            "[A <: Type[M] & Type[N]](v: A) -> String",
            None,
            "v.mm",
            Some("undefined method `mm` for A"),
        ),
        (
            "[A <: Type[Foo] & Type[M]](v: A) -> String",
            None,
            "v.mk",
            Some("undefined method `mk` for A"),
        ),
    ] {
        for sig in std::iter::once(through).chain(written) {
            let src = format!("{fo}def f{sig}\n  {body}\nend\n");
            match refused {
                Some(msg) => err(&src, msg),
                None => ok(&src),
            }
        }
    }
    // (A generic class's class object narrowed at other arguments: the
    // test itself is refused, through the bound and written alike.)
    let gh = "class G[T]\n  def self.gk -> String = \"G\"\nend\nclass H[T] < G[T]\nend\n";
    for arg in ["Int", "String"] {
        for sig in ["[A <: Type[G[Int]]](v: A)", "(v: Type[G[Int]])"] {
            err(
                &format!("{gh}def f{sig} -> String = v.is_a?(Type[H[{arg}]]) ? v.gk : \"\"\n"),
                "type arguments are not known then",
            );
        }
    }
    // (Several bounds, `Shareable` beside the class object's type: read as
    // the class object's, as written; `is_a?(Shareable)` narrows nothing.)
    for sig in [
        "[A <: Type[Foo] & Shareable](v: A)",
        "[A <: Type[Foo], B <: A & Shareable](v: B)",
        "[A <: Type[Foo] & Type[Own]](v: A)",
        "(v: Type[Own])",
    ] {
        ok(&format!("{fo}def f{sig} -> Foo = v.build\n"));
    }
    ok(&format!("{fo}def f[A <: Type[Foo]](v: A) -> String = v.is_a?(Shareable) ? \"#{{v.mk}} #{{v}}\" : \"\"\n"));
    // (A union of class objects with another class object's: interpolation
    // refused alike when their `to_s` differ by an extension.)
    let ux = "class Foo\nend\nclass Other\nend\nextension Foo\n  def self.to_s -> String = \"Foo-ext\"\nend\n";
    for sig in [
        "[A <: Type[Foo]](v: A | Type[Other])",
        "(v: Type[Foo] | Type[Other])",
    ] {
        err(
            &format!("{ux}def f{sig} -> String = \"#{{v}}\"\n"),
            "cannot tell at run time which `to_s` the interpolation calls",
        );
    }
    // (Two active extensions' modules both answering, through a narrowed
    // parameter and written alike: ambiguous, #577; `extension_sources`
    // reads the parameter as its lookup does, #1753.)
    let xo = "module M2\n  def it -> String = \"M2\"\nend\nmodule M3\n  def it -> String = \"M3\"\nend\nclass Foo\nend\nclass Own < Foo\nend\nmodule S2\n  extension Object\n    include M2\n  end\nend\nmodule S3\n  extension Object\n    include M3\n  end\nend\n";
    for sig in [
        "[A <: Type[Foo]](v: A)",
        "(v: Type[Foo])",
        "[A <: Type[Foo] & Type[M2]](v: A)",
    ] {
        err(
            &format!("{xo}def f{sig} -> String\n  using S2\n  using S3\n  v.is_a?(Type[Own]) ? v.it : \"\"\nend\n"),
            "the call of `it` is ambiguous",
        );
    }
    // (An unbounded parameter, as `Object`, #1759: its lookup has
    // `Object`'s methods, the extensions' among them.)
    for sig in ["[T](v: T)", "(v: Object)"] {
        err(
            &format!("{xo}def f{sig} -> String\n  using S2\n  using S3\n  v.it\nend\n"),
            "the call of `it` is ambiguous",
        );
    }
    // #1762, a matrix: two active extensions answering `it`, on each
    // kind of receiver, with both `using`s or one. The receivers: a class,
    // a generic class, a module, a parameter bounded by a module, a
    // class's class object, a module's, a parameter's (`Type[T]`). The
    // extensions:
    // - of `Object`, each including a module with `it` (#577). Every
    //   receiver's lookup has `Object`'s methods (a module's value and a
    //   module's class object read them as main did not, #1762): both
    //   active, the call is ambiguous everywhere; one, it is that one's.
    // - of the module `KK` itself, each defining `it` (an extension of a
    //   module includes nothing): only a value of `KK` (the module type, a
    //   parameter bounded by it) has `it`, ambiguous with both; the class
    //   objects and the other classes have none. Unchanged by #1762.
    // Not an axis: an extension of `Module` or `Class` (no such target).
    let mx = "module M2\n  def it -> String = \"M2\"\nend\nmodule M3\n  def it -> String = \"M3\"\nend\nmodule KK\nend\nclass CC\nend\nclass GG[T]\nend\n";
    let receivers = [
        ("(v: CC)", "CC"),
        ("(v: GG[Int])", "GG[Int]"),
        ("(v: KK)", ""),
        ("[T <: KK](v: T)", ""),
        ("(v: Type[CC])", "Type[CC]"),
        ("(v: Type[KK])", "Type[KK]"),
        ("[T <: KK](v: Type[T])", "Type[T]"),
    ];
    let ambiguous = "the call of `it` is ambiguous";
    for (target, body2, body3) in [
        ("Object", "include M2", "include M3"),
        (
            "KK",
            "def it -> String = \"S2\"",
            "def it -> String = \"S3\"",
        ),
    ] {
        let exts = format!("module S2\n  extension {target}\n    {body2}\n  end\nend\nmodule S3\n  extension {target}\n    {body3}\n  end\nend\n");
        for (sig, of) in receivers {
            let has = target == "Object" || of.is_empty();
            for usings in ["  using S2\n  using S3\n", "  using S2\n"] {
                let src = format!("{mx}{exts}def f{sig} -> String\n{usings}  v.it\nend\n");
                match (has, usings.contains("S3")) {
                    (true, true) => err(&src, ambiguous),
                    (true, false) => ok(&src),
                    (false, _) => err(&src, &format!("undefined method `it` for {of}")),
                }
            }
        }
    }
    // (An extension of `Object` including the receiver's module itself:
    // a value of `KK`, or of a parameter bounded by it, may be any object
    // while `S2` is active, so the pair stays unordered and the advice is
    // not to pass it as a `KK`; a class including `KK` keeps its own
    // ancestors first and is accepted, as on main.)
    let ki = "module KK\n  def it -> String = \"KK\"\nend\nmodule M3\n  def it -> String = \"M3\"\nend\nclass CC\n  include KK\nend\nmodule S2\n  extension Object\n    include KK\n  end\nend\nmodule S3\n  extension Object\n    include M3\n  end\nend\n";
    for sig in ["(v: KK)", "[T <: KK](v: T)", "(v: CC)"] {
        let src = format!("{ki}def f{sig} -> String\n  using S2\n  using S3\n  v.it\nend\n");
        if sig.contains("CC") {
            ok(&src);
        } else {
            err(&src, "the value is a `KK` already, and the extension of `Object` in `S2` makes other values `KK`s too, so leave out one `using`");
        }
    }
    // #1766 (decided 2026-12-14, (a)): a bound's `Self` is the `Self` of
    // the head that passes the argument. A `data` type or an enum has no
    // such head: `Self` in its parameter's bound is refused where it is
    // written (an alias of it too). A class's or module's is kept, met by
    // `include M[Self]` and `class Sub < Foo[Self]`, and another use is
    // refused naming the head's `Self`.
    let header = "`Self` cannot be in the bound of a `data` type's or an enum's type parameter";
    for decl in [
        "data D[T <: Self] = (v: T)\n",
        "data E[T <: Comparable[Self]] = (v: T)\n",
        "enum En[T <: Self]\n  variant V(v: T)\nend\n",
        "type Me = Self\ndata Al[T <: Me] = (v: T)\n",
        "data Two[T, U <: Comparable[T] & Self] = (t: T, u: U)\n",
    ] {
        err(decl, header);
    }
    for decl in [
        "class Foo[T <: Self]\n  def initialize; end\nend\n",
        "module M[T <: Comparable[Self]]\nend\n",
        "class Bar[T <: Array[Self]]\nend\n",
        "class Ok[T <: Comparable[T]]\n  def initialize; end\nend\n",
    ] {
        ok(decl);
    }
    err(
        "module M[T <: Self]\nend\nclass Foo\n  include M[Int]\n  def initialize; end\nend\n",
        "type argument Int for `T` of `M` must be Self (`Self` in the bound of `T` is the `Self` of the class or module whose head passes the argument: `include M[Self]`)",
    );
    // (#1832's h1 and h2: a head's `Self` meets the bound.)
    ok("module M[T <: Self]\n  abstract def make -> T\nend\nclass Foo\n  include M[Self]\n  def initialize; end\n  def make -> Self = self\nend\np Foo.new.make\n");
    ok("class Foo[T <: Self]\n  def initialize; end\nend\nclass Sub < Foo[Self]\nend\np Sub.new\n");
    err(
        "class Foo[T <: Self]\n  def initialize; end\nend\nx = Foo[Foo[Int]].new\n",
        "type argument Foo[Int] for `T` of `Foo` must be Self (`Self` in the bound of `T` is the `Self` of the class or module whose head passes the argument: `class Sub < Foo[Self]`)",
    );
    // (`Self` as a class method's parameter type: refused at the
    // declaration, so no override can take a parent's class object.)
    err(
        "class Q\n  def self.eq(o: Self) -> Bool = true\nend\n",
        "`Self` cannot be the type of a value the caller passes in",
    );
    // #1761 (decided 2026-12-12): `Self` anywhere in a type parameter's
    // upper bound of a method a subclass may override is refused at the
    // declaration, instance and class methods alike, as a parameter of
    // type `Self` is: the bound is met against the receiver's static
    // class, the override run has a narrower `Self`. #1756's and #1761's
    // reproducers are refused there. Out of the rule: a `data` type's
    // methods (no override runs), and a bare lower bound, `U >: Self`.
    let sf = "class G[T]\n  def self.gk -> String = \"G\"\nend\nclass Foo\n  def initialize; end\n  def self.build -> Self = new\n";
    let refused =
        "`Self` cannot be in a type parameter's bound of a method a subclass may override";
    for def in [
        "def self.pick[A <: Type[Self]](v: A) -> Self = v.build",
        "def self.pick[B <: Type[Self], A <: B](v: A) -> Self = v.build",
        "def self.pick[A <: Type[G[Self]]](v: A) -> String = v.gk",
        "def self.pick[U <: Self](v: U) -> Self = v",
        "def self.pick[U <: Self, A <: Type[U]](v: A) -> Self = v.build",
        "def take[U <: Self](v: U) -> String = \"\"",
        "def take[U <: G[Self]](v: U) -> String = \"\"",
        "def take[U <: Comparable[Self] & Shareable](v: U) -> String = \"\"",
        "def take[U <: (Self) -> Int](v: U) -> String = \"\"",
    ] {
        err(&format!("{sf}  {def}\nend\n"), refused);
    }
    for def in [
        "def mk[U >: (Self) -> String](seed: U, &blk: (Self) -> Void) -> U = seed",
        "def mk[U >: Array[Self]](seed: U) -> U = seed",
        "def mk[U >: Self?](seed: U) -> U = seed",
        "def self.mk[A >: Type[Self]](seed: A) -> A = seed",
    ] {
        err(&format!("{sf}  {def}\nend\n"), refused);
    }
    // (Round two's reproducer, at the declaration.)
    err(
        &format!("{sf}  def tag -> String = \"foo\"\n  def mk[U >: (Self) -> String](seed: U, &blk: (Self) -> Void) -> U\n    h: (Self) -> String = ->(s: Self) {{ s.tag }}\n    h\n  end\nend\nclass Sub < Foo\n  @extra: String\n  def initialize\n    @extra = \"x\"\n  end\n  override def mk[U >: (Self) -> String](seed: U, &blk: (Self) -> Void) -> U\n    h: (Self) -> String = ->(s: Self) {{ s.extra_of }}\n    h\n  end\n  def extra_of -> String = @extra\nend\n"),
        refused,
    );
    // (In a module, an extension, and an override, too.)
    err(
        "module M\n  def take[U <: Self](v: U) -> String = \"\"\nend\n",
        refused,
    );
    err(
        &format!("{sf}end\nextension Foo\n  def take[U <: Self](v: U) -> String = \"\"\nend\n"),
        refused,
    );
    // (#1756's and #1761's reproducers, at the declaration.)
    for (base, over) in [
        (
            "def self.pick[A <: Type[Self]](v: A) -> Self = v.build",
            "override def self.pick[A <: Type[Self]](v: A) -> Self\n    x = v.build\n    puts x.hi\n    x\n  end",
        ),
        (
            "def self.pick[U <: Self](v: U) -> Self = v",
            "override def self.pick[U <: Self](v: U) -> Self\n    puts v.hi\n    v\n  end",
        ),
    ] {
        err(
            &format!("{sf}  {base}\nend\nclass Own < Foo\n  def hi -> String = \"hi\"\n  {over}\nend\ndef via(c: Type[Foo]) -> Foo = c.pick(Foo)\n"),
            refused,
        );
    }
    // (A `static def` too: an `override static def` replaces it at run
    // time, docs/14 §1; round one's review of #1764 ran `Own#hi` on a
    // `Foo` through `c.cast(o)`.)
    err(
        &format!("{sf}  static def self.pick[A <: Type[Self]](c: A, o: Object) -> String = c.name\nend\nclass Own < Foo\n  def hi -> String = \"hi\"\n  override static def self.pick[A <: Type[Self]](c: A, o: Object) -> String = c.cast(o).hi\nend\n"),
        refused,
    );
    // (Not refused: no override runs, a `data` type's, whose `Type[Self]`
    // finds `Type`'s own methods alone; or `Self` is a lower bound.)
    ok("data Pt(x: Int)\n  def self.pick[A <: Type[Self]](v: A) -> String = \"#{v} #{v.name}\"\n  def take[U <: Self](v: U) -> String = \"\"\nend\n");
    // (A bare lower bound, `U >: Self`: `U` is the static class or above,
    // so above an override's `Self` too. `Self` elsewhere in a lower bound
    // is refused, #1761 (C): round two's review of #1764 had an override
    // hand out a `(Sub) -> String` as a `U >: (Self) -> String`.)
    ok(&format!("{sf}  def take[U >: Self](v: U) -> String = \"\"\nend\nclass Own < Foo\n  override def take[U >: Self](v: U) -> String = v.to_s\nend\ndef via(c: Foo) -> String = c.take(Foo.new)\n"));
    err(
        &format!("{sf}  def take[U >: Self](v: U) -> String = \"\"\nend\nclass Own < Foo\n  def hi -> String = \"hi\"\n  override def take[U >: Self](v: U) -> String = v.hi\nend\n"),
        "undefined method `hi` for U",
    );
    // (The written forms, refused as before: a parameter of type `Self`.)
    for sig in ["(v: Type[Self]) -> Self", "(v: Type[G[Self]]) -> String"] {
        err(
            &format!("{sf}  def self.pick{sig} = raise \"no\"\nend\n"),
            "`Self` cannot be the type of a value the caller passes in",
        );
    }
}

#[test]
fn a_parameters_lookup_reads_every_bound_in_one_order() {
    // Rule L, points 2 and 3, of tmp/plan-param-lookup.md (#1651, #1829;
    // R1 (a) decided 2026-12-14, narrowed 2026-12-16): on a type
    // parameter, two extensions' own methods as specific as each other,
    // whose owners the lookup's own order leaves unordered (two modules
    // no class bound includes), are ambiguous, for declared and narrowed
    // bounds alike: the value's class may order the owners either way,
    // and an extension's method is chosen statically. The accepted cells
    // and the outputs: fixtures/param_lookup_matrix.qz.
    let pre = "class P[out T]\n  def initialize; end\nend\nclass Q[out T] < P[T]\n  def initialize; end\nend\nmodule M\nend\nmodule N\nend\nclass R < Q[Int]\n  include M\n  include N\n  def initialize; end\nend\n";
    let qm = "extension Q[T]\n  def to_s -> String = \"Qext\"\nend\nextension M\n  def to_s -> String = \"Mext\"\nend\n";
    let mn = "extension M\n  def to_s -> String = \"Mext\"\nend\nextension N\n  def to_s -> String = \"Next\"\nend\n";
    let ambiguous = |who: &str, bounds: &str| {
        format!("the call of `to_s` is ambiguous: {who}, both active here, each define it with the same parameters; {bounds} put neither before the other: call it on a value typed as one of them")
    };
    // Declared bounds: `M & N`.
    err(
        &format!("{pre}{mn}def f[A <: M & N](v: A) -> String = v.to_s"),
        &ambiguous(
            "the top-level extension of `M` and the top-level extension of `N`",
            "`A`'s bounds `M` and `N`",
        ),
    );
    // The same pair by narrowing.
    err(
        &format!("{pre}{mn}def f[A <: M](v: A) -> String\n  if v.is_a?(N)\n    v.to_s\n  else\n    \"no\"\n  end\nend"),
        &ambiguous(
            "the top-level extension of `M` and the top-level extension of `N`",
            "`A`'s narrowed bounds `M` and `N`",
        ),
    );
    // `self` in a module that includes both: no class orders them.
    err(
        &format!(
            "{pre}{mn}module K\n  include M\n  include N\n  def me -> String = self.to_s\nend"
        ),
        "; `Self`'s bound `K` includes `N` and `M` and puts neither before the other: call it on a value typed as one of them",
    );
    // Both scoped: the `using` hint, then the bounds.
    let errors = diagnostics(&format!("{pre}module S1\n  extension M\n    def to_s -> String = \"Mext\"\n  end\nend\nmodule S2\n  extension N\n    def to_s -> String = \"Next\"\n  end\nend\nusing S1\nusing S2\ndef f[A <: M & N](v: A) -> String = v.to_s"));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].contains("both active here, each define it with the same parameters; leave out one `using`; `A`'s bounds `M` and `N` put neither before the other"),
        "{errors:?}"
    );
    // A plain method between the two does not order them, in any written
    // order (`beats` is pairwise, #1876's review).
    for bounds in ["M & K & N", "N & K & M", "K & M & N", "M & N & K"] {
        err(
            &format!("{pre}module K\n  override def to_s -> String = \"K\"\nend\n{mn}def f[A <: {bounds}](v: A) -> String = v.to_s"),
            "the call of `to_s` is ambiguous: the top-level extension of",
        );
    }
    // `!=` where `==` ties: `==`'s error, not `Object#!=`.
    err(
        &format!("{pre}extension M\n  def ==(o: Object) -> Bool = true\nend\nextension N\n  def ==(o: Object) -> Bool = false\nend\ndef f[A <: M & N](v: A, w: A) -> Bool = v != w"),
        "the call of `==` is ambiguous",
    );
    // `.:`: no arguments to choose with.
    err(
        &format!("{pre}{mn}def f[A <: M & N](v: A) -> String = v.:to_s.call"),
        "`.:to_s` is ambiguous: the top-level extension of `M` and the top-level extension of `N`, both active here, each define it; `A`'s bounds `M` and `N` put neither before the other",
    );
    // Equally specific, not equal: the text says so.
    err(
        &format!("{pre}extension M\n  def gen[T](x: T) -> String = \"M\"\nend\nextension N\n  def gen(x: Object) -> String = \"N\"\nend\ndef f[A <: M & N](v: A) -> String = v.gen(1)"),
        "both active here, each define it, neither more specific than the other; `A`'s bounds",
    );
    // Ordered by the lookup's order, so accepted (the value's method, as
    // on the class itself): `Q[Int] & M` (a module the class bound does
    // not include comes first: `Mext`), declared and narrowed; a class
    // bound including both (`[A <: R]`, narrowed to `R`, `self` in `R`,
    // and a `data` type including both); a class's own override below
    // both; a module including both with its own method, before both.
    ok(&format!(
        "{pre}{qm}def f[A <: Q[Int] & M](v: A) -> String = v.to_s"
    ));
    ok(&format!("{pre}{qm}def f[A <: Q[Int]](v: A) -> String\n  if v.is_a?(M)\n    v.to_s\n  else\n    \"no\"\n  end\nend"));
    ok(&format!("{pre}{mn}def f[A <: R](v: A) -> String = v.to_s"));
    ok(&format!("{pre}{mn}def f[A <: M & N](v: A) -> String\n  if v.is_a?(R)\n    v.to_s\n  else\n    \"no\"\n  end\nend"));
    ok(&format!("{pre}{mn}class R2\n  include M\n  include N\n  def initialize; end\n  def me -> String = self.to_s\n  def eq(o: Object) -> Bool = self != o\nend"));
    ok(&format!(
        "{pre}{mn}data D(x: Int)\n  include M\n  include N\n  def me -> String = self.to_s\nend"
    ));
    ok(&format!("{pre}{mn}class RO\n  include M\n  include N\n  def initialize; end\n  override def to_s -> String = \"RO\"\n  def me -> String = self.to_s\nend\ndef f[A <: RO](v: A) -> String = v.to_s"));
    ok(&format!("{pre}{mn}module K\n  include M\n  include N\n  override def to_s -> String = \"K\"\n  def me -> String = self.to_s\nend\ndef f[A <: K](v: A) -> String = \"#{{v.to_s}} #{{v.:to_s.call}}\""));
    // Accepted: one extension; plain methods of both modules (dispatched
    // on the value's class); an extension of a module and one of
    // `Object`, which every module is below; unequal parameters, the more
    // specific; the class itself as receiver (its own order).
    ok(&format!("{pre}extension M\n  def to_s -> String = \"Mext\"\nend\ndef f[A <: M & N](v: A) -> String = v.to_s"));
    ok(&format!("{pre}module M2\n  def hi -> String = \"M2\"\nend\nmodule N2\n  def hi -> String = \"N2\"\nend\ndef f[A <: M2 & N2](v: A) -> String = v.hi"));
    ok(&format!("{pre}extension Object\n  def tag -> String = \"O\"\nend\nextension M\n  def tag -> String = \"M\"\nend\ndef f[A <: M & N](v: A) -> String = v.tag"));
    ok(&format!("{pre}extension M\n  def hi(x: Int) -> String = \"Mint\"\nend\nextension N\n  def hi(x: Object) -> String = \"Nobj\"\nend\ndef f[A <: M & N](v: A) -> String = v.hi(1)"));
    ok(&format!("{pre}{mn}p R.new.to_s"));
}

/// #1674: one rule for the three run-time tables, `entries_clash`, matrix
/// `bare_call_tables`. Each shape is checked as a call's table (`v.tj`),
/// an interpolation's `to_s` (`"#{v}"`) and `!`'s (`!v`), in both orders
/// of the union, written directly and through a block checked once per
/// type (where `!`'s own table is written: directly, a union whose
/// members all answer `!` is the call's table). The verdict is the rule's:
/// (i) one class with two methods, (ii) a module beside an unrelated
/// member or `Object` with an extension's method: refused for the three;
/// (iii) a class object's entry at `Class` beside an ancestor of it:
/// refused for an interpolation and, in a block, `!` (their tables key
/// class objects at `Class`), accepted for a call (which tells them
/// apart; `!` written directly is one). A module and an unrelated class
/// with their own methods: accepted. Skipped: the interpolation's arm of
/// (ii) with no extension (#1674's (A)), which needs a module's `to_s`
/// that only an extension's `include` brings beside an unrelated module
/// member (none built); another cog (the same tables); the compiled
/// backend (the checker's tables, the lowering unchanged); a type
/// parameter's `!` entry, keyed apart (#1746); members answering `!` by
/// the built-in negation (#1344's test, `check_table_tests`).
#[test]
fn bare_call_tables_matrix() {
    let bx = "class Box[T]\n  var @v: T\n  def initialize(@v: T); end\n  def each(&blk: (T) -> Void) -> Void\n    blk.call(@v)\n    nil\n  end\nend\n";
    // (name, how it is declared, the use, the result type)
    let tables = [
        ("tj", "def tj -> String", "v.tj", "String"),
        ("to_s", "def to_s -> String", "\"#{v}\"", "String"),
        ("!", "def ! -> Bool", "!v", "Bool"),
    ];
    for (k, (name, decl, form, ret)) in tables.iter().enumerate() {
        let val = if *ret == "Bool" { "true" } else { "\"x\"" };
        let own = if *name == "to_s" {
            format!("override {decl} = {val}")
        } else {
            format!("{decl} = {val}")
        };
        let refused = format!("cannot tell at run time which `{name}`");
        let check = |prelude: &str,
                     direct: &[&str],
                     members: (&str, &str),
                     refuse: (bool, bool)| {
            for u in direct {
                let src = format!("{prelude}def f{u} -> {ret} = {form}\n");
                if refuse.0 {
                    err(&src, &refused)
                } else {
                    ok(&src)
                }
            }
            let (a, b) = members;
            for (x, y) in [(a, b), (b, a)] {
                let src = format!("{prelude}{bx}def f(w: Box[{x}] | Box[{y}]) -> Void\n  w.each {{ |v| r = {form} }}\nend\n");
                if refuse.1 {
                    err(&src, &refused)
                } else {
                    ok(&src)
                }
            }
        };
        // (i) One class, two methods: `D[Int]` beside `D[String]`, one by
        // a conditional extension.
        check(
            &format!("class D[T]\n  @v: T\n  def initialize(@v: T); end\n  {own}\nend\nextension D[T <: Int]\n  {decl} = {val}\nend\n"),
            &["(v: D[Int] | D[String])", "(v: D[String] | D[Int])"],
            ("D[Int]", "D[String]"),
            (true, true),
        );
        // (ii) A module beside `Object`, an extension's on each side.
        check(
            &format!("module M[X]\n  abstract def x -> X\nend\nextension Object\n  {decl} = {val}\nend\nextension M[X <: String]\n  {decl} = {val}\nend\n"),
            &["[A](v: A | M[String])", "[A](v: M[String] | A)"],
            ("Object", "M[String]"),
            (true, true),
        );
        // (ii) A module beside an unrelated class, the module's method an
        // extension's.
        check(
            &format!("module N\nend\nclass C\n  include N\n  def initialize; end\nend\nclass E\n  def initialize; end\n  {own}\nend\nextension N\n  {decl} = {val}\nend\n"),
            &["(v: E | N)", "(v: N | E)"],
            ("E", "N"),
            (true, true),
        );
        // (iii) A class object beside `Object` (an unbounded parameter's
        // key), with an extension's class-side method.
        check(
            &format!("class Foo\nend\nextension Object\n  {decl} = {val}\nend\nextension Foo\n  {} = {val}\nend\n", decl.replacen("def ", "def self.", 1)),
            &["[A](v: A | Type[Foo])", "[A](v: Type[Foo] | A)"],
            ("Object", "Type[Foo]"),
            (k == 1, k != 0),
        );
        // A module and an unrelated class, each with its own method: told
        // apart by a class test.
        check(
            &format!("module P\n  {own}\nend\nclass C\n  include P\n  def initialize; end\nend\nclass E\n  def initialize; end\n  {own}\nend\n"),
            &["(v: E | P)", "(v: P | E)"],
            ("E", "P"),
            (false, false),
        );
    }
}

/// #1747's review: a `!` refused in a check that is thrown away (the block
/// checked for an overload not taken) leaves no conflict mark on the node,
/// so the overload taken records its table.
#[test]
fn a_not_refused_in_an_overload_not_taken_leaves_no_mark() {
    let src = "class Foo\n  def self.! -> Bool = false\nend\nclass Bar\n  def self.! -> Bool = true\nend\nclass P\n  def initialize; end\n  def ! -> Bool = true\nend\nclass Q\n  def initialize; end\nend\nextension Q\n  def ! -> Bool = false\nend\nclass R\n  def initialize; end\n  def run(x: Int, &blk: (Type[Foo] | Type[Bar] | Nil) -> Int) -> Void\n    puts \"int\"\n  end\n  def run(x: Int, &blk: (P | Q) -> Bool) -> Void\n    puts blk.call(P.new)\n  end\nend\nR.new.run(1) { |v| !v }\n";
    let prelude = parse(PRELUDE_SOURCE);
    let base = unit_base(0);
    let parsed = parse_with_bases(src, base, base);
    let (checked, diags) = check(&prelude.program, &parsed.program);
    let errors: Vec<_> = diags.iter().filter(|(_, d)| d.is_error()).collect();
    assert!(errors.is_empty(), "{errors:?}");
    let out = checked.expect("checked").output;
    assert!(out.union_conflicts.is_empty(), "{:?}", out.union_conflicts);
    assert!(!out.union_calls.is_empty());
}

/// #1747's review: the `!` table judged written directly too, where a
/// union mixes members with their own `!` and the built-in negation's
/// (`... | Nil`): its own table, so `entries_clash` (where a call's table
/// would be #1344's test). Class objects each with their own `self.!`:
/// refused, as main ran one's for the other (F2 (a)); and, in a block,
/// two overriding one common class method, refused where the call
/// `v.!()` takes their common base (F2 (b), (b1)).
#[test]
fn not_tables_mixed_with_the_built_in_negation() {
    let clash = "cannot tell at run time which `!` to call for";
    err(
        "class D[T]\n  @v: T\n  def initialize(@v: T); end\n  def ! -> Bool = true\nend\nextension D[T <: Int]\n  def ! -> Bool = false\nend\ndef f(v: D[Int] | D[String] | Nil) -> Bool = !v\n",
        &format!("{clash} D[Int] and D[String]"),
    );
    err(
        "class Foo\n  def self.! -> Bool = false\nend\nclass Bar\n  def self.! -> Bool = true\nend\ndef g(x: Type[Foo] | Type[Bar] | Nil) -> Bool = !x\n",
        &format!("{clash} Type[Foo] and Type[Bar]"),
    );
    err(
        "class Foo\nend\nclass Bar\nend\nextension Foo\n  def self.! -> Bool = false\nend\ndef g(x: Type[Foo] | Type[Bar] | Nil) -> Bool = !x\n",
        "cannot tell at run time which `!`",
    );
    let bx = "class Box[T]\n  var @v: T\n  def initialize(@v: T); end\n  def each(&blk: (T) -> Void) -> Void\n    blk.call(@v)\n    nil\n  end\nend\n";
    let ab = "class A\n  def self.! -> Bool = true\nend\nclass Foo < A\n  override def self.! -> Bool = false\nend\nclass Bar < A\n  override def self.! -> Bool = true\nend\n";
    err(
        &format!("{ab}{bx}def f(w: Box[Type[Foo]] | Box[Type[Bar]]) -> Void\n  w.each {{ |v| puts !v }}\nend\n"),
        &format!("{clash} Type[Foo] and Type[Bar]"),
    );
    ok(&format!("{ab}{bx}def f(w: Box[Type[Foo]] | Box[Type[Bar]]) -> Void\n  w.each {{ |v| puts v.!() }}\nend\n"));
}

#[test]
fn std_exports_are_the_top_level_declarations() {
    let scanned: Vec<(&str, Vec<String>)> = quarz_types::load::std_exports().to_vec();
    assert_eq!(scanned, quarz_types::load::std_exports_parsed());
}

#[test]
fn equality_takes_an_object() {
    // The runtime calls a class's own `==` by name with any value, so a
    // narrower parameter would receive a value not of its type.
    err(
        "class P\n  def ==(o: P) -> Bool = true\nend",
        "`==` takes one parameter of type `Object`",
    );
    err(
        "class P\n  def !=(o: P) -> Bool = true\nend",
        "`!=` takes one parameter of type `Object`",
    );
    err(
        "class P\n  def ==(o: Object, strict: Bool = false) -> Bool = true\nend",
        "`==` takes one parameter of type `Object`",
    );
    // (An extension's `==` is an ordinary method, docs/01 §3.)
    ok("extension String\n  def ==(o: String) -> Bool = true\nend");
    err(
        "class P\n  def same(o: P) -> Bool = true\n  alias == same\nend",
        "`==` takes one parameter of type `Object`",
    );
    ok("class P\n  override def ==(o: Object) -> Bool = o.is_a?(P)\n  override def !=(o: Object) -> Bool = !(self == o)\nend");
    // A class method or another name is free.
    ok("class P\n  def self.==(o: P) -> Bool = true\n  def eq(o: P) -> Bool = true\nend");
}

#[test]
fn what_runs_deinitialize_is_not_copied() {
    // An exception is copied when raised while referred to.
    err(
        "class E < StandardError\n  def deinitialize -> Void\n  end\nend",
        "an exception class cannot define `deinitialize`",
    );
    err(
        "module M\n  def deinitialize -> Void\n  end\nend\nclass E < StandardError\n  include M\nend",
        "`E` cannot include `M`, which defines `deinitialize`",
    );
    // A subclass reports nothing of its own.
    let src = "module M\n  def deinitialize -> Void\n  end\nend\nclass E < StandardError\n  include M\nend\nclass F < E\nend";
    assert!(!diagnostics(src)
        .iter()
        .any(|e| e.contains("`F` cannot include")));
    // Data types, enums and built-in value classes are copied too.
    err(
        "module M\n  def deinitialize -> Void\n  end\nend\ndata D(v: Int)\n  include M\nend",
        "`D` cannot include `M`",
    );
    err(
        "module M\n  def deinitialize -> Void\n  end\nend\nenum Light = Red | Green\nextension Light\n  include M\nend",
        "`Light` cannot include `M`",
    );
    err(
        "module M\n  def deinitialize -> Void\n  end\nend\nextension String\n  include M\nend",
        "`String` cannot include `M`",
    );
    // Through a module the prelude's copied classes include (`Exception`
    // includes `Shareable`).
    err(
        "module M\n  def deinitialize -> Void\n  end\nend\nextension Shareable\n  include M\nend",
        "`Shareable` cannot include `M`",
    );
    // A copy would release what the original owns again.
    err(
        "class R\n  def deinitialize -> Void\n  end\nend\nR.new.dup",
        "cannot dup R",
    );
    err(
        "class R\n  def deinitialize -> Void\n  end\nend\nclass S < R\nend\nS.new.dup",
        "cannot dup S",
    );
    err(
        "class R\n  def deinitialize -> Void\n  end\n  def again -> R = dup\nend",
        "cannot dup R",
    );
    ok("class P\nend\nP.new.dup\nclass E < StandardError\nend\nE.new(\"e\").dup");
}

#[test]
fn eq_comes_with_hash() {
    // Hash keys and Set members are compared by both.
    warns(
        "class P\n  override def ==(o: Object) -> Bool = true\nend",
        "`P` defines `==` but not `hash`",
    );
    warns(
        "class P\n  override def hash -> Int = 0\nend",
        "`P` defines `hash` but not `==`",
    );
    no_warnings(
        "class P\n  override def ==(o: Object) -> Bool = true\n  override def hash -> Int = 0\nend",
    );
    // What keys compare by decides (`World::key_methods`, #813). A
    // `hash(seed: Int)` is not the `hash` a key calls: beside an own `==`
    // the keys hash by the built-in one, and alone it defines no key
    // method.
    warns(
        "class P\n  override def ==(o: Object) -> Bool = true\n  def hash(seed: Int) -> Int = seed\nend",
        "`P` defines `==` but not `hash`",
    );
    no_warnings("class P\n  def hash(seed: Int) -> Int = seed\nend");
    // An abstract `==` compares nothing until implemented.
    no_warnings("abstract class P\n  abstract override def ==(o: Object) -> Bool\nend");
    // The other one inherited from a superclass, or from a module included
    // directly or by an unconditional extension, goes with it.
    no_warnings("class S\n  override def ==(o: Object) -> Bool = true\n  override def hash -> Int = 0\nend\nclass P < S\n  override def ==(o: Object) -> Bool = false\nend");
    no_warnings("module E\n  override def ==(o: Object) -> Bool = true\nend\nclass P\n  include E\n  override def hash -> Int = 0\nend");
    no_warnings("module H\n  override def hash -> Int = 0\nend\nclass P\n  override def ==(o: Object) -> Bool = true\nend\nextension P\n  include H\nend");
    // Not an extension's own `hash`, nor a scoped extension's: neither
    // takes part in dispatch, so keys hash by the built-in one.
    warns(
        "class P\n  override def ==(o: Object) -> Bool = true\nend\nextension P\n  def hash -> Int = 0\nend",
        "`P` defines `==` but not `hash`",
    );
    warns(
        "class P\n  override def ==(o: Object) -> Bool = true\nend\nmodule Sc\n  extension P\n    def hash -> Int = 0\n  end\nend",
        "`P` defines `==` but not `hash`",
    );
    // A generic class as any other.
    warns(
        "class P[T]\n  override def ==(o: Object) -> Bool = true\nend",
        "`P` defines `==` but not `hash`",
    );
}

#[test]
fn type_of_classes() {
    // A class written in an expression is a `Type[C]`; `Type[T]` takes a
    // class argument and binds `T` to the class.
    ok("def name_of[T](t: Type[T]) -> String = t.name\np name_of(Int), name_of(Array[Int])");
    ok("t: Type[Int] = Int\np t.name, t <= Comparable, t == Int");
    // Covariant: `Type[Sub]` is a `Type[Base]`, and `Class` is `Type[Object]`.
    ok("class A; end\nclass B < A; end\nt: Type[A] = B\nc: Class = B\nts: Array[Type[A]] = [A, B]\np ts.map(&:name)");
    err(
        "t: Type[String] = Int",
        "cannot assign Type[Int] to `t` of type Type[String]",
    );
    // The arguments count: `Type[Array[Int]]` is not a `Type[Array[String]]`.
    err(
        "t: Type[Array[String]] = Array[Int]",
        "cannot assign Type[Array[Int]] to `t` of type Type[Array[String]]",
    );
    ok("t: Type[Array[Object]] = Array[Int]");
    // Only a class or a type parameter.
    err(
        "t: Type[Int | String] = Int",
        "`Type[Int | String]`: the argument must be a class or a type parameter",
    );
    // `Type` alone is `Type[Object]`.
    ok("t: Type = Int\np t.name");
    err(
        "t: Type[Int, String] = Int",
        "`Type` takes at most 1 type argument",
    );
    // The class methods of the bound, with `Self` the parameter.
    ok("class M\n  def initialize; end\n  def self.label -> String = \"m\"\n  def self.make -> Self = new\nend\nclass N < M; end\ndef label_of[T <: M](t: Type[T]) -> String = t.label\ndef make[T <: M](t: Type[T]) -> T = t.make\nn: N = make(N)\np label_of(N)");
    err(
        "def label_of[T](t: Type[T]) -> String = t.label",
        "undefined method `label`",
    );
}

#[test]
fn new_only_where_the_class_is_written() {
    ok("class P\n  def initialize(x: Int); end\nend\nP.new(1)\nArray[Int].new");
    ok("class P\n  def initialize(x: Int); end\n  def self.make -> Self = new(1)\n  def self.make2 -> Self = self.new(1)\nend");
    // A `Type[P]` value may be a subclass with another `initialize`.
    err(
        "class P\n  def initialize(x: Int); end\nend\nk = P\nk.new(1)",
        "cannot call `new` on a `Type[P]` value",
    );
    err(
        "class P\n  def initialize(x: Int); end\n  def copy -> P = self.class.new(1)\nend",
        "cannot call `new` on a `Type[Object]` value",
    );
    err(
        "def make[T](t: Type[T]) -> T = t.new",
        "cannot construct a `Type[T]`",
    );
}

#[test]
fn class_values_in_tests_and_patterns() {
    // A class value is testable for its class, not for the class's
    // arguments: `Type[C]` for a `C` without type parameters.
    ok("def g(y: Object) -> Bool = y.is_a?(Type[Int])\nmodule Named; end\ndef g2(y: Class) -> Bool = y.is_a?(Type[Named])");
    ok("class M\n  def self.label -> String = \"m\"\nend\nclass N < M; end\ndef f(y: Object) -> String\n  if y.is_a?(Type[M])\n    y.label\n  elsif k = y.as?(Type[M])\n    k.label\n  else\n    y.as(Type[N]).label\n  end\nend");
    err(
        "def g(y: Object) -> Bool = y.is_a?(Type[Array[Int]])",
        "cannot check at run time that a value of type Object is a Type[Array[Int]]",
    );
    err(
        "class Box[T]; end\ndef g(y: Class) -> Type[Box[Int]] = y.as(Type[Box[Int]])",
        "cannot check at run time that a value of type Type[Object] is a Type[Box[Int]]",
    );
    ok("def g(y: Object) -> Bool = y.is_a?(Class)\ndef g2(y: Object) -> Bool = y.is_a?(Type)\ndef g3(y: Object) -> Class? = y.as?(Type)\ndef h(y: Object) -> String = case y\n  in Type then y.name\n  else \"no\"\nend");
    // The bound's class methods come before `Type`'s own, as a class
    // object's do (and as the run time dispatches).
    ok("class P\n  override def self.name -> String = \"p\"\nend\ndef f[T <: P](t: Type[T]) -> String = t.name");
    // `Class` is a type alias, so a pattern or `when` names `Type`.
    err(
        "k = 1.class\ncase k\nin Class then 1\nend",
        "`Class` is a type alias of `Type[Object]`, not a class: write `Type`",
    );
    err(
        "k = 1.class\ncase k\nwhen Class then 1\nend",
        "`Class` is a type alias, not a value; the class of class values is `Type` (`when Type`, `in Type`)",
    );
    // `raise` takes a `Type[E]` value, as it took a `Class`.
    // A class value may be a subclass whose `initialize` takes other
    // arguments: raise the class by name (docs/01 §12).
    err(
        "def fail(k: Type[StandardError], m: String) -> Nothing\n  raise k, m\nend",
        "cannot raise a class value",
    );
    err(
        "def fail[E <: Exception](k: Type[E]) -> Nothing\n  raise k\nend",
        "cannot raise",
    );
}

#[test]
fn in_cog_matches_the_class_values_a_cog_root_may_be() {
    // A cog root is a module, and its class object a `Cog`: `in Cog`
    // over a `Type`, a `Type[Object]`, a `Type[M]` of a module or a
    // `Type[T]` may match, with no warning (#735); the arm is a `Cog`.
    no_warnings(
        "def f(t: Type[Object]) -> String = case t\n  in Cog then t.version\n  else \"no\"\nend",
    );
    no_warnings(
        "def f(t: Type) -> String = case t\n  in Cog then t.module_name\n  else \"no\"\nend",
    );
    no_warnings("module Mo\nend\ndef f(t: Type[Mo]) -> String = case t\n  in Cog then t.name\n  else \"no\"\nend");
    no_warnings(
        "def f[T](t: Type[T]) -> String = case t\n  in Cog then t.name\n  else \"no\"\nend",
    );
    // A class's class object never is one.
    warns(
        "def f(t: Type[Int]) -> String = case t\n  in Cog then t.name\n  else \"no\"\nend",
        "Cog never matches Type[Int]",
    );
    warns(
        "class Cl\nend\ndef f(t: Type[Cl]) -> String = case t\n  in Cog then t.name\n  else \"no\"\nend",
        "Cog never matches Type[Cl]",
    );
    // The arm's type still joins the `case`'s.
    err(
        "def f(t: Type[Object]) -> Int = case t\n  in Cog then \"a\"\n  else 2\nend",
        "its body has type String | Int",
    );
    // A `Cog` is a `Type[Object]` (#744): returned, passed, in an array
    // literal, as a `Type`; `Type[T]` from a `Cog` infers `T = Object`.
    ok("def f(c: Cog) -> Type[Object] = c\ndef g(c: Cog) -> Type = c\ndef h(t: Type[Object]) -> String = t.name\ndef k(c: Cog) -> String = h(c)\ndef a(c: Cog) -> Array[Type[Object]] = [c]");
    ok("def n[T](t: Type[T]) -> String = t.name\ndef k(c: Cog) -> String = n(c)");
    // Not a `Type[Int]`, nor a `Type[M]` of a module (`Object <: M`
    // fails: a root including `M` is one only as its own class object).
    err(
        "def f(c: Cog) -> Type[Int] = c",
        "returns Type[Int] but its body has type Cog",
    );
    err(
        "module Mo\nend\ndef f(c: Cog) -> Type[Mo] = c",
        "returns Type[Mo] but its body has type Cog",
    );
    // Its class methods, `Self` and `new` are not `Object`'s: it stands
    // for no class (`class_object_instance`).
    err(
        "def f(c: Cog) -> Object = c.new",
        "undefined method `new` for Cog",
    );
    // `case c in Type` over a `Cog`: the arm is a `Cog` (its methods), and
    // nothing is left for `else`.
    ok("def f(c: Cog) -> String = case c\n  in Type then c.version\n  else \"no\"\nend");
    no_warnings("def f(c: Cog) -> String = case c\n  in Type then c.version\n  else \"no\"\nend");
    // The same split narrows `is_a?`: its then-branch is a `Cog` where a
    // cog root may arrive, no longer `Nothing`, which accepted anything
    // (#746, a soundness hole: an `Int` holding a `Cog`).
    for t in ["Type[Object]", "Type[Mo]", "Type[T]"] {
        let src = format!("module Mo\nend\ndef f[T](t: {t}) -> Int\n  if t.is_a?(Cog)\n    n: Int = t\n    1\n  else\n    2\n  end\nend");
        err(&src, "cannot assign Cog to `n` of type Int");
        let src = format!("module Mo\nend\ndef f[T](t: {t}) -> String\n  if t.is_a?(Cog)\n    t.version\n  else\n    \"no\"\n  end\nend");
        no_warnings(&src);
        // `in Cog`'s arm was a `Cog` already (as a dead arm): the same
        // error, only the warning gone.
        let src = format!("module Mo\nend\ndef f[T](t: {t}) -> Int = case t\n  in Cog then\n    n: Int = t\n    1\n  else 2\nend");
        err(&src, "cannot assign Cog to `n` of type Int");
    }
    // A class's class object is never a `Cog`: the then-branch stays
    // `Nothing`, which is right there, as on main.
    ok("def f(t: Type[Int]) -> Int\n  if t.is_a?(Cog)\n    n: Int = t\n    1\n  else\n    2\n  end\nend");
    ok("class Cl\nend\ndef f(t: Type[Cl]) -> Int\n  if t.is_a?(Cog)\n    n: Int = t\n    1\n  else\n    2\n  end\nend");
    // A class value is not a `Meta::ClassDef` (a static def's `self`):
    // unchanged by #735, the warning kept for every class value.
    for t in ["Type[Object]", "Type[Mo]", "Type[T]", "Type[Int]"] {
        let src = format!("module Mo\nend\ndef f[T](t: {t}) -> Int = case t\n  in Meta::ClassDef then 1\n  else 2\nend");
        warns(&src, "Meta::ClassDef never matches");
    }
    // `is_a?(Meta::ClassDef[Object])` stays refused (its argument is not
    // testable); where the value may be a class value of a module or a
    // parameter, its then-branch is now that type, not `Nothing`.
    err(
        "module Mo\nend\ndef f(t: Type[Mo]) -> Int\n  if t.is_a?(Meta::ClassDef[Object])\n    n: Int = t\n    1\n  else\n    2\n  end\nend",
        "cannot assign Meta::ClassDef[Object] to `n` of type Int",
    );
    // Two classes are decided as such (finding of #745's review): a
    // static def's `self` under `in Cog`, and a `Cog` under
    // `in Meta::ClassDef`, keep their warning.
    warns(
        "class K\n  static def self.mk -> Void\n    x = case self\n      in Cog then 1\n      else 2\n    end\n  end\nend",
        "Cog never matches Meta::ClassDef[K]",
    );
    warns(
        "def f(c: Cog) -> Int = case c\n  in Meta::ClassDef then 1\n  else 2\nend",
        "Meta::ClassDef never matches Cog",
    );
}

/// `static def` and class bodies' `static` statements (docs/14): what
/// the checker accepts and rejects; running them is quarz-cli's.
#[test]
fn static_declarations() {
    // A `static` class method's `self` is the class's `Meta::ClassDef`,
    // a `Type[Self]` with reflection; the body may call the class's own
    // class methods and `Type`'s.
    ok("class Model\n  def self.table -> String = \"t\"\n  static def self.describe -> String = name + table + fields.size.to_s + method?(:x).to_s\nend");
    // A statement in a class body calls a `static def` class method of a
    // file loaded earlier; here there is none, so of this file: an error
    // that names the rule, not \"only declarations\".
    err(
        "class Model\n  static def self.has_many(t: Type[Object]) -> Void; end\nend\nclass Post < Model\n  has_many Post\nend",
        "`has_many` is a `static def` of this file",
    );
    err(
        "class Model\n  def self.plain -> Void; end\nend\nclass Post < Model\n  plain\nend",
        "a statement in a class body must call a `static def` class method; `plain` is not one",
    );
    err(
        "class P\n  1 + 1\nend",
        "only declarations are allowed in a class body",
    );
    // A module body takes no statements (docs/14 §2, #718): a module
    // offers `static def self.` methods to the classes including it.
    err(
        "module Mk\n  static def self.mark -> Void; end\nend\nmodule M\n  include Mk\n  mark\nend",
        "a module body takes no `static` statements: only a class body does",
    );
    // Reflection is compile-time only: not from ordinary code.
    err("p Int.fields", "`fields` runs at compile time only");
    err(
        "enum Order = Defined | Random\np Order.variants",
        "`variants` runs at compile time only",
    );
    err(
        "def f[T](t: Type[T]) -> Bool = t.method?(:x)",
        "`method?` runs at compile time only",
    );
    // A `static def` that does not reach `Meta` is also an ordinary
    // method, callable at run time.
    ok("class M\n  static def self.twice(x: Int) -> Int = x * 2\nend\np M.twice(2)");
    // `static(...)` takes a call (docs/14 §8).
    err(
        "x = static(1)",
        "`static(...)` takes a call of a method or function",
    );
    let parsed = quarz_syntax::parse("class A\n  static abstract def x -> Int\nend");
    assert!(
        parsed
            .diagnostics
            .iter()
            .any(|d| d.message.contains("a `static def` cannot be abstract")),
        "{:?}",
        parsed.diagnostics
    );
    // `Meta::ClassDef[X]` is a `Type[X]`.
    ok("class Model\n  static def self.me -> Type[Model] = self\n  static def self.named -> String = self.name\nend");
    // `Type` is not for subclassing outside the prelude, nor `Class`, and
    // a class is not included: `World::replaceable_type_classes` keys its
    // kept result on the superclasses alone because of these (#717).
    err("class K < Type[Int]; end", "cannot inherit from `Type`");
    err("class K < Class; end", "cannot inherit from `Type`");
    err(
        "class A; end\nclass B\n  include A\nend",
        "only modules can be included",
    );
}

#[test]
fn narrowing_holds_only_where_the_test_succeeded() {
    // A `Box[T]` tested with a subclass that fixes its argument
    // (`IntBox < Box[Int]`): `T` may be `Int`, so the branch is a live
    // `IntBox`, checked.
    let boxes = "class Box[T]\n  @v: T\n  def initialize(@v: T)\n  end\nend\nclass IntBox < Box[Int]\nend\n";
    err(
        &format!("{boxes}class W[T]\n  def f(b: Box[T]) -> Int\n    if b.is_a?(IntBox)\n      s: String = b\n      return 1\n    end\n    0\n  end\nend"),
        "cannot assign IntBox to `s` of type String",
    );
    ok(&format!("{boxes}class W[T]\n  def f(b: Box[T]) -> Int\n    if b.is_a?(IntBox)\n      i: IntBox = b\n      return 1\n    end\n    0\n  end\nend"));
    // An existing local an `in` test binds holds the binding's type only
    // where it matched: elsewhere it keeps its old one (a failed match puts
    // it back, docs/01 §11).
    let p = "data P = (a: Int, b: Int)\n";
    err(
        &format!("{p}def h(p: P | Int, y: Int | String) -> Int\n  return 0 unless y.is_a?(String)\n  if p in P(y, 9)\n    return 1\n  end\n  y + 1\nend"),
        "expects String but found Int",
    );
    ok(&format!("{p}def h(p: P | Int, y: Int | String) -> Int\n  return 0 unless y.is_a?(String)\n  if p in P(y, 9)\n    return y + 1\n  end\n  0\nend"));
    // A pattern that rebinds its subject leaves it the binding's type.
    let l = "enum L\n  variant Cons(h: Int, tail: L)\n  variant E\nend\n";
    err(
        &format!("{l}def f(l: L) -> Int\n  case l\n  in L::Cons(_, l) then l.h\n  in L::E then 0\n  end\nend"),
        "undefined method `h` for L",
    );
    err(
        &format!("{l}def f(l: L) -> Int\n  if l in L::Cons(_, l)\n    return l.h\n  end\n  0\nend"),
        "undefined method `h` for L",
    );
    ok(&format!("{l}def f(l: L) -> Int\n  case l\n  in L::Cons(_, L::Cons => l) then l.h\n  in L::Cons(h, _) then h\n  in L::E then 0\n  end\nend"));
    // Without a rebinding arm before, the subject narrows as usual.
    ok(&format!("{l}def f(l: L) -> Int\n  case l\n  in L::Cons(h, _) then h + l.h\n  in L::E then 0\n  end\nend"));
    // In `case ... in`, the names an arm's pattern binds are its own: a
    // failed arm leaves the outer `y` as it was (docs/01 §11).
    let ys =
        "def h(p: P | Int, y: Int | String) -> Int\n  return 0 unless y.is_a?(String)\n  case p\n";
    for rest in [
        "  in P(y, 9) then 1\n  in _ then y.size\n  end\nend",
        "  in P(y, 9) then 1\n  else y.size\n  end\nend",
        "  in P(y, _) if y > 100 then 1\n  in _ then y.size\n  end\nend",
        "  in P(y, 9) then return 1\n  in _ then 0\n  end\n  y.size\nend",
    ] {
        ok(&format!("{p}{ys}{rest}"));
    }
    // A guard that assigns an outer local does change it.
    err(
        &format!("{p}{ys}  in P(_, _) if (y = 5) == 0 then 1\n  in _ then y.size\n  end\nend"),
        "undefined method `size` for Int",
    );
    // A guard that only tests a field keeps what it was narrowed to.
    ok(&format!("{p}class C\n  @x: Int | String | Nil\n  def initialize\n    @x = 1\n  end\n  def takes(v: Int | String) -> Int = 1\n  def k(p: P | Int) -> Int\n    return 0 if @x.nil?\n    case p\n    in P(_, _) if @x.is_a?(String) then 1\n    in _ then takes(@x)\n    end\n  end\nend"));
    // A field a failing guard assigned.
    err(
        &format!("{p}class C\n  @x: Int?\n  def initialize(p: P | Int)\n    @x = 1\n    case p\n    in P(_, _) if (@x = nil).nil? && false then puts 1\n    in _ then puts @x + 1\n    end\n  end\nend"),
        "undefined method `+` for Nil",
    );
    // An arm's own `x` or `l` is not the subject: later arms narrow it.
    ok("def h(x: Int | Array[Int]) -> Int\n  case x\n  in [x, 1] then 1\n  in Array then x.size\n  in Int then 0\n  end\nend");
    ok(&format!("{l}def f(l: L) -> Int\n  case l\n  in L::Cons(_, l) if false then 0\n  in L::Cons then l.h\n  in L::E then 0\n  end\nend"));
}

#[test]
fn rescue_and_raise_build_what_they_say() {
    // `retry` belongs directly in the clause.
    err(
        "class Box\n  def once(&: () -> Void) -> Nil\n    yield\n    nil\n  end\nend\ndef f -> Int\n  begin\n    raise ArgumentError, \"x\"\n  rescue ArgumentError\n    Box.new.once do\n      retry\n    end\n  end\n  0\nend",
        "`retry` outside of a rescue clause",
    );
    err(
        "def f -> Int\n  begin\n    raise ArgumentError, \"x\"\n  rescue ArgumentError\n    -> { retry }.call\n  end\n  0\nend",
        "`retry` outside of a rescue clause",
    );
    // Nor in the `ensure` body of a `begin` in the clause, which a jump
    // out of that `begin` runs, its own rescue left (as Ruby refuses).
    err(
        "def h -> Int\n  tries = 0\n  begin\n    raise \"a\" if tries == 0\n  rescue\n    tries += 1\n    begin\n      return 5\n    ensure\n      retry if tries < 2\n    end\n  end\n  tries\nend",
        "`retry` outside of a rescue clause (it must be directly in one, not in a block or an `ensure` body)",
    );
    // A `rescue` inside the `ensure` body is a clause of its own.
    ok("def h -> Int\n  tries = 0\n  begin\n    p 1\n  ensure\n    begin\n      raise \"a\" if tries == 0\n    rescue\n      tries += 1\n      retry\n    end\n  end\n  tries\nend");
    // `raise K, m` builds `K.new(m)`: its `initialize` takes one String.
    err(
        "class E < StandardError\n  @code: Int\n  def initialize(@code: Int)\n    super(\"e\")\n  end\nend\ndef f -> Nothing = raise E, \"m\"",
        "`E#initialize` does not take one String",
    );
    err(
        "def f(k: Type[StandardError]) -> Nothing = raise k, \"m\"",
        "cannot raise a class value",
    );
    ok("class E < StandardError\n  @code: Int = 7\nend\ndef f -> Nothing = raise E, \"m\"\ndef g -> Nothing = raise E");
    err(
        "abstract class AE < StandardError\n  abstract def code -> Int\nend\ndef f -> Nothing = raise AE, \"x\"",
        "cannot instantiate `AE`",
    );
    err(
        "class Sn < StandardError\n  def self.new(message: String, n: Int) -> Sn = Sn.allocate_with(message)\nend\ndef f -> Nothing = raise Sn, \"r\"",
        "defines or inherits `self.new`",
    );
    ok("class Sp < StandardError\n  def initialize(message: String, *rest: Int)\n    super(message)\n  end\nend\ndef f -> Nothing = raise Sp, \"x\"");
}

#[test]
fn a_kept_closure_reads_fields_as_declared() {
    // A kept closure reads an immutable field as declared (docs/02 §6).
    // `initialize` assigning the field after the method that made the
    // closure is refused now (#1423).
    err(
        "class C\n  @a: Int?\n  var @f: (() -> Int)?\n  def initialize\n    @a = 1\n    @f = nil\n    make\n    @a = nil\n  end\n  def make -> Nil = nil\nend",
        "field `@a` is assigned after the object may have left `initialize`",
    );
    let c = "class C\n  @a: Int?\n  var @f: (() -> Int)?\n  def initialize\n    @a = 1\n    @f = nil\n    make\n  end\n";
    err(
        &format!("{c}  def make -> Nil\n    if @a\n      @f = ->() -> Int {{ @a + 1 }}\n    end\n    nil\n  end\nend"),
        "undefined method `+` for Nil",
    );
    err(
        &format!("{c}  def make -> Nil\n    if @a\n      Task.spawn {{ @a + 1 }}\n    end\n    nil\n  end\nend"),
        "undefined method `+` for Nil",
    );
    // A local copy keeps it; so does a block only yielded to.
    ok(&format!("{c}  def make -> Nil\n    a = @a\n    if a\n      @f = ->() -> Int {{ a + 1 }}\n    end\n    nil\n  end\nend"));
    ok(&format!("{c}  def make -> Nil\n    if @a\n      [1].each {{ |x| p @a + x }}\n    end\n    nil\n  end\nend"));
}

#[test]
fn a_data_types_fields_keep_their_narrowing_in_closures() {
    // Only a generated constructor assigns them, before any code of the
    // type runs: a kept closure keeps their narrowing (docs/02 §6).
    ok("data D(n: Int?)\n  def later -> Int\n    if @n\n      Task.spawn { @n + 1 }.await\n    else\n      0\n    end\n  end\n  def f -> (() -> Int)?\n    if @n\n      -> { @n + 1 }\n    end\n  end\nend");
    // Not where the type has an `initialize` of its own.
    err(
        "data D2(n: Int?)\n  def initialize(n: Int?)\n    @n = n\n  end\n  def f -> (() -> Int)?\n    if @n\n      -> { @n + 1 }\n    end\n  end\nend",
        "undefined method `+` for Nil",
    );
}

#[test]
fn a_shareable_promise_holds_for_every_instance() {
    // A class that promises Shareable bounds the parameters its fields
    // use, so that every instance keeps the promise (docs/03).
    err("class Counter\n  var @n: Int = 0\n  def bump -> Int\n    @n += 1\n    @n\n  end\n  def n -> Int = @n\nend\nmodule Sendable\n  include Shareable\n  def run -> Int = 0\nend\nclass Holder[S <: Counter]\n  include Sendable\n  @y: S\n  def initialize(@y: S)\n  end\n  override def run -> Int = @y.bump\nend\ndef spread(x: Sendable) -> Int\n  ts = (1..4).map { Task.spawn { s = 0; 100000.times { s = x.run }; s } }\n  ts.map(&:await).sum\nend\nk = Counter.new\nspread(Holder[Counter].new(k))\np k.n\n", "its parameter `S` may be a non-Shareable type");
    err("# A Shareable-promised class whose subclass hides a mutable object behind\n# a type parameter of its own (erased when the promise is checked).\nclass Counter\n  var @n: Int = 0\n  def bump -> Int\n    @n += 1\n    @n\n  end\n  def n -> Int = @n\nend\nclass Cell[T]\n  include Shareable\n  @x: T\n  def initialize(@x: T)\n  end\n  def run -> Int = 0\nend\nclass Sub[S <: Counter] < Cell[Int]\n  @y: S\n  def initialize(@y: S)\n    super(1)\n  end\n  override def run -> Int = @y.bump\nend\ndef spread(x: Cell[Int]) -> Int\n  ts = (1..4).map do\n    Task.spawn do\n      s = 0\n      100000.times { s = x.run }\n      s\n    end\n  end\n  ts.map(&:await).sum\nend\nk = Counter.new\nspread(Sub[Counter].new(k))\np k.n\n", "its parameter `T` may be a non-Shareable type");
    ok("module Sendable\n  include Shareable\nend\nclass Holder[S <: Shareable]\n  include Sendable\n  @y: S\n  def initialize(@y: S)\n  end\nend");
    // A collection is a `Shareable` only when its elements are.
    err("n = 0\nx: Shareable = [-> { n += 1; n }]\nch = Channel[Shareable].new(1)\nch.send(x)\np 0\n", "array elements have type () -> Int but Shareable was expected");
    ok("x: Shareable = [1, 2]\ny: Shareable = {a: [\"s\"]}\np x, y");
}

#[test]
fn shareable_by_arguments_is_not_laundered() {
    // A `data` type or enum taking the promise from a module follows the
    // class rule: the module's `self` carries no arguments (docs/03).
    err("class Counter\n  var @n: Int = 0\n  def bump -> Int\n    @n += 1\n    @n\n  end\n  def n -> Int = @n\nend\nmodule Sendable\n  include Shareable\n  abstract def run -> Int\n  def me -> Sendable = self\nend\ndata D[T <: Counter](x: T)\n  include Sendable\n  def run -> Int = x.bump\nend\nk = Counter.new\ns = D[Counter].new(k).me\nts = (1..4).map do\n  Task.spawn do\n    100000.times { s.run }\n    0\n  end\nend\nts.each(&:await)\np k.n\n", "its parameter `T` may be a non-Shareable type");
    err("class Counter\n  var @n: Int = 0\n  def bump -> Int\n    @n += 1\n    @n\n  end\n  def n -> Int = @n\nend\nmodule Sendable\n  include Shareable\n  def me -> Sendable = self\nend\nenum E[T]\n  include Sendable\n  variant A(x: T)\nend\nv = E::A.new(Counter.new)\ns: Sendable = v\nt = v.me\np 1\n", "its parameter `T` may be a non-Shareable type");
    // A tuple is a `Shareable` only with Shareable elements.
    err("class Counter\n  var @n: Int = 0\n  def bump -> Int\n    @n += 1\n    @n\n  end\n  def n -> Int = @n\nend\ndef id(x: Shareable) -> Shareable = x\nk = Counter.new\nt = [k, 1]\ns = id(t)\nts = (1..4).map do\n  Task.spawn do\n    a = s.as(Array[Counter | Int])\n    c = a[0]\n    100000.times { c.bump } if c.is_a?(Counter)\n    0\n  end\nend\nts.each(&:await)\np k.n\n", "expects Shareable but found [Counter, Int]");
    // A run-time test against `Shareable` sees the class only.
    err("class Counter\n  var @n: Int = 0\n  def bump -> Int\n    @n += 1\n    @n\n  end\n  def n -> Int = @n\nend\nk = Counter.new\no: Object = [k]\nif o.is_a?(Shareable)\n  s = o\n  ts = (1..4).map do\n    Task.spawn do\n      a = s.as(Array[Counter])\n      100000.times { a[0].bump }\n      0\n    end\n  end\n  ts.each(&:await)\nend\np k.n\n", "`is_a?` cannot be checked at run time against Shareable");
    err(
        "def launder(o: Object) -> Shareable?\n  case o\n  when Shareable then o\n  else nil\n  end\nend",
        "`when` cannot be checked at run time against Shareable",
    );
    // A generic `data` type or enum including `Shareable` itself is
    // Shareable by its arguments, as a collection.
    ok("data D[T](x: T)\n  include Shareable\nend\nenum E[T]\n  include Shareable\n  variant A(x: T)\nend");
    // Parameters that cannot make a field non-Shareable, and an F-bound.
    ok("class H2[T]\n  include Shareable\n  @t: Type[T]\n  @f: shareable (Int) -> Int\n  def initialize(@t: Type[T], @f: shareable (Int) -> Int)\n  end\nend");
    ok("class Counter\n  var @n: Int = 0\n  def bump -> Int\n    @n += 1\n    @n\n  end\n  def n -> Int = @n\nend\nclass Node[T <: Comparable[T] & Shareable]\n  include Shareable\n  @v: T\n  def initialize(@v: T)\n  end\nend\nclass B[U <: B[U]]\n  include Shareable\n  @x: U?\n  def initialize(@x: U?)\n  end\nend\ndata P = (x: Int)\nclass Bx[T <: P]\n  include Shareable\n  @x: T\n  def initialize(@x: T)\n  end\nend\np 1\n");
}

#[test]
fn a_generic_data_type_is_shareable_by_its_instantiated_fields() {
    let counter = "class Counter\n  var @n: Int = 0\nend\n";
    // `T` only in a `shareable` procedure type: Shareable for any `T`, so
    // a class promising Shareable may hold one (docs/03 §5).
    ok(&format!("{counter}class Model\nend\ndata ModelOps[T] = (as_model: shareable (T) -> Model)\nclass Query[T]\n  include Shareable\n  @ops: ModelOps[T]?\n  def initialize(@ops: ModelOps[T]?); end\nend\nops: Shareable = ModelOps[Counter].new(->(c: Counter) {{ Model.new }})\nq: Shareable = Query[Counter].new(nil)\n"));
    // A variant without fields, and a `Type[T]` field.
    ok(&format!("{counter}enum L[T]\n  variant Cons(h: T, t: L[T])\n  variant E\nend\ndata K[T] = (t: Type[T])\nz: Shareable = L::E[Counter].new\nk: Shareable = K[Counter].new(Counter)\nl: Shareable = L::Cons[Int].new(1, L::E[Int].new)\n"));
    // Refused: a field `T` with a non-Shareable argument, `Array[T]` with
    // a class argument, an enum one of whose variants holds a `T`.
    err(
        &format!("{counter}data Box[T] = (v: T)\nx: Shareable = Box[Counter].new(Counter.new)\n"),
        "cannot assign Box[Counter] to `x` of type Shareable",
    );
    err(&format!("{counter}data Arr[T] = (v: Array[T])\ny: Shareable = Arr[Counter].new([Counter.new])\n"), "cannot assign Arr[Counter] to `y` of type Shareable");
    err(&format!("{counter}enum L[T]\n  variant Cons(h: T, t: L[T])\n  variant E\nend\ndef f(l: L[Counter]) -> Shareable = l\n"), "L[Counter]");
    // An instance met again assumes nothing for good: `Y` is not
    // Shareable because `A[Counter, Y]` holds a `Counter`, whichever of
    // `Z` and `Y` is decided first.
    err(&format!("{counter}data A[T, U] = (u: U?, v: T)\ndata Z = (a: A[Counter, Y]?)\ndata Y = (a: A[Counter, Y]?)\ny = Y.new(A[Counter, Y].new(nil, Counter.new))\ns: Shareable = y\n"), "cannot assign Y to `s` of type Shareable");
    // A generic module promising Shareable is so by its arguments: a
    // `data` type including it and `Shareable` need not bound `T`.
    err(&format!("{counter}module M[T]\n  include Shareable\n  def share -> Task[Int]\n    me = self\n    Task.spawn {{ me.hash }}\n  end\nend\ndata D[T](v: T)\n  include Shareable\n  include M[T]\nend\n"), "`me` has the non-shareable type Self");
    // A class decided Shareable leaning on an instance that is not does
    // not stay so when a bound drops the instance's negative answer: `D`
    // holds a procedure, so `D2`, which holds a `D`, is not Shareable.
    err(&format!("{counter}module M\n  include Shareable\nend\ndata G[T, U] = (u: U?, v: T)\ndata D2[T <: Shareable](f: G[T, D]?)\n  include M\nend\ndata D = (g: G[() -> Nothing, D]?)\n"), "`D2` must be Shareable, since `M` includes `Shareable`, but its field `@f` has the non-shareable type");
    // Nor is an instance whose answer leaned on a class decided only
    // provisionally (`D`, which `C` holding a `Counter` makes not
    // Shareable), whatever the order of `C`'s fields.
    err(&format!("{counter}data C = (d: D, b: Box[D], k: Counter)\ndata D = (c: C?)\ndata Box[T] = (v: T)\ncc = C.new(D.new(nil), Box.new(D.new(nil)), Counter.new)\nx = Box.new(D.new(cc))\nt = Task.spawn do\n  x.v.c\n  0\nend\n"), "`x` has the non-shareable type Box[D]");
    // An instance of a type parameter (`Self`) is judged where it is
    // asked, not kept: `Box[Self]` is Shareable in `A`, not in `B`.
    err("data Box[T] = (v: T)\nclass A\n  include Shareable\n  def go -> Self\n    b: Box[Self] = Box.new(self)\n    t = Task.spawn { b.hash }\n    t.await\n    self\n  end\nend\nclass B\n  var @n: Int = 0\n  def bump -> Int\n    @n += 1\n    @n\n  end\n  def go -> Self\n    b: Box[Self] = Box.new(self)\n    t = Task.spawn { b.v.bump }\n    t.await\n    self\n  end\nend\n", "`b` has the non-shareable type Box[Self]");
    // Instances reached by many paths are judged once (this took time
    // exponential in the number of types).
    let chain: String = (0..30)
        .map(|i| match i {
            28 => "data T28[X] = (a: T29[X]?, v: X)\n".to_string(),
            29 => "data T29[X] = (v: X)\n".to_string(),
            _ => format!(
                "data T{i}[X] = (a: T{}[X]?, b: T{}[X]?, v: X)\n",
                i + 1,
                i + 2
            ),
        })
        .collect();
    ok(&format!("{chain}x = T0[Int].new(nil, nil, 1)\nt = Task.spawn {{ x.v }}\ndef f(y: T0[Int]) -> Shareable = y\n"));
    // Instances whose arguments grow end (by their arguments there).
    ok("data N[T] = (n: N[Array[T]]?, v: T)\ndef f(x: N[Int]) -> Shareable = x\nx = N[Int].new(nil, 1)\nputs x.v\n");
    // A class promising Shareable whose field is a generic `data` type
    // holding a `T` still needs `T` bounded.
    err("data Box[T] = (v: T)\nclass Q[T]\n  include Shareable\n  @b: Box[T]\n  def initialize(@b: Box[T]); end\nend\n", "its parameter `T` may be a non-Shareable type");
}

#[test]
fn a_rescue_clauses_variable_is_its_own() {
    // As a block's parameter (docs/01 §12): separate `begin`s may bind it
    // to other classes, an outer local of the name is unchanged, and the
    // code after the clause does not see it.
    ok("begin\n  raise ArgumentError, \"a\"\nrescue ArgumentError => e\n  p e.message\nend\nbegin\n  raise KeyError, \"b\"\nrescue KeyError => e\n  p e.message\nend");
    ok("def f(n: Int) -> Int\n  e = 5\n  begin\n    raise ArgumentError, \"x\" if n > 0\n  rescue ArgumentError => e\n    p e.message\n  end\n  e\nend");
    err(
        "begin\n  raise ArgumentError, \"a\"\nrescue ArgumentError => e\n  p 1\nend\np e",
        "undefined local variable or method `e`",
    );
    err(
        "begin\n  raise ArgumentError, \"a\"\nrescue ArgumentError => e\n  p 1\nensure\n  p e\nend",
        "undefined local variable or method `e`",
    ); // In a large frame (the index of its names) too.
    let many: String = (0..35).map(|i| format!("v{i} = {i}\n")).collect();
    err(
        &format!(
            "{many}begin\n  raise ArgumentError, \"a\"\nrescue ArgumentError => e\n  p 1\nend\np e"
        ),
        "undefined local variable or method `e`",
    );
    // The outer local keeps its narrowing: the clause assigns its own.
    ok("def r(n: Int | Nil) -> Int\n  e = n\n  return 0 unless e\n  i = 0\n  while i < 2\n    begin\n      raise ArgumentError, \"a\"\n    rescue ArgumentError => e\n      e = ArgumentError.new(\"b\")\n    ensure\n      p e + 1\n    end\n    i += 1\n  end\n  e + 1\nend");
}

#[test]
fn a_class_method_has_no_fields() {
    // `self` is the class there: reading `@a` checked, then failed at run
    // time ("instance variable access outside of an object").
    err(
        "class C\n  @a: Int?\n  def initialize\n    @a = 1\n  end\n  def self.f -> Int? = @a\nend\np C.f",
        "instance variables are not available here: `self` is a class",
    );
    err(
        "data D(n: Int)\n  def self.g -> Int = @n\nend",
        "instance variables are not available here: `self` is a class",
    );
    // A field parameter of a class method, and a constant's initializer.
    err(
        "class C\n  var @a: Int? = nil\n  def initialize\n  end\n  def self.f(@a: Int) -> Nil = nil\nend\nC.f(1)",
        "instance variables are not available here: `self` is a class",
    );
    err(
        "class C\n  @a: Int = 1\n  X = @a\nend",
        "instance variables are not available here: `self` is a class",
    );
}

#[test]
fn expansive_inheritance_is_refused_at_the_class() {
    // Kennedy and Pierce: a cycle through an expansive edge would make
    // subtyping run forever (found by the Lean model).
    for parent in [
        "N[N[C[C[X]]]]",
        "N[N[C[C[X]]] | N[C[X]]]",
        "N[N[C[Hash[X, X]]]]",
    ] {
        err(
            &format!(
                "class N[in Z]\nend\nclass C[X] < {parent}\nend\ndef f(x: C[Int]) -> N[C[Int]] = x"
            ),
            "expansive inheritance, `X` grows through",
        );
    }
    // Through an extension's include, and through a module.
    err(
        "module N[in Z]\nend\nclass C[X]\nend\nextension C[X]\n  include N[N[C[C[X]] | Int] | N[C[X]]]\nend\ndef f(x: C[Int]) -> N[C[Int]] = x",
        "`extension C[X] includes N[N[C[C[X]] | Int] | N[C[X]]]`: expansive inheritance",
    );
    err(
        "module N[in Z]\nend\nmodule M[Y]\n  include N[N[C[C[Y]]]]\nend\nclass C[X]\n  include M[X]\nend\ndef f(x: C[Int]) -> N[C[Int]] = x",
        "`M[Y] includes N[N[C[C[Y]]]]`: expansive inheritance",
    );
    // Without expansion the questions are finitely many, and one met again
    // while being answered is answered no: this ends (it hung).
    err(
        "class N[in Z]\nend\nclass C[X] < N[N[C[X]] | N[N[N[C[X]]]]]\nend\ndef f(x: C[Int]) -> N[C[Int]] = x",
        "method `f` returns N[C[Int]] but its body has type C[Int]",
    );
    // A union with the parameter as a member does not grow.
    ok("class Base[out T]\nend\nclass Opt[out T] < Base[Opt[T?]]\nend");
    // Recursion without growth, and F-bounds, are fine.
    ok("class L[T]\n  include Comparable[L[T]]\n  def <=>(o: L[T]) -> Int = 0\nend\nclass Tree[T]\n  @kids: Array[Tree[T]]\n  def initialize(@kids: Array[Tree[T]])\n  end\nend");
    // A deep but finite coercion is checked as before (63 deep in the
    // CLI's tests, where the stack is the main thread's).
    let (mut t, mut u, mut v) = ("Int".to_string(), "Int?".to_string(), "1".to_string());
    for _ in 0..30 {
        t = format!("Array[{t}]");
        u = format!("Array[{u}]");
        v = format!("[{v}]");
    }
    ok(&format!("def g(x: {t}) -> {u} = x\np g({v})"));
}

#[test]
fn a_data_type_shareable_by_its_fields_is_a_shareable() {
    // docs/03: the derivation decides, without `include Shareable`.
    ok("data Point = (x: Int, y: Int)\nenum Col = Red | Green\nx: Shareable = Point.new(1, 2)\ny: Shareable = [Point.new(1, 2)]\nz: Shareable = {\"a\" => [Col::Red]}\nw: Shareable = [Point.new(1, 2), 1]");
    err(
        "class Counter\n  var @n: Int = 0\nend\ndata Holds = (c: Counter)\nx: Shareable = Holds.new(Counter.new)",
        "cannot assign Holds to `x` of type Shareable",
    );
    err(
        "class Counter\n  var @n: Int = 0\nend\ndata Box[T] = (v: T)\nx: Shareable = Box.new(Counter.new)",
        "of type Shareable",
    ); // A recursive type's answer leans on its own: kept only once the
       // outermost is decided (`B` holds an `A` holding a `Counter`).
    for b in [
        "data A = (b: B?, c: Counter)\ndata B = (a: A?)\nx: Shareable = B.new(A.new(nil, Counter.new))",
        "enum E = One(b: B?) | Two(c: Counter)\ndata B = (e: E)\nx: Shareable = B.new(E::Two.new(Counter.new))",
    ] {
        err(
            &format!("class Counter\n  var @n: Int = 0\nend\n{b}"),
            "to `x` of type Shareable",
        );
    }
    // A negative answer a caller drops (a parameter's other bound) still
    // undoes what leaned on it: `X` holds a `Y` that holds a `Counter`.
    err(
        "data O = (p: P[Nothing]?)\nclass Counter\n  var @n: Int = 0\nend\nclass P[T <: Y & Shareable]\n  include Shareable\n  @t: T\n  def initialize(@t: T)\n  end\nend\ndata Y = (x: X?, k: Counter)\ndata X = (y: Y?)\nx: Shareable = X.new(Y.new(nil, Counter.new))\np x\n",
        "cannot assign X to `x` of type Shareable",
    );
    // Mutually recursive types are decided in polynomial time (each once
    // per outermost decision; 12 such types took minutes).
    let n = 12;
    let mut src = String::new();
    for i in 0..n {
        let fields: Vec<String> = (0..n)
            .filter(|j| *j != i)
            .map(|j| format!("f{j}: K{j}?"))
            .collect();
        src.push_str(&format!("data K{i} = ({})\n", fields.join(", ")));
    }
    src.push_str("x: Shareable = K0.new(nil, nil, nil, nil, nil, nil, nil, nil, nil, nil, nil)\n");
    ok(&src);
    // Known to the declaration's own checks (an override's result).
    ok("data Point = (x: Int, y: Int)\nclass Base\n  def get -> Shareable = 1\nend\nclass Sub < Base\n  override def get -> Point = Point.new(1, 2)\nend");
}

#[test]
fn what_may_be_nil_or_false_is_decided_by_subtyping() {
    // A module `Nil` and `Bool` include holds them (tmp/repro/lean-falsy-module.qz).
    err(
        "def f(x: Shareable) -> Int\n  x && 1\nend",
        "returns Int but its body has type Nil | Bool | Int",
    );
    err(
        "def g(x: Shareable) -> Int\n  if x\n    1\n  else\n    x.foo\n  end\nend",
        "undefined method `foo` for Nil",
    );
    // A class does not.
    ok("class K\nend\ndef h(x: K) -> Int\n  x && 1\nend");
    // A type not decided yet may become `Bool` (an element pushed later).
    err(
        "xs = []\ni = 0\ntotal = 0\nwhile i < 2\n  if xs.size > 0\n    total = total + (xs[0] && 1)\n  end\n  xs = xs.push(false)\n  i += 1\nend",
        "cannot assign Array[Int | Bool] to `xs` of type Array[Int]",
    );
    // A field `&&=` or a multiple assignment sets in `initialize`
    // (tmp/repro/lean-opassign-init-field.qz).
    err(
        "class C\n  @x: Int?\n  def initialize\n    @x = 1\n    @x &&= nil\n    p(@x + 1)\n  end\nend",
        "undefined method `+` for Nil",
    );
    err(
        "class C\n  @x: Int?\n  @y: Int?\n  def initialize\n    @x = 1\n    @x, @y = nil, 2\n    p(@x + 1)\n  end\nend",
        "undefined method `+` for Nil",
    );
}

/// A block's declared result type (`do |x| -> T ... end`) is its result,
/// as a `def`'s return type is: the body and `next` are checked against
/// it, it binds the callee's result type, and the callee must take it.
#[test]
fn block_result_type() {
    ok("names: Array[String] = [1, 2].map { |x| -> String x.to_s }");
    ok("u: Array[Int | String] = [1, 2].map { |x| -> Int | String x > 1 ? x : \"one\" }");
    ok("[1].each { |x| -> Void x + 1 }");
    ok("def keep(&blk: (Int) -> Bool) -> Bool = blk.call(1)\nkeep { |x| -> Bool x > 0 }");
    // Declared `-> Int` where the callee expects `Void`: Void takes any.
    ok("def run(&blk: (Int) -> Void) -> Void = blk.call(1)\nrun { |x| -> Int x }");
    ok("def try_it(&blk: () -> Int) -> Int = blk.call\ntry_it { -> Nothing raise \"no\" }");
    ok("p([1, 2].map { |x| -> Int\n  next 0 if x == 2\n  x\n})");
    err(
        "a = [1, 2].map { |x| -> String\n  x\n}",
        "block returns Int but is declared `-> String`",
    );
    err(
        "a = [1, 2].map { |x| -> String\n  next 1 if x == 2\n  \"s\"\n}",
        "`next` has type Int but the block returns String",
    );
    // Without overloads to try, at the expression.
    err_at(
        "def one(&blk: (Int) -> String) -> String = blk.call(1)\none { |x| -> String\n  x\n}",
        "block returns Int but is declared `-> String`",
        3,
    );
    err(
        "[1].each { |x| -> Void next x }",
        "`next` gives a Int but the block's result is `Void`",
    );
    err(
        "def try_it(&blk: () -> Int) -> Int = blk.call\ntry_it { -> Nothing 1 }",
        "block returns Int but is declared `-> Nothing`",
    );
    err(
        "def keep(&blk: (Int) -> Bool) -> Bool = blk.call(1)\nkeep { |x| -> String \"s\" }",
        "the block is declared `-> String` but `keep` expects (Int) -> Bool",
    );
    // A task's declared result reaches the awaiting task.
    err(
        "class Box\n  @v: Int\n  def initialize(@v: Int); end\nend\nc = true\nt = Task.spawn { -> Int | Box\n  next Box.new(1) if c\n  1\n}\np t.await",
        "a task block returns the non-shareable type",
    );
    // The declared type, not the body's, is the block's result.
    err(
        "a: Array[Int] = [1, 2].map { |x| -> Int | String x }",
        "the block is declared `-> Int | String` but `map` expects (Int) -> Int",
    );
}

#[test]
fn a_case_arms_names_are_its_own() {
    // docs/01 §11: as a block's parameters; not seen after the `case`.
    err(
        "def h(v: Int) -> Int\n  case v\n  in Int => n then 1\n  end\n  n\nend",
        "undefined local variable or method `n`",
    );
    // Two arms may bind one name to different types; an outer local of
    // the name is shadowed, unchanged.
    ok("def g(v: Int | String) -> Int\n  x = \"outer\"\n  r = case v\n      in Int => x then x + 1\n      in String => x then x.size\n      end\n  r + x.size\nend");
}

#[test]
fn alternatives_bind_no_names_and_objects_have_no_rest() {
    // docs/01 §11 (tmp/repro/pattern-alt-binding*.qz).
    for src in [
        "# Hole on main (found in the pattern-binding review, 2026-10-31): a name bound in only some alternatives of `|` is typed as bound whichever matched; here `a` is still a String at run time (VM: QIR fact violated). Ruby refuses names in alternatives.\ndata P = (a: Int, b: Int)\ndef ob(p: P, a: Int | String) -> Int\n  return 0 unless a.is_a?(String)\n  if p in P(b: 7, a:) | P(b: 1)\n    return a + 1\n  end\n  -1\nend\np ob(P.new(5, 1), \"str\")\ndef oc(p: P, a: Int | String) -> Int\n  case p\n  in P(b: 7, a:) | P(b: 1) then a + 1\n  else -1\n  end\nend\np oc(P.new(5, 1), \"str\")\n",
        "# Same as pattern-alt-binding.qz in a case/in arm: the arm's own `a` is nil when the other alternative matched.\ndata P = (a: Int, b: Int)\ndef oc(p: P, a: Int | String) -> Int\n  case p\n  in P(b: 7, a:) | P(b: 1) then a + 1\n  else -1\n  end\nend\np oc(P.new(5, 1), \"str\")\n",
        "# A failed alternative's partial bindings are seen by a later alternative's pin (`^a` reads the 1 the failed one bound).\ndata P = (a: Int, b: Int)\ndef ob(p: P | Int) -> String\n  a = -1\n  r = p in P(a:, b: 7) | P[_, ^a]\n  \"#{r} #{a}\"\nend\nputs ob(P.new(1, 1))\nputs ob(P.new(5, -1))\ndef oc(p: P | Int) -> String\n  a = -1\n  r = case p\n      in P(a:, b: 7) | P[_, ^a] then \"arm #{a}\"\n      else \"else\"\n      end\n  \"#{r} #{a}\"\nend\nputs oc(P.new(1, 1))\nputs oc(P.new(5, -1))\n",
    ] {
        err(src, "is bound in an alternative pattern");
    }
    ok("def f(v: Array[Int]) -> Bool = v in [_, 7] | [_, 6]");
    // tmp/repro/pattern-object-rest.qz; a hash pattern keeps `**rest`.
    err("# Hole on main (2026-10-31): `**rest` in a class's hash pattern type-checks as a Hash but is never bound (object_hash_pattern stores no rest): nil at run time.\ndata P = (a: Int, b: Int)\ndef oh(p: P | Int) -> Int\n  if p in P(a: 1, **rest)\n    return rest.size\n  end\n  -1\nend\np oh(P.new(1, 2))\n", "in a class pattern: an object has no rest of keys");
    ok("def g(h: Hash[Symbol, Int]) -> Int\n  case h\n  in {a: 1, **rest} then rest.size\n  else 0\n  end\nend");
    // Nor a hash pattern on a `data` value.
    err(
        "data P = (a: Int, b: Int)\ndef g5(p: P) -> Int\n  case p\n  in {a: 1, **r} then r.size\n  else -1\n  end\nend",
        "on a `data` value: an object has no rest of keys",
    );
    // (Nor was a range's bound, `"a".."#{... (e in Int => z) ...}"`: a
    // bound is now a literal or a constant, #1418, so an interpolated one
    // is a parse error: quarz-cli's `a_range_pattern_needs_a_bound`.)
    // An expression in a pin is no part of the alternative.
    ok("def f(v: Int, w: Array[Int]) -> Bool\n  v in 0 | ^(case w\n             in [y] then y\n             else 1\n             end)\nend");
}

/// `y := e` and `y: T = e` declare in the innermost scope (docs/01 §10):
/// an outer `y` is hidden, not changed; one in the same scope is an error.
#[test]
fn local_declarations() {
    // The hidden variable and its type are unchanged after the block.
    ok("y = \"s\"\n[1].each { |x| y := x }\np y.size");
    ok("y = \"s\"\n[1].each { |x| y: Int? = x }\np y.size");
    // The value reads the outer one.
    ok("y = 1\n[1].each { |x| y := \"#{y}\" }\np y + 1");
    ok("def f(y: Int) -> String\n  [1].map { |x| y := y.to_s\n    y }[0]\nend");
    // The outer's narrowing is not affected by the inner's assignments.
    ok("def f(s: String?) -> Int\n  return 0 unless s\n  [1].each { |x| s: Int? = x\n    s = nil }\n  s.size\nend");
    ok("def f(s: String?) -> Int\n  return 0 unless s\n  [1].each { |x| s := x\n    s = 2 }\n  s.size\nend");
    // A case arm and a rescue clause are scopes.
    ok("z = 5\ncase 3\nin Int => n\n  z := \"arm\"\n  p z.size\nend\np z + 1");
    ok("z = 5\nbegin\n  p 1\nrescue => e\n  z := e.message\nend\np z + 1");
    // `y := e` types `y` as `e`; `nil` is Nil.
    err("y := nil\ny = 1", "cannot assign Int to `y` of type Nil");
    err("y := [1, \"a\"]\ny = y.push(:s)", "cannot assign");
    // The same scope: an error, wherever the first one came from.
    let again = "`y` is already declared in this scope; a local variable's type is fixed at its declaration";
    err("y = 1\ny := 2", again);
    err("y := 1\ny: Int = 2", again);
    err(
        "def f -> Void\n  y = 1\n  if true\n    y := 2\n  end\nend",
        again,
    );
    err("def f(y: Int) -> Void\n  y := 2\nend", again);
    err("[1].each { |y| y := 2 }", again);
    err("case 1\nin Int => y\n  y := 2\nend", again);
    err("begin\n  p 1\nrescue => y\n  y := 2\nend", again);
    // Out of scope after the arm.
    err(
        "case 1\nin Int\n  k := 2\nend\np k",
        "undefined local variable or method `k`",
    );
    // A closure keeps the variable it saw.
    ok("fs = []\n[1, 2].each { |j| m := j\n  fs = fs.push(-> { m }) }\np fs");
    // What is learned of a declared variable after its declaration is
    // its own: a late closure's read is not narrowed when it is assigned
    // later, also where the declaration is in an `if`'s body (the scope
    // is the enclosing one) or the late closure is made in a loop.
    for decl in ["y: Int? = 5", "y := maybe(5)"] {
        err(
            &format!("def maybe(n: Int) -> Int? = n > 100 ? nil : n\nif true\n  {decl}\n  f = -> {{ y + 1 }}\n  y = nil\n  p f.call\nend"),
            "undefined method `+` for Nil",
        );
        err(
            &format!("def maybe(n: Int) -> Int? = n > 100 ? nil : n\ng = -> {{ nil }}\ni = 0\nwhile i < 2\n  if true\n    {decl}\n  end\n  if y\n    g.call\n    p y + 1\n  end\n  g = -> {{ y = nil\n    nil }}\n  i += 1\nend"),
            "undefined method `+` for Nil",
        );
    }
    // ... and where the declaration is directly in a block, an arm or a
    // rescue clause, seen from the method's own scan.
    for (open, close) in [
        ("[1].each do |_|", "end"),
        ("case 1\nin Int", "end"),
        ("begin\n  raise \"x\"\nrescue", "end"),
    ] {
        err(
            &format!("{open}\n  y: Int? = 5\n  f = -> {{ y + 1 }}\n  y = nil\n  p f.call\n{close}"),
            "undefined method `+` for Nil",
        );
    }
    // An arm's guard is in its scope.
    err(
        "case 3\nin Int => n if (q := n; true)\n  p q\nend\np q",
        "undefined local variable or method `q`",
    );
}

#[test]
fn a_type_not_yet_known_cannot_cross_tasks() {
    // docs/03: what decides it later might not be Shareable.
    let c = "class Counter\n  var @n: Int = 0\nend\nk = Counter.new\n";
    for (src, msg) in [
        ("ch = Channel[Shareable].new(4)\na = []\nch.send(a)\na = a.push(k)", "the type is not yet known here, and it must be Shareable"),
        ("data Box[T] = (v: T)\nch = Channel[Shareable].new(4)\na = []\nch.send(Box.new(a))\na = a.push(k)", "the type is not yet known here, and it must be Shareable"),
        ("ch = Channel.new(4)\na = []\nch.send(a)\na = a.push(k)", "the type argument for `T` of `Channel` is not yet known here"),
        ("a = []\nt = Task.spawn { a }\na = a.push(k)\np t.await", "the type of `a` is not yet known here"),
        ("t = Task.spawn { a = []; a }\np t.await", "the type of a task block's result is not yet known here"),
    ] {
        err(&format!("{c}{src}"), msg);
    }
    // Annotated, it is checked as any type.
    ok("a: Array[Int] = []\nch = Channel[Shareable].new(4)\nch.send(a)\nch2 = Channel[Int].new(4)\nch2.send(1)");
    // Whatever was checked before (#2017): an overload tried and dropped
    // met an empty literal, and the type argument made next is not taken
    // for that literal's element, which a task block's result decides as
    // `Nothing`.
    let dropped = "class G\n  def self.go[A, B, C](&b: () -> Int) -> Int = 1\n  def self.go(&b: () -> String) -> String = \"s\"\nend\nG.go { x = [[]].size; \"s\" }\n";
    for before in ["", dropped] {
        err(
            &format!("data W[T] = (v: Array[T])\n{before}c = Task.blocking {{ W.new([]) }}\np c"),
            "the type of a task block's result is not yet known here",
        );
        err(
            &format!("class Cell[T]\n  var @v: T? = nil\nend\n{before}c = Task.blocking {{ Cell.new }}\np c"),
            "the type of a task block's result is not yet known here",
        );
        // (A literal's own element is still decided.)
        ok(&format!("{before}c = Task.blocking {{ [] }}\np c"));
    }
    // Nor for a literal's of another body, whose variables are another
    // table's.
    err(
        "class G\n  def self.mk[T] -> Array[T] = []\nend\ndef m -> Int\n  x1 = [].size\n  x2 = [].size\n  x3 = [].size\n  x4 = {}.size\n  x1 + x2 + x3 + x4\nend\np m\nt = Task.spawn { G.mk }\np t.await",
        "the type of a task block's result is not yet known here",
    );
}

/// `using` is in effect from its statement to the end of the statement
/// list it appears in (docs/01 §7): at a file's top level and in a class
/// body as in a method body, what is above it does not see it.
#[test]
fn using_is_positional() {
    let m = "module M\n  extension String\n    def shout -> String = upcase + \"!\"\n  end\nend\n";
    for above in [
        "puts \"a\".shout",
        "def early -> String = \"a\".shout",
        "X = \"a\".shout",
        "class Before\n  def f -> String = \"a\".shout\nend",
        "class Before\n  @g: String = \"a\".shout\nend",
    ] {
        err(
            &format!("{m}{above}\nusing M\n"),
            "undefined method `shout` for String",
        );
    }
    ok(&format!(
        "{m}using M\nputs \"a\".shout\ndef late -> String = \"a\".shout\nY = \"a\".shout\nclass After\n  @g: String = \"a\".shout\n  def f -> String = \"a\".shout\nend"
    ));
    err(
        &format!("{m}class C\n  def a -> String = \"a\".shout\n  using M\nend"),
        "undefined method `shout` for String",
    );
    ok(&format!(
        "{m}class C\n  using M\n  def b -> String = \"b\".shout\nend"
    ));
    err(
        &format!("{m}def f -> String\n  x = \"a\".shout\n  using M\n  x\nend"),
        "undefined method `shout` for String",
    );
    // A module's own extensions are in effect in its body, without `using`.
    ok("module M\n  extension String\n    def shout -> String = upcase + \"!\"\n    def twice -> String = shout + shout\n  end\n  X = \"k\".shout\n  def self.m -> String = \"m\".shout\nend\nputs M.m, M::X");
    err(
        &format!("{m}puts \"a\".shout"),
        "undefined method `shout` for String",
    );
    // In a class or module body, to its end: constants, field defaults
    // of nested classes, `static` statements.
    ok(&format!("{m}class C\n  using M\n  X = \"a\".shout\nend"));
    ok(&format!(
        "{m}module N\n  using M\n  class C\n    @g: String = \"a\".shout\n  end\nend"
    ));
    // An extension's method is written in the extension's module: its
    // `using`s, not the extended class's.
    ok(&format!(
        "{m}module N\n  using M\n  extension Int\n    def g -> String = \"g\".shout\n  end\nend"
    ));
    err(
        &format!("{m}class C\n  using M\nend\nmodule N\n  extension C\n    def g -> String = \"g\".shout\n  end\nend"),
        "undefined method `shout` for String",
    );
    // Lexical: `class M::D` written at the top level is not in M's body,
    // nor in N's: neither M's own extensions nor N's `using` reach it,
    // though M's names do.
    for d in [
        "class M::D\n  def f -> String = \"a\".shout\nend",
        "class M::D\n  @g: String = \"a\".shout\nend",
        "class M::D\n  X = \"a\".shout\nend",
        "module N\n  using M\nend\nclass N::Inner\n  def f -> String = \"a\".shout\nend",
    ] {
        err(&format!("{m}{d}"), "undefined method `shout` for String");
    }
    ok("module M\n  extension String\n    def shout -> String = upcase + \"!\"\n  end\n  K = 7\nend\nclass M::D\n  using M\n  def f -> String = \"a\".shout + K.to_s\nend");
}

/// #750: a body's value meets its declared type inside the body, where
/// the body's `using`s are active (the accepted shapes are the fixture
/// `using_in_a_body_converts_its_value`); a `using` whose scope ended
/// before the value, or none, converts nothing. An argument's body is
/// converted at the call (#763).
#[test]
fn a_bodys_value_is_converted_where_its_usings_are() {
    let d = "class V\n  def initialize; end\nend\nmodule Desc\n  extension V\n    include Comparable[V]\n    def <=>(other: V) -> Int = 0\n  end\nend\n";
    ok(&format!(
        "{d}def f(v: V) -> Comparable[V]\n  using Desc\n  v\nend"
    ));
    // A `static def`'s body, as any method's.
    ok(&format!(
        "{d}class C\n  static def self.gen(v: V) -> Comparable[V]\n    using Desc\n    v\n  end\nend"
    ));
    // A value that fits without the body's `using`s keeps its own type,
    // as on main: what the caller reads of it is not widened to the
    // expected type.
    for kept in [
        "y: Int | String = begin\n  using Desc\n  1\nend\nputs y + 1",
        "x: Object = begin\n  using Desc\n  V.new\nend\nputs x.is_a?(V)\nz: V = x",
        "def f(v: V, c: Bool) -> Object\n  r = if c\n    using Desc\n    v\n  else\n    v\n  end\n  q: V = r\n  q\nend",
        // Where the expected type is a hint: an inference variable of a
        // generic call, a block of `map` with no result type, overloads.
        "def id[T](x: T) -> T = x\nr: V = id(begin\n  using Desc\n  V.new\nend)",
        "r: Array[V] = [V.new].map do |v|\n  using Desc\n  v\nend",
        "def o(x: Comparable[V]) -> String = \"cmp\"\ndef o(x: V) -> String = \"v\"\nputs o(begin\n  using Desc\n  V.new\nend)",
        // A `using` at the file's top level or in a class body: the body
        // activates nothing, as on main.
        "using Desc\ndef f(v: V) -> Comparable[V]\n  v\nend",
        "class C\n  using Desc\n  def self.f(v: V) -> Comparable[V]\n    v\n  end\nend",
        // A lambda written in a body with a `using`: in the `using`'s
        // scope, nested in it (docs/01 §7), its value converts as on main.
        "def f(v: V) -> Comparable[V]\n  using Desc\n  g = ->() -> Comparable[V] do\n    v\n  end\n  g.call\nend",
        // An argument's conversion is the call's (#763's decision (a)):
        // `using` before the call, or a typed local outside it holding
        // the body's value.
        "def k(x: Comparable[V]) -> Bool = true\nusing Desc\nputs k(V.new)",
        "def k(x: Comparable[V]) -> Bool = true\nc: Comparable[V] = begin\n  using Desc\n  V.new\nend\nputs k(c)",
    ] {
        ok(&format!("{d}{kept}"));
    }
    for (body, why) in [
        // No `using`.
        (
            "def f(v: V) -> Comparable[V]\n  v\nend",
            "method `f` returns Comparable[V] but its body has type V",
        ),
        // A `using` in an inner body, which ended before the value.
        (
            "def f(v: V) -> Comparable[V]\n  begin\n    using Desc\n  end\n  v\nend",
            "method `f` returns Comparable[V] but its body has type V",
        ),
        (
            "def f(v: V, c: Bool) -> Comparable[V]\n  if c\n    using Desc\n    1\n  end\n  v\nend",
            "method `f` returns Comparable[V] but its body has type V",
        ),
        // A value the conformance does not cover.
        (
            "def f(v: V) -> Comparable[V]\n  using Desc\n  1\nend",
            "method `f` returns Comparable[V] but its body has type Int",
        ),
        (
            "f = ->(v: V) -> Comparable[V] do\n  v\nend",
            "lambda returns V but Comparable[V] was expected",
        ),
        // An argument is converted to its parameter's type at the call,
        // outside its body's `using` (#763's decision (a), docs/01 §7);
        // a typed local inside the body reads as its value's type there.
        (
            "def k(x: Comparable[V]) -> Bool = true\nputs k(begin\n  using Desc\n  V.new\nend)",
            "argument `x` of k(x: Comparable[V]) -> Bool expects Comparable[V] but found V",
        ),
        (
            "def k(x: Comparable[V]) -> Bool = true\nputs k(begin\n  using Desc\n  c: Comparable[V] = V.new\n  c\nend)",
            "argument `x` of k(x: Comparable[V]) -> Bool expects Comparable[V] but found V",
        ),
    ] {
        err(&format!("{d}{body}"), why);
    }
}

#[test]
fn a_literal_no_variable_holds_is_decided() {
    // An empty literal sent, or a join's empty branch, has no holder that
    // could decide it later (the user's refinement of docs/03's rule).
    ok("ch = Channel[Shareable].new(4)\nch.send([])\nch.send([[], 1])\nx: Shareable = {}\ny = true ? [1] : []\nch.send(y)\nt = Task.spawn { [] }\np t.await\nt2 = Task.spawn { if true then [1] else [] end }\np t2.await");
    // Only literals: an empty array a variable holds is still undecided
    // (it may be pushed to later), whatever it is joined with.
    ok("c = true\nx = []\ny = c ? [1] : x\nx = x.push(\"s\")");
    err(
        "c = true\nch = Channel[Shareable].new(4)\ny = if c then [] else [] end\nch.send(y)",
        "not yet known",
    );
    ok("c = true\nch = Channel[Shareable].new(4)\nch.send(c ? [] : [])\nz = c ? [[1]] : [[]]\nch.send(z)\nw: Shareable? = []");
    // A non-Shareable element is still refused.
    err(
        "class Counter\n  var @n: Int = 0\nend\nch = Channel[Shareable].new(4)\nch.send([Counter.new])",
        "array elements have type Counter but Shareable was expected",
    );
}

#[test]
fn an_overload_is_not_dropped_for_a_type_not_yet_known() {
    // `f(a)` would take the Shareable overload once `a` is known: rather
    // than silently taking the other one, an error asks to annotate.
    let defs = "def f(x: Shareable) -> Int\n  1\nend\ndef f(x: Object) -> Int\n  2\nend\n";
    err(
        &format!("{defs}a = []\np f(a)"),
        "which overload this call takes depends on a type not yet known here, which must be Shareable for f(x: Shareable) -> Int",
    );
    ok(&format!(
        "{defs}a: Array[Int] = []\np f(a)\np f([1])\np f(1)"
    ));
    // A block's result, too.
    err(
        "def m(x: Int, &blk: () -> Shareable) -> Int\n  1\nend\ndef m(x: Object, &blk: () -> Object) -> Int\n  2\nend\na = []\np m(1) { a }",
        "depends on a type not yet known here",
    );
    // Not when the candidate fails for another reason as well.
    ok("def h(x: Shareable, &blk: () -> Int) -> Int\n  1\nend\ndef h(x: Object, &blk: () -> String) -> Int\n  2\nend\na = []\np h(a) { \"s\" }");
    // An overload that does not fit for another reason is dropped as before.
    ok("def g(x: Int) -> Int\n  1\nend\ndef g(x: Object) -> Int\n  2\nend\na = []\np g(a)");
}

/// Chosen again as if the type were known, two overloads may tie, and
/// which of a tie is "chosen" is the first declared: compared with the
/// first choice's winner, the verdict followed the order of the
/// declarations (#2063). A tie that holds another method than the first
/// choice's is the annotation error, in every order (decided there).
#[test]
fn a_tie_as_if_known_is_the_annotation_error_in_every_order_2063() {
    let class = |defs: &[&str], new: &str, call: &str| {
        format!(
            "class G[T]\n  var @v: T? = nil\n  def initialize; end\n  def set(x: T) -> Void\n    @v = x\n  end\n{}\nend\ng = {new}\n{call}\ng.set(3)\n",
            defs.join("\n")
        )
    };
    let blocks = [
        "  def go(a: Array[T] | Shareable, &b: (Int) -> T) -> String = \"K\"",
        "  def go(a: Shareable, &b: (Int) -> Object) -> String = \"C\"",
    ];
    let plain = [
        "  def go(a: Array[T] | Shareable) -> String = \"K\"",
        "  def go(a: Shareable) -> String = \"C\"",
    ];
    let annotate = "which overload this call takes depends on a type not yet known here, which must be Shareable for go(a: Array[T] | Shareable";
    for (defs, call) in [(blocks, "p(g.go([1]) { |x| 2 })"), (plain, "p(g.go([1]))")] {
        for order in [[0, 1], [1, 0]] {
            let defs = [defs[order[0]], defs[order[1]]];
            // The receiver's argument not known: the first choice
            // refuses `K` for it, and as if known the two tie.
            err(&class(&defs, "G.new", call), annotate);
            // Known: the tie itself, as before.
            err(
                &class(&defs, "G[Int].new", call),
                "the call of `go` is ambiguous",
            );
        }
    }
    // A third overload, in its six places: one that fits less well
    // (`Object`) and one that does not fit (`Int`).
    for third in [
        "  def go(a: Object) -> String = \"O\"",
        "  def go(a: Int) -> String = \"I\"",
    ] {
        let defs = [plain[0], plain[1], third];
        for order in [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ] {
            let defs = [defs[order[0]], defs[order[1]], defs[order[2]]];
            err(&class(&defs, "G.new", "p(g.go([1]))"), annotate);
            err(
                &class(&defs, "G[Int].new", "p(g.go([1]))"),
                "the call of `go` is ambiguous",
            );
        }
    }
    // The choice is made again and gives the same winner alone: accepted
    // as before, in both orders (`K` is refused for the undecided `T`
    // first; as if known an `Int` still takes `at(a: Int)`).
    let apart = [
        "  def at(a: Int) -> String = \"S\"",
        "  def at(a: Array[T] | Shareable) -> String = \"K\"",
    ];
    for order in [[0, 1], [1, 0]] {
        let defs = [apart[order[0]], apart[order[1]]];
        ok(&class(&defs, "G.new", "p(g.at(1))"));
    }
    // A call whose first choice ties already is ambiguous as it is: no
    // annotation error beside it for the methods of that tie (with
    // `G[Int].new` it is ambiguous still).
    let tie = [
        "  def go(a: Array[Int] | String) -> String = \"S\"",
        "  def go(a: Array[Int] | Symbol) -> String = \"Y\"",
        "  def go(a: Array[T] | Shareable) -> String = \"K\"",
    ];
    for order in [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ] {
        let defs = [tie[order[0]], tie[order[1]], tie[order[2]]];
        let errors = diagnostics(&class(&defs, "G.new", "p(g.go([1]))"));
        assert_eq!(errors.len(), 1, "{order:?}: {errors:?}");
        assert!(
            errors[0].contains("the call of `go` is ambiguous"),
            "{errors:?}"
        );
    }
    // (Not covered by the decision, and order-dependent still: an
    // argument still being inferred takes the first declared that fits,
    // docs/01 §9 rule 4, #2198; a tie in the first choice, #2199.)
}

#[test]
fn clamp_gives_the_receiver_or_a_bound() {
    // `clamp` returns `min` or `max`, a `T`, which need not be `Self`.
    let include = "class B\n  def b -> String = \"B\"\nend\nclass A\n  include Comparable[B]\n  def <=>(other: B) -> Int = -1\n  def a -> String = \"A\"\nend\n";
    err(
        &format!("{include}r = A.new.clamp(B.new, B.new)\nputs r.a"),
        "undefined method `a`",
    );
    ok(&format!(
        "{include}r = A.new.clamp(B.new, B.new)\nputs r.class"
    ));
    let sub = "class P\n  @v: Int\n  include Comparable[P]\n  def initialize(@v: Int)\n  end\n  def <=>(other: P) -> Int = @v <=> other.v\n  def v -> Int = @v\nend\nclass Q < P\n  def name -> String = \"Q\"\nend\n";
    err(
        &format!("{sub}r = Q.new(5).clamp(P.new(0), P.new(3))\nputs r.name"),
        "undefined method `name`",
    );
    ok(&format!(
        "{sub}r = Q.new(5).clamp(P.new(0), P.new(3))\nputs r.v"
    ));
    // When `T` is the class itself, it is that class.
    ok("x: Int = 5.clamp(1, 3)\ny: Int = 5.clamp(1..3)\nz = \"b\".clamp(\"a\"..\"c\")");
    // `clamp(range:)` takes a range of a `U` the receiver compares with
    // and that compares with itself (`[U <: T & Comparable[U]]`, #1514),
    // as a `Range` needs: not a range of `B` on `Comparable[B]`.
    err(
        &format!("{include}r = A.new.clamp(B.new..B.new)"),
        "no overload of `clamp` on A matches",
    );
    // `U` is the range's own type: a `Float` takes a range of `Float`s, not
    // one of `Int` literals.
    ok("x: Float = 2.5.clamp(1.0..2.0)");
    err(
        "p 2.5.clamp(1..2)",
        "`U <: T`: `Int` is not a `Float` (write the bounds as `Float` literals: `1.0..2.0`)",
    );
    // (Only for a range of integer literals a parameter naming `U` took,
    // mixed ends included; not for other overload failures.)
    err(
        "p 2.5.clamp(1..2.0)",
        "(write the bounds as `Float` literals: `1.0..2.0`)",
    );
    let errors = diagnostics(
        "def sc[U <: Float](x: U) -> Int = 0
p sc(1)",
    );
    assert!(
        !errors.iter().any(|e| e.contains("`Float` literals")),
        "{errors:?}"
    );
    // (Only for literals: a range of `Int` values gets no such advice.)
    let errors = diagnostics("lo = 1\nhi = 2\np 2.5.clamp(lo..hi)");
    assert!(
        !errors.iter().any(|e| e.contains("`Float` literals")),
        "{errors:?}"
    );
    // A class's own `clamp(range:)` overrides it with the same generic
    // signature; a concrete one does not, and says so.
    let w = "class W\n  include Comparable[W]\n  def initialize; end\n  def <=>(o: W) -> Int = 0\n";
    ok(&format!(
        "{w}  override def clamp[U <: W & Comparable[U]](range: Range[U]) -> Self | U = self\nend"
    ));
    // (A plain `clamp(range: Range[W])` takes not every `Range[U]`: an
    // overload beside the generic one, #1624; calls typed `Comparable`
    // run the native one. With `override`, it replaces nothing.)
    ok(&format!(
        "{w}  def clamp(range: Range[W]) -> W = W.new\nend"
    ));
    err(
        &format!("{w}  override def clamp(range: Range[W]) -> W = W.new\nend"),
        "`override def clamp(range: Range[W])` replaces no inherited method: it would overload",
    );
}

/// #1514, #1502: a written type naming a type parameter meets the class's
/// bounds through the parameter's bounds, in every position, and a
/// written class object (`Type[Span[X]]`) meets them too.
#[test]
fn a_written_type_meets_the_bounds_through_its_parameters() {
    let span = "class Span[T <: Comparable[T]]\n  def initialize; end\n  def cmp(a: T, b: T) -> Int = a <=> b\n  def self.mk -> Self = new\nend\nmodule Cmp[T <: Comparable[T]]\nend\nclass NC\nend\n";
    let refused = "type argument U for `T` of `Span` must be Comparable[U]";
    for body in [
        // A parameter, a result, a block, a field, a local, a cast, an
        // alias's use, a written receiver, a type argument, a class
        // object.
        "def f[U](x: Span[U]) -> Int = 0",
        "def f[U](x: U) -> Span[U]? = nil",
        "def f[U](&: (Span[U]) -> Int) -> Int = 0",
        "class G[U]\n  @s: Span[U]?\n  def initialize; @s = nil; end\nend",
        "def f[U](x: U) -> Int\n  s: Span[U]? = nil\n  0\nend",
        "def f[U](o: Object) -> Int\n  q = o.as?(Span[U])\n  0\nend",
        "type SpanOf[U] = Span[U]\ndef f[U](x: SpanOf[U]) -> Int = 0",
        "def f[U](x: U) -> Int = Span[U].mk.cmp(x, x)",
        "def g[V](a: Array[V]) -> Int = 0\ndef f[U](x: U) -> Int = g(Array[Span[U]].new)",
        "def f[U](k: Type[Span[U]]) -> Int = 0",
        // The enclosing class's, an enum's, an extension's parameter.
        "class G[U]\n  def initialize; end\n  def h(x: Span[U]?) -> Int = 0\nend",
        "enum E[U]\n  variant A(s: Span[U])\nend",
        "extension Array[U]\n  def h(x: Span[U]?) -> Int = 0\nend",
        // Bounds that do not imply `Comparable[U]`: `Comparable` is
        // invariant, so neither `U <: Int` nor `U <: V <: Comparable[V]`.
        "def f[U <: Object](x: Span[U]?) -> Int = 0",
        "def f[U <: Int](x: Span[U]?) -> Int = 0",
        "def f[V <: Comparable[V], U <: V](x: Span[U]?) -> Int = 0",
    ] {
        err(&format!("{span}{body}"), refused);
    }
    err(
        &format!("{span}def f[U](x: Cmp[U]?) -> Int = 0"),
        "type argument U for `T` of `Cmp` must be Comparable[U]",
    );
    // #1502: a written class object at a concrete argument.
    err(
        &format!("{span}def f(k: Type[Span[NC]]) -> Int = 0"),
        "type argument NC for `T` of `Span` must be Comparable[NC]",
    );
    for body in [
        "def f[U <: Comparable[U]](x: Span[U]?) -> Int = 0",
        "class G[U <: Comparable[U]]\n  def initialize; end\n  def h(x: Span[U]?) -> Int = 0\nend",
        "enum E[U <: Comparable[U]]\n  variant A(s: Span[U])\nend",
        "extension Array[U <: Comparable[U]]\n  def h(x: Span[U]?) -> Int = 0\nend",
        "def f(k: Type[Span[Int]]) -> Int = 0",
        "def f[U <: Comparable[U]](x: U) -> Int = Span[U].mk.cmp(x, x)\np f(1)",
        // Through another parameter's bound.
        "def f[V <: Shareable, U <: V](x: Channel[U]?) -> Int = 0",
    ] {
        ok(&format!("{span}{body}"));
    }
    // The prelude's task and channel methods bound their parameters; a
    // task's non-shareable result keeps its own message.
    let mutable = "class Mut\n  var @n: Int = 0\nend\n";
    for body in [
        "t = Task.spawn { Mut.new }",
        "r = Task.scope do |s|\n  t = s.spawn { Mut.new }\n  1\nend",
    ] {
        let errors = diagnostics(&format!("{mutable}{body}"));
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert!(
            errors[0].contains("a task block returns the non-shareable type Mut"),
            "{errors:?}"
        );
    }
    ok("r = Task.scope do |s|\n  t = s.spawn { [1, 2] }\n  t.await\nend\nch = Channel[Int].new\nTask.spawn { ch.send(1) }\nChannel.select do |s|\n  s.receive(ch) { |v| p v }\nend");
    // A procedure passed with `&f` whose result is decided: the procedure
    // rule refuses it, once (not the bound again).
    let errors = diagnostics(&format!("{mutable}class MutBox[T]\n  @v: T?\n  def initialize; @v = nil; end\n  def self.mk -> MutBox[Mut] = MutBox[Mut].new\nend\nt = Task.spawn(&-> {{ MutBox.mk }})"));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].contains("returns the non-shareable type MutBox[Mut]"),
        "{errors:?}"
    );
    // A method type parameter's lower bound; a type alias where it is
    // declared (#1498), once; the advice for a parameter.
    err(
        &format!("{span}def f[U, V >: Span[U]](x: V) -> Int = 0"),
        "type argument U for `T` of `Span` must be Comparable[U] (bound it: `[U <: Comparable[U]]`)",
    );
    let errors = diagnostics(&format!("{span}type Bad = Span[NC]"));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].contains("type argument NC for `T` of `Span` must be Comparable[NC]"),
        "{errors:?}"
    );
    // (One naming its own parameters is checked at each use, where it is
    // expanded.)
    err(
        &format!("{span}type A[U] = Span[U]\nx: A[NC]? = nil"),
        "type argument NC for `T` of `Span` must be Comparable[NC]",
    );
    // An alias's own parameters' bounds, met at each use (#1530): a
    // local's annotation, a signature, a field, a body's local, through
    // another alias (reported at its use), a method's parameter by its
    // bound; once each.
    let s = "type S[U <: Int] = Array[U]\n";
    for (src, want) in [
        (
            "x: S[String] = [\"a\"]",
            "type argument String for `U` of `S` must be Int",
        ),
        (
            "def f(z: S[Symbol]) -> Int = 1",
            "type argument Symbol for `U` of `S` must be Int",
        ),
        (
            "class K\n  @f: S[Float] = [1.0]\nend",
            "type argument Float for `U` of `S` must be Int",
        ),
        (
            "def m\n  t: S[Symbol] = [:a]\nend",
            "type argument Symbol for `U` of `S` must be Int",
        ),
        (
            "type S2[V] = S[V]\nw: S2[String] = [\"b\"]",
            "type argument String for `U` of `S` must be Int",
        ),
        (
            "def g[T](z: S[T]) -> Int = 1",
            "type argument T for `U` of `S` must be Int (bound it: `[T <: Int]`)",
        ),
    ] {
        let errors = diagnostics(&format!("{s}{src}"));
        assert_eq!(errors.len(), 1, "{src}: {errors:?}");
        assert!(errors[0].contains(want), "{src}: {errors:?}");
    }
    ok(&format!(
        "{s}y: S[Int] = [1]\ndef h[T <: Int](z: S[T]) -> Int = 1\ntype S3[V <: Int] = S[V]\nv: S3[Int] = [2]\np y, v"
    ));
    err(
        "type L[U >: Int] = Array[U]",
        "only a method's type parameters take a lower bound `>:`",
    );
    // An alias that refers to itself (#1373, decided (a)): an error at its
    // declaration, once, directly, through another alias (each alias of the
    // cycle), through a generic alias's argument or its own parameter's
    // bound; no further error where it is used. An alias naming another
    // alias without a cycle is accepted.
    let cyc = "a type alias cannot refer to itself";
    for (src, want) in [
        (
            "type J = Int | Array[J]\nx: J = 1\np x\n",
            vec!["`J` is expanded inside its own definition;"],
        ),
        (
            "type A = Array[B]\ntype B = A | Int\n",
            vec![
                "`A` is expanded inside its own definition (through `B`)",
                "`B` is expanded inside its own definition (through `A`)",
            ],
        ),
        (
            "type G[T] = Array[T]\ntype R = G[R]\n",
            vec!["`R` is expanded inside its own definition;"],
        ),
        (
            "type S[U <: S[Int]] = Array[U]\n",
            vec!["`S` is expanded inside its own definition;"],
        ),
        (
            "type J = Array[J]\ndef f(x: J) -> Int = 1\nclass K\n  @a: J? = nil\nend\n",
            vec!["`J` is expanded inside its own definition;"],
        ),
    ] {
        let errors = diagnostics(src);
        assert_eq!(errors.len(), want.len(), "{src}: {errors:?}");
        for w in want {
            assert!(
                errors.iter().any(|e| e.contains(cyc) && e.contains(w)),
                "{src}: {errors:?}"
            );
        }
    }
    ok("type A = Int\ntype B = Array[A] | A\ntype C[T] = Array[T]\ntype D = C[A]\nx: D = [1]\ny: B = 2\np x, y\n");
    // A written construction reports once; an implicit `new` in an
    // extension's class method is checked at the extension's arguments.
    let errors = diagnostics(&format!(
        "{span}def f[U](x: U) -> Int\n  s = Span[U].new\n  0\nend"
    ));
    assert_eq!(errors.len(), 1, "{errors:?}");
    err(
        &format!("{span}extension Span[U]\n  def self.make3(x: U) -> Int = new.cmp(x, x)\nend"),
        refused,
    );
    // `Self` in a signature is bounded by the declaring class (a module:
    // the module), as in a body. (`out`: `Self` goes in a result only
    // covariantly, #1767.)
    let model = "class Changeset[out M <: Model]\n  def initialize; end\nend\n";
    for body in [
        "class Model\n  def initialize; end\n  def changes -> Changeset[Self] = Changeset[Self].new\nend\nclass Post < Model\nend\np Post.new.changes",
        "class Model\n  def initialize; end\n  def self.blank -> Changeset[Self] = Changeset[Self].new\nend",
        "class Model\n  def initialize; end\nend\nmodule Tracked\n  def track(c: Changeset[Model]) -> Int = 0\nend",
        "class Model\n  def initialize; end\nend\nextension Model\n  def changes2 -> Changeset[Self] = Changeset[Self].new\nend",
    ] {
        ok(&format!("{model}{body}"));
    }
    ok("data D(n: Int)\n  include Comparable[D]\n  def <=>(o: D) -> Int = n <=> o.n\n  def r -> Range[Self]? = nil\nend");
    // A class with a native `self.new` of its own has no subclass either
    // (#1620, #1631): `Self` in it is the class itself.
    ok("module Ord\n  extension Random\n    include Comparable[Random]\n    def <=>(o: Random) -> Int = 0\n    def r -> Range[Self]? = nil\n  end\nend");
    // (In a body too.)
    ok("module Ord\n  extension Random\n    include Comparable[Random]\n    def <=>(o: Random) -> Int = 0\n    def r -> Int\n      x: Range[Self]? = nil\n      0\n    end\n  end\nend");
    err(
        "class Sh[T <: Shareable]\nend\nextension Random\n  def s -> Sh[Self]? = nil\nend",
        "type argument Random for `T` of `Sh` must be Shareable",
    );
    // (`Self.new` on it is refused as before: it is not built with `new`.)
    err(
        "extension Random\n  def twin -> Self = Self.new(1)\nend",
        "`Random` is not built with `new`",
    );
    // A pin of it narrows the subject to it (`case_eq_narrowing`, #1612:
    // its `==` is decided now).
    ok("def f(x: Random | String, r: Random) -> Int\n  case x\n  in ^r then x.rand(3)\n  else 0\n  end\nend");
    // Never equal to another class no subclass can be (`may_equal`).
    warns(
        "def g(r: Random) -> Bool = r == \"s\"\n",
        "`==` compares `Random` with `String`: they are never equal",
    );
    // An enum's `Self` may be a variant, which `Comparable[E]` does not
    // make comparable to itself (`Comparable` is invariant, #1367). (In
    // its result, `Range`'s unmarked argument is refused first, #1767.)
    err(
        "enum E\n  variant A(n: Int)\n  include Comparable[E]\n  def <=>(o: E) -> Int = 0\n  def r -> Range[Self]? = nil\nend",
        "`Self` cannot be where the result takes values in",
    );
    // `Self` in a `data` type's body is the type itself, too.
    ok("data D(n: Int)\n  include Comparable[D]\n  def <=>(o: D) -> Int = n <=> o.n\n  def r -> Self\n    x: Range[Self]? = nil\n    self\n  end\nend\np D.new(1).r");
    // Round two (#1524): a signature, a field, an extension and an alias
    // are checked in the scope a body is: the extensions active where
    // they are written (a conformance a conditional extension or a
    // `using` brings), and `Self` an extension's target.
    let w = "data W[X](v: X)\nend\nextension W[T <: Comparable[T]]\n  include Comparable[W[T]]\n  def <=>(o: W[T]) -> Int = v <=> o.v\nend\n";
    ok(&format!(
        "{w}def g(r: Range[W[Int]]) -> Int = 0\np g(W.new(1)..W.new(2))"
    ));
    ok(&format!(
        "{w}def g2[U <: Comparable[U]](r: Range[W[U]]) -> Int = 0"
    ));
    ok(&format!("{w}class F\n  @r: Range[W[Int]]? = nil\nend"));
    ok("class Sc\n  def initialize(@v: Int); end\n  def v -> Int = @v\nend\nmodule ScS\n  extension Sc\n    include Comparable[Sc]\n    def <=>(o: Sc) -> Int = v <=> o.v\n  end\nend\nmodule UseS\n  using ScS\n  def self.r -> Range[Sc]? = nil\n  type RS = Range[Sc]\nend");
    ok(&format!(
        "{span}extension Array[U <: Comparable[U]]\n  def sp -> Int\n    x: Span[Self]? = nil\n    0\n  end\nend"
    ));
    // An alias's parts that name none of its own parameters.
    err(
        &format!("{span}type A[U] = [U, Span[NC]]"),
        "type argument NC for `T` of `Span` must be Comparable[NC]",
    );
    // The advice adds to an existing bound; an undecided argument is said
    // to be not yet known, with no `?N`.
    err(
        &format!("{span}def f[U <: Int](x: Span[U]?) -> Int = 0"),
        "(add the bound: `[U <: Int & Comparable[U]]`)",
    );
    let errors = diagnostics(&format!("{mutable}class MutBox[T]\n  @v: T?\n  def initialize; @v = nil; end\n  def self.mk -> MutBox[Mut] = MutBox[Mut].new\nend\nt = Task.spawn(&-> {{ MutBox.mk }})"));
    assert!(
        !errors
            .iter()
            .any(|e| e.contains('?') && e.contains("MutBox[?")),
        "{errors:?}"
    );
    // One report: an enum's parameter bounds (not again per variant), a
    // written construction.
    let errors = diagnostics(&format!(
        "{span}enum E[U, V <: Span[U]]\n  variant A(u: U)\n  variant B(v: V)\nend"
    ));
    assert_eq!(errors.len(), 1, "{errors:?}");
    let errors = diagnostics("def f[U](x: U) -> Int\n  c = Channel[U].new(1)\n  0\nend");
    assert_eq!(errors.len(), 1, "{errors:?}");
}

/// #1464: a generic enum's variant is made under the enum's bounds, the
/// variants sharing its parameters bounds included.
#[test]
fn a_variant_is_made_under_its_enums_bounds() {
    let bx = "enum Bx[T <: Comparable[T]]\n  variant Full(v: T)\n  variant Other(s: String)\n  variant Empty\n  def lt(a: T, b: T) -> Bool = a < b\nend\nclass NC\nend\n";
    let must = "for `T` of `Bx::";
    // Written, inferred from a field, a variant without fields written out.
    err(&format!("{bx}a = Bx::Other[NC].new(\"s\")"), must);
    err(&format!("{bx}c = Bx::Full.new(NC.new)"), must);
    err(&format!("{bx}e = Bx::Empty[NC].new"), must);
    // Within the bound: accepted, and the enum's method runs at it.
    ok(&format!("{bx}c = Bx::Full.new(1)\np c.lt(1, 2)\nd = Bx::Other[String].new(\"s\")\ne = Bx::Empty[Int].new"));
    // A pattern on a value of the enum is as before.
    ok(&format!("{bx}def f(b: Bx[Int]) -> Int\n  case b\n  in Bx::Full(v:) then v\n  in Bx::Other(s:) then s.size\n  in Bx::Empty then 0\n  end\nend"));
    // A Shareable bound, as std's `HTTP::Router`'s `Found[U <: Shareable]`.
    let sh =
        "class Mut\n  var @a: Int = 0\nend\nenum Sh[U <: Shareable]\n  variant Has(v: U)\nend\n";
    err(
        &format!("{sh}x = Sh::Has.new(Mut.new)"),
        "for `U` of `Sh::Has` must be Shareable",
    );
    ok(&format!("{sh}x = Sh::Has.new(1)"));
    // Costs, as for a class or a `data` type on main:
    // 1. A variant that does not hold a `Shareable`-bounded parameter
    //    writes its argument where nothing states it; the expected type
    //    states it (#1471), its enum's arguments taken for the variant,
    //    and checked there; an argument's parameter too (#1487).
    let lbl = "enum Sl[U <: Shareable]\n  variant Has(v: U)\n  variant Lbl(s: String)\nend\n";
    let unknown =
        "the type argument for `U` of `Sl::Lbl` is not yet known here, but it must be Shareable";
    err(&format!("{lbl}y = Sl::Lbl.new(\"s\")"), unknown);
    ok(&format!("{lbl}x: Sl[Int] = Sl::Lbl.new(\"s\")"));
    ok(&format!("{lbl}x: Sl[Int] = Sl::Lbl[Int].new(\"s\")"));
    let errors = diagnostics(&format!(
        "{lbl}class Mut\n  var @a: Int = 0\nend\nx: Sl[Mut] = Sl::Lbl.new(\"s\")"
    ));
    assert_eq!(errors.len(), 2, "{errors:?}");
    assert!(
        errors[0].contains("type argument Mut for `U` of `Sl` must be Shareable")
            && errors[1].contains("type argument Mut for `U` of `Sl::Lbl` must be Shareable"),
        "{errors:?}"
    );
    ok(&format!(
        "{lbl}def g(s: Sl[Int]) -> Int = 1\np g(Sl::Lbl.new(\"s\"))"
    ));
    // 2. A deconstructing pattern on a subject that does not give the
    //    arguments, `Object` not meeting the bound: one error naming it
    //    and the way out, no follow-on for the field's name.
    let errs = diagnostics(&format!(
        "{bx}def f(x: Object) -> Int\n  case x\n  in Bx::Full(v:) then 1\n  else 0\n  end\nend"
    ));
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert!(
        errs[0].contains("cannot deconstruct a value of type Object as Bx::Full")
            && errs[0].contains("would not meet `T`'s bound Comparable[T]")
            && errs[0].contains("(as `Bx[Int]`)"),
        "{errs:?}"
    );
    ok(&format!(
        "{bx}def f(x: Bx[Int]) -> Int\n  case x\n  in Bx::Full(v:) then v\n  else 0\n  end\nend"
    ));
    // 3. A type parameter whose bound does not imply the enum's.
    err(
        &format!("{bx}def a[U <: Int](u: U) -> Int\n  Bx::Full.new(u)\n  0\nend"),
        "must be Comparable[U]",
    );
}

#[test]
fn a_construction_takes_the_expected_types_arguments_for_its_bounds() {
    // #1471: a bounded class built where the expected type states its
    // arguments takes them before its bounds are checked, in every
    // position the expected type reaches; they are then checked there.
    let sh = "class NS\n  var @n: Int = 0\nend\n";
    let unknown = "is not yet known here, but it must be Shareable";
    for (decl, new, t) in [
        (
            "class Cl[U <: Shareable]\n  @s: String\n  def initialize(@s: String); end\nend\n",
            "Cl.new(\"s\")",
            "Cl",
        ),
        (
            "data Dt[U <: Shareable] = (s: String)\n",
            "Dt.new(\"s\")",
            "Dt",
        ),
    ] {
        for src in [
            format!("x: {t}[Int] = {new}"),
            format!("def f -> {t}[Int] = {new}"),
            format!("def f(b: Bool) -> {t}[Int]\n  return {new} if b\n  {new}\nend"),
            format!("a: Array[{t}[Int]] = [{new}]"),
            format!("h: Hash[String, {t}[Int]] = {{\"k\" => {new}}}"),
            format!("class Hold\n  @c: {t}[Int] = {new}\nend"),
            format!("def d(c: {t}[Int] = {new}) -> Int = 1"),
            format!("x: {t}[Int]? = {new}"),
            format!("x: {t}[Int] | String = {new}"),
        ] {
            ok(&format!("{decl}{src}"));
        }
        // Checked on them: a violation is the construction's error too.
        err(
            &format!("{sh}{decl}x: {t}[NS] = {new}"),
            &format!("type argument NS for `U` of `{t}` must be Shareable"),
        );
        // No single class member to take, or none: as before.
        err(&format!("{decl}x: {t}[Int] | {t}[String] = {new}"), unknown);
        err(&format!("{decl}x: Object = {new}"), unknown);
    }
    // The constructor's own arguments first; the expected type fills what
    // they leave, and a disagreement is the assignment's, as before.
    let two =
        "class Two[A <: Shareable, B <: Shareable]\n  @a: A\n  def initialize(@a: A); end\nend\n";
    ok(&format!("{two}x: Two[Int, String] = Two.new(1)"));
    err(
        &format!("{two}x: Two[String, String] = Two.new(1)"),
        "for `B` of `Two` is not yet known here",
    );
    // An annotation outside the bound, and the construction it decides:
    // both reported (two true errors).
    let span = "class Span[T <: Comparable[T]]\n  def initialize; end\nend\n";
    let errors = diagnostics(&format!("{span}x: Span[Nil] = Span.new"));
    assert_eq!(errors.len(), 2, "{errors:?}");
    // An argument: a bounded class's construction is checked in each
    // trial with the parameter's type (#1487, decided (a)), with one
    // candidate or among overloads; the overload whose type admits it is
    // chosen; its own arguments are typed once, before the trials (a
    // flow effect in them is seen once, after the call too).
    let cl = "class Cl[U <: Shareable]\n  @s: String\n  def initialize(@s: String); end\nend\n";
    ok(&format!(
        "{cl}def g(c: Cl[Int]) -> Int = 1\np g(Cl.new(\"s\"))"
    ));
    ok(&format!(
        "{cl}def g(c: Cl[Int]) -> Int = 1\ndef g(x: Int) -> Int = 2\np g(Cl.new(\"s\"))"
    ));
    ok(&format!("{cl}class Obj\n  var @n: Int = 0\nend\ndef g(c: Cl[Int]) -> Int = 1\ndef g(c: Obj) -> Int = 2\np g(Cl.new(\"s\"))"));
    ok(&format!("{cl}def g(c: Cl[Int]) -> Int = 1\ndef g(x: Int) -> Int = 2\np g(Cl.new(s = \"x\"))\nputs s"));
    // Its block, checked in each trial, is reported once, in the
    // overloads' list.
    let errors = diagnostics("class Cb[U <: Shareable]\n  @n: Int\n  def initialize(&b: () -> Int)\n    @n = b.call\n  end\nend\ndef g(c: Cb[Int]) -> Int = 1\ndef g(x: Int) -> Int = 2\np g(Cb.new { \"bad\" })");
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].contains("block returns String but Int was expected"),
        "{errors:?}"
    );
    // One bounded construction directly inside another is typed with no
    // expected type, as before: refused where only the outer trial's
    // type would decide it (#1627), the outer one decided.
    let w = "class W[V <: Shareable]\n  @c: Cl[Int]\n  def initialize(@c: Cl[Int]); end\nend\ndef g(w: W[Int]) -> Int = 1\n";
    let errors = diagnostics(&format!("{cl}{w}p g(W.new(Cl.new(\"s\")))"));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].contains("the type argument for `U` of `Cl` is not yet known here"),
        "{errors:?}"
    );
    ok(&format!("{cl}{w}p g(W.new(Cl[Int].new(\"s\")))"));
    // Nested in arguments, each level is checked once (a trial checks
    // only its `new` call): seven levels among three overloads.
    let mut e = "\"s\"".to_string();
    for _ in 0..7 {
        e = format!("g(Cl.new({e}.to_s))");
    }
    ok(&format!("{cl}def g(c: Cl[Int]) -> Int = 1\ndef g(x: String) -> Int = 2\ndef g(x: Float) -> Int = 3\np {e}"));
    // An unbounded class's construction in an argument: as before, alone
    // and among overloads (the built-in classes' `new`, and `Set`'s own
    // `self.new` written in Quarz).
    for (arg, param) in [
        ("Hash.new", "Hash[String, Int]"),
        ("Array.new(3) { |i| i }", "Array[Int]"),
        ("Set.new", "Set[Int]"),
        ("Set.new([1, 2])", "Set[Int]"),
    ] {
        ok(&format!("def g(x: {param}) -> Int = x.size\np g({arg})"));
        ok(&format!(
            "def g(x: {param}) -> Int = x.size\ndef g(x: Float) -> Int = 2\np g({arg})"
        ));
    }
    // `||=`/`&&=` and a lambda's result (#1627 step one, decided
    // 2026-12-14): the right side of `||=`/`&&=` is expected as the
    // target's declared type, as `=`'s is, not as its narrowed value; a
    // lambda's last expression as its result, declared or expected, as a
    // block's body is. A local, an immutable field in `initialize`, a
    // block's captured local narrowed to `Nil` in the block; a lambda
    // bound to a typed local and passed as an argument. (Each refused on
    // main; `&&=` on a value already narrowed to the class, and a
    // captured local the block widens, were accepted already.)
    let sp = "class Span[T <: Shareable]\n  @v: Int = 0\nend\n";
    for cell in [
        "n: Span[Int]? = nil\nn ||= Span.new",
        "n: Span[Int] | Int = 1\nn &&= Span.new",
        "class Hold\n  @s: Span[Int]?\n  def initialize\n    @s = nil\n    @s ||= Span.new\n  end\nend",
        "a: Span[Int]? = nil\n[1].each do |i|\n  a = nil\n  a ||= Span.new\nend",
        "m: () -> Span[Int] = -> { Span.new }",
        "def g2(f: () -> Span[Int]) -> Int = 1\np g2(-> { Span.new })",
        "m: (Int) -> (Span[Int] | Nil) = ->(i: Int) { i > 0 ? Span.new : nil }",
    ] {
        ok(&format!("{sp}{cell}"));
    }
    // Where the expected type does not decide it, as before: an untyped
    // local or lambda, two members of the class (`take_expected_arguments`
    // takes a single one), a result the lambda declares otherwise.
    for cell in [
        "n = nil\nn ||= Span.new",
        "f = -> { Span.new }",
        "u: Span[Int] | Span[String] | Nil = nil\nu ||= Span.new",
        "m: () -> (Span[Int] | Span[String]) = -> { Span.new }",
    ] {
        err(
            &format!("{sp}{cell}"),
            "the type argument for `T` of `Span` is not yet known here",
        );
    }
    // The expected type seeds no argument the value decides: an
    // unbounded class keeps its own (`Box[Int]`, not `Box[Object]`).
    let bx = "class Box[T]\n  @v: T\n  def initialize(@v: T); end\nend\n";
    err(
        &format!("{bx}b: Box[Object]? = nil\nb ||= Box.new(1)"),
        "cannot assign Box[Int] to `b` of type Box[Object]?",
    );
    err(
        &format!("{bx}m: () -> Box[Object] = -> {{ Box.new(1) }}"),
        "lambda returns Box[Int] but Box[Object] was expected",
    );
    // What a change to arguments must not do (#1488's review): an
    // unbounded construction typed after a later argument's assignment,
    // and `U >: T` methods widening from a construction.
    let bxs = "class Box[T]\n  @v: T\n  def initialize(@v: T); end\n  def v -> T = @v\nend\n";
    err(
        &format!("{bxs}def show(b: Box[String], n: String) -> String = b.v + n\nname: String? = nil\nputs show(Box.new(name), name = \"x\")"),
        "expects Box[String] but found Box[Nil]",
    );
    ok("class Node[T]\n  var @v: T? = nil\nend\nnodes: Array[Int | Node[String]] = [1, 2].unshift(Node.new)\np nodes.size\nh = {\"n\" => 0}.put(\"head\", Node.new)\np h.size");
    // An unbounded class is left to the use, as before: its own arguments
    // decide it (`Box[Int]`, not `Box[Object]`).
    let bx = "class Box[T]\n  @v: T\n  def initialize(@v: T); end\nend\n";
    err(
        &format!("{bx}x: Box[Object] = Box.new(1)"),
        "cannot assign Box[Int] to `x` of type Box[Object]",
    );
    err(
        &format!("{bx}def g(b: Box[Object]) -> Int = 1\np g(Box.new(1))"),
        "expects Box[Object] but found Box[Int]",
    );
    ok(&format!(
        "{bx}x: Box[Int]? = Box.new(1)\ny: Box[Int] | String = Box.new(1)"
    ));
}

#[test]
fn a_class_methods_bounded_result_follows_news_rule_1627() {
    // #1627 step two (decided 2026-12-16): a class method's result of a
    // bounded generic class takes the expected type's arguments by
    // `new`'s rule (`take_expected_arguments`): the one member of the
    // class, none from two or more (main took the first written) nor from
    // a supertype's instantiation; then refused as `new` is. As an
    // argument it is checked in each overload trial, as `C.new` is (#1487).
    let span =
        "class Span[T <: Comparable[T]]\n  @v: Int = 0\n  def self.mk2 -> Span[T] = new\nend\n";
    let unknown = "the type argument for `T` of `Span` is not yet known here, but it must be Comparable[T]: write it (as `Span[Int].mk2`)";
    for src in [
        format!("{span}n: Span[Int] | Span[String] | Nil = nil\nn = Span.mk2\n"),
        format!("{span}n: Span[String] | Span[Int] | Nil = nil\nn = Span.mk2\n"),
    ] {
        let errors = diagnostics(&src);
        assert!(
            errors.iter().any(|e| e.contains(unknown)),
            "{src}: {errors:?}"
        );
        assert_eq!(errors.len(), 1, "{src}: {errors:?}");
    }
    let sub = "class Base[T]\nend\nclass Sub[T <: Comparable[T]] < Base[T]\n  def self.mk -> Sub[T] = new\nend\nb: Base[Int] = Sub.mk\n";
    let errors = diagnostics(sub);
    assert!(
        errors.iter().any(|e| e
            .contains("the type argument for `T` of `Sub` is not yet known here")
            && e.contains("`Sub[Int].mk`")),
        "{errors:?}"
    );
    // Accepted: one member, an argument (an overload chosen by it), a
    // class method with arguments, one that does not return the class.
    for src in [
        format!("{span}n: Span[Int]? = nil\nn = Span.mk2\nx: Span[Int] = Span.mk2\n"),
        format!("{span}def g(s: Span[Int]) -> Int = 1\ng(Span.mk2)\n"),
        format!("{span}def g(s: Span[Int]) -> Int = 1\ndef g(s: Span[String]) -> Int = 2\ndef h(n: Int) -> Int = n\ng(Span[String].mk2)\nh(Span.count)\n").replace("  def self.mk2", "  def self.count -> Int = 3\n  def self.mk2"),
    ] {
        let errors = diagnostics(&src);
        assert!(errors.is_empty(), "{src}: {errors:?}");
    }
    // An overload chosen by the other argument, the class method checked
    // per trial at each one's parameter (main refuses it).
    let errors = diagnostics(&format!(
        "{span}def g(s: Span[Int], t: Int) -> String = \"int\"\ndef g(s: Span[String], t: String) -> String = \"string\"\ng(Span.mk2, \"a\")\ng(Span.mk2, 1)\n"
    ));
    assert!(errors.is_empty(), "{errors:?}");
    // A class method given a lambda is pre-typed, not checked per trial:
    // ten levels of `f(Span.bl(&-> ... ))` under a three-way overload
    // (#1886's review: 55 s before, its body checked in every trial of
    // every enclosing call).
    let errors = diagnostics(
        r##"class Span[T <: Comparable[T]]
  @v: Int = 0
  def self.mk2 -> Span[T] = new
  def self.opt -> Span[T]? = new
  def self.arr -> Array[Span[T]] = [new]
  def self.me -> Self = new
  def self.cnt -> Int = 3
  def self.bl(&: (T) -> Void) -> Span[T] = new
  def show -> String = "span"
end
def f(s: Span[Int]) -> Int = 1
def f(s: String) -> Int = 2
def f(s: Float) -> Int = 3
f(Span.bl(&-> (v9: Int) { f(Span.bl(&-> (v8: Int) { f(Span.bl(&-> (v7: Int) { f(Span.bl(&-> (v6: Int) { f(Span.bl(&-> (v5: Int) { f(Span.bl(&-> (v4: Int) { f(Span.bl(&-> (v3: Int) { f(Span.bl(&-> (v2: Int) { f(Span.bl(&-> (v1: Int) { f(Span.bl(&-> (v0: Int) { nil; nil })); nil })); nil })); nil })); nil })); nil })); nil })); nil })); nil })); nil }))
p 1
"##,
    );
    assert!(errors.is_empty(), "{errors:?}");
    // Also with the lambda inside an array literal argument (round two:
    // eight levels of `f(Span.arr([-> { ... }]))` ran past a minute).
    let errors = diagnostics(
        r##"class Span[T <: Comparable[T]]
  @v: Int = 0
  def self.mk2 -> Span[T] = new
  def self.of(x: Object) -> Span[T] = new
  def self.wrap(x: Int) -> Span[T] = new
  def self.arr(x: Array[() -> Int]) -> Span[T] = new
  def self.hs(x: Hash[Symbol, () -> Int]) -> Span[T] = new
  def self.s(x: String) -> Span[T] = new
  def self.kw(x: Array[() -> Int]) -> Span[T] = new
  def initialize(x: Object = nil)
  end
end
class Sq[T <: Comparable[T]]
  def initialize(g: () -> Int)
  end
end
def f(s: Span[Int]) -> Int = 1
def f(s: String) -> Int = 2
def f(s: Float) -> Int = 3
def k(g: () -> Int) -> Int = g.call
def kk(n: Int) -> Int = n
f(Span.arr([-> { f(Span.arr([-> { f(Span.arr([-> { f(Span.arr([-> { f(Span.arr([-> { f(Span.arr([-> { f(Span.arr([-> { f(Span.arr([-> { 1; 1 }])); 1 }])); 1 }])); 1 }])); 1 }])); 1 }])); 1 }])); 1 }]))
p 1
"##,
    );
    // (Pre-typed: refused as on main where only the trial's type would
    // decide `T`.)
    assert!(
        !errors.is_empty() && errors.iter().all(|e| e.contains("is not yet known here")),
        "{errors:?}"
    );
    // An unbounded class is unchanged: the first member, as on main.
    let errors = diagnostics("class Box[T]\n  def self.mk -> Box[T] = new\nend\nn: Box[Int] | Box[String] | Nil = nil\nn = Box.mk\n");
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn a_class_without_initialize_is_made_under_its_bounds() {
    // #1491: a class with no `initialize` checks its bounds where it is
    // made, as one with an `initialize` does: an undecided `Shareable`
    // argument is refused there, not handed to a task later.
    let sh2 = "class Sh2[U <: Shareable]\n  include Shareable\n  def id(u: U) -> U = u\nend\n";
    let unknown =
        "the type argument for `U` of `Sh2` is not yet known here, but it must be Shareable";
    err(&format!("{sh2}s = Sh2.new"), unknown);
    err(
        &format!("class Mut\n  var @a: Int = 0\nend\n{sh2}s = Sh2.new\np s.id(Mut.new)"),
        unknown,
    );
    ok(&format!("{sh2}s = Sh2[Int].new\np s.id(3)"));
    // Where the expected type states it, it is taken, as with an
    // `initialize` (#1471).
    for src in [
        "x: Sh2[Int] = Sh2.new\np x.id(3)",
        "def f -> Sh2[Int] = Sh2.new\np f.id(3)",
        "class Hold\n  @s: Sh2[Int] = Sh2.new\nend\np Hold.new",
        "a: Array[Sh2[Int]] = [Sh2.new]\np a.size",
    ] {
        ok(&format!("{sh2}{src}"));
    }
    // The same as with an `initialize`.
    err(
        "class Sh3[U <: Shareable]\n  include Shareable\n  def initialize; end\nend\ns = Sh3.new",
        "the type argument for `U` of `Sh3` is not yet known here",
    );
    // A bound other than `Shareable`, undecided: refused there too, as
    // with an `initialize` (#1439's (B)); written outside it: refused.
    let sp = "class Sp[T <: Comparable[T]]\n  def cmp(a: T, b: T) -> Int = 0\nend\n";
    err(
        &format!("{sp}s = Sp.new\np s.cmp(1, 2)"),
        "the type argument for `T` of `Sp` is not yet known here, but it must be Comparable[T]",
    );
    err(
        &format!("class NC\nend\n{sp}s = Sp[NC].new"),
        "type argument NC for `T` of `Sp` must be Comparable[NC]",
    );
}

#[test]
fn an_undecided_bounded_argument_is_refused_where_it_is_made() {
    // #1439 (decided 2026-12-05, (B)): an argument of a bounded parameter
    // still undecided where the value is made is an error there, for every
    // bound, as `Shareable` was: no check is left to a later use, which
    // ran `<=>` on nil or on a class without it.
    let span = "class Span[T <: Comparable[T]]\n  def initialize; end\n  def cmp(a: T, b: T) -> Int = a <=> b\nend\nclass NC\nend\n";
    let unknown = "the type argument for `T` of `Span` is not yet known here, but it must be Comparable[T]: write it (as `Span[Int].new`)";
    err(&format!("{span}s = Span.new\np s.cmp(nil, nil)"), unknown);
    err(&format!("{span}s = Span.new\np s.cmp(1, 2)"), unknown);
    // Written, or stated by the expected type (#1471): decided where made.
    ok(&format!(
        "{span}s = Span[Int].new\np s.cmp(1, 2)\nt: Span[Int] = Span.new\np t.cmp(1, 2)"
    ));
    // A variant, its bounds its enum's (#1465): the same rule.
    let bx = "enum Bx[T <: Comparable[T]]\n  variant Full(v: T)\n  variant Other(s: String)\n  def lt(a: T, b: T) -> Bool = a < b\nend\nclass NC\nend\n";
    err(
        &format!("{bx}x = Bx::Other.new(\"s\")\np x.lt(NC.new, NC.new)"),
        "the type argument for `T` of `Bx::Other` is not yet known here, but it must be Comparable[T]: write it (as `Bx::Other[Int].new`)",
    );
    ok(&format!(
        "{bx}x: Bx[Int] = Bx::Other.new(\"s\")\np x.lt(1, 2)\ny = Bx::Full.new(1)"
    ));
    // A class of several parameters: one error for the construction,
    // naming each undecided bounded parameter, a placeholder for each.
    let two = "class Two[A <: Comparable[A], B <: Shareable]\n  def initialize; end\nend\n";
    let errors = diagnostics(&format!("{two}t = Two.new"));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].contains("the type arguments for `A` and `B` of `Two` are not yet known here, but `A` must be Comparable[A] and `B` must be Shareable: write the type arguments (as `Two[Int, Int].new`)"),
        "{errors:?}"
    );
    let one = "class One[A, B <: Shareable]\n  def initialize; end\nend\n";
    err(
        &format!("{one}t = One.new"),
        "the type argument for `B` of `One` is not yet known here, but it must be Shareable: write the type arguments (as `One[Int, Int].new`)",
    );
    ok(&format!(
        "{two}t = Two[Int, String].new\n{one}u = One[Bool, Int].new"
    ));
}

#[test]
fn a_reference_on_a_bare_generic_class_is_typed_as_the_call_1871() {
    // #1871 (decided 2026-12-16, option 1): `.:` and `&:` on a generic
    // class written without arguments make fresh variables, as the call
    // does: the reference's type has no raw `T`, decided by its use.
    let g = "class G[T]\n  def initialize(var @v: Array[T] = [])\n  end\n  def self.mk -> Self = new\n  def self.of(x: T) -> G[T] = new([x])\n  def put(x: T) -> Void\n    @v = @v.push(x)\n  end\n  def first -> T = @v[0]\nend\n";
    // (An element of `[G]` is a class value, not the class written: a
    // class method naming `Self` is refused there, #1955; `G.:mk` below,
    // on the class written, is typed as the call.)
    err(
        &format!("{g}a = [G].map(&:mk)\na[0].put(\"s\")\nx: String = a[0].first"),
        "cannot call `mk` on a `Type[G]` value: its signature depends on `G`'s type arguments",
    );
    ok(&format!(
        "{g}f = G.:of\ng = f.call(\"s\")\nx: String = g.first"
    ));
    ok(&format!("{g}k = G.:mk\nm = k.call\nm.put(\"s\")"));
    // Decided by its first use, as `g = G.mk` is.
    err(
        &format!("{g}f = G.:of\nf.call(\"s\")\nf.call(1)"),
        "expected String but found Int",
    );
    // With arguments written, as before.
    err(
        &format!("{g}f = G[Int].:of\nf.call(\"s\")"),
        "expected Int but found String",
    );
}

#[test]
fn a_class_objects_instantiation_is_checked_at_every_site() {
    // #1535: one function checks a class-side method's instantiation on a
    // class object, called at every site that resolves one; a bare
    // generic class object stays bare where only `Object`'s or `Type`'s
    // instance methods answer, (b').
    let span = "class Span[T <: Comparable[T]]\n  def initialize; end\n  def cmp(a: T, b: T) -> Int = a <=> b\n  def self.mk -> Self = new\n  def self.of(a: T) -> Int = new.cmp(a, a)\n  def self.! -> Self = new\nend\nclass NC\nend\nc = ARGV.size == 0\n";
    let undecided =
        "the type argument for `T` of `Span` is not yet known here, but it must be Comparable[T]";
    // `Object`'s and `Type`'s own methods keep the class object bare: no
    // undecided argument leaves with it.
    ok(&format!("{span}Span.tap {{ |k| p 1 }}\np Span.then {{ 3 }}\np Span.dup == Span\np Span.instance_exec {{ 1 }}\np Task.dup.to_s\nk = Span\np k.dup"));
    // (`Span.dup` is a class value, not the class written: its `mk`,
    // naming `Self`, is refused, #1955.)
    err(
        &format!("{span}p [Span.dup].map(&:mk).size"),
        "cannot call `mk` on a `Type[Span]` value: its signature depends on `Span`'s type arguments",
    );
    // (A reference on the bare class object gets fresh variables as the
    // call does, #1871: its instantiation is checked at the reference, as
    // the call's is at the call, where `T`'s bound needs it decided.)
    err(
        &format!("{span}f = Span.dup.:of\np f.(NC.new)"),
        // (`Span.dup` is a class value: #1955's refusal comes first.)
        "cannot call `of` on a `Type[Span]` value",
    );
    err(
        &format!("{span}f = Span[NC].:of"),
        "type argument NC for `T` of `Span` must be Comparable[NC]",
    );
    err(
        &format!("{span}p Span.tap {{ |x| x }}.mk.cmp(NC.new, NC.new)"),
        "cannot call `mk` on a `Type[Span]` value",
    );
    // Through a nil, and through a union (#1516's `k&.mk`).
    err(
        &format!("{span}k = c ? Span : nil\np k&.mk"),
        "cannot call `mk` on a `Type[Span]` value",
    );
    err(
        &format!("{span}k = c ? Span : nil\np k&.of(NC.new)"),
        "cannot call `of` on a `Type[Span]` value",
    );
    // An operator's call (`!`, #1516's `!Span`); one whose signature names
    // no receiver variable is left alone.
    err(&format!("{span}x = !Span\np x"), undecided);
    ok("class Span[T <: Comparable[T]]\n  def initialize; end\n  def self.! -> Bool = false\nend\np(!Span)");
    // A name both a class method and `Object`'s answer: the receiver is
    // freshened, and the instance method's instantiation checked too.
    let both = "class Span[T <: Comparable[T]]\n  def initialize; end\n  def self.then(x: Int) -> Span[T] = new\nend\n";
    err(&format!("{both}k = Span.then {{ |s| s }}"), undecided);
    // A decided argument whose bound names an undecided one (#1535 (c)),
    // with no `?0` in the text.
    let errors = diagnostics("class Two[P, Q <: Comparable[P]]\n  def initialize; end\n  def self.q1(a: Q) -> Int = 1\nend\np Two.q1(1)");
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].contains("the type argument for `P` of `Two` is not yet known here, but `Q`'s bound Comparable[P] names it"),
        "{errors:?}"
    );
    // In a block checked once per type, a call on a class object finds its
    // method in the call's table by the member's class (each check
    // freshens the class object anew): `Task.spawn` there is checked as
    // anywhere (the fixture `threads/symbol_proc_shared.qz`).
    ok("def pick(i: Int) -> Array[Int] | Array[String]\n  i > 0 ? [1] : [\"a\"]\nend\n[0, 1].each do |i|\n  pick(i).each do |x|\n    t = Task.spawn do\n      1\n    end\n    p t.await\n  end\nend");
    // `!=` where a class-side `==` of an extension answers is `!(a == b)`:
    // the receiver is freshened for the `==` (not kept bare by (b'), which
    // would skip it), and the `==`'s instantiation is checked.
    let eq_ext = "extension Span[T]\n  def self.==(a: T) -> Bool = of(a) == 0\nend\n";
    err(
        &format!("{span}{eq_ext}p Span != NC.new"),
        "type argument NC for `T` of `Span` must be Comparable[NC]",
    );
    ok(&format!("{span}{eq_ext}p Span != 1\np Span == 1"));
    // Round one of #1559's review: an operator's call takes the one member
    // loop a call does (`check_receiver_members`): `!k` on a union of
    // class objects that all answer `!`, refused where an undecided
    // argument leaves.
    let ab = "class Base\n  def self.! -> Self = new\n  def initialize; end\nend\nclass A[T <: Comparable[T]] < Base\n  def cmp(a: T, b: T) -> Int = a <=> b\nend\nclass B < Base\nend\nc = ARGV.size == 0\n";
    err(
        &format!("{ab}k = c ? A : B\ns = !k\np s"),
        // (`k` is a class value and `!` gives `Self`: #1955's refusal.)
        "cannot call `!` on a `Type[A]` value",
    );
    // An extension's class-side `==` runs on a class object whatever the
    // receiver's static type (decided 2026-12-06, #1563): on a nilable one
    // too, so `!=` against NC is checked as `==` is, and `k == 1` runs it
    // with no "never equal" warning; on a union of two classes' objects,
    // one of whose `==` is an extension's, the run time cannot choose
    // (dispatch never reaches an extension's method): refused.
    err(
        &format!("{span}{eq_ext}k = c ? Span : nil\np k != NC.new"),
        "cannot call `==` on a `Type[Span]` value",
    );
    assert!(warnings(&format!(
        "{span}{eq_ext}k = c ? Span : nil\np k == 1\np k != 1"
    ))
    .is_empty());
    err(
        &format!(
            "{span}{eq_ext}class Bx[X]\n  def initialize; end\nend\nk = c ? Span : Bx\np k == 1"
        ),
        "cannot tell at run time which `==` to call",
    );
    // A call resolved to a function takes no class side: not judged, with
    // `self` a bare bounded generic class object.
    ok("class Span[T <: Comparable[T]]\n  WIDTH = format(\"%d\", 2)\nend\np Span::WIDTH");
    ok("Task.instance_exec { p 1 }");
    // (b') member by member: `Object`'s instance methods on a union or a
    // nilable of class objects keep them bare.
    ok(&format!("{span}k = c ? Span : nil\np k&.dup\n[Channel, Task].each {{ |x| x.tap {{ |y| p y }} }}\np((c ? Range : Array).then {{ |x| x.name }})"));
    // The requirement on an undecided receiver, as the call's: no `?N`; in
    // a block checked once per type, at the reference (not "no overload").
    let errors = diagnostics("xs = []\nf = xs.:max\nxs.push!(2)\np f.()");
    assert!(
        errors
            .iter()
            .any(|e| e.contains("`max` requires T to be Comparable[T], which is not known here")),
        "{errors:?}"
    );
    assert!(!errors.iter().any(|e| e.contains("?0")), "{errors:?}");
    // A conditional extension's requirement at a method reference, as at
    // a call and at `&:m` (#1524's F1, one function for the three): on an
    // instance and on the class.
    let boxed = "class Span[T <: Comparable[T]]\n  def initialize; end\n  def cmp(a: T, b: T) -> Int = a <=> b\nend\nclass Box[T]\n  def initialize; end\nend\nextension Box[T <: Comparable[T]]\n  def sp -> Span[T] = Span[T].new\n  def self.mk -> Span[T] = Span[T].new\nend\nclass NC\nend\n";
    err(
        &format!("{boxed}f = Box[NC].new.:sp\np f.().cmp(NC.new, NC.new)"),
        "`sp` requires T to be Comparable[NC] (found NC) (in `.:sp`)",
    );
    err(
        &format!("{boxed}g = Box[NC].:mk\np g.().cmp(NC.new, NC.new)"),
        "`mk` requires T to be Comparable[NC] (found NC) (in `.:mk`)",
    );
    err(
        &format!("{boxed}p Box[NC].new.sp"),
        "`sp` requires T to be Comparable[NC] (found NC)",
    );
    ok(&format!("{boxed}f = Box[Int].new.:sp\np f.().cmp(1, 2)"));
    err(
        &format!("{boxed}def pick(i: Int) -> Array[Box[NC]] | Array[Box[Int]]\n  i > 0 ? [Box[NC].new] : [Box[Int].new]\nend\n[0, 1].each {{ |i| pick(i).each {{ |q| f = q.:sp }} }}"),
        "`sp` requires T to be Comparable[NC] (found NC) (in `.:sp`)",
    );
    // A call the checker refused keeps its one error (the skip by
    // `note_refused`'s predicate).
    let errors = diagnostics(&format!("{span}p Span.nosuch"));
    assert_eq!(errors.len(), 1, "{errors:?}");
}

#[test]
fn what_leaves_a_class_methods_call_meets_the_class_bounds() {
    // #1470, with #1439's (B): a class method called on a class object
    // whose arguments are undecided; every type of its signature
    // instantiated at the receiver that mentions them is checked as the
    // call decided it, and the receiver's own instance with them.
    let bx = "enum Bx[T <: Comparable[T]]\n  variant Full(v: T)\n  variant Other(s: String)\n  def lt(a: T, b: T) -> Bool = a < b\n  def self.mk(x: T) -> Bx[T] = Full.new(x)\n  def self.empty -> Bx[T] = Other.new(\"e\")\n  def self.helper -> Int = 1\nend\nclass NC\nend\n";
    err(
        &format!("{bx}p Bx.mk(NC.new).lt(NC.new, NC.new)"),
        "type argument NC for `T` of `Bx` must be Comparable[NC]",
    );
    err(
        &format!("{bx}b = Bx.empty\np b.lt(NC.new, NC.new)"),
        "the type argument for `T` of `Bx` is not yet known here, but it must be Comparable[T]: write it (as `Bx[Int].empty`)",
    );
    err(
        &format!("{bx}k = Bx\np k.mk(NC.new)"),
        // (A class value: #1955's refusal comes first.)
        "cannot call `mk` on a `Type[Bx]` value",
    );
    ok(&format!("{bx}p Bx.mk(1).lt(1, 2)\np Bx[Int].empty\nc: Bx[Int] = Bx.empty\np c.lt(1, 2)\np Bx.helper"));
    let span = |extra: &str| {
        format!("class Span[T <: Comparable[T]]\n  def initialize; end\n  def cmp(a: T, b: T) -> Int = a <=> b\n{extra}end\nclass NC\nend\n")
    };
    // `Self` (H1), a type parameter bounded by the receiver's (`[U <: T]`).
    err(
        &format!(
            "{}p Span.mk.cmp(NC.new, NC.new)",
            span("  def self.mk -> Self = new\n")
        ),
        "the type argument for `T` of `Span` is not yet known here",
    );
    err(
        &format!(
            "{}p Span.g(NC.new)",
            span("  def self.g[U <: T](x: U) -> Int = new.cmp(x, x)\n")
        ),
        "type argument NC for `T` of `Span` must be Comparable[NC]",
    );
    // An inherited class method building the receiver's class (H2).
    err(
        "class Base[A]\n  def initialize; end\n  def self.mk -> Base[A] = new\n  def put(a: A) -> Int = 0\nend\nclass Span[T <: Comparable[T]] < Base[T]\n  override def put(a: T) -> Int = a <=> a\nend\nclass NC\nend\nb = Span.mk\np b.put(NC.new)",
        "the type argument for `T` of `Span` is not yet known here",
    );
    // A `Shareable` bound: a non-shareable argument reaching a task.
    err(
        "class Sz[T <: Shareable]\n  include Shareable\n  @v: T?\n  def initialize(@v: T?); end\n  def self.go(x: T) -> Int\n    s = Sz[T].new(x)\n    Task.spawn { s; 1 }.await\n  end\nend\nclass NC\n  @a: Array::Builder[Int] = Array::Builder[Int].new\nend\np Sz.go(NC.new)",
        "type argument NC for `T` of `Sz` must be Shareable",
    );
    // Methods using none of the class's parameters decide nothing.
    ok("Task.sleep(1.ms)\nt = Task.spawn { 1 }\np t.await\nTask.yield\np Task.blocking { 2 }\np Task.current.done?");
    // A `!` call (`k = k.at(x)`), and a call fallen through to a class
    // object from a block with another receiver: as written on it.
    err(
        &format!(
            "{}k = Span\nk.at!(NC.new)",
            span("  def self.at(x: T) -> Type[Span[T]] = self\n")
        ),
        // (`k` is a class value: #1955's refusal comes first.)
        "cannot call `at` on a `Type[Span]` value",
    );
    let errors = diagnostics(&format!(
        "{}p Span.instance_exec {{ 1.instance_exec {{ of(NC.new) }} }}",
        span("  def self.of(a: T) -> Int = new.cmp(a, a)\n")
    ));
    assert_eq!(errors.len(), 1, "{errors:?}");
    // (Inside a block with a receiver, #1955's refusal comes first,
    // decided 2026-12-19, option 1.)
    assert!(
        errors[0].contains("cannot call `of` on a `Type[Span]` value"),
        "{errors:?}"
    );
    // The receiver's decided arguments, though nothing of the class leaves
    // (`new` in the body at them): a parameter, a module's class method.
    err(
        &format!(
            "{}p Span.arr([NC.new])",
            span("  def self.arr(xs: Array[T]) -> Int = new.cmp(xs[0], xs[0])\n")
        ),
        "type argument NC for `T` of `Span` must be Comparable[NC]",
    );
    err(
        "class NC\nend\nmodule M[T <: Comparable[T]]\n  def self.lt(a: T, b: T) -> Bool = a < b\nend\np M.lt(NC.new, NC.new)",
        "type argument NC for `T` of `M` must be Comparable[NC]",
    );
    // An undecided one only where the call ties it: `keep` leaves `Q` free.
    ok("class Two[P, Q <: Comparable[Q]]\n  def initialize; end\n  def self.keep(a: P) -> Int = 1\nend\np Two.keep(1)");
    // `Object`'s and `Type`'s own methods on the class object build
    // nothing of the class: not this rule's.
    ok(&format!("{}Span.tap {{ |k| p 1 }}\np Span.then {{ 3 }}\np Span.dup == Span\np Span.instance_exec {{ 1 }}\np Channel.then {{ 1 }}\np Task.dup.to_s\nk = Span\np k.dup", span("")));
    // One error for a call: a variant receiver, and a class method called
    // inside `instance_exec`'s block (no `?0`).
    let errors = diagnostics(&format!("{bx}x = Bx::Full.empty"));
    assert_eq!(errors.len(), 1, "{errors:?}");
    let errors = diagnostics(&format!(
        "{}p Span.instance_exec {{ mk }}",
        span("  def self.mk -> Self = new\n")
    ));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(!errors[0].contains('?'), "{errors:?}");
    // The residue: a signature mentioning no receiver variable is not
    // checked even if the body builds the receiver's class; the value is
    // typed `Object`, and no test or cast gives it a `Span[X]` type.
    let sneaky = "class Sk[T <: Comparable[T]]\n  def initialize; end\n  def self.sneaky -> Object = new\nend\n";
    ok(&format!("{sneaky}o = Sk.sneaky\np o"));
    err(
        &format!("{sneaky}o = Sk.sneaky\np o.is_a?(Sk[Int])"),
        "cannot check at run time that a value of type Object is a Sk[Int]",
    );
    // A cost, as for a construction: decided only by a later use.
    err(
        &format!(
            "{}p Span.mk2.cmp(1, 2)",
            span("  def self.mk2 -> Span[T] = new\n")
        ),
        "write it (as `Span[Int].mk2`)",
    );
    // (A), decided 2026-12-05: an undecided receiver variable appearing
    // anywhere in the instantiated signature is refused, whatever later
    // use would decide it: a procedure, an array or an optional of one, an
    // argument given `[]` or `nil`.
    let undecided =
        "the type argument for `T` of `Span` is not yet known here, but it must be Comparable[T]";
    for (method, call) in [
        (
            "  def self.lt -> (T) -> Bool = ->(a: T) { a < a }\n",
            "f = Span.lt\np f.(NC.new)",
        ),
        (
            "  def self.lts -> Array[(T) -> Bool] = [->(a: T) { a < a }]\n",
            "f = Span.lts\np f[0].(NC.new)",
        ),
        (
            "  def self.ltq(xs: Array[T]) -> (T) -> Bool = ->(a: T) { a < a }\n",
            "f = Span.ltq([])\np f.(NC.new)",
        ),
        (
            "  def self.ltn(x: T?) -> (T) -> Bool = ->(a: T) { a < a }\n",
            "f = Span.ltn(nil)\np f.(NC.new)",
        ),
    ] {
        err(&format!("{}{call}", span(method)), undecided);
    }
    // Only the variable that appears: `P` decided, `Q` refused.
    err(
        "class NC\nend\nclass Two[P <: Comparable[P], Q <: Comparable[Q]]\n  def initialize; end\n  def self.half(a: P) -> (Q) -> Bool = ->(q: Q) { q < q }\nend\nf = Two.half(1)\np f.(NC.new)",
        "the type argument for `Q` of `Two` is not yet known here",
    );
    // A class object passed through a generic method keeps its undecided
    // argument (#1524's f10).
    err(
        &format!(
            "{}def mk[Z](t: Type[Z]) -> Type[Z] = t\nk = mk(Span)\np k.mk.cmp(NC.new, NC.new)",
            span("  def self.mk -> Self = new\n")
        ),
        "cannot call `mk` on a `Type[Span]` value",
    );
    // A call the checker refused already has its one error.
    let errors = diagnostics(&format!("{}p Span.nosuch", span("")));
    assert_eq!(errors.len(), 1, "{errors:?}");
}

#[test]
fn a_variant_is_its_enum_at_any_argument_its_fields_do_not_mention() {
    // #1459 (decided 2026-12-05, (a)): a variant against its enum compares
    // only the arguments of the parameters its fields mention
    // (`World::variant_as_enum`); the accepted cells run in the fixture
    // `variant_free_params_matrix.qz`. Here, what stays refused.
    let iv = "enum Iv[T]\n  variant Some(v: T)\n  variant None\nend\n";
    ok(&format!(
        "{iv}a: Iv[Int] = Iv::None\nn = Iv::None\ns: Iv[String] = n"
    ));
    // A variant holding the parameter, at another argument.
    err(
        &format!("{iv}s = Iv::Some.new(1)\nx: Iv[String] = s"),
        "cannot assign Iv::Some[Int] to `x` of type Iv[String]",
    );
    // The enum where the variant is expected (the reverse direction).
    err(
        &format!("{iv}def r(o: Iv::None[Int]) -> Int = 1\ndef s(o: Iv[Int]) -> Int = r(o)"),
        "expects Iv::None[Int] but found Iv[Int]",
    );
    // Only the enum itself: a type reached through it is as before.
    err(
        "module Has[T]\n  def holds(x: T) -> Bool = true\nend\nenum Op[T]\n  include Has[T]\n  variant Some(v: T)\n  variant None\nend\ndef q(h: Has[Int]) -> Bool = h.holds(1)\np q(Op::None)",
        "expects Has[Int] but found Op::None",
    );
    // A variable declared as the enum keeps its arguments when narrowed to
    // the free variant: `T` is `Int` for its methods.
    let opt = "enum Opt[T]\n  variant Some(v: T)\n  variant None\n  def or(d: T) -> T\n    case self\n    in Some(v:) then v\n    else d\n    end\n  end\nend\n";
    ok(&format!("{opt}o: Opt[Int] = Opt::None\np o.or(3)\nq: Opt[Int]? = Opt::None\np q.or(4)\nclass Hold\n  var @o: Opt[Int] = Opt::None\n  def go -> Int = @o.or(5)\nend"));
    // Shareable, the sound direction: a free variant held as an enum of a
    // non-shareable argument is not shareable; the bare value is.
    let mt = "class Mut\n  var @a: Int = 0\nend\n";
    err(
        &format!("{iv}{mt}def g(o: Iv[Mut]) -> Int = Task.spawn {{ o; 1 }}.await\np g(Iv::None)"),
        "`o` has the non-shareable type Iv[Mut]",
    );
    ok(&format!(
        "{iv}n = Iv::None\nt = Task.spawn {{ n; 1 }}\np t.await"
    ));
    // Only an enum none of whose parameters has a bound (decided
    // 2026-12-05, (A)): a bounded one is as on main, so a bare variant is
    // no value of `Bx[NC]` through a written `Bx[U]`, and no mix of a held
    // and a free argument escapes a bound relating them (#1500's reviews).
    let bx = "enum Bx[T <: Comparable[T]]\n  variant Full(v: T)\n  variant Empty\n  def lt(a: T, b: T) -> Bool = a < b\nend\nclass NC\nend\n";
    for src in [
        "def f[U](b: Bx[U], u: U) -> Bool = b.lt(u, u)\np f(Bx::Empty, NC.new)",
        "def f[U](u: U, b: Bx[U]) -> Bool = b.lt(u, u)\np f(NC.new, Bx::Empty)",
        "def f[U](u: U, b: Bx[U]) -> Bool = b.lt(u, u)\np f(1, Bx::Empty)",
        "x: Bx[Int] = Bx::Empty",
        "class H[U]\n  @b: Bx[U]\n  def initialize(@b: Bx[U]); end\nend\np H[NC].new(Bx::Empty)",
    ] {
        let errors = diagnostics(&format!("{bx}{src}"));
        assert!(!errors.is_empty(), "{src}");
    }
    let sx = "enum Sx[T <: Shareable]\n  variant Has(v: T)\n  variant Nope\n  def run(x: T) -> Int = Task.spawn { x; 1 }.await\nend\n";
    err(
        &format!("{sx}{mt}def f[U](s: Sx[U], u: U) -> Int = s.run(u)\np f(Sx::Nope, Mut.new)"),
        "expects T but found Mut",
    );
    // A bound relating a held parameter to a free one (`B <: A`).
    err(
        "enum E2[A, B <: A]\n  variant P(a: A)\n  variant R(b: B)\n  def up(d: A) -> A\n    case self\n    in R(b:) then b\n    else d\n    end\n  end\nend\ndef g[U](e: E2[U, Int], u: U) -> U = e.up(u)\nx = E2::R[Object, Int].new(1)\np g(x, \"s\").size",
        "undefined method `size` for Object",
    );
    err(
        "enum E[out A, B <: A]\n  variant X(a: A)\n  variant Q\n  def up(b: B) -> A = b\nend\nx: E::X[Int, Int] = E::X.new(1)\no: E[Object, String] = x",
        "cannot assign E::X[Int, Int] to `o` of type E[Object, String]",
    );
    // A decided free argument still decides the enum side's variable.
    ok("def errs[T, E](r: Result[T, E]) -> Array[E] = []\nr: Result[Int, String] = Result::Ok.new(1)\np errs(r).map { |s| s.size }");
    // A union with two members of the enum: the narrowing takes none.
    let opt2 = "enum Op2[T]\n  variant Some(v: T)\n  variant None\n  def or(d: T) -> T\n    case self\n    in Some(v:) then v\n    else d\n    end\n  end\nend\n";
    ok(&format!("{opt2}o: Op2[Int] | Op2[String] = Op2::None\np o"));
    // A variant of two parameters: only the one it mentions is compared.
    let res = "enum Res[T, E]\n  variant Ok(v: T)\n  variant Err(e: E)\nend\n";
    ok(&format!(
        "{res}e = Res::Err.new(\"x\")\nr: Res[Int, String] = e\nq: Res[Bool, String] = e"
    ));
    err(
        &format!("{res}e = Res::Err.new(\"x\")\nr: Res[Int, Int] = e"),
        "cannot assign",
    );
}

/// #1418 (decided 2026-12-04): a range's bound is typed without `nil`, so
/// no range is open at both ends. An open end is written by leaving the
/// bound out. A literal's bound and a range pattern's are checked; one
/// whose type is an inference variable is decided when the variable is.
#[test]
fn a_range_bound_is_typed_without_nil() {
    let refused = "a range's bound may be `nil` here";
    for (bounds, ok_) in [
        ("a: Int, b: Int", true),
        ("a: Int?, b: Int", false),
        ("a: Int, b: Int?", false),
        ("a: String?, b: String", false),
    ] {
        let src = format!("def f({bounds}) -> String = (a..b).to_s\n");
        if ok_ {
            ok(&src);
        } else {
            err(&src, refused);
        }
    }
    err("p((nil..nil).to_s)\n", "it is Nil");
    err("p((1..nil).to_s)\n", "it is Nil");
    err("p((nil...5).to_s)\n", "it is Nil");
    // The open forms.
    ok("p((1..).to_s, (..5).to_s, (1...).to_s, (...5).to_s)\n");
    // A type parameter: by its bounds (`T <: Comparable[T]` holds no `nil`,
    // as `Nil` is no `Comparable`).
    ok("def f[T <: Comparable[T]](a: T, b: T) -> Range[T] = a..b\n");
    // A bound whose type is not decided where the range is made is
    // refused by `check_range_bound` (a range compares its bounds), once;
    // decided `Int` before, accepted.
    err(
        "xs = []\nr = xs[0]..5\nxs = xs.push(nil)\np r\n",
        "not yet known",
    );
    ok("xs = []\nxs = xs.push(3)\np((xs[0]..5).to_s)\n");
    // Inside an overloaded call's argument: its own error, not "no
    // overload matches".
    err("n: Int? = nil\np 1, (n..n)\n", refused);
    // One error per range: not also an overload search's, an assignment's,
    // a return's or the bounds' `Comparable`.
    for src in [
        "def f(n: Int?) -> Array[Int] = [1, 2, 3][n..]\n",
        "def f(n: Int?) -> String = \"abc\"[n..1]\n",
        "def f(x: Int?) -> Range[Int] = x..x\n",
        "def f(x: Object) -> Int\n  r = x..\n  1\nend\n",
        "def f[T](x: T) -> Int\n  r = x..x\n  1\nend\n",
        "r: Range[Int] = nil..nil\n",
    ] {
        let errs = diagnostics(src);
        assert_eq!(errs.len(), 1, "{src:?}: {errs:?}");
        assert!(errs[0].contains(refused), "{src:?}: {errs:?}");
    }
    // Ways to handle `nil` first, as the error says. (A range of a type
    // parameter is made, not tested: a range test of one is refused,
    // #1601.)
    ok("def f[T <: Comparable[T]](a: T?, x: T) -> String\n  return \"\" if a.nil?\n  (a..).to_s\nend\n");
    ok("def f[T <: Comparable[T]](a: T?, x: T) -> String\n  if a\n    (a..x).to_s\n  else\n    \"\"\n  end\nend\n");
    ok("def f[T <: Comparable[T]](a: T?, x: T) -> String\n  case a\n  in nil then \"\"\n  else (a..x).to_s\n  end\nend\n");
    // A range pattern's bound (#1412: `in ..HI` with `HI = nil` matched
    // everything, and the arm's narrowing was wrong).
    let pattern = "a range pattern's bound may be `nil` here";
    err("def nn -> Int? = nil\nHI = nn()\ndef w(s: String | Int) -> Int\n  case s\n  in ..HI then s + 1\n  else 0\n  end\nend\n\n", pattern);
    ok("HI = 5\ndef w(s: Int) -> Int\n  case s\n  in ..HI then 1\n  else 0\n  end\nend\n");
    // #1414: `when r` with `r: Range[Int]?` on a `String` is never taken
    // once no `Range[Int]` is open at both ends, so the error is right; a
    // program that took it only through `nil..nil` is refused at the
    // literal.
    err("def w(s: String, r: Range[Int]?) -> Int\n  case s\n  when r then 1\n  else 0\n  end\nend\n", "never taken");
    err("def mk(o: Object) -> Range[Int]\n  if o.is_a?(Range[Int])\n    o\n  else\n    100..200\n  end\nend\ndef obj(r: Range[Int]?) -> Object = r\ndef w(s: String, r: Range[Int]?) -> Int\n  case s\n  when obj(r) then 1\n  else 0\n  end\nend\np w(\"x\", mk(nil..nil))\np w(\"x\", ..5)\n", refused);
    // A refused bound in a constant first reached from a check thrown away
    // (a block's first check, an overload trial, nested; the second
    // review's m2 family): refused, through #1430's `keep_lazy_body`.
    for src in [
        "def nn -> Int? = nil\nA = [1].map { |v| R }\nR = nn()..nn()\np R\np R === \"x\"\no: Object = R\np o.is_a?(Range[Int])\n",
        "A = [1].map { |v| R }\nR = nil..nil\np R\np R === \"x\"\n",
        "def nn -> Int? = nil\nA = [1].map { |v| K }\nK = case 5\n    in ..HI then 1\n    else 0\n    end\nHI = nn()\np K\n",
        "HI = nn()\ndef nn -> Int? = nil\nA = [1].map { |v| K }\nK = [3].map { |s| case s in ..HI then 1 else 0 end }\np K\n",
        "def ov(f: () -> Int) -> Int = 1\ndef ov(f: () -> String) -> Int = 2\nA = ov(-> { R.to_s })\nR = nil..nil\np R\n",
        "A = [1].map { |v| R }\nR = [nil..nil, 1..2]\np R\np R[0] === \"x\"\n",
        "def nn -> Int? = nil\nA = [1].map { |v| K }\nK = [1].map { |v| nn()..nn() }\np K\n",
        "def nn -> Int? = nil\nA = [1, \"a\"].map { |v| R.to_s + v.to_s }\nR = nn()..nn()\np R\np R === \"x\"\np A\n",
        "def nn -> Int? = nil\ndef ov(a: Int, &b: () -> Int) -> Int = 1\ndef ov(a: String, &b: () -> Int) -> Int = 2\nA = ov(\"s\") { R.to_s.size }\nR = nn()..nn()\np R\np R === \"x\"\np A\n",
    ] {
        let errs = diagnostics(src);
        assert!(
            errs.iter().any(|e| e.contains("bound may be `nil` here")),
            "{src:?}: {errs:?}"
        );
    }
    // #1441: a generic module type `Nil` includes through an extension
    // may be `nil` (a negative judgment, `World::may_be_of`, #1455's
    // decision (n)): a method's parameter, a class's parameter and the
    // module's `self` are refused. (A range pattern's bound of that type
    // cannot be written: it is a constant, and `M[Nil]` is not
    // shareable.)
    let m_nil = "module M[T]\n  include Comparable[M[T]]\nend\nextension Nil\n  include M[Nil]\n  def <=>(o: M[Nil]) -> Int = 0\nend\ndef mnil -> M[Nil] = nil\n";
    for (rest, text) in [
        (
            "def g1[T](a: M[T], b: M[T]) -> String = (a..b).inspect\n",
            refused,
        ),
        (
            "class Bx[T]\n  def mk(a: M[T], b: M[T]) -> Range[M[T]] = a..b\nend\n",
            refused,
        ),
    ] {
        err(&format!("{m_nil}{rest}"), text);
    }
    // (The module's `self`, in the module itself.)
    err(
        "module M[T]\n  include Comparable[M[T]]\n  def span -> String = span_of(self)\n  def span_of(s: M[T]) -> String = (s..s).inspect\nend\nextension Nil\n  include M[Nil]\n  def <=>(o: M[Nil]) -> Int = 0\nend\n",
        refused,
    );
    // A type parameter whose bounds admit `nil` only through an extension
    // (decided 2026-12-08): accepted, read by the bounds' declarations; the
    // run-time guard holds it (`fixtures/range_param_nil_through_extension`).
    // A bound that admits `nil` by its declarations is still refused.
    let nil_comparable =
        "extension Nil\n  include Comparable[Nil]\n  def <=>(o: Nil) -> Int = 0\nend\n";
    ok(&format!("{nil_comparable}def r[T <: Comparable[T]](a: T, b: T) -> Range[T] = a..b\np r(1, 3)\np r(nil, nil)\n"));
    ok(&format!("{nil_comparable}def r[T <: Comparable[T]](a: T, b: T) -> String\n  if a && b\n    (a..b).inspect\n  else\n    \"none\"\n  end\nend\n"));
    err(
        &format!(
            "{nil_comparable}def r[T <: Comparable[T]?](a: T, b: T) -> String = (a..b).inspect\n"
        ),
        refused,
    );
    // A type parameter bounded by another one follows it (`U <: T`): no
    // `nil` through `T <: Comparable[T]`, `nil` through `T <: Int?` and an
    // unbounded `T`, along a chain.
    let no_nil_error = |src: &str| {
        let errs = diagnostics(src);
        assert!(
            !errs.iter().any(|e| e.contains("bound may be `nil`")),
            "{src:?}: {errs:?}"
        );
    };
    no_nil_error("def h[T <: Comparable[T], U <: T](a: U, b: U) -> Int\n  r = a..b\n  1\nend\n");
    no_nil_error(
        "def h[T <: Comparable[T], U <: T, V <: U](a: V, b: V) -> Int\n  r = a..b\n  1\nend\n",
    );
    err(
        "def h[T <: Int?, U <: T](a: U, b: U) -> String = (a..b).to_s\n",
        "(it is U, whose bounds admit `nil`: ",
    );
    err(
        "def h[T, U <: T](a: U, b: U) -> String = (a..b).to_s\n",
        "(it is U, whose bounds admit `nil`: ",
    );
    // v19: a refused all-`nil` range leaves its element to a later use, so
    // a later assignment adds no error of its own.
    let errs = diagnostics("def v(x: Nil) -> Int\n  r = x..x\n  r = x..5\n  1\nend\n");
    assert_eq!(errs.len(), 2, "{errs:?}");
    assert!(
        errs.iter().all(|e| e.contains("bound may be `nil`")),
        "{errs:?}"
    );
    // A low bound whose type the high bound's check decides (#1442): both
    // are checked before either is asked; the mirror, as before; bounds
    // undecided at the range stay "not yet known".
    err(
        "xs = []\nr = xs.first?..(xs.push(3)[0])\np r\n",
        "it is Int?",
    );
    err(
        "xs = []\nr = (xs.push(3)[0])..xs.first?\np r\n",
        "it is Int?",
    );
    err("xs = []\nr = xs[0]..(xs.push(nil); 3)\np r\n", "it is Nil");
    err(
        "x = []\nr = x[0]..x[1]\nx.push(1)\np r\n",
        "the type of the range's bounds is not yet known here",
    );
    ok("a = 1\nb = 2\np a..b\n");
}

#[test]
fn a_range_compares_its_bounds() {
    // #559: `Range[T <: Comparable[T]]`, checked where a range is made
    // (`a..b`) and where a range pattern compares (`in a..b`), as a written
    // `Range[T]` is.
    let g = "class G[T]\n  @v: T\n  def initialize(@v: T); end\n  def v -> T = @v\nend\nextension G[T <: Int]\n  include Comparable[G[T]]\n  def <=>(other: G[T]) -> Int = @v <=> other.v\nend\n";
    let must = "for `T` of `Range` must be Comparable";
    // Values not known to be comparable: refused at the literal and at a
    // range pattern.
    err(&format!("{g}r = G.new(\"a\")..G.new(\"c\")\n"), must);
    err(
        "class P\n  def initialize; end\nend\nr = P.new..P.new\n",
        must,
    );
    err(
        "data P = (x: Int)\nLO = P.new(1)\nHI = P.new(3)\ndef f(x: P) -> Bool\n  case x\n  in LO..HI then true\n  else false\n  end\nend\n",
        must,
    );
    // Comparable ones: accepted. (Made, not tested: a `G[Int]` range is
    // refused a range test, a `G[String]` passing its class test, #1601.)
    ok(&format!("{g}r = G.new(1)..G.new(3)\np r.to_s\n"));
    err(
        &format!("{g}r = G.new(1)..G.new(3)\np r.include?(G.new(2))\n"),
        "a range of G[Int] cannot be tested: a value of its class need not be of type G[Int]",
    );
    ok("p (\"a\"..\"c\").include?(\"b\")\n");
    // A missing bound is no value to compare: endless, beginless, a
    // nil-able bound.
    ok("p (1..).include?(5), (..3).include?(5), (1...).to_s\n");
    // (A bound that may be `nil` is refused, #1418:
    // `a_range_bound_is_typed_without_nil`.)
    // Built-in numbers compare with each other.
    ok("p (1..Float::INFINITY).include?(2.5)\n");
    // A type parameter: refused without the bound, accepted with it.
    // (An unbounded `T` may also be `nil`, #1418: one error, which says
    // to bound it as `Comparable`.)
    err(
        "def f[T](a: T, b: T) -> Range[T] = a..b\n",
        "a range's must be `Comparable`, as `T <: Comparable[T]`",
    );
    ok("def f[T <: Comparable[T]](a: T, b: T) -> Range[T] = a..b\n");
    // Bounds of a type not yet inferred: refused, it could become anything.
    err(
        "a = []\nr = a.first..a.last\n",
        "the type of the range's bounds is not yet known here",
    );
}

/// #1601 (decided (a), G1, 2026-12-14): a range test whose range is typed
/// with a member `Range[E]` (a type parameter's by its bounds), `E` not
/// exact (`World::compares_exactly`) or a type parameter, is refused at
/// compile time, whatever the subject; anything untyped is the run time's
/// (fixtures/range_tests_rows_1601.qz).
///
/// Axes: E (`Int`, a class without type arguments: exact; `Box[Ver]`:
/// type arguments; a module promising `Shareable`; a module a conditional
/// extension brings; `Array[Box[Ver]]`; a type parameter; `Object` by
/// narrowing); the range's static type (`Range[E]`, `Range[E]?`, a union
/// with `Int`, a union of two ranges, a type parameter bounded by
/// `Range[E]`, `Object`, `Enumerable[E]`, an `Array[Object]`'s element);
/// the form (`===`, `include?`, `member?`, `cover?`, `&.`, `when`, a pin,
/// `in lo..hi`, implicit self, a method reference). Round one's and two's
/// holes of #1831 that a typed range reaches are cells here.
#[test]
fn range_test_refusal_matrix_1601() {
    let p = "class Ver\n  include Comparable[Ver]\n  @n: Int\n  def initialize(@n: Int); end\n  def n -> Int = @n\n  def <=>(other: Ver) -> Int = @n <=> other.n\nend\n\
class Box[T <: Comparable[T]]\n  include Comparable[Box[T]]\n  @v: T\n  def initialize(@v: T); end\n  def v -> T = @v\n  def <=>(other: Box[T]) -> Int = @v <=> other.v\nend\n\
module ShM\n  include Comparable[ShM]\n  include Shareable\n  def <=>(other: ShM) -> Int = 0\nend\n\
data Sh = (r: Int)\nextension Sh\n  include ShM\nend\ndef sh(n: Int) -> ShM = Sh.new(n)\n\
module CmM\n  include Comparable[CmM]\n  def <=>(other: CmM) -> Int = 0\nend\n\
class Cg[T]\n  def initialize; end\nend\nextension Cg[T <: Int]\n  include CmM\nend\ndef cm -> CmM = Cg[Int].new\n\
def bx(n: Int) -> Box[Ver] = Box.new(Ver.new(n))\n";
    let args =
        "a value of its class need not be of type Box[Ver] (the run time tests the class, not its type arguments)";
    let refused = |src: &str, needle: &str| err(&format!("{p}{src}"), needle);
    let accepted = |src: &str| ok(&format!("{p}{src}"));
    // E = Box[Ver], typed `Range[Box[Ver]]`: every form.
    for form in [
        "r === x",
        "r.include?(x)",
        "r.member?(x)",
        "r.cover?(bx(2))",
        "case x\n  when r then true\n  else false\n  end",
        "case x\n  in ^r then true\n  else false\n  end",
    ] {
        refused(
            &format!("def f(r: Range[Box[Ver]], x: Object) -> Bool\n  {form}\nend\n"),
            &format!("a range of Box[Ver] cannot be tested: {args}; compare with its bounds (`lo <= x && x <= hi`)"),
        );
    }
    // The range's static type: nil-able (`&.`), a union, a type parameter's
    // bound; a literal.
    refused(
        "def f(r: Range[Box[Ver]]?, x: Box[Ver]) -> Bool? = r&.include?(x)\n",
        args,
    );
    refused(
        "def f(r: Range[Box[Ver]] | Int, x: Object) -> Bool = r === x\n",
        args,
    );
    refused(
        "def f(r: Range[Int] | Range[Box[Ver]], x: Object) -> Bool = r === x\n",
        args,
    );
    refused(
        "def f[R <: Range[Box[Ver]]](r: R, x: Object) -> Bool = r === x\n",
        args,
    );
    refused("p((bx(1)..bx(3)) === 2)\n", args);
    // A method reference to a range test, judged as its call is (the
    // review of #1836): `.:` and a block made of one.
    for r in ["r.:cover?", "r.:include?", "r.:member?", "r.:==="] {
        refused(
            &format!("def f(r: Range[Box[Ver]]) -> (Box[Ver]) -> Bool = {r}\n"),
            args,
        );
    }
    refused(
        "def f(r: Range[Box[Ver]], xs: Array[Box[Ver]]) -> Bool = xs.all?(&r.:include?)\n",
        args,
    );
    // Other inexact E: a module promising `Shareable`, one a conditional
    // extension brings, an array of a generic class.
    refused(
        "x: Object = 1\np((sh(1)..sh(3)) === x)\n",
        "a range of ShM cannot be tested: whether a value of type Object is Shareable depends on what it holds",
    );
    refused(
        "x: Object = 1\np((cm..cm) === x)\n",
        "a range of CmM cannot be tested:",
    );
    refused(
        "x: Object = 1\np(([bx(1)]..[bx(3)]) === x)\n",
        "a range of Array[Box[Ver]] cannot be tested",
    );
    // A range pattern (its bounds are constants: `ShM` is `Shareable`).
    refused(
        "LO = sh(1)\nHI = sh(3)\ndef f(x: Object) -> Bool\n  case x\n  in LO..HI then true\n  else false\n  end\nend\n",
        "a range of ShM cannot be tested",
    );
    // A type parameter (G1): in a generic method, and in an extension of
    // `Range` by implicit self (#1831's round two, 1).
    let param =
        "a range of T cannot be tested: T is a type parameter, which a run-time test does not see";
    refused(
        "def f[T <: Comparable[T]](r: Range[T], x: T) -> Bool = r.include?(x)\n",
        param,
    );
    refused(
        "extension Range[T]\n  def has3(x: T) -> Bool = cover?(x)\nend\n",
        param,
    );
    // An extension method's result in a `when` (#1831's round one, H2).
    refused(
        "extension Box[T]\n  def pick(q: Int) -> Range[Box[Ver]] = bx(1)..bx(q)\nend\ndef f(b: Box[Ver], x: Object) -> Bool\n  case x\n  when b.pick(3) then true\n  else false\n  end\nend\n",
        args,
    );
    // A block checked once per type: refused under the check where `r` is
    // a `Range[Box[Ver]]` (#1831's round two, 2).
    refused(
        "class A\n  def initialize; end\n  def go(&blk: (Range[Box[Ver]]) -> Bool) -> Bool = blk.call(bx(1)..bx(3))\nend\nclass B\n  def initialize; end\n  def go(&blk: (Object) -> Bool) -> Bool = blk.call(1)\nend\ndef f(u: A | B, x: Object) -> Bool\n  u.go do |r|\n    case x\n    when r then true\n    else false\n    end\n  end\nend\n",
        args,
    );
    // Exact E: accepted in every form.
    accepted("def f(r: Range[Ver], x: Object) -> Bool\n  case x\n  when r then r === x\n  else r.include?(x) || r.member?(x)\n  end\nend\n");
    accepted("def f(x: Object) -> Bool\n  case x\n  in 1..5 then (1..5) === x\n  else (\"a\"..\"c\").include?(x)\n  end\nend\n");
    accepted("def f(r: Range[Int], x: Int) -> Bool = r.cover?(x)\n");
    // Untyped ranges: not judged (the run time decides).
    accepted("def f(o: Object, x: Object) -> Bool = o === x\n");
    accepted(
        "def f(e: Enumerable[Box[Ver]], x: Box[Ver]) -> Bool = e.include?(x) || e.member?(x)\n",
    );
    accepted("def f(a: Array[Object], x: Object) -> Bool = a[0] === x\n");
    accepted("def f(o: Object, x: Object) -> Bool\n  case o\n  in Range => r then r.cover?(x)\n  else false\n  end\nend\n");
    accepted("def f(e: Enumerable[Box[Ver]]) -> (Box[Ver]) -> Bool = e.:include?\n");
    // A program's own extension method of one of the names: an ordinary
    // call.
    accepted("extension Range[T <: Comparable[T]]\n  def member?(v: Object) -> Bool = false\nend\ndef f(r: Range[Box[Ver]], x: Object) -> Bool = r.member?(x)\n");
    accepted("extension Range[T <: Comparable[T]]\n  def member?(v: Object) -> Bool = false\nend\ndef f(r: Range[Box[Ver]] | Array[Int], x: Int) -> Bool = r.member?(x)\n");
    // Making a range of an inexact E is not testing it.
    accepted("def f(a: Box[Ver], b: Box[Ver]) -> Range[Box[Ver]] = a..b\n");
    // (Pinned, the plan's §4: the two programs that would make a class
    // comparable a second way, which the rows' argument rests on, are
    // refused.)
    err(
        &format!("{p}class GB[T] < Ver\n  include Comparable[GB[T]]\n  def <=>(o: GB[T]) -> Int = 0\nend\n"),
        "a module is included with one set of type arguments",
    );
    err(
        &format!("{p}class GB[T] < Ver\n  def <=>(o: GB[T]) -> Int = 0\nend\n"),
        "for some type arguments",
    );
}

/// #1839 (decided 2026-12-15): `in lo..hi` with bounds the run time reads
/// as arrays (an array's, a tuple's) does not narrow the subject: the test
/// compares element pairs up to the first that differs. It still matches;
/// scalar bounds still narrow.
#[test]
fn a_range_pattern_with_array_bounds_does_not_narrow_1839() {
    let f = |bounds: &str, ret: &str, arm: &str, other: &str| {
        format!("{bounds}def f(o: Object) -> {ret}\n  case o\n  in LO..HI then {arm}\n  else {other}\n  end\nend\n")
    };
    let arr = "LO = [1]\nHI = [5]\n";
    let tup = "LO = [1, \"a\"]\nHI = [5, \"z\"]\n";
    // The issue's arm, and a tuple's: refused, the subject is an `Object`.
    err(
        &f(arr, "Int", "o[1] + 1", "-1"),
        "undefined method `[]` for Object",
    );
    err(
        &f(tup, "Int", "o[0] + 1", "-1"),
        "undefined method `[]` for Object",
    );
    // Matching is unchanged.
    ok(&f(arr, "String", "\"in\"", "\"out\""));
    ok(&f(tup, "String", "\"in\"", "\"out\""));
    // An `Array` subject keeps its own type.
    ok("LO = [1]\nHI = [5]\ndef f(o: Array[Int]) -> Int\n  case o\n  in LO..HI then o[0]\n  else -1\n  end\nend\n");
    // Scalar bounds narrow.
    ok(&f("LO = 1\nHI = 5\n", "String", "(o + 1).to_s", "\"\""));
    ok("def f(o: Object) -> String\n  case o\n  in \"a\"..\"m\" then o.upcase\n  else \"\"\n  end\nend\n");
}

#[test]
fn an_overridden_candidate_is_left_out_of_the_list() {
    // #624: "no overload … matches" lists a method another candidate
    // overrides once, as the overriding one, whatever their result types
    // (`Array#select -> Array[T]` over `Enumerable#select ->
    // Enumerable[T]`).
    let errs = diagnostics(
        "class Member\n  def age -> Int? = nil\nend\np([Member.new].select { |m| m.age > 18 })\n",
    );
    let all = errs.join("\n");
    assert!(
        all.contains("select(&: (T) -> Object) -> Array[T]"),
        "{all}"
    );
    assert!(!all.contains("-> Enumerable[T]"), "{all}");
}

#[test]
fn an_override_with_wider_parameters_keeps_the_result_and_block_types() {
    // The runtime takes a method with wider parameters to override
    // (`rtworld::overridden_methods`): its result and block type are
    // checked as a same-parameter override's.
    err(
        "class A\n  def f(x: Int) -> Int = x + 1\nend\nclass B < A\n  override def f(x: Object) -> String = \"str\"\nend",
        "`f` returns String but `A#f`, which it overrides, returns Int",
    );
    // (Not an override: a block or a class's type parameter of another
    // type makes an overload, which a call through the parent does not
    // reach.)
    ok("class A\n  def f(x: Int, &blk: (Int) -> Int) -> Int = yield x\nend\nclass B < A\n  def f(x: Int, &blk: (String) -> Int) -> Int = yield \"s\"\nend");
    // The interpreter also overrides where a parameter is a type
    // parameter (`same_signature`): the parameters must then take what
    // the overridden method's callers pass.
    // (Not an override: a block or a class's type parameter of another
    // type makes an overload, which a call through the parent does not
    // reach.)
    ok("class A[T]\n  def f(x: T) -> T = x\nend\nclass B < A[Int]\n  def f(x: String) -> String = x\nend");
    err(
        "class A\n  def f[U](x: U) -> U = x\nend\nclass B < A\n  override def f[V](x: Int) -> String = \"s\"\nend",
        "`f` takes Int for `x`, but `A#f`, which it overrides, takes U there (`U` is its first type parameter): an override takes what the method it overrides does",
    );
    // (With another number of own type parameters, a parameter mentioning
    // them pairs by type equality alone, #1624: an overload, refused as
    // an `override` that replaces nothing.)
    err(
        "class A\n  def f[U](x: U) -> U = x\nend\nclass B < A\n  override def f(x: Int) -> String = \"s\"\nend",
        "`override def f(x: Int)` replaces no inherited method: it would overload `A#f(x: U) -> U` (its parameter `x` takes Int, not every U)",
    );
    // #1443: where both sides' own type parameters are mentioned, each
    // side is named in its own declaration's terms, with its place: the
    // two `T`s here are different parameters. The same through a module
    // a subclass includes, and the class's own arguments still
    // substituted on the overridden side.
    err(
        "class A\n  def initialize; end\n  def f[T, U](x: T, y: U) -> Int = 1\nend\nclass B < A\n  override def f[U, T](x: T, y: U) -> Int = 2\nend",
        "`f` takes T for `x` (`T` is its second type parameter), but `A#f`, which it overrides, takes T there (`T` is its first type parameter): an override's type parameters stand for the overridden method's in order",
    );
    err(
        "module M\n  def f[U, T](x: T, y: U) -> Int = 2\nend\nclass A\n  def initialize; end\n  def f[T, U](x: T, y: U) -> Int = 1\nend\nclass B < A\n  include M\nend",
        "`f` takes T for `x` (`T` is its second type parameter), but `A#f`, which it overrides in `B`, which includes `M`, takes T there (`T` is its first type parameter)",
    );
    err(
        "class A[K]\n  def initialize; end\n  def f[T](x: K, y: T) -> Int = 1\nend\nclass B < A[Int]\n  override def f[T](x: T, y: Int) -> Int = 2\nend",
        "`f` takes T for `x` (`T` is its first type parameter), but `A#f`, which it overrides, takes Int there: an override takes what the method it overrides does",
    );
    err(
        "class A\n  def f(x: Int) -> Int = x\nend\nclass B < A\n  override def f[V](x: Int) -> String = \"s\"\nend",
        "`f` returns String but `A#f`, which it overrides, returns Int",
    );
    // Class methods, a module's method over the superclass's, `Self`.
    err(
        "class A\n  def self.make -> Int = 1\nend\nclass B < A\n  override def self.make -> String = \"s\"\nend",
        "`make` returns String but `A.make`, which it overrides, returns Int",
    );
    err(
        "class A\n  def f -> Int = 1\nend\nmodule M\n  def f -> String = \"s\"\nend\nclass B < A\n  include M\nend",
        "`f` returns String but `A#f`, which it overrides in `B`, which includes `M`, returns Int",
    );
    err(
        "class A\n  def me -> Self = self\nend\nclass B < A\n  override def me -> Int = 5\nend",
        "`me` returns Int but `A#me`, which it overrides, returns Self",
    );
    // A block the overridden method may go without, the override must too.
    err(
        "class A\n  def each(&b: ((Int) -> Void)?) -> Void\n    b.call(1) if b\n  end\nend\nclass B < A\n  override def each(&b: (Int) -> Void) -> Void\n    yield 2\n  end\nend",
        "`each` requires a block but `A#each`, which it overrides, may be called without one",
    );
    // A block whose result is dropped takes one of any result.
    ok("class A\n  def each(&blk: (Int) -> Int) -> Void\n    puts yield 1\n  end\nend\nclass B < A\n  def each(&blk: (Int) -> Void) -> Void\n    yield 2\n  end\nend");
    // A narrower result, and a block of a wider type (one giving any
    // Object takes one giving an Int), are fine.
    ok("class A\n  def f(x: Int, &blk: (Int) -> Int) -> Object = yield x\nend\nclass B < A\n  override def f(x: Object, &blk: (Int) -> Object) -> Int = 1\nend");
}

#[test]
fn a_task_blocks_next_value_must_be_shareable() {
    // tmp/repro/task-next-shareable.qz: the body ends in `raise`, so a
    // `next` value is all that passes to the awaiting task.
    err("# A task block's `next` value reaches the task that awaits it, so it must\n# be Shareable, as the body's last value must be. When the body ends in\n# `raise`, only the last value is checked (it is Nothing): this program is\n# accepted, and a mutable Box crosses tasks. Expected: an error at `next`,\n# \"a task block returns the non-shareable type Box\".\nclass Box\n  var @v: Int\n  def initialize(@v: Int); end\nend\nc = true\nt = Task.spawn do\n  next Box.new(1) if c\n  raise \"unreachable\"\nend\np t.await\n", "a task block returns the non-shareable type Box");
    ok("c = true\nt = Task.spawn do\n  next 1 if c\n  raise \"x\"\nend\np t.await");
}

/// A top-level `def` is a function, which has no `self` (docs/01 §2):
/// calling it does not use the caller's, so it is allowed before
/// `initialize` has assigned the fields, in a field's default, and in a
/// task's block in a mutable class.
#[test]
fn toplevel_defs_take_no_self() {
    ok("def label -> String = \"x\"\nclass D\n  @a: String = label\n  @b: String\n  def initialize\n    @b = label\n  end\nend");
    ok("def work -> Int = 1\nclass Counter\n  var @n: Int = 0\n  def go -> Int = Task.spawn { work }.await\nend");
    // A method of the class still uses it.
    err(
        "class Counter\n  var @n: Int = 0\n  def work -> Int = @n\n  def go -> Int = Task.spawn { work }.await\nend",
        "calling `work` uses `self`",
    );
}

/// A function has no `self` (docs/01 §2): `self`, `super`, a field and
/// an implicit call of a method of an object are errors in its body, its
/// parameters' defaults and its blocks and lambdas, each saying what to
/// write instead; a block with a receiver has its receiver, and the top
/// level keeps its `self`.
#[test]
fn a_function_has_no_self() {
    let no_self = "a function has no `self`: pass what it needs as an argument";
    err("def me -> Object = self", no_self);
    err("def name -> String = self.class.name", no_self);
    err("def f(x: String = self.to_s) -> String = x", no_self);
    err("def f -> Array[Object] = [1].map { |_| self }", no_self);
    err("def f -> Object = (-> { self }).call", no_self);
    err(
        "def f -> Int
  Task.spawn { self }
  1
end",
        no_self,
    );
    err(
        "def shown -> String = inspect",
        "a function has no `self`: `inspect` is a method of an object, not a function; call it on one (`x.inspect`)",
    );
    err(
        "def f -> Bool = [1].all? { |x| frozen? }",
        "a function has no `self`: `frozen?` is a method of an object",
    );
    err(
        "def f -> Int = instance_exec { 1 }",
        "a function has no `self`: `instance_exec` is a method of an object",
    );
    err("def f -> Bool = self == 1", no_self);
    err(
        "def f -> Int = @x",
        "a function has no `self`, so no fields: keep state in an object of a class",
    );
    err(
        "def f -> Void
  @x = 1
end",
        "a function has no `self`, so no fields",
    );
    err(
        "def f -> Void
  @x ||= 1
end",
        "a function has no `self`, so no fields",
    );
    err(
        "def to_s -> String = super",
        "a function has no `self`, so no `super`",
    );
    // Implicit calls find the functions (a `def` of an `Object` method's
    // name included, which an object's method no longer hides) and
    // `Kernel`'s.
    ok("def one -> Int = 1
def two -> Int = one + one
def show -> Void
  puts two
  p [1].map { |x| x + two }
end
show");
    ok("def inspect(x: Int) -> String = x.to_s
def f -> String = inspect(1)");
    // An `Object` method the bare call would mean, beside functions of
    // its name that take other arguments, or a special form.
    err(
        "def inspect(x: Int) -> String = x.to_s\ndef f -> String = inspect",
        "a function has no `self`: `inspect` is a method of an object, not a function; call it on one (`x.inspect`); the functions `inspect` take other arguments: inspect(x: Int) -> String",
    );
    // (`respond_to?` is no method of an object since #948.)
    err(
        "def f -> Bool = respond_to?(:size)",
        "undefined method `respond_to?` for main; Quarz has no `respond_to?`: test the type (`x.is_a?(T)`, a pattern, a module the class includes), or use `Type#method?` in compile-time code",
    );
    err(
        "def f -> String = to_s(16)",
        "a function has no `self`: `to_s` is a method of an object, not a function; call it on one (`x.to_s(...)`)",
    );
    // A block with a receiver has one, and the top level keeps its own.
    ok("def f -> String = 5.instance_exec { to_s + self.inspect }");
    ok("p self, inspect, [1].map { |_| self.class }
x = -> { self }
p x.call");
}

#[test]
fn an_extension_or_class_method_in_place_of_a_modules_keeps_its_types() {
    // An extension's method the runtime dispatches to in place of a
    // module's (abstract or not), and a class method implementing an
    // extended module's abstract one, take and return what it declares.
    let sized = |body: &str| {
        format!("module Sized\n  {body}\n  def plus -> Int = size2 + 1\nend\nclass Box\nend\nextension Box\n  include Sized\n  def size2 -> String = \"s\"\nend")
    };
    err(
        &sized("abstract def size2 -> Int"),
        "`size2` returns String but `Sized#size2`, which it overrides, returns Int",
    );
    err(
        &sized("def size2 -> Int = 3"),
        "`size2` returns String but `Sized#size2`, which it overrides, returns Int",
    );
    err(
        "module Named\n  abstract def self.label -> Int\n  def self.twice -> Int = label + 1\nend\nclass Thing\n  include Named\n  def self.label -> String = \"s\"\nend",
        "`label` returns String but `Named.label`, which it overrides, returns Int",
    );
    // Another extended module's method found first runs in its place.
    err(
        "module Named\n  abstract def self.label -> Int\n  def self.twice -> Int = label + 1\nend\nmodule Other\n  def self.label -> String = \"o\"\nend\nclass A\n  include Named\n  include Other\nend",
        "`label` returns String but `Named.label`, which it overrides, returns Int",
    );
    // Generic extensions and extended modules are seen with their own
    // type arguments.
    ok("class Bag[T]\n  @items: Array[T]\n  def initialize(@items: Array[T])\n  end\n  def items -> Array[T] = @items\nend\nextension Bag[T]\n  include Enumerable[T]\n  def each(&: (T) -> Void) -> Void\n    items.each { |x| yield x }\n  end\nend\np Bag.new([1, 2]).map { |x| x * 2 }");
    ok("module Factory[T]\n  abstract def self.make -> T\nend\nclass Foo\n  include Factory[Foo]\n  def self.make -> Foo = Foo.new\nend");
    // A superclass's class method is not found before a module the class
    // includes, whose class method overrides it (docs/01 §6).
    err(
        "module Named\n  def self.label -> Int = 1\nend\nclass A\n  def self.label -> String = \"a\"\nend\nclass B < A\n  include Named\nend",
        "`label` returns Int but `A.label`, which it overrides in `B`, which includes `Named`, returns String",
    );
    // A class method with a wider parameter overrides an included module's
    // as it would a superclass's (#494).
    err(
        "module Named\n  def self.f(x: Int) -> Int = x\nend\nclass A\n  include Named\n  override def self.f(x: Object) -> String = \"a\"\nend",
        "`f` returns String but `Named.f`, which it overrides, returns Int",
    );
    // A class method overrides an extended module's concrete method too.
    err(
        "module Named\n  def self.label -> Int = 1\nend\nclass Thing\n  include Named\n  override def self.label -> String = \"s\"\nend",
        "`label` returns String but `Named.label`, which it overrides, returns Int",
    );
}

#[test]
fn an_implementation_is_at_least_as_visible_as_its_requirement() {
    // #1515 (decided 2026-12-05, (i)): a method narrower than the module's
    // requirement it implements is an error at the class, since a call
    // through the module reaches it from outside: the class's own, a
    // superclass's, a protected one. As visible, or a requirement itself
    // private, is accepted.
    let m = "module M\n  abstract def who -> Int\nend\n";
    let why = "a method is at least as visible as the requirement it implements";
    err(
        &format!("{m}class C\n  include M\n  private def who -> Int = 4\nend\nputs C.new.who"),
        "`C#who` is private but implements `M#who`, which is public",
    );
    err(&format!("{m}class P\n  private def who -> Int = 4\nend\nclass C < P\n  include M\nend\nputs C.new.who"), "`P#who` is private but implements `M#who`, which is public");
    err(
        &format!("{m}class C\n  include M\n  protected def who -> Int = 4\nend\nputs C.new.who"),
        why,
    );
    ok(&format!(
        "{m}class C\n  include M\n  def who -> Int = 4\nend\nputs C.new.who"
    ));
    ok("module M\n  private abstract def who -> Int\n  def show -> Int = who\nend\nclass C\n  include M\n  private def who -> Int = 4\nend\nputs C.new.show");
}

#[test]
fn a_class_method_implementation_is_at_least_as_visible_as_its_requirement() {
    // #1575, #1515's rule on the class side: a call on the class object
    // binds to the module's public `self.who`, so a private or protected
    // class method implementing it is an error: the class's own, a
    // superclass's, through an extension's `include` (at the extension),
    // the extension's own. As visible, or a private requirement, is
    // accepted.
    let n = "module N\n  abstract def self.who -> Int\nend\n";
    err(
        &format!("{n}class C\n  include N\n  private def self.who -> Int = 4\nend\nputs C.who"),
        "`C.who` is private but implements `N.who`, which is public",
    );
    err(
        &format!("{n}class C\n  include N\n  protected def self.who -> Int = 4\nend\nputs C.who"),
        "`C.who` is protected but implements `N.who`, which is public",
    );
    err(&format!("{n}class P\n  private def self.who -> Int = 4\nend\nclass C < P\n  include N\nend\nputs C.who"), "`P.who` is private but implements `N.who`, which is public");
    err(&format!("{n}class C\n  private def self.who -> Int = 4\nend\nextension C\n  include N\nend\nputs C.who"), "`C.who` is private but implements `N.who`, which is public");
    err(&format!("{n}class C\nend\nextension C\n  include N\n  private def self.who -> Int = 4\nend\nputs C.who"), "`C.who` is private but implements `N.who`, which is public");
    ok(&format!(
        "{n}class C\n  include N\n  def self.who -> Int = 4\nend\nputs C.who"
    ));
    ok("module N\n  private abstract def self.who -> Int\nend\nclass C\n  include N\n  private def self.who -> Int = 4\nend\nputs 1");
}

#[test]
fn an_override_is_at_least_as_visible_as_what_it_replaces() {
    // #1578 (decided 2026-12-07, option 1): the matrix side (instance,
    // class) x what is replaced (a superclass's method with a body, an
    // abstract class's requirement, a module's default, a module's
    // requirement) x the pair of visibilities (replaced, overrider).
    // Expected from the rule: refused when the overrider is less visible
    // (public > protected > private), "replaces" a method with a body,
    // "implements" an abstract one; accepted when as visible or wider.
    // Skipped, each a cell below: an instance `initialize` (exempt: reached
    // only through `new`); an extension's own method over the class's own
    // (bound statically, not a pair); `Type[P]`'s `new` (refused at the
    // call whatever the constructor).
    let vis = [
        ("public", ""),
        ("protected", "protected "),
        ("private", "private "),
    ];
    let rank = |v: &str| match v {
        "public" => 2,
        "protected" => 1,
        _ => 0,
    };
    for side in ["", "self."] {
        let sep = if side.is_empty() { "#" } else { "." };
        for (pn, pv) in vis {
            for (cn, cv) in vis {
                let kinds = [
                    (
                        format!("class A\n  {pv}def {side}x -> Int = 1\nend\nclass C < A\n  {cv}override def {side}x -> Int = 4\nend\nputs 0"),
                        "replaces",
                        "A",
                    ),
                    (
                        format!("abstract class A\n  {pv}abstract def {side}x -> Int\nend\nclass C < A\n  {cv}def {side}x -> Int = 4\nend\nputs 0"),
                        "implements",
                        "A",
                    ),
                    (
                        format!("module M\n  {pv}def {side}x -> Int = 1\nend\nclass C\n  include M\n  {cv}override def {side}x -> Int = 4\nend\nputs 0"),
                        "replaces",
                        "M",
                    ),
                    (
                        format!("module M\n  {pv}abstract def {side}x -> Int\nend\nclass C\n  include M\n  {cv}def {side}x -> Int = 4\nend\nputs 0"),
                        "implements",
                        "M",
                    ),
                ];
                for (src, verb, owner) in kinds {
                    if rank(cn) < rank(pn) {
                        err(
                            &src,
                            &format!("`C{sep}x` is {cn} but {verb} `{owner}{sep}x`, which is {pn}"),
                        );
                    } else {
                        ok(&src);
                    }
                }
            }
        }
    }
    // `Object`'s own, an inherited method meeting a requirement (at the
    // class), a module's default put over a superclass's by an `include`
    // (at the class), through an extension's `include` (at the extension).
    err(
        "class C\n  private override def to_s -> String = \"c\"\nend\nputs 0",
        "`C#to_s` is private but replaces `Object#to_s`, which is public",
    );
    err("module M\n  abstract def who -> Int\nend\nclass P\n  private def who -> Int = 4\nend\nclass C < P\n  include M\nend\nputs 0", "`P#who` is private but implements `M#who`, which is public");
    err("module M\n  private def who -> Int = 1\nend\nclass P\n  def who -> Int = 2\nend\nclass C < P\n  include M\nend\nputs 0", "`M#who` is private but replaces `P#who`, which is public");
    err("module M\n  abstract def who -> Int\nend\nclass C\n  private def who -> Int = 4\nend\nextension C\n  include M\nend\nputs 0", "`C#who` is private but implements `M#who`, which is public");
    // The skipped cells.
    ok("class P\n  def initialize\n  end\nend\nclass C < P\n  private def initialize\n    super\n  end\nend\nputs C.new.class.name");
    ok("class A\n  def x -> Int = 1\nend\nclass C < A\nend\nextension C\n  private def x -> Int = 4\nend\nputs C.new.x");
    err("class P\n  def initialize\n  end\nend\nclass C < P\n  private def initialize\n    super\n  end\nend\nk: Type[P] = C\nputs k.new.class.name", "cannot call `new` on a `Type[");
}

#[test]
fn a_negative_judgment_sees_every_extension() {
    // #1455's decision (n): a judgment that relies on a value never being a
    // module's (`&.`'s skip, a branch the condition's truthiness makes dead,
    // a bound's falsiness) asks whether an extension anywhere makes `Nil`
    // or `Bool` one (`World::class_is_a_at_run_time`); acceptance stays
    // lexical. The matrix: judgment x where the extension is (none, the
    // same scope, another module's scoped one) x the class it includes the
    // module into (`Nil`, `Bool`). Expected from the rule: with no
    // extension, `&.` is refused and the dead branch, where `x` is
    // `Nothing`, is not checked; with one anywhere, the branch is checked
    // (`x` is `Nil` or `Bool` there, which has no `size`), and `&.` may
    // skip when `Nil` is the class. (A user class or a generic one is never
    // falsy: those cells are empty. A generic class's method and a `T <:
    // Mo` bound are the generic places, below. Another file and a cog are
    // quarz-cli's: `a_negative_judgment_sees_another_files_extension`.)
    let module = "module Mo\n  def n -> Int = 1\nend\n";
    let places = |class: &str| {
        [
            ("none", String::new()),
            (
                "same scope",
                format!("extension {class}\n  include Mo\nend\n"),
            ),
            (
                "another module",
                format!("module Other\n  extension {class}\n    include Mo\n  end\nend\n"),
            ),
        ]
    };
    let branches = [
        ("if", "def f(x: Mo) -> Int\n  if x\n    1\n  else\n    x.size\n  end\nend\n", "x"),
        ("ternary", "def f(x: Mo) -> Int = x ? 1 : x.size\n", "x"),
        ("until", "def f(x: Mo) -> Int\n  until x\n    return x.size\n  end\n  0\nend\n", "x"),
        ("while", "def f(x: Mo) -> Int\n  while !x\n    return x.size\n  end\n  0\nend\n", "x"),
        ("bound", "def f[T <: Mo](x: T) -> Int = x ? 1 : x.size\n", "T"),
        (
            "generic class",
            "class Box[T]\n  def initialize(@v: T); end\n  def g(x: Mo) -> Int = x ? 1 : x.size\nend\n",
            "x",
        ),
    ];
    for class in ["Nil", "Bool"] {
        for (place, ext) in places(class) {
            for (judgment, body, shown) in branches {
                let src = format!("{module}{ext}{body}puts 0");
                let errors = diagnostics(&src);
                let checked = errors.iter().any(|e| e.contains("undefined method `size`"));
                if place == "none" {
                    assert!(
                        !checked,
                        "{class}/{place}/{judgment}: the dead branch is checked: {errors:?}"
                    );
                } else {
                    // (The lexical view names the value: `Nil` or `Bool`
                    // where the extension is active, the module itself
                    // elsewhere, #1586's review; `T` for a bound.)
                    let seen = if shown == "T" {
                        "T".to_string()
                    } else if place == "same scope" {
                        class.to_string()
                    } else {
                        "Mo".to_string()
                    };
                    assert!(
                        errors
                            .iter()
                            .any(|e| e.contains(&format!("undefined method `size` for {seen}"))),
                        "{class}/{place}/{judgment}: the branch is not checked: {errors:?}"
                    );
                }
            }
            let src = format!("{module}{ext}def g(x: Mo) -> Int? = x&.n\nputs 0");
            let errors = diagnostics(&src);
            let refused = errors
                .iter()
                .any(|e| e.contains("`&.` on a receiver that cannot be nil"));
            assert_eq!(
                refused,
                place == "none" || class == "Bool",
                "{class}/{place}/&.: {errors:?}"
            );
        }
    }
    // The falsy branch keeps the value as the lexical view names it, an
    // `Mo` (#1586's review): right programs that use it as one there, or
    // after the merge, are accepted as on main, with the extension
    // elsewhere.
    let elsewhere =
        "module Other\n  extension Nil\n    include Mo\n  end\nend\ndef use(o: Mo) -> Int = o.n\n";
    for body in [
        "def f(o: Mo) -> Int\n  puts \"falsy\" unless o\n  use(o)\nend\n",
        "def f(o: Mo) -> Int\n  if o\n    puts \"t\"\n  end\n  o.n\nend\n",
        "def f(o: Mo) -> Mo\n  return o unless o\n  o\nend\n",
        "def f(o: Mo) -> Mo = o ? o : o\n",
        "def f(o: Mo) -> Mo | Int = o || use(o)\n",
        "def f(o: Mo) -> Int\n  unless o\n    y: Mo = o\n    return use(y)\n  end\n  0\nend\n",
        "def f(o: Mo) -> Mo | Int = o && 5\n",
    ] {
        ok(&format!("{module}{elsewhere}{body}puts 0"));
    }
    // An accepting judgment stays lexical: a `case` over a `Mo | Int`
    // without a `Nil` arm is not covered because an extension elsewhere
    // makes `Nil` an `Mo` (a `Nil` is not a value of `Mo` here).
    ok(&format!(
        "{module}module Other\n  extension Nil\n    include Mo\n  end\nend\ndef h(x: Mo | Int) -> Int\n  case x\n  in Int then 1\n  in Mo then 2\n  end\nend\nputs 0"
    ));
}

#[test]
fn a_variable_narrowed_to_a_variant_keeps_the_held_arguments_it_has() {
    // #1569: a declared member's arguments are taken only where the variant
    // at them is the value's type or narrower (`is_subtype`); k08, refused
    // on main, is accepted, `x` staying a `Res::Ok[Bool, Int]`.
    let res = "enum Res[T, E]\n  variant Ok(v: T)\n  variant Err(e: E)\nend\n";
    ok(&format!("{res}def f(k: Res::Ok[Bool, Int]) -> Void\n  x: Res[Int, String] | Res::Ok[Bool, Int] = k\n  y = x\n  w: Res::Ok[Bool, Int] = x\n  p y, w\nend\nputs 0"));
    // What the narrowing is for: a variant whose arguments are free takes
    // the declared enum's (`Opt::None` under `Opt[Int]`).
    ok("enum Opt[T]\n  variant Some(v: T)\n  variant None\nend\ndef g(n: Int) -> Int\n  o: Opt[Int] = Opt::None\n  case o\n  in Opt::Some(v) then v + 1\n  in Opt::None then n\n  end\nend\nputs g(3)");
}

#[test]
fn a_modules_method_over_a_superclass_is_told_at_the_include() {
    // #1533 (b), the round-one reader's findings. A top-level extension's
    // pair is reported at its `include` line, not at `extension`.
    err_at(
        "module M\n  def x -> String = \"m\"\nend\nclass P[T]\n  def x -> String = \"p\"\nend\nclass K[T] < P[T]\n  def initialize; end\nend\nextension K[T]\n  include M\nend\nputs K[Int].new.x\n",
        "`include M` makes `M#x` replace `P#x`",
        11,
    );
    // An abstract requirement named like one of `Object`'s methods
    // replaces nothing (`Object`'s meets it): no word, accepted as on main.
    ok("module M\n  abstract def to_s -> String\n  def show -> String = \"<\" + to_s + \">\"\nend\nclass C\n  include M\n  def initialize; end\nend\nputs C.new.show.size > 3\n");
    ok("module M\n  abstract def hash -> Int\n  abstract def ==(other: Object) -> Bool\nend\nclass C\n  include M\n  def initialize; end\nend\nputs (C.new == C.new).to_s\n");
    // So `abstract override def` in a module claims a replacement there is
    // not (in a class it re-abstracts the superclass's method, #687): the
    // word is the mistake.
    err(
        "module M\n  abstract override def to_s -> String\nend\nclass C\n  include M\n  def initialize; end\nend\nputs 1\n",
        "`abstract override def to_s`: an abstract requirement replaces nothing: write `abstract def to_s`",
    );
    // A module's method over another module's whose body runs for the
    // superclass's instances is (b)'s too (decided 2026-12-08): the module
    // included by the superclass, by a class above it, or by a top-level
    // extension of the superclass.
    let mods =
        "module Mq\n  def x -> String = \"mq\"\nend\nmodule M\n  def x -> String = \"m\"\nend\n";
    for (src, line) in [
        ("class P\n  include Mq\nend\nclass K < P\n  include M\n  def initialize; end\nend\nputs K.new.x\n", 11),
        ("class G\n  include Mq\nend\nclass P < G\nend\nclass K < P\n  include M\n  def initialize; end\nend\nputs K.new.x\n", 13),
        ("class P\nend\nextension P\n  include Mq\nend\nclass K < P\n  include M\n  def initialize; end\nend\nputs K.new.x\n", 13),
    ] {
        err_at(&format!("{mods}{src}"), "`include M` makes `M#x` replace `Mq#x`, which has a body", line);
    }
    // The class's own method, written, makes the include legal: it says
    // what runs (round two's hand-written counterpart of g6).
    ok("module M\n  def x -> String = \"m\"\nend\nclass P\n  def x -> String = \"p\"\n  def initialize; end\nend\nclass K < P\n  include M\n  override def x -> String = \"k\"\nend\ndef f(p: P) -> String = p.x\nputs f(K.new)\n");
    // Not a module a conditional extension of the superclass includes
    // (it overrides nothing, #504 (e)), nor one the class itself includes
    // before it: there the class chose the order.
    ok(&format!("{mods}class P[T]\n  def initialize; end\nend\nextension P[T <: Int]\n  include Mq\nend\nclass K < P[Int]\n  include M\n  include Mq\nend\nputs K.new.x\n"));
    ok(&format!(
        "{mods}class K\n  include Mq\n  include M\n  def initialize; end\nend\nputs K.new.x\n"
    ));
}

#[test]
fn a_modules_method_over_objects_is_a_fact_per_class() {
    // #1533 (b-3), decided (A): the word on a module's method answers for
    // the `Object` methods it replaces in every includer
    // (`World::object_overrides`), which are no entry of the override
    // table; so an extension of `Object` including a module and defining
    // a method of the module's name meets no module method over an
    // ancestor's.
    ok("module Mo\n  def zz -> Object = 1\nend\nextension Object\n  include Mo\n  def zz -> Int = 5\nend\nputs 1.zz + 1\n");
    err(
        "module Mn\n  def to_s -> String = \"n\"\nend\nputs 1\n",
        "`Mn#to_s` replaces `Object#to_s`, which has a body: write `override def`",
    );
    ok("module Mn\n  override def to_s -> String = \"n\"\nend\nputs 1\n");
    // A method of the name it would overload says so, as in a class.
    err(
        "module Mx\n  override def to_s(x: Int) -> String = \"x\"\nend\nputs 1\n",
        "replaces no inherited method: it would overload `Object#to_s() -> String`",
    );
}

#[test]
fn a_modules_method_replaces_no_superclass_method_with_a_body() {
    // #1533's decision: (b) a module's method that would replace a method
    // with a body of the class's superclass chain is an error at the
    // `include` that brings the module; (b-3) a module's method replaces
    // `Object`'s saying `override`, and including it is no error. The
    // matrix: side (instance, class) x what is replaced (`Object`'s or
    // `Type`'s, a superclass's with a body, an abstract one) x where the
    // `include` is (the class, a top-level extension, a scoped extension,
    // through another module). Expected from the rule: an error for a
    // superclass's body from the class's own include, through a module, or
    // from a top-level extension; none for a scoped extension (its module
    // replaces nothing of the class's), an abstract method (a requirement
    // met further up), or `Object`'s with `override`.
    let says = "a module's method does not replace a superclass's";
    for side in ["", "self."] {
        let sep = if side.is_empty() { "#" } else { "." };
        let p = format!("class P\n  def {side}x -> Int = 1\nend\n");
        let pa = format!("abstract class P\n  abstract def {side}x -> Int\nend\n");
        let m = format!("module M\n  def {side}x -> Int = 2\nend\n");
        let places = [
            ("class", "class C < P\n  include M\nend\n".to_string(), true),
            (
                "through",
                "module A\n  include M\nend\nclass C < P\n  include A\nend\n".to_string(),
                true,
            ),
            (
                "top-level extension",
                "class C < P\nend\nextension C\n  include M\nend\n".to_string(),
                true,
            ),
            (
                "scoped extension",
                "class C < P\nend\nmodule Sc\n  extension C\n    include M\n  end\nend\n"
                    .to_string(),
                false,
            ),
        ];
        for (place, body, refused) in &places {
            let src = format!("{p}{m}{body}puts 0");
            if *refused {
                err(
                    &src,
                    &format!("replace `P{sep}x`, which has a body: {says}"),
                );
            } else {
                ok(&src);
            }
            // An abstract method: a requirement, met by the module. (Not
            // through a scoped extension: an extension's method never
            // implements a requirement of the class's own side, rule A,
            // an error of its own.)
            if *place != "scoped extension" {
                ok(&format!("{pa}{m}{body}puts 0"));
            }
        }
    }
    // `Object`'s (and on the class side `Type`'s): the module says
    // `override`, required there (the override relation's one rule), and
    // the include is no error; without the word, an error at the module's
    // `def`.
    ok("module M\n  override def to_s -> String = \"m\"\nend\nclass C\n  include M\nend\nputs 0");
    err(
        "module M\n  def to_s -> String = \"m\"\nend\nclass C\n  include M\nend\nputs 0",
        "`M#to_s` replaces `Object#to_s`, which has a body: write `override def`",
    );
    ok("module N\n  override def self.name -> String = \"n\"\nend\nclass C\n  include N\nend\nputs 0");
    err(
        "module N\n  def self.name -> String = \"n\"\nend\nclass C\n  include N\nend\nputs 0",
        "`N.name` replaces `Type#name`, which has a body: write `override def`",
    );
    // One error for a module's `private override def to_s` (#1584's rule,
    // reached through the override table), at its `def`.
    let d = diagnostics("module Show\n  private override def to_s -> String = \"s\"\nend\nclass C\n  include Show\nend\nputs 0");
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(
        d[0].contains("`Show#to_s` is private but replaces `Object#to_s`"),
        "{d:?}"
    );
    // A class between that re-abstracts the method (`abstract override
    // def`, #687) hides the body: the module meets that requirement, no
    // error (abstract_requirement_further_up.qz's cells).
    ok("class Base\n  def m -> Int = 1\nend\nabstract class A < Base\n  abstract override def m -> Int\nend\nmodule N\n  def m -> Int = 2\nend\nclass C < A\n  include N\nend\nputs C.new.m");
    // A standard library module: `Comparable#>` over a class's own `>`
    // (dispatch_by_signature.qz's removed cell).
    err("class A\n  def initialize(@v: Int); end\n  def v -> Int = @v\n  def <=>(other: A) -> Int = @v <=> other.v\nend\nclass B < A\n  def >(other: A) -> Bool = false\nend\nclass D < B\n  include Comparable[A]\nend\nputs 0", "`include Comparable` makes `Comparable#>` replace `B#>`");
    // A class that inherits the include is not told again.
    let d = diagnostics("class P\n  def x -> Int = 1\nend\nmodule M\n  def x -> Int = 2\nend\nclass C < P\n  include M\nend\nclass D < C\nend\nputs 0");
    assert_eq!(d.len(), 1, "{d:?}");
    // An enum including a module: its own method over the module's is an
    // ordinary override (the word), no (b) error (a variant cannot carry
    // methods of its own, so the enum is where they are written).
    ok("module M\n  def label -> String = \"m\"\nend\nenum E\n  include M\n  variant A\n  override def label -> String = \"e\"\nend\nputs 0");
}

#[test]
fn an_extension_implementing_an_abstract_method_keeps_its_types_anywhere() {
    // What `ext_impl` runs for an abstract method is checked for a prelude
    // class's extension and for one in a module, active through `using`.
    let describable = "module Describable\n  abstract def describe -> String\n  def shout -> String = describe.upcase\nend\n";
    err(
        &format!(
            "{describable}extension Int\n  include Describable\n  def describe -> Int = 3\nend"
        ),
        "`describe` returns Int but `Describable#describe`, which it overrides, returns String",
    );
    err(
        &format!("{describable}class Pt\nend\nmodule Describing\n  extension Pt\n    include Describable\n    def describe -> Int = 3\n  end\nend\nusing Describing"),
        "`describe` returns Int but `Describable#describe`, which it overrides, returns String",
    );
    // A target with a method of the name (`Int#abs()`) still runs the
    // extension's in its place (`find_override`).
    err(
        "module Absy\n  abstract def abs(x: Int) -> String\n  def shout -> String = abs(1).upcase\nend\nextension Int\n  include Absy\n  def abs(x: Int) -> Int = x + 41\nend",
        "`abs` returns Int but `Absy#abs`, which it overrides, returns String",
    );
    // tmp/repro/extension-implements-abstract.qz: an extension's method
    // for a superclass's abstract one is refused by rule A (#636); it makes
    // no conformance, so it is no witness to check as an override (#665's
    // decision (α)).
    err("abstract class Base\n  abstract def describe -> String\nend\nextension Shape\n  def describe -> Int = 3\nend\nclass Shape < Base\nend\ndef f(b: Base) -> String = b.describe\nputs f(Shape.new).size", "`Shape` has `Base#describe` from its superclass `Base`, so it is implemented in `Shape` (its own methods, includes or superclasses), not by a top-level `extension Shape`'s method");
}

#[test]
fn an_extensions_own_witness_makes_its_other_overloads_no_implementation() {
    // R0 chooses the extension's `f(x: Int) -> Int` by type
    // (`World::ext_choices`): only it is held to `Sized#f`, and the other
    // overload, which takes the calls by shape only, is not (rule (1''),
    // #720).
    ok("module Sized\n  abstract def f(x: Int) -> Int\n  def g -> Int = f(1) + 1\nend\nclass Box\nend\nextension Box\n  include Sized\n  def f(x: String) -> String = x\n  def f(x: Int) -> Int = x\nend");
}

#[test]
fn an_extension_method_of_the_shape_is_held_to_a_requirement_another_witnesses() {
    // R0 chooses the superclass's `G#m` (the extension's own `m` does not
    // take `M#m`'s place by type): the extension's `m`, which takes its
    // calls by shape, could be taken for the implementation, so it is held
    // to the requirement (rule (1''), #720).
    err(
        "module M\n  abstract def m -> Int\n  def mm -> Int = m + 1\nend\nclass G\n  def m -> Int = 1\nend\nclass A < G\nend\nextension A\n  include M\n  def m -> String = \"x\"\nend",
        "`m` returns String but `M#m`, which it overrides, returns Int",
    );
}

#[test]
fn keywords_are_part_of_an_overrides_signature() {
    // tmp/repro/kw-*.qz: a method requiring a keyword the abstract one does
    // not take, or not taking one it does, does not implement it.
    let kw = "module Kw\n  abstract def kw(x: Int) -> String\n  def go -> String = kw(1)\nend\n";
    err(
        &format!(
            "{kw}class Pt\n  include Kw\n  def kw(x: Int, *, y: Int) -> String = \"kw#{{y}}\"\nend"
        ),
        "`Pt` must implement `kw` (abstract in `Kw`)",
    );
    err(
        &format!("{kw}class Pt\nend\nextension Pt\n  include Kw\n  def kw(x: Int, *, y: Int) -> String = \"kw#{{y}}\"\nend"),
        "this extension includes `Kw` but nothing here implements `kw`",
    );
    err(
        &format!("{kw}extension Int\n  include Kw\n  def kw(x: Int, *, y: Int) -> String = \"kw#{{y}}\"\nend"),
        "this extension includes `Kw` but nothing here implements `kw`",
    );
    err(
        "module Kw\n  abstract def kw(x: Int, *, y: Int) -> String\nend\nclass Pt\n  include Kw\n  def kw(x: Int) -> String = \"nokw\"\nend",
        "`Pt` must implement `kw` (abstract in `Kw`)",
    );
    // A `**rest` stands in for no keyword, and a parent's `**rest` takes
    // an override's `**rest` of a type at least as wide.
    err(
        "module M\n  abstract def f(x: Int, *, y: Int) -> String\nend\nclass C\n  include M\n  def f(x: Int, **opts: String) -> String = \"c\"\nend",
        "`C` must implement `f` (abstract in `M`)",
    );
    err(
        "module M\n  abstract def f(x: Int, **opts: Int) -> String\nend\nclass C\n  include M\n  def f(x: Int, *, k: String = \"d\", **opts: Int) -> String = k\nend",
        "`C` must implement `f` (abstract in `M`)",
    );
    // A concrete method of a module the included one includes implements it.
    ok("module M1\n  abstract def f -> String\nend\nmodule M2\n  include M1\n  def f -> String = \"M2#f\"\nend\nextension Int\n  include M2\nend\nputs 1.f");
    // An extra keyword with a default implements it; a keyword's type is
    // compared as a parameter's (one typed by a type parameter matches
    // any at run time, so it must take what callers pass).
    ok(&format!(
        "{kw}class Pt\n  include Kw\n  def kw(x: Int, *, y: Int = 1) -> String = \"kw\"\nend"
    ));
    // (Not an override: a block or a class's type parameter of another
    // type makes an overload, which a call through the parent does not
    // reach.)
    ok("class A[T]\n  def g(x: Int, *, y: T) -> Int = x\nend\nclass B < A[Int]\n  def g(x: Int, *, y: String) -> Int = 1\nend");
}

/// `::name(...)` calls a function: the file's top-level `def`s of the
/// name, then the built-in `Kernel` functions (docs/01 §1); never a
/// method of `self` or an `Object` method.
#[test]
fn function_calls() {
    ok("def f -> Int = 1\nclass C\n  def f -> String = \"m\"\n  def g -> Int = ::f\nend");
    ok("class C\n  def puts(*values: Object) -> Void = nil\n  def g -> Void = ::puts(\"x\")\nend");
    let none =
        "calls a built-in function or a top-level `def` of this cog, and there is none named";
    err("::inspect", none);
    err("::nosuch(1)", none);
    err(
        "class C\n  def m -> Int = 1\n  def g -> Int = ::m\nend",
        none,
    );
    // `Kernel` holds functions only: an extension adds module methods.
    err(
        "extension Kernel\n  def shout -> String = \"S\"\nend",
        "`extension Kernel` declares no instance methods",
    );
    // A top-level `def` comes before the built-in for `::` as for an
    // implicit call at the top level, whose other overloads stay.
    ok("def puts(s: String) -> Void = nil\nclass D\n  def g -> Void = ::puts(\"b\")\nend");
    ok("def puts(s: String) -> Void = nil\nclass D\n  def g -> Void = ::puts(2)\nend");
    ok("class D\n  def Integer(s: String) -> Int = 99\n  def g -> Int = ::Integer(\"3\")\nend");
    // It takes no `self`: allowed before the fields are assigned.
    ok("class D\n  @a: Int\n  def initialize\n    ::puts(\"early\")\n    @a = 1\n  end\nend");
}

/// #950: a class method in the place of a method of the class value's
/// class whose result names the receiver (its owner's type parameter or
/// `Self`: `Object#dup`, `#tap`, `Meta::ClassDef`'s generators and
/// handles) would be checked for its class alone and inherited by its
/// subclasses, where the result is theirs: refused at its declaration,
/// whatever it returns, for a class (abstract, generic) and a module (at
/// the module, once, not at its includers). Another name or other
/// parameters are an ordinary class method; an extension's class method
/// takes no part in dispatch and is not paired; `type` stays an ordinary
/// class method (#553), and `then` (`-> U`) names no receiver.
#[test]
fn a_class_method_cannot_take_a_receiver_naming_methods_place() {
    let refused = |owner: &str, name: &str, of: &str, ret: &str| {
        format!("`{owner}.{name}` would take the place of `{of}` on the class value, whose result ({ret}) names the class it is called on: a class method there would be checked for `{owner}` alone and inherited by its subclasses, for which it is wrong; give it another name or other parameters")
    };
    err(
        "class A\n  override def self.dup -> Type[A] = A\nend\nclass B < A\nend",
        &refused("A", "dup", "Object#dup", "Self"),
    );
    err(
        "class A\n  override def self.tap(&: (Type[A]) -> Void) -> Type[A] = A\nend",
        &refused("A", "tap", "Object#tap", "Self"),
    );
    err(
        "abstract class A\n  override def self.dup -> Type[A] = A\nend",
        &refused("A", "dup", "Object#dup", "Self"),
    );
    err(
        "class G[X]\n  override def self.dup -> Type[G[X]] = G[X]\nend",
        &refused("G", "dup", "Object#dup", "Self"),
    );
    err(
        "class A\n  override def self.field_ref[U](name: Symbol) -> Meta::FieldRef[A, U] = raise \"x\"\nend",
        &refused(
            "A",
            "field_ref",
            "Meta::ClassDef#field_ref",
            "Meta::FieldRef[T, U]",
        ),
    );
    // A module's: at the module, once.
    let errs = diagnostics("module M\n  override def self.dup -> Type[M] = M\nend\nclass A\n  include M\nend\nclass B\n  include M\nend");
    assert_eq!(
        errs,
        vec![refused("M", "dup", "Object#dup", "Self")],
        "{errs:?}"
    );
    // Other parameters, another name, an extension's, `type`, `then`.
    ok("class A\n  def self.dup(n: Int) -> Int = n\n  def self.tap -> Int = 1\nend");
    ok("class A\nend\nextension A\n  def self.dup -> Type[A] = A\nend\nclass B < A\nend");
    ok("class A\n  def self.type -> Int = 42\nend");
    ok("class A\n  override def self.then[U](&: (Type[A]) -> U) -> U = yield(A)\nend");
}

/// #944 with #950: `Type#cast?` and `#cast` return `T?` and `T`, which
/// name the class they are called on, so a class method of their
/// signature is refused at its declaration (the hole #946's review found:
/// `A.cast` inherited by `B` gave an `A` typed `B`); other parameters are
/// an overload.
#[test]
fn a_class_method_cannot_take_type_casts_place() {
    let errs = diagnostics("class A\n  override def self.cast?(value: Object) -> A? = A.new\n  override def self.cast(value: Object) -> A = A.new\nend\nclass B < A\nend\ndef f[T](t: Type[T], v: Object) -> T = t.cast(v)\n");
    assert_eq!(errs.len(), 2, "{errs:?}");
    assert!(errs[0].starts_with("`A.cast?` would take the place of `Type#cast?` on the class value, whose result (T?) names the class it is called on"), "{errs:?}");
    assert!(errs[1].starts_with("`A.cast` would take the place of `Type#cast` on the class value, whose result (T) names the class it is called on"), "{errs:?}");
    ok("class A\n  def self.cast(s: String) -> A = A.new\n  def self.cast?(s: String) -> A? = nil\nend");
}

/// #1091: on a `Type[U]` whose `U` has a class bound, `Type`'s own
/// methods are `U`'s (`cast` gives a `U`, `cast?` a `U?`), as without the
/// bound; the bound's class methods are still found.
#[test]
fn type_methods_on_a_bounded_parameter_keep_the_parameter() {
    let defs = "class A\n  def self.make -> A = A.new\nend\nclass B < A\nend\n";
    ok(&format!(
        "{defs}def c2[U <: A](t: Type[U], v: Object) -> U = t.cast(v)\np c2(B, B.new).class.name"
    ));
    ok(&format!(
        "{defs}def c3[U <: A](t: Type[U], v: Object) -> U? = t.cast?(v)\np c3(B, A.new)"
    ));
    ok(&format!(
        "{defs}def c4[U <: A](t: Type[U]) -> A = t.make\np c4(B).class.name"
    ));
    // Through a bound that is itself a parameter.
    ok(&format!(
        "{defs}def c5[V <: A, U <: V](t: Type[U], v: Object) -> U = t.cast(v)\np c5(B, B.new)"
    ));
    // A block given to `def_method`, declared `-> U?` (#1089's `command`).
    ok("class Base\n  static def self.command[U <: Base](name: Symbol, type: Type[U]) -> Void\n    def_method(name) do -> U?\n      type.cast?(self)\n    end\n  end\nend");
}

/// `Kernel.name(...)` is the built-in function, wherever it is written
/// (docs/01 §1); another name is a method of the module object.
#[test]
fn kernel_functions_by_name() {
    ok("def puts(s: String) -> Void = Kernel.puts(\"[mine] \" + s)\nputs \"a\"");
    ok("class W\n  def self.run -> Void\n    Kernel.sleep(1.ms)\n    Kernel.exit(3)\n  end\nend");
    ok("x: String = Kernel.inspect");
    err("Kernel.nosuch(1)", "undefined method `nosuch`");
    // So no module method may take a built-in's name, overloads included;
    // other names and the instance side are as before.
    err(
        "extension Kernel\n  def self.puts(n: Int) -> Void = nil\nend",
        "`puts` is a built-in function: `Kernel.puts` always calls it; name the method otherwise",
    );
    ok("extension Kernel\n  def self.shout -> String = \"S\"\nend\nx: String = Kernel.shout");
}

/// `Date(text)` and `Time(text)` are built-in functions (#932), and the
/// classes keep their names everywhere else: the constant alone, before
/// `.` and `::`, in a type, a pattern, an argument, `is_a?` (with a space
/// before `(`, a parse error as for `Integer`: tests/diagnostics.rs). A
/// program's `def` of the signature hides the built-in; an extension
/// cannot give one.
#[test]
fn conversion_functions_beside_their_classes() {
    ok("d: Date = Date(\"2026-11-20\")\nt: Time = Time(\"2026-01-02T03:04:05Z\")\nx: Date = ::Date(\"2026-11-20\")\ny: Time = Kernel.Time(\"2026-01-02T03:04:05Z\")");
    ok("k: Type[Date] = Date\nd: Date = Date.parse(\"2026-11-20\")\ne: Date = Date::parse(\"2026-11-20\")\nv: Object = d\nb: Bool = v.is_a?(Date)\ncase v\nin Date => x then puts x\nelse nil\nend\ndef take(t: Type[Date]) -> String = t.name\nputs take(Date)");
    err("x: Int = Date(\"2026-11-20\")", "Date");
    ok("def Date(text: String) -> String = text\ns: String = Date(\"x\")\nd: Date = Kernel.Date(\"2026-11-20\")");
    ok("def Date(n: Int) -> String = n.to_s\ns: String = Date(3)\nd: Date = Date(\"2026-11-20\")");
    err(
        "extension Kernel\n  def self.Date(text: String) -> Date = Date.parse(text)\nend",
        "`Date` is a built-in function: `Kernel.Date` always calls it; name the method otherwise",
    );
}

/// A function an active `extension Kernel` gives (`def self.name`) is
/// found by a bare call and by `::name`, after `self`'s methods and the
/// program's functions (#885); a program's function of the name beside
/// it is an ambiguity at the call, as two extensions' of the same
/// parameters are; one of a built-in's name is refused where declared.
#[test]
fn kernel_extension_functions_are_found_bare() {
    let h = "module H\n  extension Kernel\n    def self.answer -> Int = 42\n    def self.twice(x: Int) -> Int = x * 2\n  end\nend\n";
    ok(&format!(
        "{h}using H\na: Int = answer + ::answer + Kernel.answer\ndef f(x: Int) -> Int = twice(x)\nclass C\n  def go -> Int = [1].map {{ |x| twice(x) }}.size + answer\nend"
    ));
    // Not where the extension is not active.
    err(
        &format!("{h}a: Int = answer"),
        "undefined local variable or method `answer` for main",
    );
    // A shareable block with parameters calls it without capturing the
    // `self` of a class that is not Shareable (the case of rotor#90).
    ok(&format!(
        "{h}using H\ndef run(&b: shareable (Int) -> Int) -> Int = b.call(1)\nclass C\n  @n: Int = 0\n  def go -> Int = run {{ |x| twice(x) }}\nend"
    ));
    // A method of `self`, or of a block's receiver, comes first.
    ok(&format!(
        "{h}using H\nclass C\n  def answer -> String = \"c\"\n  def go -> String = answer\nend\nclass D\n  def answer -> String = \"d\"\nend\nx: String = D.new.instance_exec {{ answer }}"
    ));
    // A program's function of the name: ambiguous, bare and as `::name`.
    let mine = format!("{h}def answer -> Int = 1\nusing H\n");
    let msg = "the call of `answer` is ambiguous: the function `answer() -> Int` and the function `Kernel.answer` that the extension of `Kernel` in `H` gives, active here, have one name; call the extension's as `Kernel.answer`, or rename one";
    err(&format!("{mine}a: Int = answer"), msg);
    err(&format!("{mine}a: Int = ::answer"), msg);
    ok(&format!("{mine}a: Int = Kernel.answer"));
    // A method of `self` of their signature hides both: no ambiguity,
    // in a class and in a block with a receiver (#898); one of another
    // signature hides neither.
    ok(&format!(
        "{mine}class C\n  def answer -> String = \"c\"\n  def go -> String = answer\nend\nclass Row\n  def answer -> String = \"row\"\nend\nx: String = Row.new.instance_exec {{ answer }}"
    ));
    err(
        &format!("{mine}class C\n  def answer(x: Int) -> Int = x\n  def go -> Int = answer\nend"),
        msg,
    );
    err(
        &format!("{mine}class Row\n  def answer(x: Int) -> Int = x\nend\nx: Int = Row.new.instance_exec {{ answer }}"),
        msg,
    );
    // Two extensions: overloads, refused with the same parameters.
    let two = "module G\n  extension Kernel\n    def self.answer -> Int = 1\n    def self.twice(x: String) -> String = x + x\n  end\nend\n";
    ok(&format!(
        "{h}{two}using H\nusing G\na: Int = twice(1)\nb: String = twice(\"s\")"
    ));
    // A private one is called bare only (as a private method is, on the
    // implicit receiver); a generic one infers its arguments.
    let p = "module P\n  extension Kernel\n    private def self.hidden -> Int = 1\n    def self.pick[T](x: T) -> T = x\n  end\nend\nusing P\n";
    ok(&format!(
        "{p}a: Int = hidden + ::hidden + pick(3)\nb: String = pick(\"s\")"
    ));
    err(&format!("{p}a: Int = Kernel.hidden"), "`hidden` is private");
    // A program's function beside a private one: ambiguous, bare and as
    // `::name`, and `Kernel.name` is not offered (#900).
    let mine_p = "module P\n  extension Kernel\n    private def self.hidden -> Int = 1\n  end\nend\ndef hidden -> Int = 2\nusing P\n";
    let msg_p = "the call of `hidden` is ambiguous: the function `hidden() -> Int` and the private function `hidden` that the extension of `Kernel` in `P` gives, active here, have one name; the extension's is called bare only, where it is active: rename the program's function, or make the call where the extension is not active";
    err(&format!("{mine_p}a: Int = hidden"), msg_p);
    err(&format!("{mine_p}a: Int = ::hidden"), msg_p);
    err(
        &format!("{h}{two}using H\nusing G\na: Int = answer"),
        "the call of `answer` is ambiguous: the extension of `Kernel` in `H` and the extension of `Kernel` in `G`, both active here, each define it with the same parameters; leave out one `using`",
    );
}

/// `Kernel`'s functions are no object's methods (docs/01 §1): a class's
/// method of one's name is its own, `super` does not reach the built-in,
/// and the prelude, which has no top-level object, calls them too.
#[test]
fn kernel_functions_are_no_methods() {
    ok("class C\n  def rand -> Int = 4\n  def go -> Int = rand\nend");
    ok("class C\n  def exit(status: Int = 0) -> Void = nil\nend");
    ok("x: Bool = 1.is_a?(Kernel)");
    err(
        "class C\n  def puts(*values: Object) -> Void = super(...)\nend",
        "no superclass method `puts`: `puts` is a built-in function, called as `Kernel.puts`",
    );
    err("x: Kernel = 3", "");
    // A class extension's module methods are found on the class object,
    // with the extension's type parameters and their bounds.
    ok("class K\nend\nextension K\n  def self.foo -> Int = 1\nend\nclass L < K\nend\nx: Int = K.foo + L.foo");
    let g = "class G[T]\n  @v: T\n  def initialize(@v: T); end\nend\nextension G[T]\n  def self.of(x: T) -> G[T] = G[T].new(x)\nend\nextension G[T <: Int]\n  def self.z -> Int = 1\nend\n";
    ok(&format!(
        "{g}a: G[Int] = G[Int].of(3)\nb: G[String] = G.of(\"s\")\nn: Int = G[Int].z"
    ));
    err(
        &format!("{g}n: Int = G[String].z"),
        "`z` requires T to be Int (found String)",
    );
    // Through a subclass, with the arguments it gives its superclass.
    let sub = "class SubI < G[Int]\n  def initialize; super(1); end\nend\nclass SubS < G[String]\n  def initialize; super(\"s\"); end\nend\n";
    ok(&format!("{g}{sub}a: G[Int] = SubI.of(3)\nn: Int = SubI.z"));
    err(
        &format!("{g}{sub}n: Int = SubS.z"),
        "`z` requires T to be Int (found String)",
    );
    // A top-level `def` an `Object` method of its signature hides from an
    // implicit call is said to be reached as `::name`; another overload
    // is not.
    warns(
        "def inspect -> String = \"x\"\np ::inspect",
        "call this `def` as `::inspect`",
    );
    ok("def inspect(n: Int) -> String = \"y\"\np inspect(1)");
    // No class or extension includes or extends `Kernel`.
    let mixin = "`Kernel` holds functions, not methods: call them as `puts` or `Kernel.puts`";
    err("class F\n  include Kernel\nend", mixin);
    err("class F\n  include Kernel\nend", mixin);
    err("module M\nend\nextension M\n  include Kernel\nend", mixin);
}

#[test]
fn an_override_keeps_the_names_callers_may_pass_by_keyword() {
    // tmp/repro/override-renames-positional.qz (docs/01 §3): a parameter
    // before `*` may be passed by keyword through the overridden method.
    err("class A\n  def f(x: Int, *, k: Int = 0) -> String = \"A#f #{x}\"\nend\nclass B < A\n  override def f(y: Int, *, k: Int = 0) -> String = \"B#f #{y}\"\nend\ndef call(a: A) -> String = a.f(x: 3)\nputs call(B.new)", "`f` renames parameter `x` to `y`; callers of `A#f`, which it overrides, may pass it as `x:`");
    // An implementation too.
    err(
        "module M\n  abstract def size_of(item: Int) -> Int\nend\nclass C\n  include M\n  def size_of(x: Int) -> Int = x\nend",
        "`size_of` renames parameter `item` to `x`",
    );
    // An operator takes no keyword argument (docs/01 §9), so its
    // parameters may be named anything.
    ok("class P\n  @v: Int\n  def initialize(@v: Int)\n  end\n  def v -> Int = @v\n  override def ==(o: Object) -> Bool = o.is_a?(P) && o.v == @v\n  override def hash -> Int = @v\nend\np P.new(1) == P.new(1)");
    err("p 1.==(other: 1)", "`==` takes no keyword arguments");
    // A setter is called by assignment, and a `Kernel` function is bound
    // where it is called: neither's parameters are passed by name.
    ok("class A\n  var @x: Int = 0\n  def x=(value: Int) -> Void\n    @x = value\n  end\nend\nclass B < A\n  override def x=(v: Int) -> Void\n    @x = v\n  end\nend");
    ok("class Logger\n  def rand(n: Int) -> Int = 4\n  def p(v: Int) -> Int = v\nend\nputs Logger.new.rand(3)");
    // A class method is named as one.
    err(
        "class A\n  def self.f(x: Int) -> Int = x\nend\nclass B < A\n  def self.f(y: Int) -> Int = y\nend",
        "callers of `A.f`, which it overrides, may pass it as `x:`",
    );
}

/// A splat gives the rest parameter only (docs/01 §9, #2071): the run time
/// binds its elements by position, so one written where a positional
/// parameter is not yet given could put an element of another type there,
/// or leave a required one without a value. The matrix: the parameter
/// before the rest required or defaulted; given before the splat or not;
/// the splat an array, a tuple or a literal; the call a function's, a
/// method's, `new`, `super` and `...`; then the calls accepted with the
/// parameter given first, the choice among overloads, and the
/// neighbours: a splat for a method without a rest, for a procedure's
/// `call` and for `yield`, each refused by a rule of its own.
#[test]
fn a_splat_gives_the_rest_parameter_only_2071() {
    let defs = "def req(a: Int, *xs: String) -> Int = a + xs.size
def opt(a: Int = 0, *xs: String) -> Int = a + xs.size
def two(a: Int, b: Int = 0, *xs: String) -> Int = a + b + xs.size
def only(*xs: String) -> Int = xs.size
class C
  def initialize(a: Int = 0, *xs: String)
  end
  def m(a: Int, *xs: String) -> Int = a + xs.size
end
arr: Array[String] = [\"x\"]
t: [String, String] = [\"y\", \"z\"]
it: [Int, String] = [1, \"z\"]
";
    let may = |call: &str, splat: &str, param: &str, sig: &str| {
        err(
            &format!("{defs}{call}"),
            &format!("{splat} may fill the parameter `{param}` of {sig}: a splat gives `*xs` only; pass `{param}` before it"),
        );
    };
    let req = "req(a: Int, *xs: String) -> Int";
    let opt = "opt(a: Int = ..., *xs: String) -> Int";
    let two = "two(a: Int, b: Int = ..., *xs: String) -> Int";
    // Not given before the splat: required, defaulted; array, tuple,
    // literal.
    may("p req(*arr)", "`*arr`", "a", req);
    may("p req(*t)", "`*t`", "a", req);
    may("p req(*[\"x\"])", "the splat", "a", req);
    may("p opt(*arr)", "`*arr`", "a", opt);
    may("p opt(*t)", "`*t`", "a", opt);
    // A tuple whose types would fit by position, too.
    may("p req(*it)", "`*it`", "a", req);
    // The first given, the second (defaulted) not.
    may("p two(1, *arr)", "`*arr`", "b", two);
    // Given by keyword, which comes after the splat.
    may("p req(*arr, a: 1)", "`*arr`", "a", req);
    // A method's, `new`'s, `super`'s.
    may(
        "p C.new.m(*arr)",
        "`*arr`",
        "a",
        "m(a: Int, *xs: String) -> Int",
    );
    may(
        "p C.new(*arr)",
        "`*arr`",
        "a",
        "initialize(a: Int = ..., *xs: String) -> Void",
    );
    may(
        "class D < C\n  override def m(a: Int, *xs: String) -> Int = super(*xs)\nend",
        "`*xs`",
        "a",
        "m(a: Int, *xs: String) -> Int",
    );
    // `...` of a method whose keyword-only parameter is the callee's
    // positional one.
    err(
        &format!("{defs}def w(*xs: String, a: Int) -> Int = req(...)"),
        "this `...` passes `*xs` to req(a: Int, *xs: String) -> Int, where it may fill the parameter `a`: pass the arguments explicitly, `a` before the splat",
    );
    // Given before the splat: accepted, with any number of splats and
    // arguments after.
    ok(&format!("{defs}p req(1, *arr)"));
    ok(&format!("{defs}p req(1, *t)"));
    ok(&format!("{defs}p opt(1, *arr, *t, \"w\")"));
    ok(&format!("{defs}p two(1, 2, *arr)"));
    ok(&format!("{defs}p only(*arr)"));
    ok(&format!("{defs}p only(*arr, *t)"));
    ok(&format!("{defs}p C.new(1, *arr)"));
    ok(&format!("{defs}p C.new.m(1, *t)"));
    ok(&format!(
        "{defs}def w(a: Int, *xs: String) -> Int = req(...)\np w(1, \"x\")"
    ));
    ok(&format!(
        "{defs}class D < C\n  override def m(a: Int, *xs: String) -> Int = super(a, *xs)\nend"
    ));
    // Among overloads the candidate is refused, and one whose rest takes
    // the whole splat is chosen (before #2071 the first was: `a` took the
    // splat's first element); with none left, each candidate's reason is
    // said.
    ok(&format!(
        "{defs}def ov(a: String, *xs: String) -> Int = 1\ndef ov(*xs: String) -> String = \"rest\"\ns: String = ov(*arr)"
    ));
    err(
        &format!("{defs}def ov(a: String, *xs: String) -> Int = 1\ndef ov(a: Int, *xs: String) -> Int = 2\np ov(*arr)"),
        "`*arr` may fill the parameter `a` of ov(a: String, *xs: String) -> Int",
    );
    err(
        &format!("{defs}def ov(a: String, *xs: String) -> Int = 1\ndef ov(a: Int, *xs: String) -> Int = 2\np ov(*arr)"),
        "`*arr` may fill the parameter `a` of ov(a: Int, *xs: String) -> Int",
    );
    // The element type is still the rest's.
    err(
        &format!("{defs}ns = [1]\np req(1, *ns)"),
        "argument `xs` of req(a: Int, *xs: String) -> Int expects Array[String] but found Array[Int]",
    );
    // The neighbours, refused by rules of their own.
    err(
        &format!("{defs}def g(a: Int, b: String) -> Int = a\np g(*arr)"),
        "does not take a variable number of arguments",
    );
    err(
        &format!("{defs}f = ->(a: String) {{ a.size }}\np f.call(*arr)"),
        "a procedure takes no `*splat`: its type gives each parameter, pass each argument",
    );
    err(
        &format!("{defs}def y(&blk: (String) -> Int) -> Int\n  yield *arr2\nend")
            .replace("arr2", "[\"x\"]"),
        "`yield` takes no `*splat`: the block's type gives each parameter, pass each value",
    );
    err(
        "xs: Array[Object] = [1]\nputs format(*xs, format: \"%d\")",
        "`*xs` may fill the parameter `format`",
    );
    // An operator takes no keyword argument in `super` either.
    err(
        "class Foo\n  override def ==(other: Object) -> Bool = super(other: other)\n  override def hash -> Int = 1\nend",
        "`==` takes no keyword arguments",
    );
    ok("class Foo\n  override def ==(other: Object) -> Bool = super(other)\n  override def hash -> Int = 1\nend");
    // A splatted tuple too, though its length is known (it was accepted
    // before #2071, checked against the rest's type alone).
    err(
        "def g(a: Int, b: Int = 0, *r: Int) -> Int = a + b\nt: [Int] = [1]\nputs g(*t, b: 2)",
        "`*t` may fill the parameter `a` of g(a: Int, b: Int = ..., *r: Int) -> Int: a splat gives `*r` only; pass `a` before it",
    );
    // A keyword-only parameter beside a splat is fine.
    ok("def k(*rest: Int, by: Int = 1) -> Int = rest.size * by\nys = [1, 2]\nputs k(*ys, by: 3)");
}

/// #1554 (decided 2026-12-08, (a)): a positional parameter may be passed
/// by keyword, so a method adding an optional one takes no call of a
/// method with a `**rest` (whose caller's `y:` goes into the rest), as one
/// adding an optional keyword-only parameter does not: no override, no
/// implementation (`World::takes_calls_of`). A `*rest` added is never
/// passed by keyword. The matrix: target (class, generic class, a module
/// a class includes, the class side) × added (an optional positional, a
/// `*rest`, an optional keyword-only parameter) × replaced (with a
/// `**rest`, without). Expected from the rule, not from a run: refused
/// exactly when the replaced method has a `**rest` and the added one is
/// not a `*rest`. (The union-table path reads the same relation through
/// `World::replaces`; fixture `added_positional_over_rest` runs the
/// module path's dispatch.)
#[test]
fn an_override_adds_no_optional_positional_beside_a_keyword_rest() {
    let refused = "replaces no inherited method";
    let reason =
        "it adds the parameter `y`, which a call of the inherited one passes as `y:` into `**o`";
    for (added, rest_ok) in [
        ("y: Int = 0, ", false),
        ("*ys: Int, ", true),
        ("*, y: Int = 0, ", false),
    ] {
        for with_rest in [true, false] {
            let (base, over) = if with_rest {
                (
                    "x: Int, **o: Int".to_string(),
                    format!("x: Int, {added}**o: Int"),
                )
            } else {
                (
                    "x: Int".to_string(),
                    format!("x: Int, {}", added.trim_end_matches(", ")),
                )
            };
            for (shape, src) in [
                (
                    "class",
                    format!("class A\n  def initialize; end\n  def m({base}) -> Int = 0\nend\nclass B < A\n  def initialize; end\n  override def m({over}) -> Int = 1\nend\n"),
                ),
                (
                    "generic class",
                    format!("class A[T]\n  def initialize; end\n  def m({base}) -> Int = 0\nend\nclass B[T] < A[T]\n  def initialize; end\n  override def m({over}) -> Int = 1\nend\n"),
                ),
                (
                    "module",
                    format!("module M\n  def m({base}) -> Int = 0\nend\nclass C\n  include M\n  def initialize; end\n  override def m({over}) -> Int = 1\nend\n"),
                ),
                (
                    "class side",
                    format!("class A\n  def self.m({base}) -> Int = 0\nend\nclass B < A\n  override def self.m({over}) -> Int = 1\nend\n"),
                ),
            ] {
                let errs = diagnostics(&src);
                let refuse = with_rest && !rest_ok;
                if refuse {
                    assert!(
                        errs.iter().any(|e| e.contains(refused)),
                        "{shape}, added {added:?}, with **rest: {src}\n{errs:?}"
                    );
                    if added.starts_with("y:") {
                        assert!(errs.iter().any(|e| e.contains(reason)), "{shape}: {errs:?}");
                    }
                } else {
                    assert!(errs.is_empty(), "{shape}, added {added:?}, with **rest {with_rest}: {src}\n{errs:?}");
                }
            }
        }
    }
    // An implementation, which #1533's (b) (a module's method over a
    // superclass's, refused at the include) does not cover: a module's
    // method adding `y` implements no abstract method with a `**rest`
    // (main ran `M#m` with an `Int` in its `String` parameter).
    err(
        "module M\n  def m(x: Int, y: String = \"\", **o: Int) -> String = \"M\"\nend\nabstract class A\n  abstract def m(x: Int, **o: Int) -> String\nend\nclass C < A\n  include M\n  def initialize; end\nend\ndef via_a(v: A) -> String = v.m(1, y: 2)\nputs via_a(C.new)\n",
        "`C` must implement `m` (abstract in `A`)",
    );
    // Without the `**rest`, it implements it.
    ok("module M\n  def m(x: Int, y: String = \"\") -> String = \"M\"\nend\nabstract class A\n  abstract def m(x: Int) -> String\nend\nclass C < A\n  include M\n  def initialize; end\nend\ndef via_a(v: A) -> String = v.m(1)\nputs via_a(C.new)\n");
}

#[test]
fn a_double_splat_supplies_only_kwrest() {
    // tmp/repro/dsplat-fills-named.qz (docs/01 §9): `b` stays an `Int`, its
    // default, and the hash's `b:` entry goes to `**kw`.
    ok("def h(a: Int, b: Int = 7, **kw: String) -> String = \"#{a} #{b + 1} #{kw}\"\nhh: Hash[Symbol, String] = {b: \"x\"}\nputs h(1, **hh)");
}

#[test]
fn the_module_extended_last_comes_first() {
    // docs/01 §6: as with include, the last module extended is looked up
    // first, statically as at run time.
    ok("class Animal\nend\nclass Dog < Animal\n  def bark -> String = \"woof\"\nend\nmodule First\n  def self.make -> Animal = Animal.new\nend\nmodule Second\n  def self.make -> Dog = Dog.new\nend\nclass Both\n  include First\n  include Second\nend\nputs Both.make.bark");
    err(
        "module First\n  def self.label -> Int = 1\nend\nmodule Second\n  def self.label -> String = \"s\"\nend\nclass Both\n  include First\n  include Second\nend",
        "`label` returns String but `First.label`, which it overrides, returns Int",
    );
}

/// `override` says a method replaces an inherited one (docs/01 §3, #552):
/// accepted where the method replaces one (a body, a native, an abstract
/// declaration, the class object's `Type#name`, a superclass's
/// `deinitialize`), with the visibility first, on operators and on a
/// re-abstraction; refused where it replaces nothing, with what keeps
/// it from replacing each inherited method of its name.
#[test]
fn override_says_a_method_replaces_an_inherited_one() {
    ok("module Describable\n  abstract def describe -> String\nend\nclass A\n  def f(x: Int) -> Int = x\n  override def to_s -> String = \"A\"\n  override def ==(other: Object) -> Bool = true\n  override def hash -> Int = 0\n  def self.make -> Int = 1\n  def deinitialize -> Void\n  end\nend\nclass B < A\n  include Describable\n  override def f(x: Int) -> Int = x + 1\n  override def to_s -> String = \"B\"\n  override def ==(other: Object) -> Bool = false\n  override def hash -> Int = 1\n  override def self.make -> Int = 2\n  override def self.name -> String = \"Bee\"\n  override def describe -> String = \"b\"\n  override def deinitialize -> Void\n    super\n  end\nend\nabstract class C < A\n  abstract override def f(x: Int) -> Int\nend");
    err(
        "class A\nend\nclass B < A\n  override def g -> Int = 1\nend",
        "`override def g`, but `B` inherits no method `g` to replace",
    );
    err(
        "class A\n  def f(x: Int) -> Int = x\nend\nclass B < A\n  override def f(x: String) -> Int = 1\nend",
        "`override def f(x: String)` replaces no inherited method: it would overload `A#f(x: Int) -> Int` (its parameter `x` takes String, not every Int)",
    );
    err(
        "class A\nend\nclass B < A\n  override def initialize\n  end\nend",
        "`initialize` takes no `override`: an `initialize` is no override of an inherited one (docs/14 §5)",
    );
    err(
        "override def top -> Int = 1",
        "`override def top`: a top-level `def` is a function, which replaces nothing (docs/01 §1)",
    );
    err(
        "class A\nend\nextension A\n  override def h -> Int = 2\nend",
        "`override def h`: an extension's own methods replace nothing (docs/01 §7)",
    );
    // An extension's own method takes no part in dispatch: a method
    // "over" it replaces nothing (`World::dispatched_overrides`), whether
    // the extension is of an included module or of a superclass.
    err(
        "module M\nend\nextension M\n  def f -> Int = 1\nend\nclass C\n  include M\n  override def f -> Int = 2\nend",
        "`override def f`, but `C` inherits no method `f` to replace",
    );
    err(
        "class B\nend\nextension B\n  def f -> Int = 1\nend\nclass C < B\n  override def f -> Int = 2\nend",
        "`override def f`, but `C` inherits no method `f` to replace",
    );
    // A subclass's class method taking an extension's witness's place
    // replaces the module's method the extension brought: accepted.
    ok("module M1\n  def self.make -> Self = new\nend\nclass F1\n  def initialize; end\nend\nextension F1\n  include M1\n  def self.make -> Self = raise \"ext\"\nend\nclass S1 < F1\n  def initialize; end\n  override def self.make -> Self = new\nend");
}

#[test]
fn methods_are_implemented_and_overridden_by_signature() {
    // tmp/repro/include-hides-superclass-*.qz: a module's method a class
    // includes over its superclass's of the same signature overrides it.
    err(
        "class A\n  @n: Int\n  def initialize(@n: Int)\n  end\n  def n -> Int = @n\nend\nclass B < A\n  def <(other: A) -> Int = 7\nend\nclass C < B\n  include Comparable[A]\n  def <=>(other: A) -> Int = 0\nend\ndef id(b: B) -> B = b\ndef m -> Int\n  x = id(C.new(5))\n  (x < A.new(1)) + 1\nend\nputs m",
        "`<` returns Bool but `B#<`, which it overrides in `C`, which includes `Comparable`, returns Int",
    );
    err(
        "class P\n  def sum -> String = \"p\"\nend\nclass X < P\n  include Enumerable[Int]\n  def each(&: (Int) -> Void) -> Void\n    yield(1)\n    yield(2)\n  end\nend\ndef id(p: P) -> P = p\ndef m -> Int\n  id(X.new).sum.size\nend\nputs m",
        "`sum` returns Int but `P#sum`, which it overrides in `X`, which includes `Enumerable`, returns String",
    );
    // tmp/repro/abstract-impl-*.qz: an abstract method is implemented by
    // signature, not by name.
    err("class V\n  include Comparable[V]\n  @n: Int\n  def initialize(@n: Int)\n  end\n  def n -> Int = @n\n  def <=>(other: Int) -> Int = n <=> other\nend\ndef m -> Int\n  a = V.new(1)\n  b = V.new(2)\n  (a < b) ? 1 : 0\nend\nputs m", "`V` must implement `<=>` (abstract in `Comparable`)");
    err("class Bag\n  include Enumerable[String]\n  def each(&: (Int) -> Void) -> Void\n    yield(1)\n  end\nend\ndef m -> Int\n  s = Bag.new.first\n  if s\n    s.size\n  else\n    0\n  end\nend\nputs m", "`Bag` must implement `each` (abstract in `Enumerable`)");
    // tmp/repro/module-body-typed-by-own-order.qz,
    // module-overrides-prelude-method.qz and
    // superclass-module-hidden-by-prelude.qz: a module's method over one
    // its includer's ancestors already have, `Object#to_s` among them.
    err("module G\n  def who -> String = \"G\"\nend\nmodule R\n  def who -> Int = 1\nend\nmodule H\n  include R\n  include G\n  def g -> String = who + \"!\"\nend\nclass X\n  include G\n  include H\nend\nputs X.new.g", "`who` returns Int but `G#who`, which it overrides in `X`, which includes `R`");
    err("module M\n  def to_s -> Int = 3\nend\nclass C\n  include M\nend\ndef f(x: Object) -> String = x.to_s + \"!\"\nputs f(C.new)", "`to_s` returns Int but `Object#to_s`, which it overrides in `C`, which includes `M`");
    err("module G\n  def between?(min: E, max: E) -> String = \"g\"\nend\nclass B\n  include G\nend\nclass E < B\n  include Comparable[E]\n  def <=>(other: E) -> Int = 0\nend\ndef id(v: B) -> B = v\ndef k -> String = id(E.new).between?(E.new, E.new) + \"!\"\nputs k", "`between?` returns Bool but `G#between?`, which it overrides in `E`, which includes `Comparable`");
    // An abstract method passes over to a concrete one further up, and a
    // module body's call reaches the implementation of its signature.
    ok("class A\n  @n: Int\n  def initialize(@n: Int)\n  end\n  def n -> Int = @n\n  def <=>(other: A) -> Int = n <=> other.n\nend\nclass C < A\n  include Comparable[A]\nend\ndef m -> Int\n  x = C.new(5)\n  y: A = x\n  (y <=> A.new(1)) + (x <=> A.new(1))\nend\nputs m");
    ok("class V\n  include Comparable[V]\n  @n: Int\n  def initialize(@n: Int)\n  end\n  def n -> Int = @n\n  def <=>(other: V) -> Int = n <=> other.n\nend\nclass W < V\n  @s: String\n  def initialize(@n: Int, @s: String)\n  end\n  def s -> String = @s\n  def <=>(other: W) -> Int = other.s.size\nend\ndef m -> Bool\n  a = V.new(1)\n  b = W.new(1, \"x\")\n  b < a\nend\nputs m");
}

#[test]
fn a_generic_module_is_included_with_one_set_of_arguments() {
    // tmp/repro/reinclude-other-args.qz (docs/02 §3).
    err(
        "abstract class P\n  include Enumerable[Int]\nend\nclass Q < P\n  include Enumerable[String]\n  def each(&: (String) -> Void) -> Void\n    yield \"x\"\n  end\nend",
        "`Q` already has `Enumerable[Int]` through `P`; a module is included with one set of type arguments",
    );
    // Through another include too; the same arguments again do nothing.
    err(
        "module M\n  include Comparable[Int]\nend\nclass C\n  include M\n  include Comparable[String]\n  def <=>(other: Int) -> Int = 0\n  def <=>(other: String) -> Int = 0\nend",
        "`C` already has `Comparable[Int]` through `M`",
    );
    ok("class A\n  include Comparable[A]\n  def <=>(other: A) -> Int = 0\nend\nclass B < A\n  include Comparable[A]\nend\nputs B.new < A.new");
}

#[test]
fn a_module_declares_no_initialize() {
    // tmp/repro/super-initialize-into-module.qz: `super` in `C#initialize`
    // reached `M#initialize`, leaving S's field unset (docs/01 §6).
    err(
        "module M\n  def initialize(x: Int)\n  end\nend\nclass S\n  @s: String\n  def initialize(x: Int)\n    @s = \"s\"\n  end\n  def s -> String = @s\nend\nclass C < S\n  include M\n  def initialize(x: Int)\n    super(x)\n  end\nend\nputs C.new(4).s + \"!\"",
        "a module cannot declare `initialize`: it is the class's; initialize fields in the including class",
    );
    err(
        "module M\n  def deinitialize\n  end\nend",
        "a module cannot declare `deinitialize`",
    );
    // A class method of the name is no constructor.
    ok("module M\n  def self.initialize -> Int = 1\nend");
}

/// A class method of the name and signature of a `Type` method replaces
/// it on the class's value, where a call through `k: Type` reaches it: it
/// is checked as an override (docs/01 §9).
#[test]
fn class_methods_override_types_methods() {
    err(
        "class A\n  override def self.name -> Int = 3\nend",
        "`name` returns Int but `Type#name`, which it overrides, returns String",
    );
    ok("class A\n  override def self.name -> String = \"a\"\n  override def self.inspect -> String = \"<A>\"\nend");
    // Another signature is an overload.
    ok("class A\n  def self.name(x: Int) -> Int = x\n  override def self.<=(o: Object) -> Bool = false\nend");
    // The rules of `nil?`, `is_a?` and `equal?` hold on the class side; a
    // `==` of another signature is an overload, which nothing calls with
    // other values (equality_takes_an_object), and one of `Type#==`'s an
    // override, checked as such (`Object#==` here).
    err(
        "class A\n  def self.==(o: Object) -> Int = 1\nend",
        "`==` returns Int but `Object#==`",
    );
    err(
        "class A\n  def self.nil? -> Bool = true\nend",
        "`nil?` cannot be redefined",
    );
    err(
        "class A\n  def self.equal?(o: Object) -> Bool = true\nend",
        "`equal?` cannot be redefined",
    );
    // So is a method of a module the class extends, which the runtime
    // finds there too; an extension's method takes no part in dispatch.
    err(
        "module M\n  def self.name -> Int = 3\nend\nclass A\n  include M\nend",
        "which it overrides in `A`, which includes `M`",
    );
    ok("extension Object\n  def describe -> String = \"obj\"\nend\nclass A\n  def self.describe -> Int = 3\nend");
    // No class method takes a `Cog` method's place (#730): a class
    // object is a `Cog` only as a cog root, whose class side never holds
    // one of a `Cog` method's name (#725 refuses the root's include of
    // such a module, and an extension of a root includes nothing). A
    // class's, whatever its kind or an extension's of it, is not paired.
    ok("class C\n  def initialize; end\n  def self.version -> Int = 3\n  def self.module_name -> Int = 4\nend");
    ok("abstract class A\n  def self.version -> Int = 1\nend\ndata P(x: Int)\n  def self.module_name -> Int = 2\nend\nenum E\n  variant V(x: Int)\n  def self.version -> Int = 5\nend\nclass D\nend\nextension D\n  def self.version -> Int = 6\nend");
    // Nor a module's: no root may include it (cogs.rs,
    // a_cog_roots_include_cannot_replace_a_cog_method), so it runs only on
    // the class objects of the classes and modules including it.
    ok("module M\n  def self.version -> Int = 3\nend\nclass A\n  include M\nend\nn: Int = A.version");
    ok("module M\n  def self.module_name -> Int = 3\nend\nmodule W\n  include M\nend\nn: Int = W.module_name");
}

#[test]
fn an_extended_module_overrides_the_superclass_class_method() {
    // On the class side an extended module's method comes before the
    // superclass's class methods (docs/01 §6): an override, checked.
    err(
        "module M\n  def self.label -> Int = 42\nend\nclass Shape\n  def self.label -> String = \"shape\"\nend\nclass A < Shape\n  include M\nend",
        "`label` returns Int but `Shape.label`, which it overrides in `A`, which includes `M`, returns String",
    );
    err(
        "module M[X]\n  def self.none(n: Int) -> X? = nil\nend\nclass Shape\n  def self.none(n: Int) -> Int? = nil\nend\nclass A < Shape\n  include M[String]\nend",
        "`none` returns String? but `Shape.none`, which it overrides in `A`, which includes `M`, returns Int?",
    );
    // A compatible one is refused too, as it would replace a body
    // (#1533).
    err(
        "module M\n  def self.label -> String = \"m\"\nend\nclass Shape\n  def self.label -> String = \"shape\"\nend\nclass A < Shape\n  include M\nend\nk: Type[Shape] = A\ns: String = k.label",
        "`include M` makes `M.label` replace `Shape.label`, which has a body: a module's method does not replace a superclass's; define `label` in `A` (it may call `super`), or rename it (#1533)",
    );
    err(
        "module M[X]\n  def self.make(x: X) -> X = x\nend\nclass Shape\n  def self.make(x: Int) -> Int = 0\nend\nclass A < Shape\n  include M[Int]\nend",
        "`include M` makes `M.make` replace `Shape.make`, which has a body",
    );
    // One that takes other arguments is an overload.
    ok("module M\n  def self.size(s: String) -> String = s\nend\nclass Shape\n  def self.size(n: Int) -> Int = n\nend\nclass A < Shape\n  include M\nend");
    // An own class method of the name that is an overload does not.
    err(
        "module M\n  def self.label -> Int = 42\nend\nclass Shape\n  def self.label -> String = \"shape\"\nend\nclass A < Shape\n  include M\n  def self.label(n: Int) -> String = \"a\"\nend",
        "`label` returns Int but `Shape.label`, which it overrides in `A`, which includes `M`",
    );
    // The class's own class method that overrides comes first: the
    // module's is not it.
    ok("module M\n  def self.label -> Object = 42\nend\nclass Shape\n  def self.label -> String = \"shape\"\nend\nclass A < Shape\n  include M\n  override def self.label -> String = \"a\"\nend");
}

#[test]
fn a_method_with_a_block_does_not_override_one_without() {
    // Overloads, not overrides: their types need not agree, and a call
    // without a block runs the one without (the runtime's relation too).
    no_warnings("class Shape\n  def self.label -> String = \"shape\"\n  def self.d -> String = label\nend\nclass A < Shape\n  def self.label(&b: () -> Int) -> Int = b.call\nend\np A.d");
    no_warnings("class Shape\n  def name -> String = \"s\"\nend\nclass A < Shape\n  def name(&b: (Int) -> Int) -> Int = b.call(1)\nend\np A.new.name");
    no_warnings("class Shape\n  def self.label(&b: () -> Int) -> Int = b.call\nend\nclass A < Shape\n  def self.label -> String = \"a\"\nend\np A.label");
}

#[test]
fn a_bare_super_forwards_the_parameters_themselves() {
    let a = "class A\n  def f(x: Int) -> Int = x + 1\nend\n";
    // Not a variable hiding the parameter's name where the `super` is.
    err(
        &format!("{a}class B < A\n  override def f(x: Int?) -> Int\n    r = 0\n    [1].each do |i|\n      x := 50\n      r = super(...)\n    end\n    r\n  end\nend"),
        "argument `x` of f(x: Int) -> Int expects Int but found Int?",
    );
    err(
        &format!("{a}class B < A\n  override def f(x: Int?) -> Int\n    case 5\n    in Int => x then super(...)\n    end\n  end\nend"),
        "argument `x` of f(x: Int) -> Int expects Int but found Int?",
    );
    err(
        &format!(
            "{a}class B < A\n  override def f(x: Int?) -> Int\n    [1].sum {{ |x| super(...) }}\n  end\nend"
        ),
        "argument `x` of f(x: Int) -> Int expects Int but found Int?",
    );
    // So one of another type there is fine.
    ok(&format!("{a}class B < A\n  override def f(x: Int) -> Int\n    r = 0\n    [1].each do |i|\n      x := \"s\"\n      r = super(...)\n    end\n    r\n  end\nend"));
    // The parameter as assigned and narrowed there.
    ok(&format!(
        "{a}class B < A\n  override def f(x: Int?) -> Int\n    x = 5\n    super(...)\n  end\nend"
    ));
    ok(&format!("{a}class B < A\n  override def f(x: Int?) -> Int\n    if x\n      super(...)\n    else\n      0\n    end\n  end\nend"));
}

/// #1445: a method with type parameters of its own and a same-named one
/// without, from two places of a class's ancestry, are paired as the
/// override relation pairs them when neither has any: the include pairs
/// (`World::include_overrides_on`) as the class's own methods' pairs.
/// Each ordered pair of places (the class `C`, a module it includes, a
/// module an extension of it includes, its superclass `P`, a module `P`
/// includes, a module an extension of `P` includes), for a class, a
/// generic class, an abstract superclass and the class side, with the
/// generic method's result the plain one's or another type, gets the
/// errors the same pair written without the type parameter gets. (The
/// pairs that check run in the fixture `builtins/generic_plain_pairs`,
/// interpreted and compiled.)
#[test]
fn generic_and_plain_methods_pair_as_plain_ones() {
    // (One cell: the generic method in place `g`, the plain one in `n`,
    // every name suffixed by `k`.)
    fn cell(g: &str, n: &str, k: usize, generic: bool, kind: &str, bad: bool) -> String {
        let sp = if kind == "static" { "self." } else { "" };
        let t = if kind == "generic" { "[T]" } else { "" };
        let meth = |place: &str| -> String {
            if place == g {
                let tp = if generic { "[U]" } else { "" };
                let ret = if bad {
                    "Int = 0".to_string()
                } else {
                    format!("String = \"{place}\"")
                };
                format!("  def {sp}who{tp}(n: Int) -> {ret}\n")
            } else if place == n {
                format!("  def {sp}who(n: Int) -> String = \"{place}\"\n")
            } else {
                String::new()
            }
        };
        let mut s = String::new();
        for m in ["MC", "EC", "MP", "EP"] {
            s += &format!("module {m}{k}{t}\n{}end\n", meth(m));
        }
        let abs = if kind == "abstract" { "abstract " } else { "" };
        s += &format!(
            "{abs}class P{k}{t}\n  def initialize; end\n  include MP{k}{t}\n{}end\nextension P{k}{t}\n  include EP{k}{t}\nend\n",
            meth("P")
        );
        let mut cm = meth("C");
        let inherited = |p: &str| matches!(p, "P" | "MP" | "EP");
        if !cm.is_empty() && (inherited(n) || inherited(g)) {
            cm = format!("  override {}", &cm[2..]);
        }
        s += &format!(
            "class C{k}{t} < P{k}{t}\n  def initialize; end\n  include MC{k}{t}\n{cm}end\nextension C{k}{t}\n  include EC{k}{t}\nend\n"
        );
        s
    }
    let places = ["C", "MC", "EC", "P", "MP", "EP"];
    let pairs: Vec<(&str, &str)> = places
        .iter()
        .flat_map(|g| {
            places
                .iter()
                .filter(move |n| *n != g)
                .map(move |n| (*g, *n))
        })
        .collect();
    assert_eq!(pairs.len(), 30);
    // (A checker run of a program grows faster than its size, #1628, and
    // one of 30 cells costs seconds: each target and result, and each
    // overload target, takes the pairs whose index is its own modulo 4,
    // so every pair is in two of the eight single-method groups, and the
    // groups go in two programs. All 300 cells are the pull request's
    // oracle, #1623. The cells are apart by their names: the generic
    // program's errors, in order, are the plain one's.)
    let singles: Vec<(&str, bool)> = ["class", "generic", "abstract", "static"]
        .into_iter()
        .flat_map(|kind| [(kind, false), (kind, true)])
        .collect();
    // Overload sets (#1624): both places hold `who(n: Int)` and an array
    // overload, `who[U](x: Array[U])` or, in the plain program,
    // `who(x: Array[Int])`. The plain overload pairs with the plain one
    // only: with another number of own type parameters, a type mentioning
    // them matches by type equality alone.
    fn overloads(g: &str, n: &str, k: usize, generic: bool, kind: &str) -> String {
        let abs_p = kind == "abstract";
        let arr = if generic {
            "[U](x: Array[U])"
        } else {
            "(x: Array[Int])"
        };
        let meths = |place: &str| -> String {
            if place != g && place != n {
                String::new()
            } else if abs_p && place == "P" {
                format!("  abstract def who(n: Int) -> String\n  abstract def who{arr} -> String\n")
            } else {
                format!(
                    "  def who(n: Int) -> String = \"{place}i\"\n  def who{arr} -> String = \"{place}a\"\n"
                )
            }
        };
        let mut s = String::new();
        for m in ["MC", "EC", "MP", "EP"] {
            s += &format!("module {m}{k}\n{}end\n", meths(m));
        }
        let abs = if abs_p { "abstract " } else { "" };
        s += &format!(
            "{abs}class P{k}\n  def initialize; end\n  include MP{k}\n{}end\nextension P{k}\n  include EP{k}\nend\n",
            meths("P")
        );
        let inherited = |p: &str| matches!(p, "P" | "MP" | "EP");
        let mut cm = meths("C");
        if !cm.is_empty() && (inherited(n) || inherited(g)) {
            cm = cm
                .lines()
                .map(|l| format!("  override {}\n", &l[2..]))
                .collect();
        }
        s += &format!(
            "class C{k} < P{k}\n  def initialize; end\n  include MC{k}\n{cm}end\nextension C{k}\n  include EC{k}\nend\n"
        );
        s
    }
    let ours =
        |j: usize| (pairs.iter().enumerate()).filter(move |(i, _)| (i + j).is_multiple_of(4));
    let program = |generic: bool, half: usize| -> String {
        let mut s = String::new();
        for (j, (kind, bad)) in singles.iter().enumerate() {
            if j % 2 == half {
                for (i, (g, n)) in ours(j) {
                    s += &cell(g, n, 30 * j + i, generic, kind, *bad);
                }
            }
        }
        let kind = ["class", "abstract"][half];
        for (i, (g, n)) in ours(8 + half) {
            s += &overloads(g, n, 30 * (8 + half) + i, generic, kind);
        }
        s
    };
    for half in [0, 1] {
        let plain = diagnostics(&program(false, half));
        // (Some cells are refused: the bad ones, and the pairs a missing
        // `override` or #1533 refuses.)
        assert!(plain.len() > 8, "{plain:#?}");
        assert_eq!(diagnostics(&program(true, half)), plain, "half {half}");
    }
}

/// #1445, decided 2026-12-09, (C): where two same-named methods of one
/// class's ancestry, from any places (the class, a module it includes, a
/// module an extension of it includes, the superclass and its modules),
/// do not pair and have another number of own type parameters, the later
/// one is refused where the pair is made (the class's own method, or the
/// include that brings the module's) if it takes every call of the other
/// for some arguments of its own type parameters (`replaces_for_some`
/// over them, the other's rigid; unsure refuses): a call on the class
/// would run one or the other by the type it is called through. Every
/// ordered pair of the six places for `f[U](x: Array[U])` beside
/// `f[U, V](x: Array[U])`; other renamings and 1 against 3 on the class,
/// include and extension include paths, both ways; quarz-lean's probes
/// of the rule; one error each. A plain method beside an ancestor's
/// generic one that takes not every call of it (`f(x: Int)` below
/// `f[U](x: U)`) stays two methods (#1624), as `f(x: Int)` below
/// `f(x: Object)` does.
#[test]
fn the_same_parameters_with_another_number_of_type_parameters_are_refused() {
    fn cell(g: &str, n: &str, k: usize, other: &str) -> String {
        let meth = |place: &str| -> String {
            if place == g {
                format!("  def f[U](x: Array[U]) -> String = \"{place}\"\n")
            } else if place == n {
                format!("  def f{other} -> String = \"{place}\"\n")
            } else {
                String::new()
            }
        };
        let mut s = String::new();
        for m in ["MC", "EC", "MP", "EP"] {
            s += &format!("module {m}{k}\n{}end\n", meth(m));
        }
        s += &format!(
            "class P{k}\n  def initialize; end\n  include MP{k}\n{}end\nextension P{k}\n  include EP{k}\nend\n",
            meth("P")
        );
        s += &format!(
            "class C{k} < P{k}\n  def initialize; end\n  include MC{k}\n{}end\nextension C{k}\n  include EC{k}\nend\n",
            meth("C")
        );
        s
    }
    let places = ["C", "MC", "EC", "P", "MP", "EP"];
    let mut program = String::new();
    let mut cells = 0;
    for g in places {
        for n in places {
            if g != n {
                program += &cell(g, n, cells, "[U, V](x: Array[U])");
                cells += 1;
            }
        }
    }
    let errs = diagnostics(&program);
    assert_eq!(errs.len(), 30, "{errs:#?}");
    assert!(
        errs.iter().all(|e| e.contains("every call of")
            && (e.contains("another number of type parameters (1, where it has 2)")
                || e.contains("another number of type parameters (2, where it has 1)"))),
        "{errs:#?}"
    );
    assert!(
        errs.iter().any(|e| e.starts_with("`C2#f[U](x: Array[U]) -> String` takes every call of `P2#f[U, V](x: Array[U]) -> String`, which `C2` inherits (with U = U), but has another number of type parameters (1, where it has 2), so it does not override it: a call on a `C2` would run one or the other by the type it is called through. Give them as many type parameters, or one of them another name")),
        "{errs:#?}"
    );
    // The other renamings, and 1 against 3: the class's own method against
    // its superclass's, a module the class includes against the class's,
    // one an extension's include brings against the class's; both ways.
    let mut program = String::new();
    let mut cells = 0;
    for other in [
        "[V, U](x: Array[U])",
        "[U, V](x: Array[V])",
        "[V, W, U](x: Array[U])",
    ] {
        for (a, b) in [("C", "P"), ("MC", "C"), ("EC", "C")] {
            for (g, n) in [(a, b), (b, a)] {
                program += &cell(g, n, cells, other);
                cells += 1;
            }
        }
    }
    let errs = diagnostics(&program);
    assert_eq!(errs.len(), 18, "{errs:#?}");
    assert!(
        errs.iter().any(|e| e.starts_with("`include MC3` brings `MC3#f[V, U](x: Array[U]) -> String` beside `C3#f[U](x: Array[U]) -> String`, and `")),
        "{errs:#?}"
    );
    assert!(
        errs.iter()
            .any(|e| e.contains("(3, where it has 1)") || e.contains("(1, where it has 3)")),
        "{errs:#?}"
    );
    // Refused: a generic method beside a narrower plain one of an
    // ancestor (it takes every call of it), in the class, through a module
    // the class includes, through an extension's include.
    let errs = diagnostics("class A\n  def f(x: Int) -> String = \"A#{x}\"\nend\nclass B < A\n  def f[U](x: U) -> String = \"B#{x}\"\nend\nmodule M\n  def f(x: Int) -> String = \"M#{x}\"\nend\nclass C\n  include M\n  def f[U](x: U) -> String = \"C#{x}\"\nend\nmodule N\n  def f(x: Int) -> String = \"N#{x}\"\nend\nclass D\n  def f[U](x: U) -> String = \"D#{x}\"\nend\nextension D\n  include N\nend\n");
    assert_eq!(errs.len(), 3, "{errs:#?}");
    assert!(
        errs.iter().all(|e| e.contains("every call of")),
        "{errs:#?}"
    );
    // quarz-lean's probes of the rule (#1623's review, 2026-12-09), called
    // through function parameters: refused where the later method takes
    // every call of the other for some arguments of its own (`U = Object`
    // in `f[U](x: U, y: U)` against `f[U, V](x: U, y: V)`), accepted where
    // it takes not every one.
    let errs = diagnostics("class A_t0\n  def initialize; end\n  def f[U](x: Array[U]) -> String = \"A_t0\"\nend\nclass B_t0 < A_t0\n  def initialize; end\n  def f[U, V](x: Array[U]) -> String = \"B_t0\"\nend\ndef ta_t0(a: A_t0) -> String = [a.f([1]),a.f[Int]([1])].join(\" \")\ndef tb_t0(b: B_t0) -> String = [b.f([1]),b.f[Int]([1])].join(\" \")\nclass A_t1\n  def initialize; end\n  def f[U](x: Array[U]) -> String = \"A_t1\"\nend\nclass B_t1 < A_t1\n  def initialize; end\n  def f[U, V](x: U) -> String = \"B_t1\"\nend\ndef ta_t1(a: A_t1) -> String = [a.f([1]),a.f[Int]([1])].join(\" \")\ndef tb_t1(b: B_t1) -> String = [b.f([1]),b.f[Int]([1])].join(\" \")\nclass A_t2\n  def initialize; end\n  def f[U <: Int](x: U) -> String = \"A_t2\"\nend\nclass B_t2 < A_t2\n  def initialize; end\n  def f[U, V](x: U) -> String = \"B_t2\"\nend\ndef ta_t2(a: A_t2) -> String = [a.f(1),a.f[Int](1)].join(\" \")\ndef tb_t2(b: B_t2) -> String = [b.f(1),b.f[Int](1)].join(\" \")\nclass A_t3\n  def initialize; end\n  def f[U](x: U, y: U) -> String = \"A_t3\"\nend\nclass B_t3 < A_t3\n  def initialize; end\n  def f[U, V](x: U, y: V) -> String = \"B_t3\"\nend\ndef ta_t3(a: A_t3) -> String = [a.f(1, 2),a.f[Int](1, 2)].join(\" \")\ndef tb_t3(b: B_t3) -> String = [b.f(1, 2),b.f[Int](1, 2)].join(\" \")\nclass A_t5\n  def initialize; end\n  def f[U](x: U) -> String = \"A_t5\"\nend\nclass B_t5 < A_t5\n  def initialize; end\n  def f[U, V](x: U, y: Int = 0) -> String = \"B_t5\"\nend\ndef ta_t5(a: A_t5) -> String = [a.f(1),a.f[Int](1)].join(\" \")\ndef tb_t5(b: B_t5) -> String = [b.f(1),b.f[Int](1)].join(\" \")\nclass A_t8\n  def initialize; end\n  def f[U](x: Array[U]) -> String = \"A_t8\"\nend\nclass B_t8 < A_t8\n  def initialize; end\n  def f[U, V](x: Array[U] | Nil) -> String = \"B_t8\"\nend\ndef ta_t8(a: A_t8) -> String = [a.f([1]),a.f[Int]([1])].join(\" \")\ndef tb_t8(b: B_t8) -> String = [b.f([1]),b.f[Int]([1])].join(\" \")\nclass A_t9\n  def initialize; end\n  def f[U](x: Array[U]) -> String = \"A_t9\"\nend\nclass B_t9 < A_t9\n  def initialize; end\n  def f[U, V](x: Array[U], *r: Int) -> String = \"B_t9\"\nend\ndef ta_t9(a: A_t9) -> String = [a.f([1]),a.f[Int]([1])].join(\" \")\ndef tb_t9(b: B_t9) -> String = [b.f([1]),b.f[Int]([1])].join(\" \")\nclass A_t12\n  def initialize; end\n  def f[U](x: Int, k: U) -> String = \"A_t12\"\nend\nclass B_t12 < A_t12\n  def initialize; end\n  def f[U, V](x: Int, k: U, j: V = nil) -> String = \"B_t12\"\nend\ndef ta_t12(a: A_t12) -> String = [a.f(1, 2)].join(\" \")\ndef tb_t12(b: B_t12) -> String = [b.f(1, 2)].join(\" \")\nclass A_u2\n  def initialize; end\n  def f[U <: Int](x: U) -> String = \"A_u2\"\nend\nclass B_u2 < A_u2\n  def initialize; end\n  def f[U, V](x: U) -> String = \"B_u2\"\nend\ndef ta_u2(a: A_u2) -> String = [a.f(1),a.f[Int](1)].join(\" \")\ndef tb_u2(b: B_u2) -> String = [b.f(1),b.f[Int](1)].join(\" \")\nclass A_u3\n  def initialize; end\n  def f[U](x: U, y: U) -> String = \"A_u3\"\nend\nclass B_u3 < A_u3\n  def initialize; end\n  def f[U, V](x: U, y: V) -> String = \"B_u3\"\nend\ndef ta_u3(a: A_u3) -> String = [a.f(1, \"s\"),a.f(1, 2)].join(\" \")\ndef tb_u3(b: B_u3) -> String = [b.f(1, \"s\"),b.f(1, 2)].join(\" \")\nclass A_u4\n  def initialize; end\n  def f[U](x: Array[U], y: Int) -> String = \"A_u4\"\nend\nclass B_u4 < A_u4\n  def initialize; end\n  def f[U, V](x: Array[U], y: Int | V) -> String = \"B_u4\"\nend\ndef ta_u4(a: A_u4) -> String = [a.f([1], 2),a.f[Int]([1], 2)].join(\" \")\ndef tb_u4(b: B_u4) -> String = [b.f([1], 2),b.f[Int]([1], 2)].join(\" \")\nclass A_u5\n  def initialize; end\n  def f[U](x: U) -> String = \"A_u5\"\nend\nclass B_u5 < A_u5\n  def initialize; end\n  def f[U, V <: Int](x: U | V) -> String = \"B_u5\"\nend\ndef ta_u5(a: A_u5) -> String = [a.f(1),a.f(\"s\")].join(\" \")\ndef tb_u5(b: B_u5) -> String = [b.f(1),b.f(\"s\")].join(\" \")\nclass A_u6\n  def initialize; end\n  def f[U, V](x: U, y: V) -> String = \"A_u6\"\nend\nclass B_u6 < A_u6\n  def initialize; end\n  def f[U](x: U, y: U) -> String = \"B_u6\"\nend\ndef ta_u6(a: A_u6) -> String = [a.f(1, 2),a.f[Int, Int](1, 2)].join(\" \")\ndef tb_u6(b: B_u6) -> String = [b.f(1, 2),b.f[Int, Int](1, 2)].join(\" \")\nclass A_v1\n  def initialize; end\n  def f(x: Object) -> String = \"A_v1\"\nend\nclass B_v1 < A_v1\n  def initialize; end\n  def f[U](x: U) -> String = \"B_v1\"\nend\ndef ta_v1(a: A_v1) -> String = [a.f(1),a.f(\"s\")].join(\" \")\ndef tb_v1(b: B_v1) -> String = [b.f(1),b.f(\"s\")].join(\" \")\nclass A_v2\n  def initialize; end\n  def f(x: Int | String) -> String = \"A_v2\"\nend\nclass B_v2 < A_v2\n  def initialize; end\n  def f[U](x: U) -> String = \"B_v2\"\nend\ndef ta_v2(a: A_v2) -> String = [a.f(1)].join(\" \")\ndef tb_v2(b: B_v2) -> String = [b.f(1)].join(\" \")\nclass A_v3\n  def initialize; end\n  def f(x: Array[Object]) -> String = \"A_v3\"\nend\nclass B_v3 < A_v3\n  def initialize; end\n  def f[U](x: Array[U]) -> String = \"B_v3\"\nend\ndef ta_v3(a: A_v3) -> String = [a.f([1])].join(\" \")\ndef tb_v3(b: B_v3) -> String = [b.f([1])].join(\" \")\nclass A_v4\n  def initialize; end\n  def f(x: Int) -> String = \"A_v4\"\nend\nclass B_v4 < A_v4\n  def initialize; end\n  def f[U](x: U) -> String = \"B_v4\"\nend\ndef ta_v4(a: A_v4) -> String = [a.f(1)].join(\" \")\ndef tb_v4(b: B_v4) -> String = [b.f(1)].join(\" \")\nclass A_v5\n  def initialize; end\n  def f(x: Int, y: Object) -> String = \"A_v5\"\nend\nclass B_v5 < A_v5\n  def initialize; end\n  def f[U](x: U, y: U) -> String = \"B_v5\"\nend\ndef ta_v5(a: A_v5) -> String = [a.f(1, 2)].join(\" \")\ndef tb_v5(b: B_v5) -> String = [b.f(1, 2)].join(\" \")\nclass A_v6\n  def initialize; end\n  def f(x: Int?) -> String = \"A_v6\"\nend\nclass B_v6 < A_v6\n  def initialize; end\n  def f[U](x: U) -> String = \"B_v6\"\nend\ndef ta_v6(a: A_v6) -> String = [a.f(1),a.f(nil)].join(\" \")\ndef tb_v6(b: B_v6) -> String = [b.f(1),b.f(nil)].join(\" \")\n");
    assert_eq!(errs.len(), 19, "{errs:#?}");
    assert!(
        errs.iter().all(|e| e.contains("every call of")),
        "{errs:#?}"
    );
    ok("class A_t11\n  def initialize; end\n  def f[U](x: Array[U]) -> String = \"A_t11\"\nend\nclass B_t11 < A_t11\n  def initialize; end\n  def f(x: Array[Int]) -> String = \"B_t11\"\nend\ndef ta_t11(a: A_t11) -> String = [a.f([1]),a.f[Int]([1])].join(\" \")\ndef tb_t11(b: B_t11) -> String = [b.f([1]),b.f[Int]([1])].join(\" \")\nclass A_u1\n  def initialize; end\n  def f(x: Object) -> String = \"A_u1\"\nend\nclass B_u1 < A_u1\n  def initialize; end\n  def f(x: Int) -> String = \"B_u1\"\nend\ndef ta_u1(a: A_u1) -> String = [a.f(1)].join(\" \")\ndef tb_u1(b: B_u1) -> String = [b.f(1)].join(\" \")\nclass A_u7\n  def initialize; end\n  def f[U](x: U, y: U) -> String = \"A_u7\"\nend\nclass B_u7 < A_u7\n  def initialize; end\n  override def f[U](x: U, y: Object) -> String = \"B_u7\"\nend\ndef ta_u7(a: A_u7) -> String = [a.f(1, 2)].join(\" \")\ndef tb_u7(b: B_u7) -> String = [b.f(1, 2)].join(\" \")\n");
    // Accepted: a plain method below an ancestor's generic one it takes
    // not every call of (#1624: compared as they are, as the plain
    // `f(x: Object)` above `f(x: Int)`).
    ok("class A\n  def f[U](x: U) -> String = \"A\"\nend\nclass B < A\n  def f(x: Int) -> String = \"B\"\nend\n");
}

/// #602's solver (`World::replaces_for_some`), for a class's and a
/// method's own type parameters alike: a parameter bound only from below
/// whose binding fails a declared bound that mentions no parameter rules
/// every choice out (`U <: String & Comparable[U]` against `Int`), whatever
/// the other bounds are (`T <: Comparable[T]` beside it); where every
/// failing bound mentions a parameter (F-bounded `U <: Box[U]`, `U <: T`,
/// `U <: V`), or the lower bound is a solvable parameter, another choice
/// may meet them, and the pair is refused as unsure (#1623's review).
#[test]
fn a_lower_binding_rules_out_every_choice_only_under_closed_bounds() {
    let errs = diagnostics("module Box_f01[T]\nend\nclass K_f01\n  include Box_f01[K_f01]\n  def initialize; end\nend\nclass SubK_f01 < K_f01\n  def initialize; end\nend\nclass P_f01\n  def initialize; end\n  def f(x: SubK_f01) -> String = \"P_f01\"\nend\nclass Q_f01 < P_f01\n  def initialize; end\n  def f[U <: Box_f01[U]](x: U) -> String = \"Q_f01\"\nend\nclass K_f02\n  def initialize; end\nend\nclass SubK_f02 < K_f02\n  def initialize; end\nend\nclass P_f02\n  def initialize; end\n  def f(x: SubK_f02, y: Int) -> String = \"P_f02\"\nend\nclass C_f02[T] < P_f02\n  def initialize; end\n  def f[U <: T](x: U, y: T) -> String = \"C_f02\"\nend\nclass K_f03\n  def initialize; end\nend\nclass SubK_f03 < K_f03\n  def initialize; end\nend\nclass P_f03\n  def initialize; end\n  def f(x: SubK_f03, y: Int) -> String = \"P_f03\"\nend\nclass Q_f03 < P_f03\n  def initialize; end\n  def f[V, U <: V](x: U, y: V) -> String = \"Q_f03\"\nend\nmodule Box_f09[T]\nend\nclass K_f09\n  include Box_f09[K_f09]\n  def initialize; end\nend\nclass SubK_f09 < K_f09\n  def initialize; end\nend\nclass P_f09\n  def self.f(x: SubK_f09) -> String = \"P_f09\"\nend\nclass Q_f09 < P_f09\n  def self.f[U <: Box_f09[U]](x: U) -> String = \"Q_f09\"\nend\n\nmodule Box_f10[T]\nend\nclass K_f10\n  include Box_f10[K_f10]\n  def initialize; end\nend\nclass SubK_f10 < K_f10\n  def initialize; end\nend\nmodule M_f10[X]\n  def g(x: X) -> String = \"M_f10\"\nend\nclass P_f10\n  def initialize; end\n  def g(x: SubK_f10) -> String = \"P_f10\"\nend\nclass C_f10[T <: Box_f10[T]] < P_f10\n  def initialize; end\n  include M_f10[T]\nend\nclass P_g01[T]\n  def initialize; end\n  def f(x: T) -> String = \"P_g01\"\nend\nclass C_g01[T] < P_g01[T]\n  def initialize; end\n  def f[U <: String](x: U) -> String = \"C_g01\"\nend\n");
    assert_eq!(errs.len(), 6, "{errs:#?}");
    ok("class P_g07\n  def initialize; end\n  def f(x: Int) -> String = \"P_g07\"\nend\nclass Q_g07 < P_g07\n  def initialize; end\n  def f[U <: String & Comparable[U]](x: U) -> String = \"Q_g07\"\nend\nclass P_f04\n  def initialize; end\n  def f(x: Int) -> String = \"P_f04\"\nend\nclass Q_f04 < P_f04\n  def initialize; end\n  def f[U <: String, V <: Comparable[V]](x: U) -> String = \"Q_f04\"\nend\nclass P_f05\n  def initialize; end\n  def f(x: Int) -> String = \"P_f05\"\nend\nclass C_f05[T <: Comparable[T]] < P_f05\n  def initialize; end\n  def f[U <: String](x: U) -> String = \"C_f05\"\nend\nmodule M_f06[X]\n  def g(x: X) -> String = \"M_f06\"\nend\nclass P_f06\n  def initialize; end\n  def g(x: Int) -> String = \"P_f06\"\nend\nclass C_f06[T <: Comparable[T], X <: String] < P_f06\n  def initialize; end\n  include M_f06[X]\nend\nmodule M_f07[X]\n  def g(x: X) -> String = \"M_f07\"\nend\nclass P_f07\n  def initialize; end\n  def g(x: Int) -> String = \"P_f07\"\nend\nclass C_f07[T, X <: String] < P_f07\n  def initialize; end\n  include M_f07[X]\nend\n");
}

#[test]
fn an_override_keeps_its_type_parameters_bounds_as_wide() {
    // A call through the overridden method may pass any type its bounds
    // admit.
    let shapes = "class Shape\n  def area -> Int = 1\nend\nclass Square < Shape\nend\n";
    err(
        &format!("{shapes}class A\n  def f[T](x: T) -> Int = 0\nend\nclass B < A\n  def f[T <: Shape](x: T) -> Int = x.area + 10\nend"),
        "`f` bounds its type parameter `T` by Shape, but `A#f`, which it overrides, admits any type",
    );
    err(
        &format!("{shapes}class A\n  def f[T <: Shape](x: T) -> Int = 0\nend\nclass B < A\n  def f[T <: Square](x: T) -> Int = 1\nend"),
        "`f` bounds its type parameter `T` by Square, but `A#f`, which it overrides, admits Shape",
    );
    err(
        &format!("{shapes}class A\n  def k[U >: Square](x: U) -> Int = 0\nend\nclass B < A\n  def k[U >: Shape](x: U) -> Int = 1\nend"),
        "`k` gives its type parameter `U` the lower bound Shape",
    );
    // An implementation of an abstract method too.
    err(
        &format!("{shapes}module Sized\n  abstract def size_of[T](x: T) -> Int\nend\nclass C\n  include Sized\n  def size_of[T <: Shape](x: T) -> Int = 3\nend"),
        "`size_of` bounds its type parameter `T` by Shape",
    );
    // A bound every type meets narrows nothing.
    ok("class A\n  def f[T](x: T) -> Int = 0\nend\nclass B < A\n  override def f[T <: Object?](x: T) -> Int = 1\nend");
    // A superclass's method implementing an included module's abstract
    // one: their type parameters are matched in order.
    ok("module M\n  abstract def h[T <: Comparable[T]](x: T, y: T) -> Bool\nend\nclass A\n  def h[T <: Comparable[T]](x: T, y: T) -> Bool = x < y\nend\nclass C < A\n  include M\nend");
    ok("module M\n  abstract def h[T](x: T, y: T) -> Bool\nend\nclass A\n  def h[T](x: T, y: T) -> Bool = true\nend\nclass C < A\n  include M\nend");
    // An included module's abstract method does not replace the
    // superclass's that implements it: a wider bound there is fine, a
    // narrower one is refused at the implementation.
    ok("module Picker\n  abstract def pick[T <: Comparable[T]](x: T, y: T) -> T\nend\nclass First\n  def pick[T](x: T, y: T) -> T = x\nend\nclass C < First\n  include Picker\nend\np C.new.pick(1, 2)");
    err(
        &format!("{shapes}module M\n  abstract def f[T <: Shape](x: T) -> Int\nend\nclass A\n  def f[T <: Square](x: T) -> Int = x.area\nend\nclass C < A\n  include M\nend"),
        "`f` bounds its type parameter `T` by Square, but `M#f`, which it overrides, admits Shape",
    );
    // A wider bound, the same one (renamed), F-bounded, or none.
    no_warnings(&format!("{shapes}class A\n  def f[T <: Square](x: T) -> Int = x.area\n  def g[T <: Shape](x: T) -> Int = x.area\n  def h[T <: Comparable[T]](x: T, y: T) -> Bool = x < y\n  def k[U >: Square](x: U) -> Int = 0\nend\nclass B < A\n  override def f[T <: Shape](x: T) -> Int = x.area + 1\n  override def g[U <: Shape](x: U) -> Int = x.area + 2\n  override def h[T <: Comparable[T]](x: T, y: T) -> Bool = x > y\n  override def k[U](x: U) -> Int = 1\nend"));
}

#[test]
fn a_rescue_variable_reassigned_after_a_closure_captured_it() {
    // tmp/repro/rescue-var-late-closure.qz: the closure reads `e` when
    // called, after the clause reassigned it.
    err("class A < StandardError\n  @n: Int = 41\n  def a -> Int = @n + 1\nend\nclass B < StandardError\n  @s: String = \"str\"\n  def s -> String = @s\nend\nbegin\n  raise A.new(\"a\")\nrescue A, B => e\n  if e.is_a?(A)\n    f = -> { e.a }\n    e = B.new(\"b\")\n    p f.call\n  end\nend", "undefined method `a` for B");
    // A clause that runs again rebinds its one variable: in a loop, or by
    // `retry`.
    err("class A < StandardError\n  @n: Int = 41\n  def a -> Int = @n + 1\nend\nclass B < StandardError\n  @s: String = \"str\"\n  def s -> String = @s\nend\ng: (() -> Int)? = nil\ni = 0\nwhile i < 2\n  begin\n    if i == 0\n      raise A.new(\"a\")\n    else\n      raise B.new(\"b\")\n    end\n  rescue A, B => e\n    if e.is_a?(A)\n      g = -> { e.a }\n    end\n    if e.is_a?(B)\n      p g.call if g\n    end\n  end\n  i += 1\nend", "undefined method `a` for B");
    err("class A < StandardError\n  @n: Int = 41\n  def a -> Int = @n + 1\nend\nclass B < StandardError\n  @s: String = \"str\"\n  def s -> String = @s\nend\ni = 0\nf: (() -> Int)? = nil\nbegin\n  i += 1\n  if i == 1\n    raise A.new(\"a\")\n  else\n    raise B.new(\"b\") if i == 2\n  end\nrescue A, B => e\n  if e.is_a?(A)\n    f = -> { e.a }\n  end\n  retry if i < 2\nend\np f.call if f", "undefined method `a` for B");
}

/// #1017: a block parameter is the block's own variable, hiding an outer
/// local of its name (docs/01): it does not count as an assignment of the
/// outer local, whose narrowing an earlier closure keeps. A block that
/// assigns its own parameter, and an outer local assigned after a closure
/// captured it, still lose theirs.
#[test]
fn a_block_parameter_does_not_reassign_an_outer_local() {
    let twice = "def twice(&b: () -> Int) -> Int = b.call * 2\ndef later(&b: () -> Int) -> (() -> Int) = b\n";
    no_warnings(&format!("{twice}def f(a: Int?, xs: Array[String]) -> Int\n  n = 0\n  if x = a\n    n = twice {{ x + 1 }}\n  end\n  n + (xs.all? {{ |x| x.empty? }} ? 1 : 0)\nend\np f(1, [\"a\"])"));
    err(&format!("{twice}def g(a: Int?) -> Int\n  x = a\n  if x\n    f = later {{ x + 1 }}\n    x = nil\n    return f.call\n  end\n  0\nend"), "undefined method `+` for Nil");
    err(&format!("{twice}def h(xs: Array[Int?]) -> Int\n  n = 0\n  xs.each do |x|\n    if x\n      f = later {{ x + 1 }}\n      x = nil\n      n = f.call\n    end\n  end\n  n\nend"), "undefined method `+` for Nil");
}

#[test]
fn a_field_handle_is_made_by_def_field_or_field_ref_only() {
    // docs/14 §5: a handle names a field it reads in place.
    err(
        "r = Meta::FieldRef[Int, Int].new",
        "a `Meta::FieldRef` is made by `def_field` or `field_ref`",
    );
    err(
        "class Mine[T, U] < Meta::FieldRef[T, U]\nend",
        "`Meta::FieldRef` cannot be subclassed",
    );
    err(
        "class B\nend\ndef outside(r: Meta::FieldRef[B, Int], b: B) -> Int = r.get(b)",
        "a `Meta::FieldRef` is read only in a block given to `def_method`",
    );
}

/// #1213: a `Task::Local` key's identity is its `@id`, which only
/// `Task::Local.new` gives. Each way a program could give a key another's
/// is refused.
#[test]
fn a_task_local_key_is_made_by_new_only() {
    err(
        "class Mine[T <: Shareable] < Task::Local[T]\nend",
        "`Task::Local` cannot be subclassed: a key is made by `Task::Local.new`, which gives it its identity",
    );
    // An extension writes no field, declares no `initialize`, runs no
    // `static` statement; nothing reopens the prelude's class.
    err(
        "extension Task::Local[T]\n  def forge(i: Int) -> Void\n    @id = i\n  end\nend",
        "field `@id` is immutable; declare it with `var` or assign it in `initialize`",
    );
    err(
        "extension Task::Local[T]\n  def initialize(@default: T, x: Int)\n    @id = x\n  end\nend",
        "an extension cannot define `initialize`: objects are made by their class's own",
    );
    err(
        "extension Task::Local[T]\n  static def_field(:extra, Int, 0)\nend",
        "only methods and `include` are allowed in an extension",
    );
    err(
        "class Task::Local[T]\nend",
        "cannot declare in `Task`: it is built in, and a qualified declaration adds only to this cog's own classes and modules",
    );
}

/// `Type` has subclasses (the prelude's `Cog`, `Meta::ClassDef`), though
/// it is a value class: `World::has_no_subclass` says so (#1778). No
/// program can observe it today (`extension Type` and a subclass of it
/// are refused); the readers would take `Self` there as `Type` itself.
#[test]
fn type_has_subclasses() {
    let prelude = parse(PRELUDE_SOURCE);
    let empty = parse("");
    let (checked, _) = check(&prelude.program, &empty.program);
    let world = checked.expect("the prelude checks").world;
    let ty = world.builtin.class_;
    assert!(world.is_value_class(ty));
    assert!(!world.has_no_subclass(ty));
    // (The other value classes, and `Integer`, keep it.)
    assert!(world.has_no_subclass(world.builtin.array));
    assert!(world.has_no_subclass(world.builtin.integer));
}

/// The natives read a key's `@id` and `@default` as its first and second
/// fields (`natives::concurrency::local_id`, `Task::Local#value`).
#[test]
fn task_local_key_fields() {
    let prelude = parse(PRELUDE_SOURCE);
    let empty = parse("");
    let (checked, _) = check(&prelude.program, &empty.program);
    let world = checked.expect("the prelude checks").world;
    let key = world.builtin.task_local;
    assert_eq!(world.field_index(key, "id"), Some(0));
    assert_eq!(world.field_index(key, "default"), Some(1));
    assert_eq!(world.all_fields(key).len(), 2);
}

#[test]
fn a_method_handle_is_made_by_classdef_only() {
    // docs/14 §5: a handle is bound only where it is baked.
    err(
        "r = Meta::Method[Int, () -> Int].new",
        "a `Meta::Method` is made by `def_method`",
    );
    err(
        "class Mine[T, P] < Meta::Method[T, P]\nend",
        "`Meta::Method` cannot be subclassed",
    );
    err(
        "class B\nend\ndef outside(r: Meta::Method[B, () -> Int], b: B) -> Int = r.bind(b).call",
        "a `Meta::Method` is bound only in a block given to `def_method`",
    );
}

#[test]
fn class_objects_a_class_test_cannot_tell_apart() {
    // A class method found differently for two class objects (docs/01
    // §9): a class test cannot choose, and a lookup by name could find a
    // subclass's overload of other types.
    err(
        "class A\n  def self.k(x: Int) -> String = \"a\"\nend\nclass Q\n  def self.k(x: Int) -> String = \"q\"\nend\ndef u[T <: A](c: Type[T] | Type[Q]) -> String = c.k(1)",
        "cannot tell at run time which `k` to call",
    );
    err(
        "class P\n  def self.k -> String = \"p\"\nend\nclass Q\n  def self.k -> String = \"q\"\nend\ndef w(c: Type[P] | Type[Q]) -> String = c.then { |x| x.:k.call }",
        "cannot tell at run time which `k` to call",
    );
    // A member's own class method overriding `Type`'s of the name: the
    // receiver's own runs, as on a `Type` receiver (#562), no error.
    ok("class P\n  override def self.name -> String = \"custom\"\nend\nclass Q\nend\ndef w(c: Type[P] | Type[Q]) -> String = c.name\nputs w(P)");
    // In a block checked once per member, `Type[T]` is a class object too.
    err(
        "class A\n  def self.k(x: Int) -> String = \"a\"\nend\nclass Q\n  def self.k(x: Int) -> String = \"q\"\nend\ndef u[T <: A](c: Type[T] | Type[Q]) -> String = c.then { |x| x.k(1) }",
        "cannot tell at run time which `k` to call for Type[T] and Type[Q]",
    );
}

#[test]
fn object_methods_once_on_a_type_parameter_with_a_class_bound() {
    // A class bound's ancestors have `Object`'s methods: found once, so a
    // call of one taking a `(Self)` block is not ambiguous.
    ok("def f[T <: Object](v: T) -> String = v.then { |x| \"s\" }");
    ok("class Th\nend\ndef f[T <: Th](v: T) -> String = v.then { |x| \"s\" }");
    ok("def f[T <: Int](v: T) -> Int = v.then { |x| x + 1 }");
    // Narrowed: `T`'s methods and the class's share `Object`'s.
    ok("class Th\nend\ndef f[T](v: T) -> Int\n  if v in Th\n    v.then { |x| 1 }\n  else\n    0\n  end\nend");
}

#[test]
fn self_in_a_body_is_the_opaque_self_whatever_the_signature() {
    // In every method body (#1837), `self` and a `Self` written in the
    // body are the opaque `Self`, not the class: a subclass's receiver is
    // one. With `Self` in the signature or not; in a class, a `data` type
    // and an extension alike.
    ok("class Node\n  def again -> Self\n    self.then { |x| -> Self\n      x\n    }\n  end\nend");
    err(
        "class Node\n  def fresh -> Self\n    n: Self = Node.new\n    n\n  end\nend",
        "cannot assign Node to `n` of type Self",
    );
    err(
        "class Node\n  def fresh -> Node\n    n: Self = Node.new\n    n\n  end\nend",
        "cannot assign Node to `n` of type Self",
    );
    // A local inferred from `self` or `Self.new` is a `Self`.
    err(
        "class C\n  def initialize; end\n  def f -> C\n    c = self\n    c = C.new\n    c\n  end\nend",
        "cannot assign C to `c` of type Self",
    );
    err(
        "class C\n  def initialize; end\n  def twin -> C\n    x = Self.new\n    x = C.new\n    x\n  end\nend",
        "cannot assign C to `x` of type Self",
    );
    err(
        "data D(n: Int)\n  def f -> D\n    s: Self = D.new(1)\n    s\n  end\nend",
        "cannot assign D to `s` of type Self",
    );
    err(
        "class C\nend\nextension C\n  def f -> C\n    s: Self = C.new\n    s\n  end\nend",
        "cannot assign C to `s` of type Self",
    );
    // `rescue Self` there names no class known at run time.
    err(
        "class E < StandardError\n  def again -> Self\n    begin\n      self\n    rescue Self => e\n      self\n    end\n  end\nend",
        "`rescue Self` names no class here",
    );
    err(
        "class E < StandardError\n  def guard -> String\n    begin\n      \"x\"\n    rescue Self => e\n      \"caught\"\n    end\n  end\nend",
        "`rescue Self` names no class here: in a method body",
    );
    // On a class, `dup` (an instance method of `Object`) gives the class,
    // no instance; `new` gives an instance.
    err(
        "class C\n  def self.mk -> Self = dup\nend",
        "method `mk` returns Self but its body has type Type[C]",
    );
    ok("class C\n  def self.mk -> Self = new\nend");
    // A generic module's macro's `self` is a `Meta::ClassDef[T]`, a
    // `Type[T]`.
    ok("abstract class Model\nend\nmodule Macros[T <: Model]\n  static def self.me -> Type[T] = self\nend");
    // A class's `static def`: `Self` is the class's instances, as in any
    // class method; its `self` (a `Meta::ClassDef`) is none.
    ok("class C\n  def hello -> Int = 1\n  static def self.mk -> Int\n    k: Self = new\n    k.hello\n  end\nend");
    err(
        "class C\n  static def self.mk -> Int\n    k: Self = self\n    1\n  end\nend",
        "cannot assign Meta::ClassDef[C] to `k` of type Self",
    );
}

#[test]
fn an_inherited_new_is_checked_against_each_initialize_in_full() {
    // `new` in a class method that a subclass inherits: the subclass's
    // `initialize` keeps the parameters' names (a call may pass them by
    // keyword) and optional ones optional; every `new` is checked.
    let msg = "`Sub#initialize` does not take the arguments of `new` in `Model.mk`";
    err(
        "class Model\n  def initialize(x: Int = 0); end\n  def self.mk -> Model = new\nend\nclass Sub < Model\n  def initialize(x: Int); end\nend",
        msg,
    );
    err(
        "class Model\n  def initialize(*, x: Int); end\n  def self.mk -> Model = new(x: 1)\nend\nclass Sub < Model\n  def initialize(*, y: Int); end\nend",
        msg,
    );
    err(
        "class Model\n  def initialize(x: Int = 0); end\n  def self.mk -> Model\n    new(5)\n    new\n  end\nend\nclass Sub < Model\n  def initialize(x: Int); end\nend",
        msg,
    );
    ok("class Model\n  def initialize(x: Int); end\n  def self.mk -> Model = new(1)\nend\nclass Sub < Model\n  def initialize(x: Int, y: Int = 2); end\nend");
    // A block of a type the subclass's does not hold, and an optional one
    // made required.
    err(
        "class Model\n  def initialize(&b: (Int) -> Int); end\n  def self.mk -> Model = new { |x| x }\nend\nclass Sub < Model\n  def initialize(&b: (Object) -> Int); end\nend",
        msg,
    );
    err(
        "class Model\n  def initialize(&b: (() -> Int)?); end\n  def self.mk -> Model = new\nend\nclass Sub < Model\n  def initialize(&b: () -> Int); end\nend",
        msg,
    );
    // With no `initialize` in the class (`new` gives nothing), a subclass
    // taking only a `*rest` or a `**opts` takes that (#1067), and one
    // with a required keyword does not.
    ok("abstract class Model\n  def self.mk -> Model = new\nend\nclass Sub < Model\n  def initialize(*xs: Int); end\nend");
    ok("abstract class Model\n  def self.mk -> Model = new\nend\nclass Sub < Model\n  def initialize(**kw: Int); end\nend");
    err(
        "abstract class Model\n  def self.mk -> Model = new\nend\nclass Sub < Model\n  def initialize(*, k: Int); end\nend",
        msg,
    );
    // A block the subclass requires, which `new` gives none of.
    err(
        "class Model\n  def initialize(x: Int); end\n  def self.mk -> Model = new(1)\nend\nclass Sub < Model\n  def initialize(x: Int, &blk: () -> Int); end\nend",
        msg,
    );
    // The same where the class has no `initialize` of its own, so `new`
    // gives nothing at all (#1065: the block was not looked at then); an
    // optional block, and one `new` gives, are taken.
    err(
        "abstract class Model\n  def self.mk -> Model = new\nend\nclass Sub < Model\n  @t: String\n  def initialize(&make: () -> String)\n    @t = make.call\n  end\nend",
        msg,
    );
    ok("abstract class Model\n  def self.mk -> Model = new\nend\nclass Sub < Model\n  @t: String\n  def initialize(&make: (() -> String)?)\n    @t = make ? make.call : \"\"\n  end\nend");
    ok("class Model\n  @t: String\n  def initialize(&make: () -> String)\n    @t = make.call\n  end\n  def self.mk -> Model = new { \"x\" }\nend\nclass Sub < Model\n  def initialize(&make: () -> String)\n    @t = make.call\n  end\nend");
    // `Self.new` in an instance method the subclass inherits, likewise.
    err(
        "abstract class Model\n  def again -> Self = Self.new\nend\nclass Sub < Model\n  @t: String\n  def initialize(&make: () -> String)\n    @t = make.call\n  end\nend",
        "`Sub#initialize` does not take the arguments of `Self.new` in `Model#again`",
    );
}

/// #1600 (decided (a1')): an inherited `new` is judged by the override
/// path, `World::constructor_fault`. A keyword `new` passes into the
/// class's `**rest` lands in a subclass's added parameter of that name
/// (#1554's hole, for constructors), positional or keyword-only.
#[test]
fn an_inherited_new_is_judged_by_the_override_path() {
    let msg = "`B#initialize` does not take the arguments of `new` in `A.make`";
    let a = "class A\n  var @s: String = \"\"\n  def initialize(x: Int, **o: String)\n    @s = \"A\"\n  end\n  def self.make -> Self = new(1, y: \"s\")\nend\n";
    for added in ["y: Int = 0, ", "*, y: Int = 0, "] {
        err(
            &format!("{a}class B < A\n  def initialize(x: Int, {added}**o: String)\n    super(x, **o)\n  end\nend"),
            msg,
        );
    }
    // A positional parameter renamed (a call may pass it by keyword), and
    // a default dropped, as an override may not.
    let p = "class A\n  def initialize(x: Int = 0); end\n  def self.make -> Self = new(1)\nend\n";
    err(
        &format!("{p}class B < A\n  def initialize(z: Int = 0); end\nend"),
        msg,
    );
    err(
        &format!("{p}class B < A\n  def initialize(x: Int); end\nend"),
        msg,
    );
    // A parameter narrower than the one it takes the place of.
    let w =
        "class A\n  def initialize(x: Int | String); end\n  def self.make -> Self = new(1)\nend\n";
    err(
        &format!("{w}class B < A\n  def initialize(x: Int); end\nend"),
        msg,
    );
    // The two leniencies of constructors: an optional block where `new`
    // gives none, and an added `**opts` where nothing is inherited.
    ok("class A\n  def initialize(x: Int); end\n  def self.make -> Self = new(1)\nend\nclass B < A\n  def initialize(x: Int, &b: (() -> Int)?); end\nend");
    ok("abstract class A\n  def self.make -> Self = new\nend\nclass B < A\n  def initialize(**o: Int); end\nend");
    // Beside an inherited `initialize`, as an override: an added `**opts`
    // (`MethodInfo::keywords_accept`: a `**rest` on one side only), and a
    // block dropped where `new` gives one (`takes_calls_of`) are refused,
    // which `initialize_fits` took (no program had either, #1600's count).
    err(
        &format!("{p}class B < A\n  def initialize(x: Int = 0, **o: Int); end\nend"),
        msg,
    );
    err(
        "class A\n  def initialize(&: () -> Int); end\n  def self.make -> Self = new { 1 }\nend\nclass B < A\n  def initialize; end\nend",
        msg,
    );
    // Refused as consequences of the override path, (a1'), which main
    // took (the maintainer's (A), 2026-12-09): an optional positional
    // before an inherited `*rest`, said so; an `initialize`'s type
    // parameter bound narrowed; and an optional block `new` gives none of
    // dropped against one that declares it.
    err(
        "class A\n  def initialize(a: Int, *xs: Int); end\n  def self.make -> Self = new(1, 2, 3)\nend\nclass B < A\n  def initialize(a: Int, b: Int = 0, *xs: Int); end\nend",
        "and add none before its `*rest`, which would take an argument the `*rest` takes",
    );
    err(
        "class A\n  def initialize(*xs: Int); end\n  def self.make -> Self = new(1, 2)\nend\nclass B < A\n  def initialize(a: Int = 0, *xs: Int); end\nend",
        "and add none before its `*rest`",
    );
    err(
        "class A\n  def initialize[U](x: Int); end\n  def self.make -> Self = new(1)\nend\nclass B < A\n  def initialize[U <: Int](x: Int); end\nend",
        msg,
    );
    err(
        "class A\n  def initialize(x: Int, &: (() -> Int)?); end\n  def self.make -> Self = new(1)\nend\nclass B < A\n  def initialize(x: Int); end\nend",
        msg,
    );
}

/// #1328: a `new` on `Self` (in a class method a subclass inherits, or
/// `Self.new` in an instance method) passing a block the written class's
/// `initialize` takes as `&:` reaches a subclass's `initialize`: one that
/// may keep the block does not take it.
#[test]
fn an_inherited_new_reaches_no_initialize_keeping_its_block() {
    let base = |make: &str| {
        format!("class P\n  def initialize(&: () -> Void)\n    yield\n  end\n{make}end\n")
    };
    let keeper = "  var @kept: (() -> Void)? = nil\n  def initialize(&blk: () -> Void)\n    @kept = blk\n  end\n";
    let why = "(it keeps its block, `&blk`, which `P#initialize` only yields to, `&:`, and `new` passes it as such: take it `&:`)";
    for make in [
        "  def self.make(&: () -> Void) -> Self\n    new(&)\n  end\n",
        "  def self.make(&: () -> Void) -> Self\n    new { yield }\n  end\n",
        "  def again(&: () -> Void) -> Self\n    Self.new(&)\n  end\n",
    ] {
        // A subclass, and one two levels down.
        err_at(
            &format!("{}class Q < P\n{keeper}end", base(make)),
            why,
            base(make).lines().count() + 3,
        );
        err(
            &format!("{}class M < P\nend\nclass Q < M\n{keeper}end", base(make)),
            why,
        );
    }
    // A generic class.
    err(
        "class P[T]\n  def initialize(&: (T) -> Void); end\n  def self.make(&: (T) -> Void) -> Self\n    new(&)\n  end\nend\nclass Q[T] < P[T]\n  var @kept: ((T) -> Void)? = nil\n  def initialize(&blk: (T) -> Void)\n    @kept = blk\n  end\nend",
        "`Q#initialize` (it keeps its block, `&blk`, which `P#initialize` only yields to",
    );
    let make = "  def self.make(&: () -> Void) -> Self\n    new(&)\n  end\n";
    // Accepted: the subclass's `initialize` only yields to it; or the
    // written class's names it (a caller then gives a block it may keep).
    ok(&format!(
        "{}class Q < P\n  def initialize(&: () -> Void)\n    yield\n  end\nend\nQ.make {{ }}",
        base(make)
    ));
    ok(&format!("class P\n  var @k: (() -> Void)? = nil\n  def initialize(&blk: () -> Void)\n    @k = blk\n  end\n  def self.make(&blk: () -> Void) -> Self\n    new(&blk)\n  end\nend\nclass Q < P\n{keeper}end\nQ.make {{ }}"));
}

#[test]
fn built_in_values_are_not_built_with_new() {
    // `new` built an object of the class, no value of it (`Int.new` an
    // `#<Int>`, `String.new` failing at run time): their literals make
    // them.
    for (src, hint) in [
        ("p Int.new", "`Int` is not built with `new`: write `0`"),
        // #1342: a secret is made from bytes or the system's random source,
        // and `Enumerator` is abstract (its values come from a method
        // called without its block, `to_enum`, or a subclass).
        (
            "p Bytes::Secret.new",
            "`Bytes::Secret` is not built with `new`: `Bytes::Secret.of(bytes)`, `Crypto.random_secret(n)` or `Base64.decode_secret(text)` make one",
        ),
        ("p Enumerator[Int].new", "cannot instantiate `Enumerator`"),
        (
            "p Float.new",
            "`Float` is not built with `new`: write `0.0`",
        ),
        (
            "p Bool.new",
            "`Bool` is not built with `new`: write `true` or `false`",
        ),
        ("p Nil.new", "`Nil` is not built with `new`: write `nil`"),
        (
            "p Symbol.new",
            "`Symbol` is not built with `new`: write `:name`",
        ),
        (
            "p Range.new",
            "`Range` is not built with `new`: write `a..b`",
        ),
        (
            "p String.new",
            "`String` is not built with `new`: write `\"\"`, or `String::Builder.new` to build one",
        ),
        (
            "p Type.new",
            "`Type` is not built with `new`: a class is a value by its name",
        ),
        (
            "p Meta::ClassDef[Int].new",
            "`Meta::ClassDef` is not built with `new`: a class is a value by its name",
        ),
        ("p Proc.new", "`Proc` is not built with `new`"),
        ("p Integer.new", "`Integer` is not built with `new`"),
        ("p IO.new", "`IO` is not built with `new`"),
        ("p File.new", "`File` is not built with `new`"),
    ] {
        err(src, hint);
    }
    ok("p Array[Int].new\np Hash[Int, Int].new\np Set[Int].new\np String::Builder.new.to_s");
}

#[test]
fn an_inherited_class_method_takes_the_superclass_type_arguments() {
    // `E < G[Int]`: `G.mk(x: T)` takes an `Int` on `E`.
    ok("class G[T]\n  @x: T\n  def initialize(@x: T); end\n  def self.mk(x: T) -> Self = new(x)\n  def get -> T = @x\nend\nclass E < G[Int]\nend\nn: Int = E.mk(1).get");
    err(
        "class G[T]\n  @x: T\n  def initialize(@x: T); end\n  def self.mk(x: T) -> Self = new(x)\nend\nclass E < G[Int]\nend\nE.mk(\"s\")",
        "expects Int but found String",
    );
    // An extended module's methods, through `extend M[U]` in `F[U]`.
    ok("module M[X]\n  def self.mk(x: X) -> X = x\nend\nclass F[U]\n  include M[U]\nend\nclass E < F[Int]\nend\na: Int = F[Int].mk(1)\nb: Int = E.mk(2)");
}

#[test]
fn a_generic_extensions_class_method_sees_the_extensions_parameters() {
    // `extension Box[T]`: `self` and `new` in its class method are of
    // `Box[T]` with the extension's `T`.
    ok("class Box[T]\n  @x: T\n  def initialize(@x: T); end\nend\nmodule Ext\n  extension Box[T]\n    def self.mk(v: T) -> Box[T] = new(v)\n  end\nend\nusing Ext\nb: Box[Int] = Box.mk(3)");
    err(
        "class Box[T]\n  @x: T\n  def initialize(@x: T); end\nend\nmodule Ext\n  extension Box[T]\n    def self.mk(v: T) -> Box[T] = new(v)\n  end\nend\nusing Ext\nb: Box[String] = Box[Int].mk(3)",
        "Box[String]",
    );
}

#[test]
fn a_return_in_a_block_inside_a_lambda_leaves_the_lambda() {
    // As at run time: typed against the lambda's result, not the method's.
    ok("def m -> String\n  f = ->(y: Int) -> Int {\n    [1, 2].each { |z| return z + y if z == 2 }\n    0\n  }\n  f.call(0).to_s\nend");
    err(
        "def m -> Int\n  f = ->(y: Int) -> String {\n    [1, 2].each { |z| return z if z == 2 }\n    \"\"\n  }\n  1\nend",
        "lambda returns String but `return` has type Int",
    );
}

#[test]
fn a_task_block_cannot_return() {
    // It runs in another task, where the method around it is not running.
    err(
        "def m -> Int\n  Task.spawn { return 5 }.await\nend",
        "`return` in a task's block",
    );
    err(
        "def m -> Int\n  f = -> { Task.spawn { [1].each { |z| return z }\n  0 }.await }\n  f.call\nend",
        "`return` in a task's block",
    );
    // `Task.timeout`'s block runs in a child task too.
    err(
        "def m -> Int\n  Task.timeout(1.second) { return 5 }\nend",
        "`return` in a task's block",
    );
    // A lambda in the task's block is left by its own `return`.
    ok("def m -> Int\n  Task.spawn { g = ->(y: Int) -> Int { [1].each { |z| return y + z }\n  0 }\n  g.call(2) }.await\nend");
}

#[test]
fn a_return_in_a_lambda_in_initialize_leaves_the_lambda() {
    ok("class C\n  @a: Int\n  def initialize\n    f = ->(y: Int) -> Int {\n      return 1 if y == 0\n      [1, 2].each { |z| return z + y if z == 2 }\n      0\n    }\n    @a = f.call(0)\n  end\nend");
    err(
        "class D\n  @a: Int\n  def initialize(n: Int)\n    return if n == 0\n    @a = n\n  end\nend",
        "field `@a` is not assigned when `initialize` returns",
    );
}

#[test]
fn a_task_block_cannot_break() {
    // It runs in another task: no call around it to leave.
    for (src, name) in [
        ("t = Task.spawn { break 5 }", "Task.spawn"),
        (
            "Task.scope { |s| s.spawn { break 1 }\n  0 }",
            "Task::Scope#spawn",
        ),
        ("x = Task.timeout(1.second) { break 2 }", "Task.timeout"),
        ("y = Task.blocking { break 3 }", "Task.blocking"),
    ] {
        err(src, &format!("`break` cannot leave `{name}`: its block runs in another task; use `next value` for the task's result"));
    }
    // `next` gives the task's result; a `break` in a loop or a plain block
    // inside the task's block leaves that.
    ok("a: Task[Int] = Task.spawn { next 5 }\nb: Int = Task.spawn { [1, 2].each { |z| break if z == 2 }\n  while true\n    break\n  end\n  7 }.await");
    // The native `timeout` only (#2014), as for `spawn` and `blocking`
    // (#2008): one an extension of `Task` defines runs its block itself.
    ok("extension Task[T]\n  def self.timeout(x: Int, &b: () -> Int) -> Int = b.call + x\nend\np Task.timeout(1) { break 5 }");
    // Pinned as implemented, not decided (#2045): where the native and an
    // extension's overload both fit, the `break` makes the native unfit
    // and the call takes the extension's; without it, the native.
    ok("extension Task[T]\n  def self.timeout(d: Duration?, &b: () -> Int) -> Int = b.call + 100\nend\np Task.timeout(1.second) { 2 }\np Task.timeout(1.second) { break 2 }");
}

#[test]
fn an_inherited_constructor_is_checked_with_the_superclass_arguments() {
    // `IntBox < Box[Int]`: `initialize(@x: Int)` takes what `Box.mk`'s
    // `new(v: T)` passes, with `T` = `Int`.
    let base = "class Box[T]\n  @x: T\n  def initialize(@x: T); end\n  def self.mk(v: T) -> Self = new(v)\nend\n";
    ok(&format!(
        "{base}class IntBox < Box[Int]\n  def initialize(@x: Int); end\nend"
    ));
    err(
        &format!("{base}class StrBox < Box[Int]\n  def initialize(s: String)\n    @x = s.size\n  end\nend"),
        "`StrBox#initialize` does not take the arguments of `new` in `Box.mk`",
    );
}

#[test]
fn a_modules_static_def_reaches_its_methods_from_a_block_with_another_receiver() {
    // Through the enclosing `self`, the class including the module.
    ok("abstract class Model\nend\nmodule Macros[T <: Model]\n  static def self.helper -> Int = 1\n  static def self.go -> Int = \"s\".instance_exec { helper + size }\nend");
}

#[test]
fn a_narrowed_type_parameter_has_the_classs_overrides() {
    // `T & Sub`: `v.k` is `Sub#k` (an `Int`), not the bound's (`Object`).
    let classes =
        "class Kind\n  def k -> Object = 1\nend\nclass Sub < Kind\n  override def k -> Int = 2\nend\n";
    ok(&format!("{classes}def f[T <: Kind](v: T) -> Int\n  if v in Sub\n    v.k + 1\n  else\n    0\n  end\nend"));
    err(
        &format!("{classes}def f[T <: Kind](v: T) -> Int\n  v.k + 1\nend"),
        "undefined method `+` for Object",
    );
    // A module test on a class bound: the module's override first (a
    // value's class includes it below the bound).
    ok("module Sized\n  def size -> Int = 3\nend\nclass Kind\n  def size -> Object = 1\nend\ndef f[T <: Kind](v: T) -> Int\n  if v in Sized\n    v.size + 1\n  else\n    0\n  end\nend");
    // A class test on a module bound the class does not include: the
    // module's methods first (a value's class includes it below the class).
    ok("module M\n  def m -> Int = 7\nend\nclass Foo\n  def m -> Object = 1\nend\ndef f[T <: M](v: T) -> Int\n  if v in Foo\n    v.m + 1\n  else\n    0\n  end\nend");
    // The tested module includes one the bound class includes and
    // overrides: the class's override before the shared module's method.
    ok("module Y\n  def m -> Object = 1\nend\nmodule C\n  include Y\nend\nclass X\n  include Y\n  override def m -> Int = 5\nend\ndef f[T <: X](v: T) -> Int\n  if v in C\n    v.m + 1\n  else\n    0\n  end\nend");
    // Two modules the tested class includes, in its order; and `Object`
    // including a module (not below `Object` for the order).
    ok("module M1\n  def m -> Object = 1\nend\nmodule M2\n  def m -> Int = 2\nend\nclass C\n  include M1\n  include M2\nend\ndef f[T <: M1](v: T) -> Int\n  if v in C\n    v.m + 1\n  else\n    0\n  end\nend");
    ok("module Mo\n  def zz -> Object = 1\nend\nextension Object\n  include Mo\n  def zz -> Int = 5\nend\nclass Kind\nend\ndef f[T <: Mo](v: T) -> Int\n  if v in Kind\n    v.zz + 1\n  else\n    0\n  end\nend");
    // A module test on a class bound including another module with the
    // method: the tested module, included below the class, first.
    ok("module First\n  def fm -> Object = 1\nend\nclass C\n  include First\nend\nmodule M\n  def fm -> Int = 7\nend\ndef f[T <: C](v: T) -> Int\n  if v in M\n    v.fm + 1\n  else\n    0\n  end\nend");
}

/// #1110: a type parameter's name in an expression is an error, as the
/// parameter has no value at run time: it hides an ancestor's (or an
/// enclosing scope's) constant of the name there as in a type, rather
/// than the expression silently naming that constant. A type position
/// keeps the parameter; a full name reaches the constant.
#[test]
fn a_type_parameter_is_no_expression() {
    err(
        "class Sub[T]\n  def self.w -> String = T.name\nend\n",
        "`T` is a type parameter here, which has no value at run time (type arguments are not kept)",
    );
    err(
        "class Base\n  class T\n  end\nend\nclass Sub[T] < Base\n  def self.w(x: T) -> String = T.name\nend\n",
        "`T` is a type parameter here, which has no value at run time (type arguments are not kept); to name `Base::T`, write it in full",
    );
    // A method's own type parameter, and a path starting with one.
    err(
        "def f[U](x: U) -> String = U.name\n",
        "`U` is a type parameter here",
    );
    err(
        "class Base\n  class T\n    X = 1\n  end\nend\nclass Sub[T] < Base\n  def self.x -> Int = T::X\nend\n",
        "`T` is a type parameter here",
    );
    ok("class Base\n  class T\n  end\nend\nclass Sub[T] < Base\n  def self.w(x: T) -> String = Base::T.name\nend\n");
    ok("class Sub[T]\n  def id(x: T) -> T = x\nend\n");
}

/// An extension's target written through a type alias is held to what the
/// direct spelling has by syntax (#1904): the target's arguments are the
/// extension's own type parameters, each once. An alias of an
/// instantiation applied to every instantiation (`Box.new("s").plus1`
/// faulted; one whose methods use nothing of `T` ran for every `Box`), and
/// so did one nesting a parameter. An alias with the class's parameters,
/// swapped ones, or of a class without parameters is accepted.
#[test]
fn an_extensions_target_through_an_alias_takes_the_extensions_own_parameters_1904() {
    let boxed = "class Box[T]\n  @v: T\n  def initialize(@v: T); end\n  def get -> T = @v\nend\n";
    for (src, want) in [
        (format!("{boxed}type IB = Box[Int]\nextension IB\n  def plus1 -> Int = get + 1\nend\n"), "`IB` is `Box[Int]`: an extension's target takes the extension's own type parameters as its arguments (`extension Box[T]`); an extension for one instantiation is not supported"),
        (format!("{boxed}type IB = Box[Int]\nextension IB\n  def tag -> Int = 1\nend\n"), "`IB` is `Box[Int]`: an extension's target takes the extension's own type parameters as its arguments (`extension Box[T]`); an extension for one instantiation is not supported"),
        (format!("{boxed}module M\n  def hi -> String = \"M#hi\"\nend\ntype IB = Box[Int]\nextension IB\n  include M\nend\n"), "`IB` is `Box[Int]`: an extension's target takes the extension's own type parameters as its arguments (`extension Box[T]`); an extension for one instantiation is not supported"),
        (format!("{boxed}type AB[U] = Box[Array[U]]\nextension AB[T]\n  def n -> Int = get.size\nend\n"), "`AB` is `Box[Array[T]]`: an extension's target takes the extension's own type parameters as its arguments (`extension Box[T]`); an extension for one instantiation is not supported"),
        (format!("{boxed}type BB[U] = Box[U]\nclass P[A, B]\nend\ntype PP[X] = P[X, X]\nextension PP[T]\n  def k -> Int = 1\nend\n"), "`PP` is `P[T, T]`"),
    ] {
        err(&src, want);
    }
    ok(&format!(
        "{boxed}type IB[U] = Box[U]\nextension IB[T]\n  def g -> T = get\nend\n"
    ));
    ok("class P[A, B]\nend\ntype Q[X, Y] = P[Y, X]\nextension Q[T, U]\n  def k -> Int = 1\nend\n");
    ok("class Foo\nend\ntype F = Foo\nextension F\n  def k -> Int = 1\nend\n");
}

#[test]
fn a_type_parameter_cannot_have_a_builtin_types_name() {
    // `extension Array[Int]`, `class Box[Int]` meant a type argument.
    err(
        "module E\n  extension Array[Int]\n    def total -> Int = 0\n  end\nend",
        "`Int` cannot be a type parameter name: it is a built-in type (an extension's brackets declare type parameters, `extension Array[T]`; an extension for one instantiation is not supported)",
    );
    err(
        "module E\n  extension Hash[String, V]\n    def any_value -> V? = nil\n  end\nend",
        "`String` cannot be a type parameter name: it is a built-in type (an extension's brackets declare type parameters, `extension Hash[T, V]`",
    );
    err(
        "class Box[Int]\nend",
        "`Int` cannot be a type parameter name: it is a built-in type (name it `T`)",
    );
    err(
        "def f[T, String](x: String) -> String = x",
        "`String` cannot be a type parameter name: it is a built-in type (name it `U`)",
    );
    // An extension's parameter with the name of a class or module the
    // program declares, visible there, meant an instantiation too (#1911);
    // a class's own parameter may hide it.
    err(
        "class Box[T]\nend\nclass Foo\nend\nextension Box[Foo]\n  def g -> Int = 1\nend\n",
        "`Foo` cannot be a type parameter name: it is a class (an extension's brackets declare type parameters, `extension Box[T]`; an extension for one instantiation is not supported)",
    );
    err(
        "class P[A, B]\nend\nmodule Mo\nend\nextension P[T, Mo]\n  def g -> Int = 1\nend\n",
        "`Mo` cannot be a type parameter name: it is a module (an extension's brackets declare type parameters, `extension P[T, U]`",
    );
    err(
        "class Box[T]\nend\ntype IB = Box[Int]\nextension Box[IB]\n  def g -> Int = 1\nend\n",
        "`IB` cannot be a type parameter name: it is a type alias (an extension's brackets declare type parameters, `extension Box[T]`",
    );
    err(
        "class Box[T]\nend\nmodule Mm\n  type Num = Int\n  extension Box[Num]\n    def g -> Int = 1\n  end\nend\n",
        "`Num` cannot be a type parameter name: it is a type alias",
    );
    ok("class Box[T]\nend\nmodule N\n  class Foo\n  end\nend\nextension Box[Foo]\n  def g -> Int = 1\nend\n");
    // A type the program declares is hidden, as any outer name (seen
    // from where the parameter is declared).
    ok("module Lib\n  class Time\n  end\n  class Q[Time]\n  end\nend");
    // An extension's method: seen from the extension's namespace.
    ok("module Lib\n  class Box\n  end\nend\nmodule App\n  class Time\n  end\n  extension Lib::Box\n    def foo[Time](x: Time) -> Time = x\n  end\nend");
    err(
        "module Lib\n  class Time\n  end\n  class Box\n  end\nend\nextension Lib::Box\n  def foo[Time](x: Time) -> Time = x\nend",
        "`Time` cannot be a type parameter name",
    );
    // A class's and a method's parameters may hide a program's class; an
    // extension's may not (#1911).
    ok("class T\nend\nclass Box[T]\nend\ndef id[T](x: T) -> T = x");
    err(
        "class T\nend\nmodule E\n  extension Array[T]\n    def second -> T? = self[1]?\n  end\nend",
        "`T` cannot be a type parameter name: it is a class (an extension's brackets declare type parameters, `extension Array[U]`",
    );
}

#[test]
fn class_objects_whose_class_methods_override_one() {
    // `Type[Kind] | Type[T]` in a block checked per member: called as
    // `Kind.k`, which the receiver's own overrides.
    let classes = "class Kind\n  def self.k -> String = \"kind\"\nend\nclass SubKind < Kind\n  override def self.k -> String = \"sub\"\nend\n";
    ok(&format!(
        "{classes}def f[T <: SubKind](c: Type[Kind] | Type[T]) -> String = c.then {{ |x| x.k }}"
    ));
    // Not an override (another signature), an unrelated class: refused.
    err(
        "class Kind\n  def self.k -> String = \"kind\"\nend\nclass Other\n  def self.k -> String = \"other\"\nend\ndef f(c: Type[Kind] | Type[Other]) -> String = c.then { |x| x.k }",
        "cannot tell at run time which `k` to call for Type[Kind] and Type[Other]",
    );
    // (An added optional parameter is an override by the one pairing rule,
    // #536: `SubKind.k` replaces `Kind.k`.)
    ok("class Kind\n  def self.k -> String = \"kind\"\nend\nclass SubKind < Kind\n  override def self.k(x: Int = 1) -> String = \"sub\"\nend\ndef f[T <: SubKind](c: Type[Kind] | Type[T]) -> String = c.then { |x| x.k }");
    // Extensions' class methods (found by name only where active): refused.
    err(
        "class Kind\nend\nclass SubKind < Kind\nend\nmodule Ext\n  extension Kind\n    def self.e -> String = \"k\"\n  end\n  extension SubKind\n    def self.e -> String = \"s\"\n  end\nend\nusing Ext\ndef f[T <: SubKind](c: Type[Kind] | Type[T]) -> String = c.then { |x| x.e }",
        "cannot tell at run time which `e` to call",
    );
}

#[test]
fn an_override_keeps_the_defaults() {
    // A call through the overridden method may leave the argument out.
    err(
        "class A\n  def k(x: Int = 1) -> Int = x\nend\nclass B < A\n  override def k(x: Int) -> Int = x\nend",
        "`k(x: Int)` overrides `A#k(x: Int = ...)` but drops the default of `x`",
    );
    err(
        "class A\n  def self.c(y: String = \"s\") -> String = y\nend\nclass B < A\n  override def self.c(y: String) -> String = y\nend",
        "`c(y: String)` overrides `A.c(y: String = ...)` but drops the default of `y`",
    );
    err(
        "abstract class Abs\n  abstract def m(x: Int = 1) -> Int\nend\nclass Impl < Abs\n  def m(x: Int) -> Int = x\nend",
        "`m(x: Int)` overrides `Abs#m(x: Int = ...)` but drops the default of `x`",
    );
    err(
        "module Ext\n  def self.e(x: Int = 1) -> Int = x\nend\nclass Ex\n  include Ext\n  override def self.e(x: Int) -> Int = x\nend",
        "`e(x: Int)` overrides `Ext.e(x: Int = ...)` but drops the default of `x`",
    );
    // Another value, or a default added: kept.
    ok("class A\n  def k(x: Int = 1) -> Int = x\nend\nclass B < A\n  override def k(x: Int = 7) -> Int = x\nend\nclass D\n  def k(x: Int) -> Int = x\nend\nclass E < D\n  override def k(x: Int = 4) -> Int = x\nend");
}

#[test]
fn a_symbol_procedure_on_class_objects_follows_the_blocks_rule() {
    // `&:k` on class objects whose class methods differ, with none they
    // all override: refused (a call by name finds no class method on a
    // class object), as the block `{ |x| x.k }` is.
    let classes = "class Left\n  def self.k -> String = \"l\"\nend\nclass Other\n  def self.k -> String = \"o\"\nend\n";
    err(
        &format!("{classes}def f(c: Type[Left] | Type[Other]) -> String = c.then(&:k)"),
        "cannot tell at run time which `k` to call for Type[Left] and Type[Other]: Left.k or Other.k",
    );
    err(
        &format!("{classes}def f(c: Type[Left] | Type[Other]) -> String = c.then {{ |x| x.k }}"),
        "cannot tell at run time which `k` to call",
    );
    // A class object and an instance, in either order: a class test tells
    // them apart, so each is called by the table, as the block is (#1333).
    for u in ["Type[A] | A", "A | Type[A]"] {
        ok(&format!("class A\n  def k -> String = \"i\"\n  def self.k -> String = \"c\"\nend\ndef f(c: {u}) -> String = c.then(&:k)"));
        ok(&format!("class A\n  def k -> String = \"i\"\n  def self.k -> String = \"c\"\nend\ndef f(c: {u}) -> String = c.then {{ |x| x.k }}"));
    }
    // A class object after two instances whose methods already differ:
    // a table, as the block's (#1333).
    let abc = "class A\n  def k -> String = \"a\"\nend\nclass B\n  def k -> String = \"b\"\nend\nclass C\n  def self.k -> String = \"c\"\nend\n";
    ok(&format!(
        "{abc}def f(c: A | B | Type[C]) -> String = c.then(&:k)"
    ));
    ok(&format!(
        "{abc}def f(c: A | B | Type[C]) -> String = c.then {{ |x| x.k }}"
    ));
    // An `extend`ed module's method on a class object: the same.
    err(
        "module M\n  def self.k -> String = \"m\"\nend\nclass A\n  include M\nend\nclass B\n  def self.k -> String = \"b\"\nend\ndef f(c: Type[A] | Type[B]) -> String = c.then(&:k)",
        "cannot tell at run time which `k` to call for Type[A] and Type[B]: M.k or B.k",
    );
    // One they all override: called as it.
    ok("class Base\n  def self.k -> String = \"b\"\nend\nclass Sub < Base\n  override def self.k -> String = \"s\"\nend\ndef f[T <: Sub](t: Type[T], base: Bool) -> String\n  c: Type[T] | Type[Base] = base ? Base : t\n  c.then(&:k)\nend");
}

#[test]
fn a_handle_has_the_methods_required_keywords() {
    err(
        "class C\n  def k(*, x: Int) -> Int = x\nend\np C.new.:k.call",
        "missing keyword `x`: the procedure requires it",
    );
    ok("class C\n  def k(*, x: Int) -> Int = x\nend\np C.new.:k.call(x: 2)\nf: (*, x: Int) -> Int = C.new.:k");
    // Through an overload whose keyword is required.
    err(
        "class A\n  def k(*, x: Int = 1) -> Int = x\nend\nclass B < A\n  def k(*, x: Int) -> Int = x\nend\nb = B.new\np b.:k.call",
        "missing keyword `x`",
    );
    // A defaulted keyword: out of the handle's type, which calls with the
    // default.
    ok("class C\n  def k(*, x: Int = 4) -> Int = x\nend\np C.new.:k.call\nf: () -> Int = C.new.:k");
    err(
        "class C\n  def k(*, x: Int = 4) -> Int = x\nend\np C.new.:k.call(x: 1)",
        "unknown keyword `x` for the procedure: it takes none",
    );
}

/// Keyword-only parameters in procedure types (docs/02 §1).
#[test]
fn keyword_parameters_in_procedure_types() {
    let run = "def run(&: (Int, *, k: Int) -> Int) -> Int = yield(2, k: 3)\n";
    ok(&format!(
        "{run}p run {{ |x, *, k| x * k }}\np run {{ |x, *, k: Int, j: Int = 1| x * k + j }}"
    ));
    // The block declares each keyword the type lists.
    err(
        &format!("{run}p run {{ |x| x }}"),
        "`run` passes the block the keyword `k`: declare it",
    );
    // Any other needs a default.
    err(
        &format!("{run}p run {{ |x, *, k, j: Int| x }}"),
        "the block requires the keyword `j`, which `run` does not pass",
    );
    err(
        "[1].each { |x, *, k: Int| x }",
        "the block requires the keyword `k`, which `each` does not pass",
    );
    ok("p [1].map { |x, *, k: Int = 1| x + k }");
    err(
        &format!("{run}p run {{ |x, *, k: String| x }}"),
        "block keyword `k` is annotated String but receives Int",
    );
    // `yield` and procedure calls: required once, no unknown one.
    err(
        "def run(&: (Int, *, k: Int) -> Int) -> Int = yield(2)",
        "missing keyword `k`: the block requires it",
    );
    err(
        "def run(&: (Int, *, k: Int) -> Int) -> Int = yield(2, k: 1, j: 2)",
        "unknown keyword `j` for the block: it takes `k`",
    );
    err(
        "def run(&: (Int, *, k: Int) -> Int) -> Int = yield(2, k: \"a\")",
        "keyword `k` takes Int but found String",
    );
    let f = "f = ->(x: Int, *, k: Int) { x + k }\n";
    ok(&format!("{f}p f.call(1, k: 2) + f.(1, k: 2) + f[1, k: 2]"));
    err(
        &format!("{f}p f.call(1)"),
        "missing keyword `k`: the procedure requires it",
    );
    err(
        &format!("{f}p f.call(1, k: 1, k: 2)"),
        "keyword `k` is given twice",
    );
    err(
        &format!("{f}p f.call(1, **{{k: 1}})"),
        "a procedure takes no `**hash`",
    );
    // A splat is named, whatever the count beside it (#2074: one splat
    // for one parameter read "takes 1 argument(s), 1 given").
    for call in [
        "f.call(*[1], k: 2)",
        "f.(*[1], k: 2)",
        "f[*[1], k: 2]",
        "f.call(1, *[2], k: 2)",
    ] {
        err(
            &format!("{f}p {call}"),
            "a procedure takes no `*splat`: its type gives each parameter, pass each argument",
        );
    }
    err(
        "def two(&blk: (Int, Int) -> Int) -> Int\n  xs = [2]\n  yield 1, *xs\nend",
        "`yield` takes no `*splat`: the block's type gives each parameter, pass each value",
    );
    // (A count that is wrong with no splat keeps its message.)
    err(
        &format!("{f}p f.call(1, 2, k: 2)"),
        "procedure takes 1 argument(s), 2 given",
    );
    // An assignment in a keyword's default counts as the closure's.
    err(
        "def nothing -> Int?\n  nil\nend\ndef go(y: Int?) -> Void\n  x = y\n  f = ->(*, k: Int = (x = nothing; 1)) { k }\n  if x\n    f.call\n    p x + 1\n  end\nend",
        "undefined method `+` for Nil",
    );
    // A class's own `instance_exec` is called as any method.
    ok("class Foo\n  def instance_exec(*, k: Int) -> Int = k * 2\nend\np Foo.new.instance_exec(k: 4)");
    // The result of `instance_exec` with keywords: `next`, `break`, `return`.
    ok("r = 7.instance_exec(1, k: 2) { |a, *, k| next self + a + k }\np r * 100\ndef m -> Int\n  7.instance_exec(1, k: 2) { |a, *, k| return self + a + k }\nend");
    // Subtyping: a lambda's optional keyword may be left out, or listed.
    let g = "g = ->(x: Int, *, k: Int = 1) { x + k }\n";
    ok(&format!(
        "{g}a: (Int) -> Int = g\nb: (Int, *, k: Int) -> Int = g\np g.call(1) + g.call(1, k: 2)"
    ));
    err(
        &format!("{f}a: (Int) -> Int = f"),
        "cannot assign (Int, *, k: Int) -> Int to `a` of type (Int) -> Int",
    );
    err(
        &format!("{f}a: (Int, *, j: Int) -> Int = f"),
        "cannot assign",
    );
    err(
        &format!("{g}a: (Int, *, k: Int, j: Int) -> Int = g"),
        "cannot assign",
    );
    // Keyword types are contravariant.
    ok("f = ->(*, k: Object) { 1 }\na: (*, k: Int) -> Int = f");
    err(
        "f = ->(*, k: Int) { 1 }\na: (*, k: Object) -> Int = f",
        "cannot assign",
    );
    // No common procedure type: the union keeps both, and a call checks each.
    err(
        &format!("{f}h = true ? f : ->(x: Int) {{ x }}\np h.call(1)"),
        "missing keyword `k`",
    );
    // `&:name` passes no keywords.
    err(
        "def sym(&: (Int, *, k: Int) -> String) -> String = yield(1, k: 2)\nsym(&:to_s)",
        "`&:to_s` passes no keywords, and the block takes `k`",
    );
    // A block type with other keywords is another signature: an overload.
    ok("class A\n  def e(&: (Int, *, k: Int) -> Void) -> Void = yield(1, k: 2)\nend\nclass B < A\n  def e(&: (Int) -> Void) -> Void = yield(1)\nend");
    // A block with a receiver is run by `instance_exec` with its keywords.
    ok("class H\n  def t(s: String) -> Void = puts(s)\nend\ndef page(&b: H.(Int, *, name: String) -> Void) -> Void = H.new.instance_exec(2, name: \"x\", &b)\np 5.instance_exec(k: 3) { |*, k| self * k }");
    err(
        "class H\nend\ndef page(&b: H.(*, name: String) -> Void) -> Void = H.new.instance_exec(&b)",
        "no overload of `instance_exec`",
    );
    err(
        "class H\nend\ndef page(&b: H.(*, name: String) -> Void) -> Void = 5.instance_exec(name: \"x\", &b)",
        "the block runs with a receiver of type H, not Int",
    );
    // `[]` on anything but a procedure takes no keyword.
    err("p [1][0, k: 1]", "`[]` takes no keyword arguments");
}

#[test]
fn an_inherited_constructor_takes_the_first_overload_that_fits() {
    // Any of the subclass's overloads may take what `new` passes: the
    // first that does is the one the runtime builds it with.
    let two = "class Two\n  @n: Int\n  def initialize(@n: Int); end\n  def self.mk(n: Int) -> Self = new(n)\nend\n";
    ok(&format!("{two}class TwoSub < Two\n  def initialize(s: String)\n    @n = s.size\n  end\n  def initialize(@n: Int); end\nend"));
    err(
        &format!("{two}class TwoSub < Two\n  def initialize(s: String)\n    @n = s.size\n  end\n  def initialize(f: Float)\n    @n = 1\n  end\nend"),
        "`TwoSub#initialize` does not take the arguments of `new` in `Two.mk`",
    );
}

#[test]
fn super_in_a_class_method_override_reaches_the_parents_new() {
    // `super` runs the parent's `new` with the subclass for `self`.
    let two = "class Two\n  @n: Int\n  def initialize(@n: Int); end\n  def self.mk(n: Int) -> Self = new(n)\n  def self.via(n: Int) -> Self = build(n)\n  def self.build(n: Int) -> Self = new(n)\nend\n";
    err(
        &format!("{two}class Sub < Two\n  def initialize(s: String); @n = 0; end\n  override def self.mk(n: Int) -> Self = super(...)\n  override def self.build(n: Int) -> Self = new(\"b\")\n  override def self.via(n: Int) -> Self = new(\"v\")\nend"),
        "`super` in `Sub.mk` runs `new` in `Two.mk` with `Sub` for `self`, but `Sub#initialize` does not take its arguments",
    );
    // Inside a block too.
    err(
        &format!("{two}class Sub < Two\n  def initialize(s: String); @n = 0; end\n  override def self.mk(n: Int) -> Self\n    f = -> {{ super(n) }}\n    f.call\n  end\n  override def self.build(n: Int) -> Self = new(\"b\")\n  override def self.via(n: Int) -> Self = new(\"v\")\nend"),
        "`super` in `Sub.mk`",
    );
    // Through another class method (`via` calls `build`): `build`'s `new`.
    err(
        &format!("{two}class Sub < Two\n  def initialize(s: String); @n = 0; end\n  override def self.mk(n: Int) -> Self = new(\"m\")\n  override def self.via(n: Int) -> Self = super(...)\nend"),
        "`Sub#initialize` does not take the arguments of `new` in `Two.build`",
    );
    // The override among overloads: by signature, any `super` of them.
    err(
        &format!("{two}class Sub < Two\n  def initialize(s: String); @n = 0; end\n  def self.mk(s: String) -> Self = new(s)\n  override def self.mk(n: Int) -> Self = super(...)\n  override def self.build(n: Int) -> Self = new(\"b\")\n  override def self.via(n: Int) -> Self = new(\"v\")\nend"),
        "`super` in `Sub.mk`",
    );
    // Another signature only: no override, the method is reached.
    err(
        &format!("{two}class Sub < Two\n  def initialize(s: String); @n = 0; end\n  def self.mk(s: String) -> Self = new(s)\n  override def self.build(n: Int) -> Self = new(\"b\")\n  override def self.via(n: Int) -> Self = new(\"v\")\nend"),
        "`Sub#initialize` does not take the arguments of `new` in `Two.mk`",
    );
    // An override as the runtime has one (a generic parent's `T`
    // substituted, a wider parameter, one added with a default): the
    // method is not reached, no `super`: accepted.
    ok("class Box[T]\n  @x: T\n  def initialize(@x: T); end\n  def self.mk(v: T) -> Self = new(v)\nend\nclass IntBox < Box[Int]\n  def initialize(s: String, v: Int); @x = v; end\n  override def self.mk(v: Int) -> Self = new(\"i\", v)\nend");
    ok(&format!("{two}class Sub < Two\n  def initialize(s: String); @n = 0; end\n  override def self.mk(n: Int | String, k: Int = 1) -> Self = new(\"w\")\n  override def self.build(n: Int) -> Self = new(\"b\")\n  override def self.via(n: Int) -> Self = new(\"v\")\nend"));
    // An overload that fits, or no `super`: accepted.
    ok(&format!("{two}class Sub < Two\n  def initialize(s: String); @n = 0; end\n  def initialize(@n: Int); end\n  override def self.mk(n: Int) -> Self = super(...)\nend"));
    ok(&format!("{two}class Sub < Two\n  def initialize(s: String); @n = 0; end\n  override def self.mk(n: Int) -> Self = new(\"m\")\n  override def self.build(n: Int) -> Self = new(\"b\")\n  override def self.via(n: Int) -> Self = new(\"v\")\nend"));
}

#[test]
fn the_both_receivers_warning_is_for_different_declarations() {
    // `to_s` both inherit from `Object`: the same method, nothing hidden.
    no_warnings("class Outer\n  def run -> String\n    \"abc\".instance_exec { to_s }\n  end\nend");
    // The enclosing class's own `to_s` is hidden by the receiver's.
    warns(
        "class Holder\n  override def to_s -> String = \"holder\"\n  def go -> String = \"s\".instance_exec { to_s }\nend",
        "`to_s` is a method of both the block's receiver String and the enclosing Holder",
    );
    // Two classes' own methods of one name.
    warns(
        "class Named\n  def label -> String = \"n\"\nend\nclass Lab\n  def label -> String = \"l\"\n  def go(n: Named) -> String = n.instance_exec { label }\nend",
        "`label` is a method of both the block's receiver Named and the enclosing Lab",
    );
}

/// The block of a union receiver's call that holds another union
/// receiver's call: a call in the inner block is reached once per member
/// of the inner call, in each outer member's check, and every way is
/// compared between the outer members (#2182: the first alone was, and
/// an outer member whose inner checks differ hid the second).
#[test]
fn a_union_call_in_a_union_calls_block_resolves_its_calls_one_way_2182() {
    let base = "class Recv\nend\nclass P\n  def m(&blk: () -> Int) -> Int = blk.call\nend\nclass P2\n  def m(&blk: () -> Int) -> Int = blk.call + 1\nend\nclass PR\n  def m(&blk: Recv.() -> Int) -> Int = Recv.new.instance_exec(&blk)\nend\nclass PR2\n  def m(&blk: Recv.() -> Int) -> Int = Recv.new.instance_exec(&blk) + 10\nend\n";
    let run = |outer: &str, inner: &str| {
        format!("{base}class Creator\n  def w -> Int = 3\n  def go(u: {outer}, u2: {inner}) -> Int = u.m {{ u2.m {{ w }} }}\nend\n")
    };
    // The outer members differ in having a receiver: under `PR` the
    // inner block's `w` falls through to the method's `self` for both
    // inner members; under `P`, for `PR2`, to the outer block's.
    for (outer, inner) in [
        ("PR | P", "P | PR2"),
        ("P | PR", "P | PR2"),
        ("PR | P", "PR2 | P"),
        ("P | PR", "PR2 | P"),
        // (Both inner members with a receiver.)
        ("PR | P", "PR | PR2"),
    ] {
        err(
            &run(outer, inner),
            "a block given to a union receiver must resolve its calls the same way for every member",
        );
    }
    // The outer members alike: every way is the same for both.
    for outer in ["PR | PR2", "P | P2"] {
        for inner in ["P | PR2", "PR2 | P", "P | P2", "PR | PR2"] {
            ok(&run(outer, inner));
        }
    }
    // The outer members differ and the inner ones are plain: the call
    // falls through to the method's `self` for `PR` and is on that same
    // `self` for `P`, one slot for both.
    ok(&run("PR | P", "P | P2"));
    ok(&run("P | PR", "P2 | P"));
    // One variable as both receivers: only the same member twice can
    // run, but the checks pair every outer member with every inner one,
    // so the call is refused in both orders (before, in one only).
    for u in ["PR | P", "P | PR"] {
        err(
            &format!("{base}class Creator\n  def w -> Int = 3\n  def go(u: {u}) -> Int = u.m {{ u.m {{ w }} }}\nend\n"),
            "a block given to a union receiver must resolve its calls the same way for every member",
        );
    }
    // A receiver that answers the call itself, for one inner member:
    // chosen by a test of the block's `self`, alike under both outer
    // members.
    let answering = "class Ans\n  def w -> Int = 7\nend\nclass QD\n  def m(&blk: Ans.() -> Int) -> Int = Ans.new.instance_exec(&blk)\nend\n";
    ok(&format!("{answering}{}", run("P | P2", "P | QD")));
}

#[test]
fn a_block_given_to_a_union_receiver_resolves_its_calls_one_way() {
    // `HA#with` runs the block on a `P`, `HB#with` on a `Q`, `HC#with`
    // with no receiver: the block is compiled once, for every member.
    let base = "class P\n  def foo -> String = \"p\"\n  def both -> String = \"pb\"\nend\nclass Q\n  def both -> String = \"qb\"\nend\nclass HA\n  def with(&b: P.() -> String) -> String = P.new.instance_exec(&b)\nend\nclass HB\n  def with(&b: Q.() -> String) -> String = Q.new.instance_exec(&b)\nend\nclass HC\n  def with(&b: () -> String) -> String = b.call\nend\n";
    // `P`'s `foo` for one member, the enclosing `Runner`'s for the other.
    err(
        &format!("{base}class Runner\n  def foo -> String = \"outer\"\n  def run(h: HB | HA) -> String = h.with {{ foo }}\nend\n"),
        "`foo` in the block of `with` resolves to `Runner#foo` of the enclosing `self` for HB and to `P#foo` for HA: a block given to a union receiver must resolve its calls the same way for every member; write the receiver (`self.foo`, or `h` narrowed with `case`)",
    );
    // Written on the receiver: `Q` has no `foo`.
    err(
        &format!("{base}class Runner\n  def foo -> String = \"outer\"\n  def run(h: HB | HA) -> String = h.with {{ self.foo }}\nend\n"),
        "undefined method `foo` for Q",
    );
    // A member whose block has no receiver: its `self` is the enclosing
    // one, the block's `self` at run time, its class choosing the method.
    ok(&format!("{base}class Runner\n  def both -> String = \"outer\"\n  def run(h: HC | HA) -> String = h.with {{ both + self.to_s + to_s + is_a?(P).to_s + self.class.name }}\nend\n"));
    // But not a call one member's receiver answers and another member's
    // leaves to the enclosing `self` of its own receiver block.
    err(
        &format!("{base}class Runner\n  def foo -> String = \"outer\"\n  def run(h: HC | HA) -> String = \"s\".instance_exec {{ h.with {{ foo }} }}\nend\n"),
        "`foo` in the block of `with` resolves to `Runner#foo` of the enclosing `self` for HC and to `P#foo` for HA",
    );
    // Nested: the inner block's `foo` is `P`'s, or the outer receiver's.
    err(
        &format!("{base}class Runner\n  def foo -> String = \"outer\"\n  def run(h: HA, g: HA | HB) -> String = h.with {{ g.with {{ foo }} }}\nend\n"),
        "`foo` in the block of `with` resolves to `P#foo` on P for HA and to `P#foo` of the enclosing `self` for HB",
    );
    // Every member's receiver answers, or none does: accepted.
    ok(&format!("{base}class Runner\n  def bar -> String = \"outer\"\n  def run(h: HB | HA) -> String = h.with {{ both + bar + self.both }}\nend\n"));
    ok(&format!("{base}class Runner\n  def run(h: HB | HA, g: HA | HB) -> String = h.with {{ g.with {{ both }} }}\nend\n"));
    ok(&format!(
        "{base}class Runner\n  def run(h: HC | HC) -> String = h.with {{ to_s }}\nend\n"
    ));
    // A function for one member, a receiver's method for another.
    err(
        &format!("{base}def foo -> String = \"fn\"\nclass Runner\n  def run(h: HB | HA) -> String = h.with {{ foo }}\nend\n"),
        "`foo` in the block of `with` resolves to the function `foo` for HB and to `P#foo` for HA",
    );
    // One enclosing `self`, its overloads chosen per member: no test of
    // the class chooses between them.
    err(
        "class P\nend\nclass Q\nend\nclass HA\n  def with(&b: P.(Int) -> String) -> String = P.new.instance_exec(1, &b)\nend\nclass HB\n  def with(&b: Q.(Float) -> String) -> String = Q.new.instance_exec(1.5, &b)\nend\nclass Runner\n  def foo(x: Int) -> String = \"i\"\n  def foo(x: Float) -> String = \"f\"\n  def run(h: HB | HA) -> String = h.with { |x| foo(x) }\nend\n",
        "resolves to `Runner#foo(Float)` of the enclosing `self` for HB and to `Runner#foo(Int)` of the enclosing `self` for HA",
    );
    // Three members, the first without a receiver: every pair compared
    // (HC's call is on its block's `self`, HB's falls through to the
    // enclosing one's hidden slot, HA's is on `P`).
    err(
        &format!("{base}class Runner\n  def foo -> String = \"outer\"\n  def run(h: HC | HB | HA) -> String = h.with {{ foo }}\nend\n"),
        "resolves to `Runner#foo` of the enclosing `self` for HB and to `P#foo` for HA",
    );
    // A function's overloads chosen per member: a test of `self` does not
    // choose a function.
    err(
        "def f(x: Int) -> String = x.to_s\ndef f(x: String) -> String = x\nclass P\nend\nclass HA\n  def with(&b: P.(Int) -> String) -> String = P.new.instance_exec(20, &b)\nend\nclass HS\n  def with(&b: (String) -> String) -> String = b.call(\"abc\")\nend\nclass Runner\n  def run(h: HS | HA) -> String = h.with { |x| f(x) }\nend\n",
        "resolves to the function `f(String)` for HS and to the function `f(Int)` for HA",
    );
    // Overloads on `self`s of a class and its subclass: a `Sub` may be
    // the `Runner` of the member without a receiver.
    err(
        "class Runner\n  def foo(x: Float) -> String = \"f\"\n  def run(h: HC | HA) -> String = h.with { |x| foo(x) }\nend\nclass Sub < Runner\n  def foo(x: Int) -> String = \"i\"\nend\nclass HA\n  def with(&b: Sub.(Int) -> String) -> String = Sub.new.instance_exec(10, &b)\nend\nclass HC\n  def with(&b: (Float) -> String) -> String = b.call(1.5)\nend\n",
        "resolves to `Runner#foo(Float)` for HC and to `Sub#foo(Int)` for HA",
    );
    // A module and a class one value may be both of (`B < A`, including
    // `M`), with different overloads.
    err(
        "module M\n  def foo(x: Float) -> String = \"m\"\nend\nclass A\n  def foo(x: Int) -> String = \"a\"\nend\nclass B < A\n  include M\nend\nclass HA\n  def with(&b: A.(Int) -> String) -> String = B.new.instance_exec(1, &b)\nend\nclass HM\n  def with(&b: M.(Float) -> String) -> String = B.new.instance_exec(2.5, &b)\nend\nclass Runner\n  def run(h: HA | HM) -> String = h.with { |x| foo(x) }\nend\n",
        "resolves to `A#foo(Int)` for HA and to `M#foo(Float)` for HM",
    );
    // An override on a subclass: chosen by the receiver's class.
    ok("class Base\n  def foo -> String = \"base\"\nend\nclass Sub < Base\n  override def foo -> String = \"sub\"\nend\nclass HS\n  def with(&b: Sub.() -> String) -> String = Sub.new.instance_exec(&b)\nend\nclass HB\n  def with(&b: Base.() -> String) -> String = Base.new.instance_exec(&b)\nend\nclass Runner\n  def run(h: HS | HB) -> String = h.with { foo }\nend\n");
    // Falling through from a receiver block inside to the method's `self`
    // for one member, to the block's own (`P`, no `both`) for another.
    err(
        "class P\nend\nclass HA\n  def with(&b: P.() -> String) -> String = P.new.instance_exec(&b)\nend\nclass HC\n  def with(&b: () -> String) -> String = b.call\nend\nclass Runner\n  def both -> String = \"r\"\n  def run(h: HA | HC) -> String = h.with { \"s\".instance_exec { upcase + both } }\nend\n",
        "`both` in the block of `with` resolves to `Runner#both` of the enclosing `self` for HA and to `Runner#both` of the block's `self` for HC",
    );
    // Falling through for one member, on the block's own `self` for one
    // whose block has none: both read that `self`.
    ok("class P\n  def bar -> String = \"p\"\nend\nclass Q\n  def baz -> String = \"q\"\nend\nclass HB\n  def with(&b: Q.() -> String) -> String = Q.new.instance_exec(&b)\nend\nclass HC\n  def with(&b: () -> String) -> String = b.call\nend\nclass Runner\n  def foo -> String = \"runner\"\n  def run(h: HC | HB) -> String = h.with { foo }\nend\n");
    // An override of a generic superclass's method (`Base[Int]#foo(T)`).
    ok("class Base[T]\n  @v: T\n  def initialize(@v: T)\n  end\n  def foo(x: T) -> String = \"base\"\nend\nclass Runner < Base[Int]\n  def initialize\n    super(1)\n  end\n  override def foo(x: Int) -> String = \"runner\"\n  def run(h: HC | HA) -> String = h.with { foo(2) }\nend\nclass HA\n  def with(&b: Base[Int].() -> String) -> String = Base[Int].new(5).instance_exec(&b)\nend\nclass HC\n  def with(&b: () -> String) -> String = b.call\nend\n");
    // In the block of a call that fell through: the function for one
    // member, `P#foo` for the other.
    err(
        "class P\n  def foo -> String = \"p-foo\"\nend\nclass Q\n  def other -> String = \"q\"\nend\nclass HA\n  def with(&b: P.() -> String) -> String = P.new.instance_exec(&b)\nend\nclass HB\n  def with(&b: Q.() -> String) -> String = Q.new.instance_exec(&b)\nend\ndef foo -> String = \"fn-foo\"\nclass Runner\n  def each_item(&b: () -> String) -> String = \"[\" + b.call + \"]\"\n  def run(h: HA | HB) -> String = h.with { each_item { foo } }\nend\n",
        "`foo` in the block of `with` resolves to `P#foo` for HA and to the function `foo` for HB: a block given to a union receiver must resolve its calls the same way for every member; narrow `h` with `case`",
    );
    // A type parameter's `self` may be a `Sub`: overloads refused.
    err(
        "class Base\n  def foo(x: Int) -> String = \"base-int\"\nend\nclass Sub < Base\n  def foo(x: Float) -> String = \"sub-float #{x * 2.0}\"\nend\nclass HT[T <: Base]\n  @v: T\n  def initialize(@v: T)\n  end\n  def with(&b: T.(Int) -> String) -> String = @v.instance_exec(1, &b)\nend\nclass HS\n  def with(&b: Sub.(Float) -> String) -> String = Sub.new.instance_exec(2.5, &b)\nend\nclass Runner\n  def run[T <: Base](h: HT[T] | HS) -> String = h.with { |x| foo(x) }\nend\n",
        "resolves to `Base#foo(Int)` for HT[T] and to `Sub#foo(Float)` for HS",
    );
    // A block with a receiver inside: its receiver for every member.
    ok(&format!("{base}class R\n  def foo -> String = \"r\"\nend\nclass Runner\n  def run(h: HC | HA) -> String = h.with {{ R.new.instance_exec {{ foo + self.to_s }} }}\n  def run2(h: HC | HA) -> String = h.with {{ f: String.() -> String = -> {{ upcase }}; \"ab\".instance_exec(&f) }}\nend\n"));
    // Built-in overloads on one `self` (`String#sub`): called by name.
    ok("class HA\n  def with(&b: String.(String) -> String) -> String = \"a-b\".instance_exec(\"-\", &b)\nend\nclass HB\n  def with(&b: String.(Regexp) -> String) -> String = \"a-b\".instance_exec(/-/, &b)\nend\nclass Runner\n  def run(h: HA | HB) -> String = h.with { |p| sub(p, \"+\") }\nend\n");
    // A function (`Kernel`'s, a top-level `def`) uses no `self`.
    ok(&format!("{base}def helper -> String = \"h\"\nclass Runner\n  def run(h: HC | HA) -> String = h.with {{ puts \"x\"; helper }}\nend\n"));
    // Narrowed with `case`: each block is checked for one receiver.
    ok(&format!("{base}class Runner\n  def foo -> String = \"outer\"\n  def run(h: HB | HA) -> String\n    case h\n    in HA then h.with {{ foo }}\n    in HB then h.with {{ foo }}\n    end\n  end\nend\n"));
}

#[test]
fn type_parameter_bounds_cannot_form_a_cycle() {
    // Refused where declared, so that method lookup never goes round it.
    err(
        "def f[U <: T, T <: U](v: T) -> String = v.to_s",
        "type parameter bounds form a cycle: U <: T <: U",
    );
    err(
        "def f[A <: B, B <: C, C <: A](v: A) -> String = v.to_s",
        "type parameter bounds form a cycle: A <: B <: C <: A",
    );
    err(
        "def f[T <: T](v: T) -> String = v.to_s",
        "type parameter bounds form a cycle: T <: T",
    );
    err(
        "class Box[P <: Q, Q <: P]\nend",
        "type parameter bounds form a cycle: P <: Q <: P",
    );
    err(
        "module E\n  extension Hash[K <: V, V <: K]\n  end\nend",
        "type parameter bounds form a cycle: K <: V <: K",
    );
    // A cycle made of the edges between two others: found too.
    err(
        "def f[A <: B, B <: A & C, C <: D & B, D <: C](v: C) -> String = v.to_s",
        "type parameter bounds form a cycle: B <: C <: B",
    );
    // A chain ending in a type, an F-bound: accepted.
    ok("def f[U <: T, T <: Int](u: U, t: T) -> Int = u + t\ndef g[T <: Comparable[T]](a: T, b: T) -> Bool = a < b");
}

#[test]
fn implicit_it() {
    // `it` (docs/01 §9) is typed as the block's one argument.
    ok("xs: Array[Int] = [1, 2].map { it * 2 }\nys: Array[String] = [1].map { it.to_s }");
    err("[1].map { it.upcase }", "undefined method `upcase` for Int");
    // A block type taking none, or two or more: an error.
    err(
        "[1].each_with_index { puts it }",
        "`it` is the single argument of a one-parameter block; this block takes 2: write `|a, b|`",
    );
    err(
        "loop { p it }",
        "`it` is the single argument of a one-parameter block; this block takes none",
    );
    // A block with a receiver takes no argument either.
    err(
        "def f(&b: String.() -> Int) -> Void\nend\nf { it }",
        "`it` is the single argument of a one-parameter block; this block takes none",
    );
    // A local `it` wins; a method `it` is called with parentheses.
    ok("it = \"s\"\n[1].each { puts it.upcase }");
    ok("class C\n  def it(n: Int) -> Int = n\n  def f -> Array[Int] = [1].map { it(2) + it }\nend");
    // An inner block's `it` is its own, an enclosing block's parameter
    // stays reachable.
    ok("[[1]].each { |xs| xs.each { puts it + xs.size } }");
    ok("[[1]].each { it.each { puts it + 1 } }");
    // `||` stays a block of no parameters for overloads.
    ok("class K\n  def run(&: () -> Void) -> Int\n    1\n  end\n  def run(&: (Int) -> Void) -> String\n    \"s\"\n  end\nend\nn: Int = K.new.run { || p 0 }\ns: String = K.new.run { p it }");
    // `it -1` calls a method `it`: the error says how to write the
    // block's argument.
    err(
        "p [1].map { it -1 }",
        "`it -1` calls a method `it`; for the block's argument write `it - 1`",
    );
    // A parameterless block that does not say `it` still fits any block.
    ok("[1].each_with_index { puts 1 }\n[1].map { 2 }");
}

#[test]
fn an_extensions_fields_have_its_parameters() {
    // `extension Box[U]` of `class Box[T]`: `@x: T` is a `U` there.
    let base = "class Box[T]\n  var @x: T\n  def initialize(@x: T); end\nend\n";
    ok(&format!("{base}module E\n  extension Box[U]\n    def same -> U = @x\n    def put(v: U) -> Void\n      @x = v\n    end\n  end\nend"));
    err(
        &format!("{base}module E\n  extension Box[U]\n    def bad -> Int = @x\n  end\nend"),
        "method `bad` returns Int but its body has type U",
    );
    // In a block run with another `Box[String]` for `self`, a `String`
    // (in the class's methods too).
    let peek = |ret: &str| {
        format!("class Box[T]\n  var @x: T\n  def initialize(@x: T); end\n  def peek(o: Box[String]) -> {ret} = o.instance_exec {{ @x }}\nend")
    };
    err(
        &peek("T"),
        "no overload of `instance_exec` on Box[String] matches",
    );
    ok(&peek("String"));
}

#[test]
fn a_case_arm_sees_the_subject_without_the_earlier_arms_matches() {
    // Whatever the subject expression: a field read, a call.
    ok("class B\n  @x: Int?\n  def initialize(@x: Int?); end\n  def s -> Int\n    case @x\n    in nil then 0\n    in v then v + 1\n    end\n  end\nend\np B.new(1).s");
    ok("def g -> Int? = 1\nr = case g\n    in nil then 0\n    in v then v + 1\n    end\np r");
    // A guard that may have assigned the subject variable: the variable
    // is no longer narrowed by the later patterns (the binding still is).
    err(
        "def g(x0: Int?) -> Int\n  x = x0\n  case x\n  in nil then 0\n  in Int if (x = nil; false) then 1\n  in v then x + 1\n  end\nend\np g(3)",
        "undefined method `+` for Nil",
    );
    err(
        "def g(x0: Int?) -> Int\n  x = x0\n  case x\n  in nil then 0\n  in Int if (x = nil; false) then 1\n  in Int then x + 1\n  end\nend\np g(3)",
        "undefined method `+` for Nil",
    );
    err(
        "def g(x0: Int?) -> Int\n  x = x0\n  case x\n  in nil then 0\n  in ^((x = nil) || 5) then 1\n  in v then x + 1\n  end\nend\np g(3)",
        "undefined method `+` for Nil",
    );
    // A positional pattern on a class a subclass with more fields extends
    // takes nothing away.
    err(
        "class Base\n  @a: Int\n  def initialize(@a: Int); end\nend\nclass Sub < Base\n  @b: Int\n  def initialize(a: Int, @b: Int)\n    super(a)\n  end\nend\ndef f(x: Base | Int) -> Int\n  case x\n  in Base(a) then a\n  in n then n * 3\n  end\nend\np f(Sub.new(1, 2))",
        "undefined method `*` for Base",
    );
}

/// #1446: a `when` item that is a class VALUE (`k: Type[Animal]`) takes a
/// value of that class only when the value's class is `k`'s, which may be
/// any subclass: it narrows its arm, and takes nothing from what the later
/// arms (and `else`) see. Only a class written by its own name does.
#[test]
fn a_when_with_a_class_value_leaves_the_rest_to_the_later_arms() {
    let h = "class Animal\n  def initialize; end\nend\nclass Dog < Animal\nend\nclass Cat < Animal\nend\n";
    let refused = "undefined method `+` for Animal";
    // (The issue's: `f(Cat.new, Dog)` reached `else` with a `Cat`.)
    for k in [
        // A parameter.
        "k",
        // A local.
        "(kk = k; kk)",
        // A call's result.
        "kf(k)",
        // An array element.
        "[k][0]",
        // A constant holding a class object (not the class's own name).
        "KD",
        // A constant whose value is not one class.
        "KC",
    ] {
        let src = format!(
            "{h}KD = Dog\ndef pick(c: Bool) -> Type[Animal] = c ? Dog : Animal\nKC = pick(true)\ndef kf(k: Type[Animal]) -> Type[Animal] = k\ndef f(x: Animal | Int, k: Type[Animal]) -> Int\n  case x\n  when {k} then 0\n  else x + 1\n  end\nend\n"
        );
        err(&src, refused);
    }
    // Several items: the named class's values are left out, the value's
    // are not.
    err(
        &format!("{h}def f(x: Animal | Int | String, k: Type[Animal]) -> Int\n  case x\n  when k, String then 0\n  else x + 1\n  end\nend\n"),
        refused,
    );
    // Without `else`, a `case` the named classes do not cover gives `nil`:
    // the issue's function is refused for its result.
    err(
        &format!("{h}def f(x: Animal | Int, k: Type[Animal]) -> String\n  case x\n  when k then \"animal\"\n  when Int then \"int\"\n  end\nend\n"),
        "String?",
    );
    // The arm itself is narrowed to the class (a value of `k`'s class is
    // an `Animal`).
    ok(&format!("{h}def f(x: Animal | Int, k: Type[Animal]) -> Int\n  case x\n  when k then x.is_a?(Animal) ? 0 : 1\n  when Animal then 2\n  else x + 1\n  end\nend\n"));
    // A class written by its name is taken away, as before: then a later
    // arm and `else` see the rest.
    ok(&format!("{h}def f(x: Animal | Int) -> Int\n  case x\n  when Animal then 0\n  else x + 1\n  end\nend\n"));
    ok(&format!("{h}KD = Dog\ndef f(x: Animal | Int) -> Int\n  case x\n  when KD then 1\n  when Animal then 0\n  else x + 1\n  end\nend\n"));
    // A module item, a generic class without arguments.
    ok("module Named\nend\nclass Box[T]\n  @v: T\n  def initialize(@v: T); end\nend\ndef f(x: Box[Int] | Int) -> Int\n  case x\n  when Box then 0\n  else x + 1\n  end\nend\n");
    // Literals take nothing away.
    err("def f(x: Int | String) -> Int\n  case x\n  when 1, \"a\" then 0\n  else x + 1\n  end\nend\n", "expects String but found Int");
}

/// #1447: a `when` item that assigns the subject's variable: the variable
/// then no longer holds the value tested, so the arm does not narrow it,
/// and the later arms and `else` see it widened by what the item may have
/// assigned (items run in turn until one is taken), as a `case/in` guard
/// that assigns it does.
#[test]
fn a_when_item_that_assigns_the_subject_ends_its_narrowing() {
    // (The issue's: the arm narrowed `x` to `Int` by the old value's test.)
    err(
        "def g(x0: Int | String) -> Int\n  x = x0\n  case x\n  when (x = \"s\"; Int) then x + 1\n  else 0\n  end\nend\n",
        "expects String but found Int",
    );
    // Through what is left for `else`.
    err(
        "def g(x0: Int | String) -> Int\n  x = x0\n  case x\n  when String then 0\n  when (x = \"s\"; 5) then 1\n  else x + 1\n  end\nend\n",
        "expects String but found Int",
    );
    // A field as the subject.
    err(
        "class C\n  var @x: Int | String = 1\n  def g -> Int\n    case @x\n    when (@x = \"s\"; Int) then @x + 1\n    else 0\n    end\n  end\nend\n",
        "expects String but found Int",
    );
    // An item that assigns another variable keeps the subject's narrowing.
    ok("def g(x0: Int | String) -> Int\n  x = x0\n  y = 0\n  case x\n  when (y = 1; Int) then x + y\n  else 0\n  end\nend\n");
    // As `is_a?`'s argument and a `case/in` guard already were.
    err(
        "def g(x0: Int | String) -> Int\n  x = x0\n  x.is_a?((x = \"s\"; Int)) ? x + 1 : 0\nend\n",
        "expects String but found Int",
    );
}

/// #1447, #1475 (#1466's first review): a `when`'s items run in turn until
/// one matches, as `a || b || …`: the arm is entered from "item k matched,
/// the items after it did not run", joined over k, and the later arms from
/// "every item ran and none matched". An item that may assign the
/// subject's variable (`assigned_names_expr`) ends its narrowing, the
/// item's own test included (the subject is evaluated once, before).
#[test]
fn a_when_runs_its_items_until_one_matches() {
    // The review's probes that failed at run time on main: refused.
    for src in [
        "def g(x0: Int | String, y: Int | String) -> Int\n  x = x0\n  case x\n  when (x = y; Int) then x + 1\n  else 0\n  end\nend\n\n",
        "def g(x0: Int | String | Float, y: Int | Float) -> Int\n  x = x0\n  case x\n  when String then 0\n  when (x = y; Int) then x + 1\n  else 2\n  end\nend\n\n",
        "def g(x0: Int | String, y: Int | String) -> Int\n  x = x0\n  case x\n  when String then 0\n  when (x = y; 7) then 1\n  else x + 1\n  end\nend\n\n",
        "def g(x: Int | String) -> Int\n  y: Int | String = 5\n  case x\n  when Int, (y = \"s\"; String) then y.size\n  else 0\n  end\nend\n\n",
        "def g(x0: Int | String) -> Int\n  x = x0\n  case x\n  when ([1].each { |i| x = \"s\" }; Int) then x + 1\n  else 0\n  end\nend\n\n",
        "def g(x0: Int | String) -> Int\n  x = x0\n  case x\n  when String then 0\n  when ([1].each { |i| x = \"s\" }; 7) then 1\n  else x + 1\n  end\nend\n\n",
        "def g(x0: Int | String) -> Int\n  x = x0\n  y = 0\n  case x\n  when ((x, y = \"s\", 1); Int) then x + 1\n  else 0\n  end\nend\n\n",
        "def g(x0: Int | String) -> Int\n  x = x0\n  case x\n  when (\"s\" => x; Int) then x + 1\n  else 0\n  end\nend\n\n",
        "x: Int | String = 5\nr = case x\nwhen (x = \"s\"; Int) then x + 1\nelse 0\nend\n\n",
        "def g(x0: Int | String) -> Int\n  x = x0\n  case x\n  when (a = (x = \"s\"); Int) then x + 1\n  else 0\n  end\nend\n\n",
        "def g(x0: Int | String, b: Bool) -> Int\n  x = x0\n  case x\n  when (if b then x = \"s\" end; Int) then x + 1\n  else 0\n  end\nend\n\n",
        "def g(x0: Int | String) -> Int\n  x = x0\n  case x\n  when (\"#{x = \"s\"}\"; Int) then x + 1\n  else 0\n  end\nend\n\n",
        "def g(x: Int | String) -> Int\n  case x\n  when (x = \"s\"; Int) then x + 1\n  else 0\n  end\nend\n\n",
        "def g(x0: Int | String) -> Int\n  x = x0\n  case x\n  when (begin; raise \"e\"; rescue => e; x = \"s\"; end; Int) then x + 1\n  else 0\n  end\nend\n\n",
        "def g(x0: Int?, y: Int?) -> Int\n  x = x0\n  case x\n  when (x = y; Int) then x + 1\n  else 0\n  end\nend\n\n",
        "class Animal\n  def initialize; end\nend\nclass Dog < Animal\n  def bark -> String = \"woof\"\nend\nclass Cat < Animal\nend\ndef g(x0: Animal, y: Animal) -> String\n  x = x0\n  case x\n  when (x = y; Dog) then x.bark\n  else \"no\"\n  end\nend\n\n",
        "class Animal\n  def initialize; end\n  def name -> String = \"animal\"\nend\nclass Dog < Animal\n  @tag: String\n  def initialize; @tag = \"woof\"; end\n  def bark -> String = @tag\nend\nclass Cat < Animal\n  @n: Int\n  def initialize; @n = 12345; end\nend\n\ndef g(x0: Animal, y: Animal) -> String\n  x = x0\n  case x\n  when (x = y; Dog) then x.bark\n  else \"no\"\n  end\nend\n\n",
        "def g(x0: Int | String, b: Bool) -> Int\n  x = x0\n  case x\n  when String then 0\n  when (if b then x = \"s\" end; 7) then 1\n  else x + 1\n  end\nend\n\n",
    ] {
        let errs = diagnostics(src);
        assert!(!errs.is_empty(), "{src:?}");
    }
    // And those that ran right: accepted, with no warning about the `case`.
    for src in [
        "def g(x0: Int | String) -> Int\n  x = x0\n  case x\n  when Int then x + 1\n  when (x = \"t\"; String) then x.size\n  else 0\n  end\nend\n\n",
        "def lim -> Int = 3\ndef g(x0: Int | String) -> Int\n  x = x0\n  y = 0\n  n = 0\n  case x\n  when (y = lim; 1), (n += 1; 2) then y + n\n  when Int then x + n\n  when String then x.size\n  end\nend\ndef h(x: Int | String) -> Int\n  case x\n  when Int\n    x = x + 1\n    x\n  else\n    x.size\n  end\nend\ndef k(x: Int | String) -> Int\n  case (x = 4)\n  when Int then x + 1\n  else 0\n  end\nend\n\n",
        "class Animal\n  def initialize; end\n  def name -> String = \"animal\"\nend\nclass Dog < Animal\n  @tag: String\n  def initialize; @tag = \"woof\"; end\n  def bark -> String = @tag\nend\nclass Cat < Animal\n  @n: Int\n  def initialize; @n = 12345; end\nend\n\ndef f(x: Animal, k: Type[Animal])\n  case x\n  when k then puts \"is one\"\n  end\nend\nf(Cat.new, Dog)\nf(Dog.new, Dog)\n\n",
        "class Animal\n  def initialize; end\n  def name -> String = \"animal\"\nend\nclass Dog < Animal\n  @tag: String\n  def initialize; @tag = \"woof\"; end\n  def bark -> String = @tag\nend\nclass Cat < Animal\n  @n: Int\n  def initialize; @n = 12345; end\nend\n\ndef f(x: Animal | Int, k: Type[Animal]) -> String\n  case x\n  when k then \"a\"\n  when Int then \"i\"\n  else \"e\"\n  end\nend\n\n",
        "class Animal\n  def initialize; end\n  def name -> String = \"animal\"\nend\nclass Dog < Animal\n  @tag: String\n  def initialize; @tag = \"woof\"; end\n  def bark -> String = @tag\nend\nclass Cat < Animal\n  @n: Int\n  def initialize; @n = 12345; end\nend\n\ndef f(x: Animal | Int | String, k: Type[Animal]) -> String?\n  case x\n  when k then \"a\"\n  when Int then \"i\"\n  end\nend\n\n",
        "class Animal\n  def initialize; end\n  def name -> String = \"animal\"\nend\nclass Dog < Animal\n  @tag: String\n  def initialize; @tag = \"woof\"; end\n  def bark -> String = @tag\nend\nclass Cat < Animal\n  @n: Int\n  def initialize; @n = 12345; end\nend\n\ndef f(x: Animal | Int, k: Type[Dog]) -> String?\n  case x\n  when k then \"d\"\n  when Animal then \"a\"\n  when Int then \"i\"\n  end\nend\n\n",
        "class Animal\n  def initialize; end\n  def name -> String = \"animal\"\nend\nclass Dog < Animal\n  @tag: String\n  def initialize; @tag = \"woof\"; end\n  def bark -> String = @tag\nend\nclass Cat < Animal\n  @n: Int\n  def initialize; @n = 12345; end\nend\n\ndef f(x: Animal?, k: Type[Animal]) -> String?\n  case x\n  when k then \"a\"\n  when nil then \"n\"\n  end\nend\ndef f2(x: Animal?, k: Type[Animal]) -> String?\n  case x\n  when k then \"a\"\n  when Nil then \"n\"\n  end\nend\n\n",
        "class Animal\n  def initialize; end\n  def name -> String = \"animal\"\nend\nclass Dog < Animal\n  @tag: String\n  def initialize; @tag = \"woof\"; end\n  def bark -> String = @tag\nend\nclass Cat < Animal\n  @n: Int\n  def initialize; @n = 12345; end\nend\n\ndef f(x: Animal | Int, k: Type[Animal], j: Type[Animal]) -> String?\n  case x\n  when k, j then \"a\"\n  when Int then \"i\"\n  end\nend\n[1, 2].each do |i|\n  x: Animal = Cat.new\n  k = Dog\n  case x\n  when k then puts \"dog\"\n  end\nend\ndef gen[T](v: T, x: Animal, k: Type[Animal]) -> T\n  case x\n  when k then puts \"g\"\n  end\n  v\nend\ngen(1, Cat.new, Dog); gen(\"s\", Dog.new, Dog)\ni = 0\nwhile i < 2\n  y: Animal = Dog.new\n  kk = Dog\n  case y\n  when kk then puts \"w\"\n  end\n  i += 1\nend\n\n",
        "class Animal\n  def initialize; end\n  def name -> String = \"animal\"\nend\nclass Dog < Animal\n  @tag: String\n  def initialize; @tag = \"woof\"; end\n  def bark -> String = @tag\nend\nclass Cat < Animal\n  @n: Int\n  def initialize; @n = 12345; end\nend\n\ndef count(xs: Array[Animal], k: Type[Animal]) -> Int\n  n = 0\n  xs.each do |x|\n    case x\n    when k then n += 1\n    end\n  end\n  n\nend\n\n",
    ] {
        ok(src);
    }
    let sized = "expects String but found Int";
    // Both orders of two items, and three with the assignment in each
    // place: the body may be entered without it.
    for items in [
        "Int, (y = \"s\"; String)",
        "(y = \"s\"; String), Int",
        "Int, Float, (y = \"s\"; String)",
        "Int, (y = \"s\"; String), Float",
    ] {
        err(
            &format!("def g(x: Int | String | Float) -> Int\n  y: Int | String = 5\n  case x\n  when {items} then y + 1\n  else 0\n  end\nend\n"),
            sized,
        );
    }
    // An item that assigns the subject: its own test is against the old
    // value, so it narrows nothing, nor do the later items.
    err(
        "def g(x0: Int | String, y: Int | String) -> Int\n  x = x0\n  case x\n  when (x = y; Int) then x + 1\n  else 0\n  end\nend\n",
        sized,
    );
    // An item that never returns: no path matches by it, and the arm is
    // entered from the other items only.
    ok("def g(x: Int | String, c: Bool) -> Int\n  case x\n  when (c ? raise(\"no\") : Int), Int then x + 1\n  else 0\n  end\nend\n");
    // `&&`/`||` inside an item: an assignment that may not run.
    err(
        "def g(x0: Int | String, c: Bool) -> Int\n  x = x0\n  case x\n  when (c && (x = \"s\"; true)) ? String : Int then 0\n  when Int then x + 1\n  else 0\n  end\nend\n",
        sized,
    );
    // A `var` field subject is not narrowed by `when` at all; an item that
    // assigns it through a method changes nothing there.
    err(
        "class C\n  var @x: Int | String = 1\n  def bump -> Bool\n    @x = \"s\"\n    true\n  end\n  def g -> Int\n    case @x\n    when Int then @x + 1\n    else 0\n    end\n  end\nend\n",
        sized,
    );
    // A `when` in a loop body, checked again after the loop's widening.
    err(
        "def g(xs: Array[Int | String]) -> Int\n  n = 0\n  y: Int | String = 1\n  xs.each do |x|\n    case x\n    when Int, (y = \"s\"; String) then n = n + y\n    else n\n    end\n  end\n  n\nend\n",
        "no overload of `+` on Int matches (Int | String)",
    );
}

#[test]
fn an_extensions_equality_is_an_ordinary_method() {
    // A class's own `==`/`!=` keep the rule: one `Object` parameter,
    // a `Bool` result.
    err(
        "class Cond\nend\nclass A\n  override def ==(other: Object) -> Cond = Cond.new\nend",
        "`==` returns Cond but `Object#==`, which it overrides, returns Bool",
    );
    err(
        "class A\n  def ==(other: String) -> Bool = true\nend",
        "`==` takes one parameter of type `Object`",
    );
    // In an extension: any parameters and result, overloads.
    ok("class Cond\nend\nclass Col\nend\nmodule M\n  extension Col\n    def ==(other: String) -> Cond = Cond.new\n    def ==(other: Int) -> Cond = Cond.new\n    def !=(other: String) -> Cond = Cond.new\n  end\nend\nusing M\nc = Col.new\nx: Cond = c == \"a\"\ny: Cond = c == 1\nz: Cond = c != \"b\"");
    // `!=` is `!(a == b)`: not of a condition.
    err(
        "class Cond\nend\nclass Col\nend\nmodule M\n  extension Col\n    def ==(other: String) -> Cond = Cond.new\n  end\nend\nusing M\nc = Col.new\np c != \"x\"",
        "`!=` on Col is `!(a == b)`, but the extension's `==` returns Cond: define `!=` in the extension",
    );
    ok("class Col\nend\nmodule M\n  extension Col\n    def ==(other: String) -> Bool = true\n  end\nend\nusing M\nc = Col.new\nb: Bool = c != \"x\"");
    // No narrowing by an extension's `==`: the branch keeps the type.
    err(
        "class Cond\nend\nmodule M\n  extension Nil\n    def ==(other: Nil) -> Cond = Cond.new\n  end\nend\nusing M\ndef f(x: Int?) -> Int\n  if x == nil\n    0\n  else\n    x + 1\n  end\nend",
        "undefined method `+` for Nil",
    );
    // An extension's `==` for a superclass's abstract one is refused by
    // rule A (#636), and no witness to check as an override (#665's
    // decision (α)).
    err(
        "class Cond\nend\nabstract class Base\n  abstract override def ==(other: Object) -> Bool\n  override def hash -> Int = 0\nend\nextension Shape\n  def ==(other: String) -> Cond = Cond.new\nend\nclass Shape < Base\nend",
        "`Shape` has `Base#==` from its superclass `Base`, so it is implemented in `Shape` (its own methods, includes or superclasses), not by a top-level `extension Shape`'s method",
    );
}

/// An override or implementation keeps `Self` where the overridden
/// signature says it (docs/01 §3), unless no class can inherit from the
/// overriding one (`data`, variants, built-in value classes).
#[test]
fn an_override_keeps_self() {
    let base = "class Base\n  def initialize; end\n  def twice -> Self = self\n  def each_me(&: (Self) -> Void) -> Void = yield(self)\nend\n";
    // The result: the class's own name is refused, `Self` accepted.
    err(
        &format!("{base}class C < Base\n  def twice -> C = C.new\nend\nclass D < C\nend\ndef f[T <: Base](t: T) -> T = t.twice\np f(D.new)"),
        "`twice` returns C but `Base#twice`, which it overrides, returns Self: write `Self` where it says `Self`",
    );
    ok(&format!(
        "{base}class C < Base\n  override def twice -> Self = self\nend"
    ));
    // A block's parameter.
    err(
        &format!("{base}class C < Base\n  def each_me(&: (C) -> Void) -> Void = yield(self)\nend"),
        "takes a block of type (C) -> Void but `Base#each_me`, which it overrides, is given one of type (Self) -> Void: write `Self`",
    );
    ok(&format!(
        "{base}class C < Base\n  override def each_me(&: (Self) -> Void) -> Void = yield(self)\nend"
    ));
    // A module's method, implemented.
    let dup = "module Dup\n  abstract def dup2 -> Self\nend\n";
    err(
        &format!("{dup}class K\n  include Dup\n  def dup2 -> K = K.new\nend"),
        "`dup2` returns K but `Dup#dup2`, which it overrides, returns Self",
    );
    // No class inherits from a `data` type or a variant: its name is `Self`.
    ok(&format!(
        "{dup}data P(x: Int)\n  include Dup\n  def dup2 -> P = P.new(x)\nend"
    ));
    // An enum's variants are its subclasses (tmp/repro/override-self-enum-variant.qz).
    err(
        &format!("{dup}enum E\n  include Dup\n  variant A\n  variant B\n  def dup2 -> E = E::B\nend\ndef g[T <: Dup](t: T) -> T = t.dup2\ny: E::A = g(E::A)"),
        "`dup2` returns E but `Dup#dup2`, which it overrides, returns Self",
    );
    ok(&format!(
        "{dup}enum E\n  include Dup\n  variant A\n  variant B\n  def dup2 -> Self = self\nend"
    ));
    // A class method alike.
    err(
        "class Base\n  def initialize; end\n  def self.build -> Self = new\nend\nclass C < Base\n  def self.build -> C = C.new\nend",
        "`build` returns C but `Base.build`, which it overrides, returns Self",
    );
    // A class method in the place of `Object#dup`, whose result is the
    // class value it is called on, is refused whatever it returns (#950:
    // it would be checked for `C` alone, and `C`'s subclasses inherit it).
    let dup = "`C.dup` would take the place of `Object#dup` on the class value, whose result (Self) names the class it is called on";
    err(
        "class C\n  def initialize; end\n  def self.dup -> Self = new\nend",
        dup,
    );
    err(
        "class C\n  def initialize; end\n  def self.dup -> Type[C] = self\nend",
        dup,
    );
    // Another type is not told to write `Self`.
    let errs = diagnostics(&format!(
        "{base}class C < Base\n  def twice -> Int = 1\nend"
    ))
    .join("\n");
    assert!(
        errs.contains("returns Int but `Base#twice`") && !errs.contains("write `Self`"),
        "{errs}"
    );
}

/// `Self.new(...)` in an instance method (docs/01 §9): typed `Self`; a
/// subclass inheriting the method keeps a compatible `initialize` or
/// overrides the method; refused where there is no such `self`.
#[test]
fn self_new_in_instance_methods() {
    let base = "class Base\n  @n: Int\n  def initialize(@n: Int); end\n  def twice -> Self = Self.new(@n * 2)\nend\n";
    // A `-> Self` override whose body is `Self.new(...)`.
    ok(&format!("{base}class C < Base\n  override def twice -> Self = Self.new(3)\nend\nclass D < C\nend\ny: D = D.new(1).twice"));
    // An incompatible `initialize` is refused at the subclass.
    err(
        &format!("{base}class Bad < Base\n  @s: String\n  def initialize(@s: String)\n    super(1)\n  end\nend"),
        "`Bad#initialize` does not take the arguments of `Self.new` in `Base#twice`, which `Bad` inherits",
    );
    // A compatible one (an optional parameter added), or an override.
    ok(&format!("{base}class Fine < Base\n  @s: String\n  def initialize(n: Int, s: String = \"x\")\n    @s = s\n    super(n)\n  end\nend"));
    ok(&format!("{base}class Over < Base\n  @s: String\n  def initialize(@s: String)\n    super(1)\n  end\n  override def twice -> Self = self\nend"));
    // The arguments are checked against the class's `initialize`.
    err(
        "class Base\n  @n: Int\n  def initialize(@n: Int); end\n  def bad -> Self = Self.new(\"x\")\nend",
        "expects Int but found String",
    );
    // Where there is no instance method's `self` to build the class of.
    err(
        "module M\n  def mk -> Self = Self.new\nend",
        "`Self.new` in a module's method",
    );
    err(
        "class K\n  def go -> Int\n    5.instance_exec { Self.new(1) }\n    1\n  end\nend",
        "which a block with another receiver hides",
    );
    err("def g -> Int = Self.new(1)", "`Self.new` in a function");
    // A construction among its arguments is checked as any.
    err(
        "abstract class Shape\n  abstract def area -> Int\nend\nclass Base\n  @s: Shape\n  def initialize(@s: Shape); end\n  def make -> Self = Self.new(Shape.new)\nend",
        "cannot instantiate `Shape`",
    );
    // It reads `self`: a task's block captures it only if Shareable.
    err(
        "class Base\n  var @n: Int\n  def initialize(@n: Int); end\n  def n -> Int = @n\n  def spawned -> Int\n    t = Task.spawn { Self.new(3).n }\n    t.await\n  end\nend",
        "`self`, whose class `Self.new` builds, has the non-shareable type Base",
    );
    err(
        "class K\n  def initialize; end\n  def self.mk -> Self = Self.new\nend",
        "`Self.new` is written in an instance method",
    );
}

#[test]
fn a_def_initialize_block_is_checked_as_an_initialize() {
    // docs/14 §5: the block given to `def_initialize` assigns the
    // bound's fields on every path, before the object is used, with
    // `super` directly in it (a bare one is `super()`, docs/01 §3:
    // `super(...)` passes the block's parameters).
    let class = |body: &str| {
        format!(
            "class Base\n  @a: Int\n  @b: String? = nil\n  @c: String?\n  def initialize(@a: Int); @c = nil; end\n  def show -> Void = puts \"a\"\n  static def self.gen -> Void\n    def_initialize(:x) do |x: Int|\n      {body}\n    end\n  end\nend\n"
        )
    };
    ok(&class("@c = nil\n      @a = x\n      show"));
    ok(&class("super(x)"));
    // (Not a field assigned after `super`, decided 2026-12-05 on #1423: the
    // parent may have let the object leave; assign it before.)
    err(
        &class("super(x)\n      @a = 2"),
        "field `@a` is assigned after the object may have left the generated `initialize`: a method running meanwhile may have seen it; assign the field before `super`",
    );
    ok(&class(
        "raise \"no\" if x < 0\n      @c = \"c\"\n      @a = x",
    ));
    err(
        &class("@c = nil\n      if x > 0\n        @a = x\n      end"),
        "field `@a` is not assigned on every path through the generated `initialize`",
    );
    err(
        &class("@c = nil\n      next if x > 0\n      @a = x"),
        "field `@a` is not assigned on every path through the generated `initialize`",
    );
    err(
        &class("@c = nil\n      p self\n      @a = x"),
        "the object is used before field `@a` is assigned",
    );
    err(
        &class("@c = nil\n      show\n      @a = x"),
        "the object is used before field `@a` is assigned",
    );
    err(
        &class("@a = x"),
        "field `@c` must be assigned in the generated `initialize`",
    );
    err(
        &class("@c = nil\n      @a = x\n      f = -> { @a = 2 }"),
        "a closure that may run later, after `initialize`, cannot assign it",
    );
    err(
        &class("super"),
        "is missing the argument `a` (a bare `super` passes nothing: write `super(...)` to pass the method's arguments)",
    );
    ok(&class("super(...)"));
    err(
        &class("[1].each { super(x) }"),
        "`super` in `initialize` must be called directly, not from a block or lambda",
    );
    err(
        &class("super(\"s\")"),
        "argument `a` of initialize(a: Int) -> Void expects Int but found String",
    );
}

#[test]
fn deinitialize_cannot_be_called() {
    // docs/03 §4: the runtime runs `deinitialize` when the object is
    // released; any other call would run it again.
    let class = "class K\n  def deinitialize -> Void\n    puts \"bye\"\n  end\n  def self.deinitialize -> Void = puts \"class\"\nend\n";
    let msg = "`deinitialize` runs when the object is released; it cannot be called";
    err(&format!("{class}K.new.deinitialize"), msg);
    err(
        "class J\n  def deinitialize -> Void = puts \"j\"\n  def go -> Void = deinitialize\nend\n",
        msg,
    );
    err(
        "class J\n  def deinitialize -> Void = puts \"j\"\n  def go -> Void = self.deinitialize\nend\n",
        msg,
    );
    err(&format!("{class}f = K.new.:deinitialize"), msg);
    err(&format!("{class}[K.new].each(&:deinitialize)"), msg);
    err(
        "class J\n  def deinitialize -> Void = puts \"j\"\n  alias bye deinitialize\nend\n",
        "`deinitialize` cannot be aliased",
    );
    // `super` in a block or lambda could run the parent's again, or after
    // the release.
    err(
        &format!(
            "{class}class L < K\n  override def deinitialize -> Void\n    3.times {{ super }}\n  end\nend\n"
        ),
        "`super` in `deinitialize` must be called directly, not from a block or lambda",
    );
    // `super` in a `deinitialize` chains the parent's; a class method of
    // the name is an ordinary one.
    ok(&format!("{class}class L < K\n  override def deinitialize -> Void\n    puts \"l\"\n    super\n  end\nend\nK.deinitialize\n"));
}

#[test]
fn super_runs_once_per_path() {
    // docs/01 §3: in `initialize` and `deinitialize`, a second `super` on
    // a path is an error; one per branch is fine.
    let class = |init: &str, deinit: &str| {
        format!(
            "class P\n  @a: Int\n  def initialize(@a: Int); end\n  def deinitialize -> Void = puts \"p\"\nend\nclass C < P\n  def initialize(x: Int)\n    {init}\n  end\n  override def deinitialize -> Void\n    {deinit}\n  end\nend\n"
        )
    };
    let again = "runs the parent's `initialize` once: it is already called on this path";
    let again_d = "runs the parent's `deinitialize` once: it is already called on this path";
    ok(&class(
        "if x > 0\n      super(1)\n    else\n      super(2)\n    end",
        "if 1 > 0\n      super\n    else\n      super\n    end",
    ));
    ok(&class(
        "if x > 0\n      super(1)\n      return\n    end\n    super(2)",
        "super",
    ));
    err(&class("super(1)\n    super(2)", "super"), again);
    err(&class("super(1)", "super\n    super()"), again_d);
    err(
        &class("if x > 0\n      super(1)\n    end\n    super(2)", "super"),
        again,
    );
    err(
        &class("super(1)", "if 1 > 0\n      super\n    end\n    super"),
        again_d,
    );
    err(
        &class(
            "i = 0\n    while i < x\n      super(i)\n      i += 1\n    end\n    @a = 1",
            "super",
        ),
        "`super` runs the parent's `initialize` once: it is called in a loop",
    );
    err(
        &class(
            "super(1)",
            "i = 0\n    while i < 2\n      super\n      i += 1\n    end",
        ),
        "`super` runs the parent's `deinitialize` once: it is called in a loop",
    );
    err(
        &class(
            "begin\n      super(1)\n    rescue\n      super(2)\n    end",
            "super",
        ),
        again,
    );
    err(
        &class(
            "super(1)",
            "begin\n      super\n    ensure\n      super\n    end",
        ),
        again_d,
    );
    err(
        &class("begin\n      super(1)\n    rescue\n      retry\n    end", "super"),
        "`super` runs the parent's `initialize` once: `retry` runs the `begin` body and this clause, which call it, again",
    );
    // A `super` in the rescue clause, which a `retry` runs again.
    err(
        &class(
            "begin\n      @a = x\n    rescue\n      super(1)\n      retry\n    end",
            "begin\n      p 1\n    rescue\n      super\n      retry\n    end",
        ),
        "`retry` runs the `begin` body and this clause, which call it, again",
    );
    // A guard (or pattern) that called `super` and did not match leaves
    // it called for the next arm; so does a parameter default.
    err(
        &class(
            "case x\n    in 1 if (super(1); false)\n      p 1\n    in _\n      super(2)\n    end",
            "super",
        ),
        again,
    );
    err(
        &class(
            "super(1)",
            "case 1\n    in 1 if (super; false)\n      p 1\n    else\n      super\n    end",
        ),
        again_d,
    );
    err(
        "class P\n  def initialize; end\nend\nclass C < P\n  def initialize(x: Int = (super(); 1))\n    super()\n  end\nend\n",
        again,
    );
    // Two defaults, or two pins of one pattern, each calling `super`.
    err(
        "class P\n  def initialize; end\nend\nclass C < P\n  def initialize(a: Int = (super(); 1), b: Int = (super(); 2))\n  end\nend\n",
        again,
    );
    err(
        "class P\n  def initialize(x: Int = 0); end\nend\nclass C < P\n  def initialize\n    case [nil, nil]\n    in [^(super()), ^(super())] then 1\n    else 2\n    end\n  end\nend\n",
        again,
    );
    // An `ensure` that always raises leaves nothing after the `begin`.
    ok(&class(
        "begin\n      super(1)\n    ensure\n      raise \"x\" if x > 0\n    end",
        "begin\n      super\n    ensure\n      raise \"x\"\n    end\n    super",
    ));
    // A branch that called `super` and returned does not fall through
    // the `ensure`.
    ok(&class(
        "begin\n      if x > 0\n        super(1)\n        return\n      end\n    ensure\n      p 1\n    end\n    super(2)",
        "begin\n      if 1 > 0\n        super\n        return\n      end\n    ensure\n      p 1\n    end\n    super",
    ));
}

#[test]
fn initialize_and_deinitialize_are_not_field_names() {
    // docs/01 §3: a field's reader would be the method only the runtime
    // (or `new`) calls.
    let d = "`deinitialize` is a reserved name: the runtime runs it when the object is released";
    let i = "`initialize` is a reserved name: `new` runs it to make the object";
    err("data D = (deinitialize: Int)", d);
    err("data D = (initialize: Int)", i);
    err("enum E\n  variant V(deinitialize: Int)\nend", d);
    err("class K\n  @deinitialize: Int = 1\nend", d);
    err(
        "class K\n  @deinitialize: Int = 1\n  attr_reader :deinitialize\nend",
        d,
    );
    err("class K\n  @initialize: Int = 1\nend", i);
}

/// #1344 (decided 2026-12-04, R-type′): a call on a union receiver whose
/// members resolve to different methods is refused where a value can reach
/// an entry whose method is tied to the type it was checked at, from a
/// member that resolved another method, and the class test cannot tell
/// them apart: the issue's reproducer (a `Q[String]` held as a `P[String]`
/// would run `Q[Int]`'s conditional extension), a method a conditional
/// extension's include brings (F1), `!` (F2), a class's own overloads
/// picked per member (F3), a type-parameter member whose bounds give no
/// class. Accepted: members resolving one method (F5), a dispatch pair
/// (an override), a subclass fixing its arguments (`IQ | P[String]`), a
/// method suiting every instance.
#[test]
fn a_union_call_is_refused_where_its_class_tests_cannot_tell() {
    let pq = "class P[T]\n  @v: T\n  def initialize(@v: T); end\nend\nclass Q[T] < P[T]\nend\nextension P[T]\n  def tj -> String = \"P\"\nend\nextension Q[T <: Int]\n  def tj -> String = \"Q #{@v + 1}\"\nend\n";
    err(
        &format!("{pq}def f(v: Q[Int] | P[String]) -> String = v.tj\n"),
        "cannot tell at run time which `tj` to call: a value of type P[String] may be a Q at other type arguments, and the run time would call `extension Q[T <: Int]#tj`, checked for Q[Int], where its type calls `extension P[T]#tj` (give the value one type first)",
    );
    err(
        &format!("{pq}def f[A <: Q[Int], B <: P[String]](v: A | B) -> String = v.tj\n"),
        "cannot tell at run time which `tj` to call",
    );
    err(
        "extension Array[T <: String]\n  def to_s -> String = \"AS\"\nend\nclass Cell[T]\n  @c: T\n  def initialize(@c: T); end\n  def with[R](&: (T) -> R) -> R = yield(@c)\nend\ndef f(v: Cell[[Int, Int]] | Cell[Array[String]]) -> String = v.with { |x| \"#{x}\" }\n",
        // (The interpolation's own record of `Array`'s `to_s` disagrees
        // first; the node reports one refusal.)
        "cannot tell at run time which `to_s` the interpolation calls for Array",
    );
    // (A type parameter's value reaching the `Proc` entry is a `Proc`,
    // and `Proc#tj` suits every one: untied, accepted. With a tied method,
    // a conditional extension's, its bounds give no class: refused.)
    ok("extension Proc\n  def tj -> String = \"proc\"\nend\nextension Object\n  def tj -> String = \"object\"\nend\ndef i[A](v: ((Int) -> Int) | A) -> String = v.tj\n");
    err(
        "class Bx[T]\n  @v: T\n  def initialize(@v: T); end\nend\nextension Bx[T <: Int]\n  def tj -> String = \"int\"\nend\nextension Object\n  def tj -> String = \"object\"\nend\ndef i[A](v: Bx[Int] | A) -> String = v.tj\n",
        "may be of any class within its bounds",
    );
    // (A tuple member's entry is tested by its class, #1398: every array
    // reaches it. An `Enumerable[String]` holding an `Array[String]` takes
    // the `Array` entry's method, an unconditional extension's, which suits
    // every array: accepted. A conditional one is tied: refused.)
    ok("extension Array[T]\n  def tj -> String = \"A\"\nend\nextension Enumerable[T <: String]\n  def tj -> String = \"ES\"\nend\ndef f(v: Enumerable[String] | [Int, Int]) -> String = v.tj\n");
    err(
        "extension Array[T <: Int]\n  def tj -> String = \"A\"\nend\nextension Enumerable[T <: String]\n  def tj -> String = \"ES\"\nend\ndef f(v: Enumerable[String] | [Int, Int]) -> String = v.tj\n",
        "cannot tell at run time which `tj` to call",
    );
    ok("extension String\n  def blank? -> Bool = empty?\nend\nextension Array[T]\n  def blank? -> Bool = empty?\nend\ndef b(x: String | Array[Int]) -> Bool = x.blank?\n");
    ok("class Box[T]\n  @v: T\n  def initialize(@v: T); end\nend\nclass IntBox < Box[Int]\n  def initialize; super(1); end\nend\nextension Box[T]\n  def tag -> String = \"box\"\nend\nextension IntBox\n  def tag -> String = \"intbox\"\nend\ndef f(v: Box[String] | IntBox) -> String = v.tag\n");
    // F1, F2, F3 (#1407's review `a2`, `n1`, `v3`).
    err("class P[T]\n  @v: T\n  def initialize(@v: T); end\n  def v -> T = @v\n  def tj -> String = \"P\"\nend\nclass Q[T] < P[T]\nend\nmodule Tg\n  abstract def val -> Int\n  def tj -> String = \"Tg #{val + 1}\"\nend\nextension Q[T <: Int]\n  include Tg\n  def val -> Int = @v + 1\nend\ndef up(q: Q[String]) -> P[String] = q\ndef f(v: Q[Int] | P[String]) -> String = v.tj\n\n", "which `tj` to call");
    err("class P[T]\n  @v: T\n  def initialize(@v: T); end\n  def v -> T = @v\nend\nclass Q[T] < P[T]\nend\ndef up(q: Q[String]) -> P[String] = q\nextension Q[T <: Int]\n  def ! -> String = \"Q! #{@v + 1}\"\nend\ndef f(v: Q[Int] | P[String]) -> String\n  r = !v\n  r.to_s\nend\n\n", "which `!` to call");
    err("class P[T]\n  @v: T\n  def initialize(@v: T); end\n  def put(x: Object) -> String = \"obj\"\n  def put(x: T) -> Array[T] = [@v, x]\nend\nclass Q[T] < P[T]\nend\ndef up(q: Q[String]) -> P[String] = q\ndef h(v: Q[Int] | P[String]) -> String\n  r = v.put(1)\n  if r.is_a?(String)\n    \"str #{r}\"\n  else\n    \"ints #{r[0] + r[1]}\"\n  end\nend\n\n", "which `put` to call");
    // F5: one method for the members a test cannot tell apart (`r3`, `x1`).
    ok("extension String\n  def blank? -> Bool = empty?\nend\nextension Array[T]\n  def blank? -> Bool = empty?\nend\ndef b(x: String | Array[Int] | Array[String]) -> Bool = x.blank?\n\n");
    ok("class P[T]\n  @v: T\n  def initialize(@v: T); end\n  def v -> T = @v\nend\nclass Q[T] < P[T]\nend\ndef up(q: Q[String]) -> P[String] = q\nextension P[T]\n  def g -> T = @v\n  def lv -> String = \"P\"\nend\nextension Int\n  def g -> Int = self\n  def lv -> String = \"I\"\nend\ndef f(v: Q[Int] | P[String] | Int) -> String\n  r = v.g\n  if r.is_a?(Int)\n    \"int #{r + 1}\"\n  else\n    \"str #{r.size}\"\n  end\nend\ndef l(v: Q[Int] | P[String] | Int) -> String = v.lv\n\n");
    // A dispatch pair, an override: the value runs what dispatch gives.
    ok("class Animal\n  def initialize; end\n  def speak -> String = \"a\"\nend\nclass Dog < Animal\n  override def speak -> String = \"d\"\nend\nclass Other\n  def initialize; end\nend\nextension Other\n  def speak -> String = \"o\"\nend\ndef f(v: Animal | Other) -> String = v.speak\n");
    // A subclass fixing its arguments: the test of `IQ` tells it.
    ok("class P[T]\n  @v: T\n  def initialize(@v: T); end\n  def v -> T = @v\n  def tj -> String = \"P\"\nend\nclass Q[T] < P[T]\nend\nmodule Tg\n  abstract def val -> Int\n  def tj -> String = \"Tg #{val + 1}\"\nend\nextension Q[T <: Int]\n  include Tg\n  def val -> Int = @v + 1\nend\nclass IQ < Q[Int]\n  def initialize; super(1); end\nend\nextension IQ\n  def tj -> String = \"IQ\"\nend\ndef f(v: IQ | P[String]) -> String = v.tj\n");
    // An over-refusal, stated (#1407's review `m1c`): an `M[String]` that is
    // a `D[String]` dispatches the abstract `M#x` to the inherited `Base#x`,
    // which the override relation does not pair (`Base` includes no `M`).
    err("module M[X]\n  abstract def x -> X\n  def get -> X = self.x\nend\nclass Base[T]\n  @v: T\n  def initialize(@v: T); end\n  def x -> T = @v\nend\nclass D[T] < Base[T]\n  include M[T]\nend\ndef up(d: D[Int]) -> Base[Int] = d\ndef f(v: M[String] | Base[Int]) -> String | Int = v.x\n\n", "which `x` to call");
    // #1421 (decided 2026-12-09, (Q)): a member that resolved a module's
    // requirement, against an entry whose class the module is not above,
    // stays in both clauses. The programs of #1630's reviews, which a
    // narrowing of them accepted and ran wrong:
    // #1630's first review (h1): `Base#x(a: T)` with `K < Base[String]`
    // overloading `x(Int)`; the entry would run `K#x(String)` on an Int.
    err(
        "module M\n  abstract def x(a: Int) -> Int\nend\nclass Base[T]\n  def initialize; end\n  def x(a: T) -> Int = 7\nend\nclass K < Base[String]\n  include M\n  override def x(a: String) -> Int = a.size\n  def x(a: Int) -> Int = a\nend\ndef f(v: M | Base[Int]) -> Int = v.x(1)\ndef up(b: M) -> M = b\n",
        "cannot tell at run time which `x` to call: a value of type M may be a Base, and the run time would call `Base#x(T)`, which does not take the calls of `M#x(Int)`, the method its type calls (give the value one type first)",
    );
    // quarz-lean's c1: `Base#x(a: Object) -> T` beside `K`'s witness `x(Int)`.
    err(
        "module M\n  abstract def x(a: Int) -> Int\nend\nclass Base[T]\n  def initialize(@v: T); end\n  def x(a: Object) -> T = @v\nend\nclass K < Base[String]\n  include M\n  def initialize\n    super(\"s\")\n  end\n  def x(a: Int) -> Int = a\nend\ndef f(v: M | Base[Int]) -> Int = v.x(1)\ndef up(b: M) -> M = b\ndef g(m: M) -> Int = m.x(1)\n",
        "cannot tell at run time which `x` to call: a value of type M may be a Base, and the run time would call `Base#x(Object)`, which does not take the calls of `M#x(Int)`, the method its type calls: it returns T, where Int is expected",
    );
    // #1630's second review (t3): `Base#x(a: Object) -> Self` through a
    // type-parameter member; the entry would return the K as a `Sub`.
    err(
        "module M\n  abstract def x(a: Int) -> Int\nend\nclass Base\n  def initialize; end\n  def x(a: Object) -> Self = self\nend\nclass Sub < Base\n  @s: String\n  def initialize(@s: String); end\n  def only -> Int = @s.size\nend\nclass K < Base\n  include M\n  def x(a: Int) -> Int = 1\nend\ndef h[B <: Base](v: M | B) -> Int | B = v.x(1)\ndef call(v: M | Sub) -> Int | Sub = h(v)\ndef up(m: M) -> M | Sub = m\n",
        "cannot tell at run time which `x` to call: a value of type M may be a Base, and the run time would call `Base#x(Object)`, which does not take the calls of `M#x(Int)`, the method its type calls: it returns Base, where Int is expected",
    );
}

#[test]
fn a_union_of_a_procedure_and_a_class_does_not_call_both_one_way() {
    // #1437: a procedure member's `call`, `[]` or `===` runs the
    // procedure, a class member's its method, and no table dispatches
    // between them: the call ran one way for every member (a `TypeError`
    // for the class, or the class's method on the lambda). Refused, in
    // either order, with a member answering by an extension too, three
    // members, a type parameter, behind `&.`, and for a block given the
    // union; procedures alone, or narrowed with `case`, are accepted. (A
    // block checked once per type is quarz#1482's.)
    let q = "class Q\n  def initialize; end\n  def call -> Int = 5\n  def [](i: Int) -> Int = 5\n  override def ===(x: Object) -> Bool = true\nend\n";
    let union =
        "runs one way for every member, so the members must agree; narrow the receiver with `case`";
    for (src, what) in [
        ("def f(v: Q | (() -> Int)) -> Int = v.call", "`call` is a procedure call for () -> Int and a method for Q"),
        ("def f(v: (() -> Int) | Q) -> Int = v.call", "`call` is a procedure call for () -> Int and a method for Q"),
        ("def f(v: (() -> Int) | Q) -> Int = v.()", "`call` is a procedure call for () -> Int and a method for Q"),
        ("def f(v: (Int) -> Int | Q) -> Int = v[0]", "`[]` is a procedure call for (Int) -> Int and a method for Q"),
        ("def f(v: (Int) -> Bool | Q) -> Bool = v === 1", "`===` is a procedure call for (Int) -> Bool and a method for Q"),
        ("def f(v: (() -> Int)? | Q) -> Int = v&.call || 0", "`call` is a procedure call for () -> Int and a method for Q"),
        ("def f[T <: Q](v: (() -> Int) | T) -> Int = v.call", "`call` is a procedure call for () -> Int and a method for T"),
        ("class Q2\n  def initialize; end\n  def call -> Int = 7\nend\ndef f(v: (() -> Int) | Q | Q2) -> Int = v.call", "`call` is a procedure call for () -> Int and a method for Q"),
        ("class Q3\n  def initialize; end\nend\nextension Q3\n  def call -> Int = 9\nend\ndef f(v: (() -> Int) | Q3) -> Int = v.call", "`call` is a procedure call for () -> Int and a method for Q3"),
    ] {
        let errors = diagnostics(&format!("{q}{src}"));
        assert_eq!(errors.len(), 1, "{src}: {errors:?}");
        assert!(errors[0].contains(what) && errors[0].contains(union), "{src}: {errors:?}");
    }
    // A member without the method: that is the one error.
    let errors = diagnostics(
        "class R\n  def initialize; end\nend\ndef f(v: (() -> Int) | R) -> Int = v.call",
    );
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].contains("undefined method `call` for R"),
        "{errors:?}"
    );
    // A block under an overload search, given the union (reported once
    // the check is kept: no "no overload" in its place).
    let errors = diagnostics(&format!(
        "{q}def w(&b: (Q | (() -> Int)) -> Int) -> Int = 1\ndef w(&b: (Int) -> Int) -> Int = 2\np w {{ |v| v.call }}"
    ));
    assert_eq!(errors.len(), 1, "{errors:?}");
    // Accepted: procedures alone, classes alone (by a table), narrowed.
    ok("def f(v: (() -> Int) | (() -> String)) -> String = v.call.to_s\np f(-> { 1 })");
    ok(&format!("{q}class Q2\n  def initialize; end\n  def call -> Int = 7\nend\ndef g(v: Q | Q2) -> Int = v.call\np g(Q2.new)"));
    ok(&format!("{q}def f(v: (() -> Int) | Q) -> Int\n  case v\n  in Q then v.call\n  else v.call\n  end\nend\np f(-> {{ 1 }})"));
}

/// #1344 (decided 2026-12-04, R-type′): every class-tested table is written
/// only where its rule checks it (`note_union_table_in`, `check_str_parts`
/// through `note_interp_to_s`, and `!`'s `not_method` through
/// `note_not_table`), or moved or restored from such a table
/// (`discard_tables`, `restore_union_record`, `check_op_logical`,
/// `check_op_reader`). A new writer fails here: it must call
/// `check_table_tests` and be listed.
/// #1407 (decided 2026-12-04, P′): `!` on a union, or in a block checked
/// once per type, has one writer for its table (`note_not_table`), doing
/// what a call's does: the checks' members folded, a subclass's entry
/// before its superclass's, #1344's rule over every member, a member with
/// the built-in negation among them. A tied method is one whose signature
/// mentions its owner's parameters, the extension's, `Self`, or a type
/// parameter of its own bounded by those (transitively); a type-parameter
/// member is judged at its own bound's instantiation.
#[test]
fn not_on_a_union_has_one_table_and_the_rule() {
    // (o1) `Q`'s untied `!` before `P`'s tied one, whichever order the
    // members come in: each value gets a right method.
    ok("class P[T]\n  var @v: T\n  def initialize(@v: T); end\n  def v -> T = @v\n  def v=(x: T) -> T\n    @v = x\n  end\nend\nclass Q[T] < P[T]\nend\ndef up(q: Q[String]) -> P[String] = q\nextension P[T <: Int]\n  def ! -> Int = @v + 1\nend\nextension Q[T]\n  def ! -> Int = 7\nend\ndef f(c: Int, p: P[Int], q: Q[String]) -> String\n  v = if c == 0\n    p\n  elsif c == 1\n    q\n  else\n    nil\n  end\n  (!v).to_s\nend\ndef g(c: Int, p: P[Int], q: Q[String]) -> String\n  v = if c == 0\n    q\n  elsif c == 1\n    p\n  else\n    nil\n  end\n  (!v).to_s\nend\n\n");
    // (tp3) A type-parameter member is named as written, with the
    // instantiation its entry was checked for.
    err("class P[T]\n  var @v: T\n  def initialize(@v: T); end\n  def v -> T = @v\n  def v=(x: T) -> T\n    @v = x\n  end\nend\nclass Q[T] < P[T]\nend\ndef up(q: Q[String]) -> P[String] = q\nextension P[T]\n  def get -> Int = 0\nend\nextension Q[T]\n  def get -> T = @v\nend\ndef f[A <: Q[String]](v: A | P[Bool]) -> String\n  x = v.get\n  case x\n  in Int then \"int #{x + 1}\"\n  in String then \"str #{x.upcase}\"\n  end\nend\ndef upb(q: Q[Bool]) -> P[Bool] = q\n\n", "which does not take the calls of `extension P[T]#get`, the method its type calls: it returns T, where Int is expected");
    // (i6) One class's two members, one of them tied: refused, by the
    // interpolation's record for the class.
    err("class P[T]\n  var @v: T\n  def initialize(@v: T); end\n  def v -> T = @v\n  def v=(x: T) -> T\n    @v = x\n  end\nend\nclass Q[T] < P[T]\nend\ndef up(q: Q[String]) -> P[String] = q\nextension Array[T <: Int]\n  def to_s -> String = \"ints #{sum}\"\nend\ndef f(v: [Int, Int] | String) -> String = \"#{v}\"\ndef g(v: Array[Int] | [String, String]) -> String = \"#{v}\"\ndef h(v: [String, String] | Array[Int]) -> String = \"#{v}\"\ndef i(v: [Int, String] | Nil) -> String = \"#{v}\"\ndef j(v: Array[Int] | Array[String]) -> String = \"#{v}\"\ndef k(v: Array[Int | String]) -> String = \"#{v}\"\n\n", "which `to_s` the interpolation calls for Array");
    // (m1) A method type parameter bounded by the owner's parameter ties
    // the method (`def set[U <: T](x: U)`): a `P[String]` that is a `Q`
    // would get `Q#set`, which assigns its `@v` an `Int`.
    err("class P[T]\n  var @v: T\n  def initialize(@v: T); end\n  def v -> T = @v\n  def v=(x: T) -> T\n    @v = x\n  end\nend\nclass Q[T] < P[T]\nend\ndef up(q: Q[String]) -> P[String] = q\nextension P[T]\n  def set(x: Object) -> String = \"P\"\nend\nextension Q[T]\n  def set[U <: T](x: U) -> String\n    @v = x\n    \"Q\"\n  end\nend\ndef f(v: Q[Int] | P[String]) -> String = v.set(1)\n\n", "which `set` to call");
    // (The second review of #1427's m2 family, for this rule) The same
    // call in a constant first reached from a check thrown away: a block's
    // first check, an overload trial. Refused, through #1430's
    // `keep_lazy_body`.
    let pq = "class P[T]\n  var @v: T\n  def initialize(@v: T); end\n  def v -> T = @v\n  def v=(x: T) -> T\n    @v = x\n  end\nend\nclass Q[T] < P[T]\nend\ndef up(q: Q[String]) -> P[String] = q\nextension P[T]\n  def set(x: Object) -> String = \"P\"\nend\nextension Q[T]\n  def set[U <: T](x: U) -> String\n    @v = x\n    \"Q\"\n  end\nend\ndef pq(b: Bool) -> Q[Int] | P[String] = b ? Q.new(1) : P.new(\"x\")\n";
    for first in [
        "A = [1].map { |v| R }\n",
        "def ov(f: () -> String) -> Int = 1\ndef ov(f: () -> Int) -> Int = 2\nA = ov(-> { R })\n",
    ] {
        err(
            &format!("{pq}{first}R = pq(true).set(1)\np R\n"),
            "which `set` to call",
        );
    }
    // With an unrelated method type parameter, `Q#set[U]` against
    // `P#set(Object)`: the override pair's decision reads `U` as itself,
    // as the override check does for the same methods written in the
    // class (#1538's review), so the call is refused: conservative.
    err("class P[T]\n  var @v: T\n  def initialize(@v: T); end\n  def v -> T = @v\n  def v=(x: T) -> T\n    @v = x\n  end\nend\nclass Q[T] < P[T]\nend\ndef up(q: Q[String]) -> P[String] = q\nextension P[T]\n  def set(x: Object) -> String = \"P\"\nend\nextension Q[T]\n  def set[U](x: U) -> String\n    \"Q\"\n  end\nend\ndef f(v: Q[Int] | P[String]) -> String = v.set(1)\n\n", "cannot tell at run time which `set` to call: a value of type P[String] may be a Q, and the run time would call `extension Q[T]#set(U)`, which does not take the calls of `extension P[T]#set(Object)`");
}

/// #1450 (#1333's conflict (b)): a call whose checks find, for one
/// receiver class, overloads of one native gets one entry, that native
/// (#1415); any other pair for one class (user overloads, a user method
/// beside a native, natives with keys of their own as `String#%`'s, an
/// extension's method) is refused: no class test chooses, and a lookup by
/// name picks by arity (decided 2026-12-05, the maintainer).
#[test]
fn one_classs_methods_found_by_different_checks() {
    let refused = "cannot tell at run time which";
    // User overloads of one class (#1457's review: g1 ran by chance, g2
    // ran the wrong one).
    err("class P[T]\n  var @v: T\n  def initialize(@v: T); end\n  def [](x: Object) -> String = \"obj\"\n  def [](x: T) -> String\n    @v = x\n    \"t\"\n  end\n  def v -> T = @v\nend\nclass A1\n  def initialize; end\n  def go(&: (String, Int) -> String) -> String = yield \"abc\", 1\nend\nclass B1\n  def initialize; end\n  def go(&: (String, Range[Int]) -> String) -> String = yield \"abc\", (0..1)\nend\n\nclass C1\n  @p: P[Int] | P[String]\n  def initialize(@p: P[Int] | P[String]); end\n  def go(&: (P[Int] | P[String], Int) -> String) -> String = yield @p, 1\nend\ndef f(w: A1 | B1 | C1) -> String = w.go { |x, k| x[k] }\n\n", refused);
    err("class P[T]\n  var @v: T\n  def initialize(@v: T); end\n  def [](x: T) -> String\n    @v = x\n    \"t\"\n  end\n  def [](x: Object) -> String = \"obj\"\n  def v -> T = @v\nend\nclass A1\n  def initialize; end\n  def go(&: (String, Int) -> String) -> String = yield \"abc\", 1\nend\nclass B1\n  def initialize; end\n  def go(&: (String, Range[Int]) -> String) -> String = yield \"abc\", (0..1)\nend\n\nclass C1\n  @p: P[Int] | P[String]\n  def initialize(@p: P[Int] | P[String]); end\n  def go(&: (P[Int] | P[String], Int) -> String) -> String = yield @p, 1\nend\ndef f(w: A1 | B1 | C1) -> String = w.go { |x, k| x[k] }\n\n", refused);
    // A user `clamp` beside `Comparable`'s native one, for one class.
    err("class Tm\n  include Comparable[Tm]\n  var @n: Int = 3\n  def n -> Int = @n\n  def <=>(o: Tm) -> Int = @n <=> o.n\n  def clamp(lo: String, hi: String = \"\") -> String = \"str:\" + lo\nend\ndef pk(i: Int) -> Array[Range[Tm]] | Array[String] = i > 0 ? [(Tm.new..Tm.new)] : [\"s\"]\nt = Tm.new\npk(0).each { |x| p(t.clamp(x).class.name) }\npk(1).each { |x| p(t.clamp(x).class.name) }\n", refused);
    // `String#%`'s two natives, each serving its own overload only (main
    // failed with "`String#%(args: Array[Object])` given Int").
    err("def pk(i: Int) -> Array[Int] | Array[Array[Int]]\n  a: Array[Int] = [7]\n  b: Array[Array[Int]] = [[1, 2]]\n  i == 0 ? a : b\nend\npk(0).each { |x| p(\"<%s>\" % x) }\n", refused);
    // An extension of the owner defining the name, which no check chose
    // (#1501's review, u01): the overloads are still one native, accepted.
    ok("module Shout\n  extension Int\n    def +(o: String) -> String = \"ext:\" + o\n  end\nend\ndef pk(i: Int) -> Array[Int] | Array[Float] = i > 0 ? [3, 2] : [1.5]\n[0, 1].each { |i| pk(i).each { |k| p(1 + k) } }\ndef g -> String\n  using Shout\n  1 + \"x\"\nend\nputs g\n");
    // An extension's `+` that one check chose, beside `Int`'s natives:
    // refused.
    err("extension Int\n  def +(o: String) -> String = \"e\"\nend\ndef pk(i: Int) -> Array[Int] | Array[String] = i > 0 ? [3] : [\"s\"]\npk(0).each { |x| p(1 + x) }\n", refused);
    // Overloads of one native: one entry, accepted.
    ok("def fl(i: Int) -> Array[[Float, Int]] | Array[[Float, Float]]\n  a: Array[[Float, Int]] = [[1.5, 2]]\n  b: Array[[Float, Float]] = [[1.5, 2.5]]\n  i == 0 ? a : b\nend\nfl(0).each { |t| p(t[0] + t[1]) }\n");
}

/// #1507 (R-type′'s untied clause, decided 2026-12-06): an entry's method
/// that does not depend on the type arguments, reached by a member whose
/// check chose another method it does not replace by dispatch, must take
/// that member's call (`World::replaces`, a result within its method's).
#[test]
fn an_untied_entry_takes_the_calls_of_the_members_that_reach_it() {
    let text = "which does not take the calls of `A#m(Int)`, the method its type calls";
    // A subclass's added overload, a module's member, an extension's
    // overload, one beside an override, one under `using` (lexical: the
    // call's own check guards it): refused.
    for f in ["class A\n  def initialize; end\n  def m(x: Int) -> String = \"A\" + x.to_s\nend\nclass B < A\n  def initialize; end\n  def m(x: String) -> String = \"B\" + x\nend\ndef pk(i: Int) -> Array[[A, Int]] | Array[[B, String]]\n  a: Array[[A, Int]] = [[B.new, 1]]\n  b: Array[[B, String]] = [[B.new, \"s\"]]\n  i == 0 ? a : b\nend\npk(1).each { |t| puts t[0].m(t[1]) }\npk(0).each { |t| puts t[0].m(t[1]) }\n", "module A\n  def m(x: Int) -> String = \"A\" + x.to_s\nend\nclass B\n  include A\n  def initialize; end\n  def m(x: String) -> String = \"B\" + x\nend\ndef pk(i: Int) -> Array[[A, Int]] | Array[[B, String]]\n  a: Array[[A, Int]] = [[B.new, 1]]\n  b: Array[[B, String]] = [[B.new, \"s\"]]\n  i == 0 ? a : b\nend\npk(1).each { |t| puts t[0].m(t[1]) }\npk(0).each { |t| puts t[0].m(t[1]) }\n", "class A\n  def initialize; end\n  def m(x: Int) -> String = \"A\" + x.to_s\nend\nclass B < A\n  def initialize; end\nend\nextension B\n  def m(x: String) -> String = \"B\" + x\nend\ndef pk(i: Int) -> Array[[A, Int]] | Array[[B, String]]\n  a: Array[[A, Int]] = [[B.new, 1]]\n  b: Array[[B, String]] = [[B.new, \"s\"]]\n  i == 0 ? a : b\nend\npk(1).each { |t| puts t[0].m(t[1]) }\npk(0).each { |t| puts t[0].m(t[1]) }\n", "class A\n  def initialize; end\n  def m(x: Int) -> String = \"A\" + x.to_s\nend\nclass B < A\n  def initialize; end\n  override def m(x: Int) -> String = \"B\" + x.to_s\n  def m(x: String) -> String = \"B\" + x\nend\ndef pk(i: Int) -> Array[[A, Int]] | Array[[B, String]]\n  a: Array[[A, Int]] = [[B.new, 1]]\n  b: Array[[B, String]] = [[B.new, \"s\"]]\n  i == 0 ? a : b\nend\npk(1).each { |t| puts t[0].m(t[1]) }\npk(0).each { |t| puts t[0].m(t[1]) }\n", "class A\n  def initialize; end\n  def m(x: Int) -> String = \"A\" + x.to_s\nend\nclass B < A\n  def initialize; end\nend\nmodule Ext\n  extension B\n    def m(x: String) -> String = \"B\" + x\n  end\nend\ndef pk(i: Int) -> Array[[A, Int]] | Array[[B, String]]\n  a: Array[[A, Int]] = [[B.new, 1]]\n  b: Array[[B, String]] = [[B.new, \"s\"]]\n  i == 0 ? a : b\nend\ndef go -> Void\n  using Ext\n  pk(1).each { |t| puts t[0].m(t[1]) }\n  pk(0).each { |t| puts t[0].m(t[1]) }\nend\ngo\n"] {
        err(f, text);
    }
    // An extension's method taking the call with a wider result: refused,
    // with the condition the override pair's decision found.
    err("class A\n  def initialize; end\n  def m(x: Int) -> String = \"A\" + x.to_s\nend\nclass B < A\n  def initialize; end\nend\nextension B\n  def m(x: Object) -> Object = \"B\"\nend\ndef pk(i: Int) -> Array[[A, Int]] | Array[[B, String]]\n  a: Array[[A, Int]] = [[B.new, 1]]\n  b: Array[[B, String]] = [[B.new, \"s\"]]\n  i == 0 ? a : b\nend\npk(1).each { |t| puts t[0].m(t[1]) }\npk(0).each { |t| puts t[0].m(t[1]) }\n", text);
    // One taking the call with a result within: accepted; an override, a
    // class unrelated to the member's: accepted.
    // A tied entry in a plain subclass (`-> Self` on the added overload; a
    // synthesized writer, tied as generated): the clause applies to it
    // too, decided 2026-12-06.
    err(
        "class A\n  def initialize; end\n  def m(x: Int) -> Self = self\nend\nclass B < A\n  def initialize; end\n  def m(x: String) -> Self = self\nend\ndef pk(i: Int) -> Array[[A, Int]] | Array[[B, String]]\n  a: Array[[A, Int]] = [[B.new, 1]]\n  b: Array[[B, String]] = [[B.new, \"s\"]]\n  i == 0 ? a : b\nend\npk(1).each { |t| t[0].m(t[1]) }\n",
        "which does not take the calls of `A#m(Int)`",
    );
    // A tied entry (a generic subclass's overload): the clause refuses
    // it before the class test, decided 2026-12-06.
    err("class A\n  def initialize; end\n  def m(x: Int, y: Int) -> String = \"A\" + (x + y).to_s\nend\nclass B[T] < A\n  @v: T\n  def initialize(@v: T); end\n  def m(x: T, y: String) -> String = \"B\" + x.to_s + y\nend\ndef pk(i: Int) -> Array[[A, Int, Int]] | Array[[B[String], String, String]]\n  a: Array[[A, Int, Int]] = [[B.new(\"q\"), 1, 2]]\n  b: Array[[B[String], String, String]] = [[B.new(\"q\"), \"s\", \"t\"]]\n  i == 0 ? a : b\nend\npk(1).each { |t| puts t[0].m(t[1], t[2]) }\npk(0).each { |t| puts t[0].m(t[1], t[2]) }\n", "which does not take the calls of `A#m(Int, Int)`");
}

#[test]
fn every_class_tested_table_goes_through_the_rule() {
    let src =
        std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/src/check.rs")).unwrap();
    let allowed = [
        "note_union_table_in",
        "note_interp_to_s",
        "discard_tables",
        "restore_union_record",
        "check_op_logical",
        "check_op_reader",
        "note_not_table",
    ];
    let mut f = String::new();
    let mut stray = Vec::new();
    let lines: Vec<&str> = src.lines().collect();
    for (i, line) in lines.iter().enumerate() {
        let t = line.trim_start();
        if line.starts_with("    fn ")
            || line.starts_with("    pub fn ")
            || line.starts_with("    pub(crate) fn ")
        {
            f = t
                .split("fn ")
                .nth(1)
                .unwrap_or("")
                .split(['(', '<'])
                .next()
                .unwrap_or("")
                .to_string();
        }
        let next = lines.get(i + 1).map(|l| l.trim_start()).unwrap_or("");
        for table in [
            "union_calls",
            "interp_to_s",
            "op_getter_tables",
            "op_logical_calls",
            "not_dispatch",
        ] {
            let here = t.contains(&format!("{table}.insert("))
                || t.contains(&format!("{table}.entry("))
                || (t.ends_with(&format!(".{table}"))
                    && (next.starts_with(".insert(") || next.starts_with(".entry(")));
            if here && !allowed.contains(&f.as_str()) {
                stray.push(format!("{table} in {f}, line {}", i + 1));
            }
        }
    }
    assert!(stray.is_empty(), "{stray:?}");
    // Every call site of every writer, and of the rule, by the function it
    // is in (#1407, decided 2026-12-04: one writer per table, and `!`'s
    // in both of `not_method`'s cases). A new site fails here, to be
    // looked at and counted.
    let mut sites: std::collections::BTreeMap<(&str, String), usize> = Default::default();
    let mut f = String::new();
    for line in src.lines() {
        let t = line.trim_start();
        if line.starts_with("    fn ")
            || line.starts_with("    pub fn ")
            || line.starts_with("    pub(crate) fn ")
        {
            f = t
                .split("fn ")
                .nth(1)
                .unwrap_or("")
                .split(['(', '<'])
                .next()
                .unwrap_or("")
                .to_string();
        }
        for w in [
            "note_union_table_in",
            "note_interp_to_s",
            "note_not_table",
            "check_table_tests",
        ] {
            let n = t.matches(&format!("self.{w}(")).count();
            if n > 0 {
                *sites.entry((w, f.clone())).or_default() += n;
            }
        }
    }
    let expected: Vec<((&str, &str), usize)> = vec![
        (("check_table_tests", "check_str_parts"), 1),
        (("check_table_tests", "note_not_table"), 1),
        (("check_table_tests", "note_union_table_in"), 1),
        (("note_interp_to_s", "check_str_parts"), 1),
        (("note_not_table", "not_method"), 4),
        (("note_union_table_in", "note_union_table"), 1),
    ];
    let found: Vec<((&str, &str), usize)> = sites
        .iter()
        .map(|((w, f), n)| ((*w, f.as_str()), *n))
        .collect();
    assert_eq!(found, expected, "the writers' call sites");
    // Each writer judges before it records.
    for w in ["note_union_table_in", "note_not_table"] {
        let at = src.find(&format!("fn {w}(")).unwrap();
        let body = &src[at..at + src[at..].find("\n    fn ").unwrap()];
        let (checked, noted) = (
            body.find("self.check_table_tests("),
            body.rfind(".insert(id, "),
        );
        assert!(
            checked.is_some() && noted.is_some() && checked < noted,
            "{w} judges its table before recording it"
        );
    }
    // The lowering reads the record as it is: an entry is tested by the
    // class the record keys it by (`dispatch_type` through
    // `World::runtime_reading`, #1398), and the table is walked in the
    // record's order (`subclasses_first`'s), never sorted again: the order
    // and the tests #1344's rule reasons about are the ones that run.
    let lower = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../quarz-lower/src/func.rs"
    ))
    .unwrap();
    let body = |name: &str| -> String {
        let at = lower
            .find(&format!("fn {name}("))
            .unwrap_or_else(|| panic!("fn {name}"));
        let rest = &lower[at..];
        let end = rest[1..].find("\n    fn ").map_or(rest.len(), |e| e + 1);
        rest[..end].to_string()
    };
    assert!(
        body("dispatch_type").contains("runtime_reading"),
        "dispatch_type"
    );
    for reader in ["emit_call_by", "varied_table"] {
        let b = body(reader);
        assert!(
            b.contains("dispatch_type("),
            "{reader} tests by dispatch_type"
        );
        // (`methods.sort_unstable()` in `emit_call_by` only asks whether
        // the entries share one method; the table itself is not sorted.)
        assert!(
            !b.contains("table.sort") && !b.contains("subclasses_first"),
            "{reader} keeps the record's order"
        );
    }
    assert_eq!(src.matches("fn note_interp_to_s(").count(), 1);
    assert_eq!(
        src.matches("self.note_interp_to_s(").count(),
        1,
        "note_interp_to_s has one caller, check_str_parts"
    );
}

#[test]
fn a_block_whose_receiver_is_a_union_resolves_its_calls_one_way() {
    // A generic `T.()` block with `T` a union: its `self` is a `P` or a
    // `Q`, and an implicit call one member answers while another leaves
    // to the enclosing `self` cannot be compiled as one (#335).
    let base = "class P\n  def foo -> String = \"P\"\n  def both -> String = \"pb\"\nend\nclass Q\n  def both -> String = \"qb\"\nend\ndef on[T](x: T, &b: T.() -> String) -> String = x.instance_exec(&b)\n";
    err(
        &format!("{base}class Outer\n  def foo -> String = \"outer\"\n  def go(x: P | Q) -> String = on(x) {{ foo }}\nend\n"),
        "`foo` is the receiver's own for P and falls through to the enclosing `self` for Q: a block whose receiver is a union must resolve its calls the same way for every member",
    );
    // Every member answers (by its class), or none does: accepted.
    ok(&format!("{base}class Outer\n  def bar -> String = \"outer\"\n  def go(x: P | Q) -> String = on(x) {{ both + bar }}\nend\n"));
}

#[test]
fn an_own_override_hides_the_inherited_method_at_a_call() {
    // A keyword superset overrides (docs/01 §3): a call both fit runs it
    // (#436); a partial overlap is no override, and still a tie.
    ok("class Base\n  def with(*, a: Int = 0, b: Int = 0) -> String = \"b\"\nend\nclass A < Base\n  override def with(*, a: Int = 0, b: Int = 0, c: Int = 0) -> String = \"a\"\nend\ns: String = A.new.with(a: 1)\n");
    err(
        "class Base\n  def part(*, a: Int = 0, b: Int = 0) -> String = \"b\"\nend\nclass A < Base\n  def part(*, a: Int = 0, c: Int = 0) -> String = \"a\"\nend\ns: String = A.new.part(a: 1)\n",
        "the call of `part` is ambiguous",
    );
    // A top-level function overrides nothing (docs/01 §1): still a tie
    // with `Object#to_s`.
    err(
        "def to_s(x: Int = 0) -> String = \"f\"\nclass C\n  def go -> String = to_s\nend\n",
        "the call of `to_s` is ambiguous",
    );
    // Nor does an extension's method, which the runtime does not put in
    // place of the class's.
    err(
        "class Base\n  def with(*, a: Int = 0) -> String = \"b\"\nend\nclass A < Base\nend\nextension A\n  def with(*, a: Int = 0, b: Int = 0) -> String = \"e\"\nend\ns: String = A.new.with(a: 1)\n",
        "the call of `with` is ambiguous",
    );
}

#[test]
fn a_tie_reads_the_include_pairs_of_the_receivers_chain() {
    // #1596, the maintainer's decision: the tie rule (#436) reads what
    // dispatch runs for the receiver, the override table and the include
    // pairs of its class chain. A module's method implementing an
    // inherited abstract method with a wider signature takes the call
    // (the matrix is the fixture overload_tie_include_pairs).
    ok("module M\n  def m(x: Int, y: String = \"\") -> String = \"M\"\nend\nabstract class A\n  abstract def m(x: Int) -> String\nend\nclass C < A\n  include M\n  def initialize; end\nend\nputs C.new.m(1)\n");
    // On a union, each member's check reads its own receiver's pairs.
    ok("module M\n  def m(x: Int, y: String = \"\") -> String = \"M\" + y\nend\n\nabstract class A\n  abstract def m(x: Int) -> String\nend\n\n# Own include.\nclass C < A\n  include M\n  def initialize; end\nend\n\n# A subclass of a class with its own include.\nclass D < C\n  def initialize; end\nend\n\nclass Q\n  def initialize; end\n  def m(x: Int) -> String = \"Q\"\nend\ndef pk(i: Int) -> C | Q\n  i == 0 ? C.new : Q.new\nend\nputs pk(0).m(1)\n");
    // Two modules' methods neither of which replaces the other stay a
    // tie: the pairs decide only where dispatch replaces one.
    err("module M\n  def m(x: Int, y: String = \"\") -> String = \"M\"\nend\nmodule N\n  def m(x: Int) -> String = \"N\"\nend\nclass C\n  include M\n  include N\n  def initialize; end\nend\nputs C.new.m(1)\n", "the call of `m` is ambiguous");
    // A module's method that replaces nothing (#1554 (a), #1597: it adds
    // an optional positional over a `**rest`, which a call of the other
    // passes into the rest) stands beside the superclass's method as an
    // overload: neither replaces the other for `C`, so a direct call both
    // take stays a tie. (Through `A` and through `M`, each runs its own:
    // the fixture added_positional_over_rest, interpreted and compiled.)
    err("module M\n  def m(x: Int, y: String = \"\", **o: String) -> String = \"M\"\nend\nclass A\n  def initialize; end\n  def m(x: Int, **o: String) -> String = \"A\"\nend\nclass C < A\n  include M\n  def initialize; end\nend\nputs C.new.m(1)\n", "the call of `m` is ambiguous");
}

#[test]
fn bang_sugar_only_on_immutable_receivers() {
    // `x.foo!` is `x = x.foo` on an immutable receiver (docs/01,
    // assignment; #472): a built-in immutable type, a `data`, a class with
    // no `var` field, a union of those, a type parameter bounded by one.
    ok("xs = [1]\nxs.push!(2)\np xs\n");
    ok("data P(x: Int)\n  def up -> P = P.new(x + 1)\nend\np = P.new(1)\np.up!\n");
    ok("class T\n  @n: Int\n  def initialize(n: Int)\n    @n = n\n  end\n  def up -> T = T.new(@n + 1)\nend\nt = T.new(1)\nt.up!\n");
    ok("u: Int | String = 1\nu.to_s!\n");
    // (On a variable of the parameter's type, the sugar applies, and the
    // result must fit the variable, as for any receiver.)
    err(
        "def f[T <: String](s: T) -> T\n  t = s\n  t.strip!\n  t\nend\n",
        "`.strip!` would assign String to `t` of type T",
    );
    // On a mutable receiver it is an undefined method, with a hint.
    err(
        "b = Array::Builder[Int].new\nb.to_a!\n",
        "undefined method `to_a!` for Array::Builder[Int]; `.to_a!` rebinds its receiver only when the receiver's type is immutable: write `b = b.to_a`, or define `to_a!`",
    );
    err(
        "class C\n  var @n: Int = 0\n  def bump -> C = C.new\nend\nc = C.new\nc.bump!\n",
        "undefined method `bump!` for C; `.bump!` rebinds its receiver only when the receiver's type is immutable: write `c = c.bump`",
    );
    err(
        "def f[T](x: T) -> T\n  x.to_s!\n  x\nend\n",
        "undefined method `to_s!` for T",
    );
    // A union with a mutable member takes no sugar.
    err(
        "class C\n  var @n: Int = 0\n  override def to_s -> String = \"c\"\nend\nu: C | String = \"a\"\nu = C.new if u.size > 5\nu.to_s!\n",
        "undefined method `to_s!` for C",
    );
    // A union whose mutable member has its own `foo!` and immutable one
    // only `foo` is still refused (the members would disagree).
    err(
        "class C\n  var @n: Int = 0\n  def up! -> Int = 1\nend\ndata D(x: Int)\n  def up -> D = D.new(x + 1)\nend\nu: C | D = D.new(1)\nu = C.new if u.x > 0\nr = u.up!\n",
        "`up!` is a method of some members of the union and `up` of others; narrow the receiver first",
    );
    // The same in a block checked once per type of a union (#2006): the
    // call is one node, an assignment for one check and a call of `up!`
    // for another, and no one meaning serves both. Whichever is checked
    // first; the message names both types.
    let pre = "class C\n  var @n: Int = 0\n  def initialize; end\n  def x -> Int = @n\n  def up! -> C\n    @n += 1\n    C.new\n  end\nend\ndata D(x: Int)\n  def up -> D = D.new(x + 1)\nend\ndata E(x: Int)\n  def up -> E = E.new(x + 2)\nend\n";
    for union in [
        "Array[D] | Array[C]",
        "Array[C] | Array[D]",
        "Array[E] | Array[C] | Array[D]",
    ] {
        let errors = diagnostics(&format!(
            "{pre}def f(u: {union}) -> Void\n  u.each {{ |v| v.up!; p v.x }}\nend\n"
        ));
        assert_eq!(errors.len(), 1, "{union}: {errors:?}");
        let first = if union.starts_with("Array[E]") {
            "E"
        } else {
            "D"
        };
        assert!(
            errors[0].contains(&format!("`.up!` assigns the result of `up` back for {first}, whose values are immutable, but calls the method `up!` for C: give the value one type first")),
            "{union}: {errors:?}"
        );
    }
    // (An assignment for every type, or a call for every type: one
    // meaning. Two calls in two blocks are two nodes. A type test in the
    // block, or a method that takes the value, tells the types apart.)
    ok(&format!(
        "{pre}def f(u: Array[D] | Array[E]) -> Void\n  u.each {{ |v| v.up!; p v.x }}\nend\n"
    ));
    ok(&format!("{pre}class B\n  var @n: Int = 0\n  def initialize; end\n  def x -> Int = @n\n  def up! -> Int = 1\nend\ndef f(u: Array[B] | Array[C]) -> Void\n  u.each {{ |v| v.up!; p v.x }}\nend\n"));
    ok(&format!("{pre}ds = [D.new(1)]\nds.each {{ |v| v.up!; p v.x }}\ncs = [C.new]\ncs.each {{ |v| v.up!; p v.x }}\n"));
    ok(&format!("{pre}def f(u: Array[D] | Array[C]) -> Void\n  u.each do |v|\n    if v.is_a?(C)\n      v.up!\n      p v.x\n    else\n      v.up!\n      p v.x\n    end\n  end\nend\n"));
    ok(&format!("{pre}def one(v: C | D) -> Void\n  case v\n  in C\n    v.up!\n    p v.x\n  in D\n    v.up!\n    p v.x\n  end\nend\ndef f(u: Array[D] | Array[C]) -> Void\n  u.each {{ |v| one(v) }}\nend\n"));
    // An inherited `var` field makes the class mutable.
    err(
        "class B\n  var @n: Int = 0\nend\nclass C < B\n  def up -> C = C.new\nend\nc = C.new\nc.up!\n",
        "undefined method `up!` for C",
    );
    // On a field, the hint names the field.
    err(
        "class C\n  var @b: Array::Builder[Int] = Array::Builder[Int].new\n  def go -> Nil\n    @b.to_a!\n    nil\n  end\nend\n",
        "write `@b = @b.to_a`",
    );
    // A type's own `foo!` is called, immutable or not (#472, decided
    // 2026-11-09: no rule against defining one).
    ok("data P(x: Int)\n  def move! -> Int = x\nend\np = P.new(1)\nn: Int = p.move!\n");
}

#[test]
fn new_in_an_abstract_class_method() {
    // #423: accepted, for the concrete subclass it runs on; refused when
    // the abstract class is written as the receiver, wherever the call is
    // checked relative to the method.
    ok("abstract class J\n  abstract def perform -> Void\n  def self.run -> Void = new.perform\n  def self.make -> Self = new\nend\nclass W < J\n  def perform -> Void = puts \"w\"\nend\nW.run\nw: W = W.make\n");
    err(
        "abstract class J\n  abstract def perform -> Void\n  def self.run -> Void = new.perform\nend\nJ.run\n",
        "cannot call `J.run`: `run` calls `new` on its receiver, and `J` is abstract",
    );
    err(
        "def go -> Void = J.run\nabstract class J\n  abstract def perform -> Void\n  def self.run -> Void = new.perform\nend\n",
        "cannot call `J.run`",
    );
    // A class method that builds nothing is called as before.
    ok("abstract class J\n  abstract def perform -> Void\n  def self.label -> String = \"j\"\nend\np J.label\n");
    // `new` in a block with another receiver is that receiver's: an
    // abstract one stays refused, a concrete one makes no `builds_self`.
    err(
        "abstract class K\n  abstract def perform -> Void\nend\nabstract class J\n  abstract def perform -> Void\n  def self.run -> Void = K.instance_exec { new.perform }\nend\n",
        "cannot instantiate `K`",
    );
    ok("class P\n  def hi -> Void = puts \"p\"\nend\nabstract class J\n  abstract def perform -> Void\n  def self.run -> Void = P.instance_exec { new.hi }\nend\nJ.run\n");
    // `J.new` itself stays refused.
    err(
        "abstract class J\n  abstract def perform -> Void\nend\nJ.new\n",
        "cannot instantiate `J`",
    );
}

#[test]
fn a_call_falls_through_to_a_union_self_every_member_answers() {
    // #429: accepted when every member of the enclosing `self` answers,
    // refused naming one that does not.
    let head = "class P\n  def foo -> String = \"P\"\nend\nclass R\n  def bar -> String = \"R\"\nend\ndef onr(r: R, &b: R.() -> String) -> String = r.instance_exec(&b)\n";
    ok(&format!("{head}class Q\n  def foo -> String = \"Q\"\nend\ntype PQ = P | Q\ndef onu(x: PQ, &b: PQ.() -> String) -> String = x.instance_exec(&b)\nx: P | Q = Q.new\nputs onu(x) {{ onr(R.new) {{ foo }} }}\n"));
    err(
        &format!("{head}class Q\n  def other -> String = \"Q\"\nend\ntype PQ = P | Q\ndef onu(x: PQ, &b: PQ.() -> String) -> String = x.instance_exec(&b)\nx: P | Q = Q.new\nputs onu(x) {{ onr(R.new) {{ foo }} }}\n"),
        "undefined local variable or method `foo` for Q",
    );
    // Members all marked `DslScope`: the union is marked too.
    err(
        "class P\n  include DslScope\n  def foo -> String = \"P\"\nend\nclass Q\n  include DslScope\n  def foo -> String = \"Q\"\nend\nclass R\n  include DslScope\nend\ntype PQ = P | Q\ndef onu(x: PQ, &b: PQ.() -> String) -> String = x.instance_exec(&b)\ndef onr(r: R, &b: R.() -> String) -> String = r.instance_exec(&b)\na: PQ = Q.new\nputs onu(a) { onr(R.new) { foo } }\n",
        "undefined local variable or method `foo` for R",
    );
    // The receiver's own method, also a union `self`'s: the warning.
    warns(
        "class P\n  def foo -> String = \"P\"\nend\nclass Q\n  def foo -> String = \"Q\"\nend\nclass R\n  def foo -> String = \"R\"\nend\ntype PQ = P | Q\ndef onu(x: PQ, &b: PQ.() -> String) -> String = x.instance_exec(&b)\ndef onr(r: R, &b: R.() -> String) -> String = r.instance_exec(&b)\nx: PQ = Q.new\nputs onu(x) { onr(R.new) { foo } }\n",
        "`foo` is a method of both the block's receiver R and the enclosing P | Q; the receiver's is called",
    );
    // #336: the arguments of a call that falls through fall through too.
    ok("class Q\nend\nclass O\n  def foo -> String = \"foo\"\n  def outer(s: String) -> String = s\n  def run -> String = on(Q.new) { outer(foo) }\n  def on(q: Q, &b: Q.() -> String) -> String = q.instance_exec(&b)\nend\n");
}

#[test]
fn a_class_object_call_checks_alike_alone_and_after_another_member() {
    // #324: a call on `Type[E] | Type[X]` (`E` extending `M`, `X` a type
    // parameter under a class that extends `M`) was accepted alone but
    // refused after a `Type[B] | Type[C]` check of the same call (a block
    // checked once per member of `H1 | H2[X]`): a type parameter's class
    // object is now taken as its bound's, whatever the order.
    let head = "module M\n  def self.k -> String = \"M#k\"\nend\nclass Base\n  include M\nend\nclass B < Base\n  override def self.k -> String = \"B.k\"\nend\nclass C < Base\n  override def self.k -> String = \"C.k\"\nend\nclass E\n  include M\nend\nclass H1\n  def run(&blk: (Type[B] | Type[C]) -> String) -> String = blk.call(C)\nend\nclass H2[T <: Base]\n  def run(&blk: (Type[E] | Type[T]) -> String) -> String = blk.call(E)\nend\n";
    // (A module listed first among the bounds: the class bound counts,
    // as for the lookup.)
    let head = head
        .replace("module M\n", "module N\nend\nmodule M\n")
        .replace(
            "class Base\n  include M\n",
            "class Base\n  include N\n  include M\n",
        );
    for bound in ["Base", "B", "C", "N & Base", "Base & N"] {
        ok(&format!(
            "{head}def alone[X <: {bound}](h: H2[X]) -> String = h.run {{ |x| x.k }}\n"
        ));
        ok(&format!(
            "{head}def both[X <: {bound}](h: H1 | H2[X]) -> String = h.run {{ |x| x.k }}\n"
        ));
        ok(&format!(
            "{head}def both[X <: {bound}](h: H2[X] | H1) -> String = h.run {{ |x| x.k }}\n"
        ));
    }
}

#[test]
fn include_brings_a_modules_class_methods() {
    // #494: `include` inherits a module's `def self.` methods on the class
    // side; `extend` is gone.
    err(
        "module M\n  def self.k -> Int = 1\nend\nclass A\n  extend M\nend",
        "`extend` is not supported: a module's class methods reach a class through `include` (write them as `def self.` methods of the module, and include it)",
    );
    ok("module M\n  def self.k -> Int = 1\n  def self.twice -> Int = k * 2\nend\nclass A\n  include M\nend\nx: Int = A.twice + M.k");
    // `Self` is the including class's instances; `new` builds the class
    // the method is called on.
    ok("module Make\n  def self.make -> Self = new\nend\nclass A\n  include Make\nend\na: A = A.make");
    // Every includer takes `new`'s arguments (none), or overrides the
    // method.
    err(
        "module Make\n  def self.make -> Self = new\nend\nclass A\n  include Make\n  def initialize(x: Int)\n  end\nend",
        "`A#initialize` does not take the arguments of `new` in `Make.make`, which `A` inherits: keep the parameters of `Object#initialize`",
    );
    ok("module Make\n  def self.make -> Self = new\nend\nclass A\n  include Make\n  def initialize(x: Int)\n  end\n  override def self.make -> Self = new(1)\nend");
    // A class method that depends on the includer is not called on the
    // module itself; one that does not is (a namespace function).
    let module = "module Make\n  abstract def self.kind -> String\n  def self.make -> Self = new\n  def self.build -> Int\n    new\n    1\n  end\n  def self.describe -> String = \"a #{kind}\"\n  def self.twice -> String = describe * 2\n  def self.hello -> String = \"hello\"\nend\nclass A\n  include Make\n  def self.kind -> String = \"A\"\nend\n";
    ok(&format!("{module}puts Make.hello, A.twice, A.make"));
    for (call, why) in [
        ("Make.make", "has `Self` in its signature"),
        (
            "Make.build",
            "calls `new`, which builds the class it is called on",
        ),
        ("Make.kind", "is abstract"),
        (
            "Make.describe",
            "calls `kind`, which depends on the class including the module",
        ),
        (
            "Make.twice",
            "calls `describe`, which depends on the class including the module",
        ),
    ] {
        let name = call.split('.').nth(1).unwrap();
        err(
            &format!("{module}{call}"),
            &format!("cannot call `{call}` on the module itself: `{name}` {why}; call it on a class that includes `Make`"),
        );
    }
    // An abstract class method is a class-side requirement.
    err(
        "module M\n  abstract def self.kind -> String\nend\nclass A\n  include M\nend",
        "`A` must implement `self.kind` (abstract in the included module `M`)",
    );
}

#[test]
fn a_modules_class_methods_review_cases() {
    // #494's review: an abstract class method of a module is passed over
    // for an implementation after it in the lookup order (a superclass's,
    // or a module included before it), as on the instance side.
    ok("module M\n  abstract def self.x -> String\nend\nclass Base\n  def self.x -> String = \"base\"\nend\nclass D < Base\n  include M\nend\nputs D.x");
    ok("module M\n  abstract def self.x -> String\n  def self.y -> String = \"y\" + x\nend\nmodule N\n  def self.x -> String = \"nx\"\nend\nclass D\n  include N\n  include M\nend\nputs D.y");
    // An abstract includer need not implement them; its concrete
    // subclasses do.
    ok("module M\n  abstract def self.x -> String\nend\nabstract class A\n  include M\nend");
    err(
        "module M\n  abstract def self.x -> String\nend\nabstract class A\n  include M\nend\nclass B < A\nend",
        "`B` must implement `self.x` (abstract in the included module `M`)",
    );
    // `new` in a block or as `self.new` marks the method too, and a
    // reference `M.:make` is refused as the call is.
    let why =
        "calls `new`, which builds the class it is called on; call it on a class that includes `M`";
    err(
        "module M\n  def self.b -> Array[String] = [1].map { |x| new.to_s }\nend\nclass C\n  include M\nend\nM.b",
        &format!("cannot call `M.b` on the module itself: `b` {why}"),
    );
    err(
        "module M\n  def self.a -> String = self.new.to_s\nend\nclass C\n  include M\nend\nM.a",
        &format!("cannot call `M.a` on the module itself: `a` {why}"),
    );
    err(
        "module M\n  def self.make -> String = new.to_s\nend\nclass C\n  include M\nend\nf = M.:make",
        &format!("cannot call `M.make` on the module itself: `make` {why}"),
    );
}

#[test]
fn a_module_bound_gives_its_class_methods() {
    // #501: `Type[T]` with `T <: M` has M's class methods, abstract ones
    // too, and those that depend on the includer (the receiver is a
    // class); several bounds give each one's.
    ok("module Named\n  abstract def self.kind -> String\n  def self.label -> String = \"named\"\n  def self.make -> Self = new\n  def tag -> String = \"t\"\nend\ndef show[T <: Named](t: Type[T]) -> String = t.kind + t.label + t.make.tag");
    ok("module A\n  def self.a -> Int = 1\n  def x -> Int = 1\nend\nmodule B\n  def self.b -> Int = 2\n  def y -> Int = 1\nend\ndef f[T <: A & B](t: Type[T]) -> Int = t.a + t.b");
    // (Through a bound that is a parameter.)
    ok("module A\n  def self.a -> Int = 1\n  def x -> Int = 1\nend\ndef f[U <: A, T <: U](t: Type[T]) -> Int = t.a");
    err(
        "module A\n  def self.a -> Int = 1\n  def x -> Int = 1\nend\ndef f[T <: A](t: Type[T]) -> Int = t.nope",
        "undefined method `nope` for Type[T]",
    );
}

#[test]
fn a_modules_new_never_reaches_a_class_the_runtime_builds() {
    // #535: for every class `World::built_by_runtime` names (generated from
    // the predicate, so a class added later is covered), a module's class
    // method calling `new` reaching it through an extension's include is
    // refused at that `new`.
    let prelude = parse(PRELUDE_SOURCE);
    let base = unit_base(0);
    let empty = parse_with_bases("", base, base);
    let (checked, _) = check(&prelude.program, &empty.program);
    let world = checked.expect("the prelude checks").world;
    let mut names = Vec::new();
    for c in &world.classes {
        if world.built_by_runtime(c.id) && c.kind == quarz_types::ClassKind::Class {
            let params: Vec<&str> = c.type_params.iter().map(|p| p.name.as_str()).collect();
            let target = if params.is_empty() {
                c.name.clone()
            } else {
                format!("{}[{}]", c.name, params.join(", "))
            };
            names.push((c.name.clone(), target));
        }
    }
    assert!(names.len() >= 30, "{names:?}");
    for (name, target) in names {
        let src = format!(
            "module M\n  def self.make -> Self = new\nend\nextension {target}\n  include M\nend\n"
        );
        let errs = diagnostics(&src).join("\n");
        assert!(
            errs.contains(&format!("reaches `{name}`, whose values the runtime makes"))
                // (`Type` is no extension target.)
                || errs.contains("an extension target must be a class or module"),
            "{name}: {errs}"
        );
    }
}

#[test]
fn a_class_method_replacing_a_class_def_method_is_checked_as_its_override() {
    // #536, decided (A): a class method of the name and a replacing
    // signature of a `Meta::ClassDef` method (a static def's `self`)
    // overrides it, as one of `Type`'s does.
    err(
        "class Post\n  override def self.doc(text: String, n: Int = 0) -> Int = 42\nend",
        "`doc` returns Int but `Meta::ClassDef#doc`, which it overrides, returns Void",
    );
    // Another signature is an overload.
    ok("class Post\n  def self.doc(text: Int) -> Int = text\nend");
    // But `type` (#553): never replaced, a class method of the name is an
    // ordinary one, whatever its signature.
    ok("class Post\n  def self.type(x: Int = 0) -> Int = 42\nend");
    ok("class Post\n  def self.type -> Int = 42\nend");
}

#[test]
fn an_extensions_include_over_a_superclass_method_is_checked() {
    // #536: a module an extension of the class includes overrides the
    // superclass's method in that class like an own include.
    err(
        "module M\n  def m(x: Int) -> Int = 5\nend\nclass B\n  def initialize; end\n  def m(x: Int) -> String = \"B\"\nend\nclass C < B\n  def initialize; end\nend\nextension C\n  include M\nend",
        "`m` returns Int but `B#m`, which it overrides in `C`, which includes `M`, returns String",
    );
}

#[test]
fn a_modules_class_method_is_checked_for_every_includer() {
    // #536: `Meta::ClassDef#method_ref` returns a method of the includer
    // (`Meta::Method[T, P]`), so a module's `def self.method_ref` was
    // checked for each class including it, whichever comes first; since
    // #950 such a method is refused at the module itself, whatever the
    // includers (its result names the receiver), once.
    let m = "module M\n  def self.method_ref[P](name: Symbol) -> Meta::Method[C1, P] = raise ArgumentError.new(\"no\")\nend\n";
    for classes in [
        "class C1\n  include M\nend\nclass C2\n  include M\nend",
        "class C2\n  include M\nend\nclass C1\n  include M\nend",
    ] {
        err(
            &format!("{m}{classes}"),
            "`M.method_ref` would take the place of `Meta::ClassDef#method_ref` on the class value, whose result (Meta::Method[T, P]) names the class it is called on",
        );
    }
}

#[test]
fn a_classs_own_method_over_a_conditional_extensions_module_is_checked() {
    // #536: the class's own method overrides the module's where the bound
    // holds (docs/01 §7), checked as an override.
    err(
        "module EM\n  def m(x: Int) -> String = \"module\"\nend\nclass Box[T]\n  def initialize; end\n  def m(x: Int) -> Int = 5\nend\nextension Box[T <: Int]\n  include EM\nend",
        "`m` returns Int but `EM#m`, which it overrides, returns String",
    );
    // A top-level unconditional extension's include puts the module's
    // class methods on the class object's dispatch (#681), over
    // `Meta::ClassDef`'s: paired, and (since #950, its result naming the
    // receiver) refused at the module.
    err(
        "module M\n  override def self.method_ref[P](name: Symbol) -> Meta::Method[M, P] = raise ArgumentError.new(\"no\")\nend\nclass D\n  def initialize; end\nend\nextension D\n  include M\nend",
        "`M.method_ref` would take the place of `Meta::ClassDef#method_ref` on the class value, whose result (Meta::Method[T, P]) names the class it is called on",
    );
}

#[test]
fn a_conditional_extensions_pairs_where_the_bound_may_hold() {
    let em = "module EM\n  def m(x: Int) -> String = \"module\"\nend\n";
    // A module target cannot include (rule B): refused by rule B alone,
    // the module kept out of the extension's includes (#536 step 3's S3).
    // A class target's conditional extension: the subclass's own method
    // over the module it includes.
    err(
        &format!("{em}module N[T]\nend\nextension N[T <: Int]\n  include EM\nend\nclass Box[T]\n  include N[T]\n  def initialize; end\n  def m(x: Int) -> Int = 5\nend"),
        "an extension of the module `N` cannot include `EM`",
    );
    err(
        &format!("{em}class NB[T]\nend\nextension NB[T <: Int]\n  include EM\nend\nclass Box[T] < NB[T]\n  def initialize; end\n  def m(x: Int) -> Int = 5\nend"),
        "`m` returns Int but `EM#m`, which it overrides, returns String",
    );
    // A bound failing for concrete arguments: no pair.
    ok(&format!("{em}class Box[T]\n  def initialize; end\nend\nextension Box[T <: Int]\n  include EM\nend\nclass CSub < Box[String]\n  def initialize; end\n  def m(x: Int) -> Int = 5\nend"));
    // (g) An extension declared in a module body holds everywhere too.
    err(
        &format!("{em}class Box\n  def initialize; end\n  def m(x: Int) -> Int = 5\nend\nmodule Scope\n  extension Box\n    include EM\n  end\nend"),
        "`m` returns Int but `EM#m`, which it overrides, returns String",
    );
}

/// #917: whether a conditional extension applies to `Box[Self]` is
/// decided in each module, not once for all: `Self`'s bound in a module's
/// `static def` (the class side) and instance method differs between
/// modules, and a walk that evaluated an extension's bound is not kept
/// (`World::ancestors_under`). `Unsafe`'s uses are refused whichever
/// module is checked first; `Safe`'s are accepted.
#[test]
fn a_conditional_extensions_bound_on_self_is_decided_per_module() {
    let pre = "class Box[T]\nend\nmodule Greet\n  def hi -> String = \"hi\"\nend\nextension Box[T <: Shareable]\n  include Greet\nend\n";
    let safe = "module Safe\n  include Shareable\n  static def self.g -> String = Box[Self].new.hi\n  def a -> String = Box[Self].new.hi\nend\n";
    let unsafe_ = "module Unsafe\n  static def self.g -> String = Box[Self].new.hi\n  def b -> String = Box[Self].new.hi\nend\n";
    for src in [
        format!("{pre}{safe}{unsafe_}"),
        format!("{pre}{unsafe_}{safe}"),
    ] {
        let class_side = "undefined method `hi` for Box[Self]";
        let instance_side = "undefined method `hi` for Box[Self]";
        err(&src, class_side);
        err(&src, instance_side);
    }
    ok(&format!("{pre}{safe}"));
}

/// #917: an ancestors walk made while a recursive data type's
/// shareability is being judged (where the type counts as Shareable until
/// its fields decide) is not kept with that assumption. `Node[Int]` is not
/// Shareable (its `Array` field), so `Box[Node[Int]]` gets no method of
/// the extension bounded by `Shareable`, whichever is asked first.
#[test]
fn a_walk_inside_a_shareability_judgement_keeps_no_assumption() {
    let pre = "class Box[T]\nend\nmodule Greet\n  def hi -> String = \"hi\"\nend\nextension Box[T <: Shareable]\n  include Greet\n  include Shareable\nend\ndef need(x: Shareable) -> Int = 1\ndata Node[T] = (v: T, nx: Box[Node[T]]?, f: Array[Int])\n";
    let judged = "p need(Node[Int].new(1, nil, [1]))\n";
    let walked = "p Box[Node[Int]].new.hi\n";
    for src in [
        format!("{pre}{judged}{walked}"),
        format!("{pre}{walked}{judged}"),
    ] {
        err(&src, "expects Shareable but found Node[Int]");
        err(&src, "undefined method `hi` for Box[Node[Int]]");
    }
}

#[test]
fn refused_until_the_exact_may_hold() {
    // Refused until #556: the arguments mention a parameter but no
    // instantiation meets the bound, so no value reaches the pair; the
    // approximation pairs them anyway (it errs toward refusing). #556
    // turns each into `ok`.
    let em = "module EM\n  def m(x: Int) -> String = \"module\"\nend\n";
    let want = "`m` returns Int but `EM#m`, which it overrides, returns String";
    // `Array[U] <: Int` for no `U`, a superclass's arguments.
    err(&format!("{em}class Box[T]\n  def initialize; end\nend\nextension Box[T <: Int]\n  include EM\nend\nclass Sub[U] < Box[Array[U]]\n  def initialize; end\n  def m(x: Int) -> Int = 5\nend"), want);
    // (A module's: refused by rule B alone since #536 step 3's S3, the
    // module target kept out of the extension's includes.)
    err(&format!("{em}module N[T]\nend\nextension N[T <: Int]\n  include EM\nend\nclass Box[T]\n  include N[Array[T]]\n  def initialize; end\n  def m(x: Int) -> Int = 5\nend"), "an extension of the module `N` cannot include `EM`");
    // `Sink[U] <: Sink[Int]` needs `Int <: U`, which `U <: String` rules out.
    err(&format!("{em}class Sink[in T]\n  def initialize; end\nend\nclass Box[T]\n  def initialize; end\nend\nextension Box[T <: Sink[Int]]\n  include EM\nend\nclass Sub[U <: String] < Box[Sink[U]]\n  def initialize; end\n  def m(x: Int) -> Int = 5\nend"), want);
}

#[test]
fn rule_5_takes_the_override_tables_class_object_entries() {
    // #536: a class method of a replacing signature overrides `Type`'s
    // method (docs/01 §9), so rule 5's tie-break takes it as the override
    // that wins, not an ambiguity.
    ok("class D\n  override def self.inspect(x: Int = 0) -> String = \"D!\"\nend\nk: Type = D\nputs k.inspect");
}

#[test]
fn a_std_classs_own_method_is_checked_against_an_extensions_module() {
    // #536 (g): a std class's own method overrides the method of a module
    // an extension includes, as a program class's does; checked at the
    // extension, top-level or scoped.
    let om = "module OM\n  def hash -> String = \"om-hash\"\nend\n";
    let want =
        "`hash` returns Int but `OM#hash`, which it overrides as `Object#hash`, returns String";
    err(&format!("{om}extension Object\n  include OM\nend"), want);
    err(
        &format!("{om}module App\n  extension Object\n    include OM\n  end\nend"),
        want,
    );
    // A compatible one, or a name no std class has, is fine.
    ok("module OM\n  override def hash -> Int = 7\n  def om_name -> String = \"om\"\nend\nextension Object\n  include OM\nend");
}

#[test]
fn the_std_side_of_an_extensions_module_is_checked_in_every_direction() {
    // #536 (g) on the std side, checked at the extension: what a std
    // class's includes bring over the module's method, a std ancestor
    // implementing its abstract method, a std class's class method on its
    // class object.
    // (What `Set`'s `Enumerable` brings: tests/diagnostics.rs, where the
    // `set` module loads.)
    err(
        "module OM\n  def now -> String = \"om\"\nend\nextension Object\n  include OM\nend",
        "`now` returns Time but `OM#now`, which it overrides as `Time.now`, returns String",
    );
    // A generic module's method, with the extension's arguments (#563):
    // `Time.utc(year: Int)` replaces `OM[Int]#utc`.
    err(
        "module OM[U]\n  def utc(year: U) -> String = \"om\"\nend\nextension Object\n  include OM[Int]\nend",
        "`utc` returns Time but `OM#utc`, which it overrides as `Time.utc`, returns String",
    );
    // A class's own method implementing the module's abstract one, over a
    // superclass's of another result: the class's runs.
    ok("module OM\n  abstract def m -> String\nend\nclass Base\n  def m -> Object = 1\nend\nclass Foo < Base\n  include OM\n  override def m -> String = \"foo\"\nend\ndef g(p: OM) -> String = p.m\nputs g(Foo.new) + \"!\"");
    // (#564's cells, an extension of `Shareable` or `Comparable` including a
    // module, are refused at the include since rule B: an extension of a
    // module cannot include.)
    for src in [
        "module OM\n  def new_seed -> Int = 1\nend\nextension Shareable\n  include OM\nend",
        "module OM\n  def now -> String = \"om\"\nend\nmodule App\n  extension Shareable\n    include OM\n  end\nend",
        "module OM\n  def now -> String = \"om\"\nend\nextension Comparable[T]\n  include OM\nend",
    ] {
        err(src, "an extension of the module `");
    }
}

#[test]
fn destructuring_a_failed_expression_reports_its_error_only() {
    // #822: the right side's error is the one reported; destructuring its
    // placeholder adds none, nor does destructuring code that never
    // returns, and each variable takes the placeholder in turn.
    assert_eq!(
        diagnostics("class K; end\na, b = K.new.nope\np a"),
        ["undefined method `nope` for K"]
    );
    assert_eq!(
        diagnostics("class K; end\na, (b, c) = K.new.nope\np a, b, c"),
        ["undefined method `nope` for K"]
    );
    // (Run, VM and compiled: `tests/fixtures/destructure_nothing.qz`.)
    ok("def f -> Nothing = raise \"no\"\na, b = f\np a");
    err(
        "a, b = 1",
        "cannot destructure Int (expected a tuple or array)",
    );
}

#[test]
fn an_array_element_is_not_spread() {
    // #1072: a block given an `Array[T]` element and declaring several
    // parameters (a `*rest` counting) is an error, whatever their types:
    // the element is taken as one parameter and matched in the body.
    let spread = |ty: &str, n: usize| {
        format!(
            "block given an `{ty}` element declares {n} parameters, but an array's length is not known: take the element as one parameter and match it in the body (`|row| row => [a, b]`, or `row => [a, *rest]`)"
        )
    };
    err(
        "xs: Array[Array[Int]] = [[1]]\nxs.each { |a, b| p a, b }",
        &spread("Array[Int]", 2),
    );
    err(
        "xs: Array[Array[Int]] = [[1]]\nxs.each { |a: Int?, b: Int?| p a, b }",
        &spread("Array[Int]", 2),
    );
    err(
        "xs: Array[Array[Int]] = [[1]]\nxs.each { |a, *r| p a, r }",
        &spread("Array[Int]", 2),
    );
    err(
        "[1, 2, 3, 4].each_slice(2) { |a, b| p a, b }",
        &spread("Array[Int]", 2),
    );
    err(
        "[1, 2, 3].combination(2).each { |a, b| p a, b }",
        &spread("Array[Int]", 2),
    );
    ok("xs: Array[Array[Int]] = [[1, 2]]\nxs.each { |row| row => [a, *r]\n p a, r }");
    // A tuple only into its arity.
    err(
        "ts: Array[[Int, String, Bool]] = [[1, \"x\", true]]\nts.each { |a, b| p a }",
        "block destructures a 3-element tuple into 2 parameters: name each element (`|a, b, c|`), or take the tuple as one parameter",
    );
    ok("ts: Array[[Int, String, Bool]] = [[1, \"x\", true]]\nts.each { |a, b, c| p a, b, c }");
    ok("h = {1 => \"a\"}\nh.each { |k, v| p k + 1, v }");
    // A `*rest` after a tuple's first elements takes the others: of any
    // of their types, not the first one's.
    err(
        "ts: Array[[Int, Int, String]] = [[1, 2, \"x\"]]\nts.each { |a, *r| r.each { |x| puts x + 1 } }",
        "Array[Int | String]",
    );
    ok("ts: Array[[Int, Int, String]] = [[1, 2, \"x\"]]\nts.each { |a, *r| p r }");
}

/// #2079: a block's `*rest` takes the arguments left from its position
/// on, as an array of the union of their types, for several arguments as
/// for a spread tuple (the test above). The accepted cells run in the
/// fixture `block_rest_2079`; here what the checker says: the refused
/// uses of an element as the first argument's type (`|a, *r|`, `|*r|`,
/// a kept block), the type `r` has (one type where what is left is of
/// one type, the union otherwise), an annotation, and two refusals that were there
/// before and bound the rule (one argument left at least; a parameter
/// after the rest).
#[test]
fn a_blocks_rest_takes_the_arguments_left_2079() {
    let defs = "def e(&: (Int, Int, String) -> Void)\n  yield 1, 2, \"x\"\nend\ndef s(&: (Int, Int, Int) -> Void)\n  yield 1, 2, 3\nend\ndef k(&b: (Int, Int, String) -> Int) -> (Int, Int, String) -> Int = b\n";
    let err = |src: &str, msg: &str| err(&format!("{defs}{src}"), msg);
    let ok = |src: &str| ok(&format!("{defs}{src}"));
    // An element, or the array, used as of the first argument's type
    // alone: refused (accepted before, to fail at run time).
    err(
        "e { |a, *r| r.each { |x| puts x + 1 } }",
        "Array[Int | String]",
    );
    err(
        "e { |*r| r.each { |x| puts x + 1 } }",
        "Array[Int | String]",
    );
    err(
        "e { |a, *r| x: Array[Int] = r }",
        "cannot assign Array[Int | String] to `x` of type Array[Int]",
    );
    err(
        "f = k { |a, *r| x: Array[Int] = r\n a }\np f.call(1, 2, \"x\")",
        "cannot assign Array[Int | String] to `x` of type Array[Int]",
    );
    // What is left is of one type: that type's array; else the union's.
    ok("e { |a, b, *r| x: Array[String] = r }");
    ok("s { |a, *r| x: Array[Int] = r }");
    ok("s { |*r| x: Array[Int] = r\n p r.sum }");
    ok("e { |a, *r| x: Array[Int | String] = r }");
    // An annotation is checked against the union.
    err(
        "e { |a, *r: Int| p r }",
        "block parameter `r` is annotated Int but receives Int | String",
    );
    ok("e { |a, *r: (Int | String)| p r }");
    ok("s { |a, *r: Int| p r.sum }");
    // One argument at least is left for the rest.
    err(
        "e { |a, b, c, *r| p r }",
        "block takes 3 parameter(s) but 4 are declared",
    );
    // A parameter after the rest is a keyword, as a method's is.
    err(
        "e { |*r, a| p r }",
        "the block requires the keyword `a`, which `e` does not pass",
    );
}

#[test]
fn a_module_or_abstract_class_written_as_a_type_argument_is_checked() {
    // #509: written as the argument of a `Type[T]` parameter, a module or
    // an abstract class is refused when a class method of `T`'s bound
    // needs on it an includer or a concrete class, as the call written on
    // it is.
    let named =
        "module Named\n  abstract def self.kind -> String\n  def self.make -> Self = new\nend\n";
    err(
        &format!("{named}def k[T <: Named](t: Type[T]) -> String = t.kind\nk(Named)"),
        "cannot pass the module `Named` itself as `Type[T]`: `T`'s class method `kind` is abstract",
    );
    err(
        "abstract class Base\n  abstract def self.kind -> String\nend\ndef kb[T <: Base](t: Type[T]) -> String = t.kind\nkb(Base)",
        "cannot pass the abstract class `Base` itself as `Type[T]`: `T`'s class method `kind` is abstract",
    );
    err(
        "abstract class Base\n  def self.make -> Self = new\nend\ndef mb[T <: Base](t: Type[T]) -> T = t.make\nmb(Base)",
        "`T`'s class method `make` calls `new` on its receiver",
    );
    // By keyword, through `Type[T]?`, to a constructor, through `super`,
    // and for a second bound.
    let want =
        "cannot pass the module `Named` itself as `Type[T]`: `T`'s class method `kind` is abstract";
    err(
        &format!(
            "{named}def kw[T <: Named](x: Int, t: Type[T]) -> String = t.kind\nkw(t: Named, x: 1)"
        ),
        want,
    );
    err(&format!("{named}def k[T <: Named](t: Type[T]?) -> String\n  if u = t\n    u.kind\n  else\n    \"\"\n  end\nend\nk(Named)"), want);
    err(&format!("{named}class Holder[T <: Named]\n  @t: Type[T]\n  def initialize(@t: Type[T])\n  end\nend\nHolder.new(Named)"), want);
    err(&format!("{named}class P\n  def initialize; end\n  def k[T <: Named](t: Type[T], n: Int) -> String = t.kind\nend\nclass Q < P\n  def k(s: String) -> String = super(Named, 1)\nend"), want);
    err(&format!("{named}module Plain2\nend\ndef k[T <: Plain2 & Named](t: Type[T]) -> String = t.kind\nk(Named)"), want);
    // A `*rest` of `Type[T]`, and a bound reached through another type
    // parameter.
    err(
        &format!("{named}def k[T <: Named](*ts: Type[T]) -> String = ts[0].kind\nk(Named)"),
        want,
    );
    err(
        &format!("{named}def k[U <: Named, T <: U](t: Type[T]) -> String = t.kind\nk(Named)"),
        want,
    );
    // What runs on it decides: an extension's witness, or the override
    // of the bound's method by signature (not another overload).
    ok("module Named2\n  abstract def self.kind -> String\nend\nabstract class Base\nend\nextension Base\n  include Named2\n  def self.kind -> String = \"ext\"\nend\ndef k[T <: Named2](t: Type[T]) -> String = t.kind\nputs k(Base)");
    err(
        "module Named3\n  abstract def self.kind -> String\nend\nabstract class Base\n  include Named3\n  def self.kind(x: Int) -> String = \"int\"\nend\ndef k[T <: Named3](t: Type[T]) -> String = t.kind\nk(Base)",
        "cannot pass the abstract class `Base` itself as `Type[T]`: `T`'s class method `kind` is abstract",
    );
    ok("module Named4\n  def self.kind -> String = \"named\"\nend\nmodule Sub\n  include Named4\n  def self.kind(x: Int) -> Self = new\nend\ndef k[T <: Named4](t: Type[T]) -> String = t.kind\nputs k(Sub)");
    // What runs passes over an abstract class method to what implements
    // it: a superclass's, or a module included after it.
    ok("module NamedA\n  abstract def self.kind -> String\nend\nabstract class Top\n  def self.kind -> String = \"top\"\nend\nabstract class Mid < Top\n  include NamedA\nend\ndef k[T <: NamedA](t: Type[T]) -> String = t.kind\nputs k(Mid)");
    ok("module NamedB\n  abstract def self.kind -> String\nend\nmodule Impl\n  def self.kind -> String = \"impl\"\nend\nabstract class Mid\n  include NamedB\n  include Impl\nend\ndef k[T <: NamedB](t: Type[T]) -> String = t.kind\nputs k(Mid)");
    // A bound whose class methods run on it, a class that includes the
    // module, and a value through a `Type[M]` variable are accepted.
    ok("module Plain\n  def self.hello -> String = \"hi\"\nend\ndef h[T <: Plain](t: Type[T]) -> String = t.hello\nputs h(Plain)");
    ok(&format!("{named}class A\n  include Named\n  def initialize; end\n  def self.kind -> String = \"a\"\nend\ndef k[T <: Named](t: Type[T]) -> String = t.kind\nputs k(A)\nx: Type[Named] = Named\nputs k(x)"));
}

#[test]
fn a_rename_names_the_method_it_overrides() {
    // #565: checked at an extension, the rename error says which method
    // overrides the module's (a std class's), as the other override errors do.
    err(
        "module OM\n  def at(x: Int) -> String = \"om\"\nend\nextension Object\n  include OM\nend",
        "`at` renames parameter `x` to `seconds`; callers of `OM#at`, which it overrides as `Time.at`, may pass it as `x:`",
    );
}

#[test]
fn sort_pairs_takes_comparable_keys_only() {
    // #579 (and #560's `sort_pairs` half): its keys are bounded as
    // `sort_by`'s, so an unbounded key, which could reach a scoped
    // extension's `<=>` by name outside it, is refused.
    err(
        "class S\n  def initialize; end\nend\nclass Bag\n  include Enumerable[Int]\n  def each(&: (Int) -> Nil) -> Nil\n    yield 1\n    nil\n  end\n  def go -> Array[[S, Int]] = sort_pairs([[S.new, 1]])\nend",
        "does not satisfy the bound Comparable[S]",
    );
}

#[test]
fn two_argument_sets_on_a_module_with_no_includer() {
    // #538: the conflict of a module target's own includes with an
    // extension's include is reported where it is written, with no class
    // including the module; since rule B, by refusing the include itself.
    err(
        "module P[T]\n  def it -> Int = 1\nend\nmodule Wrap[U]\n  include P[U]\nend\nmodule Mid\n  include P[Int]\nend\nextension Mid\n  include Wrap[String]\nend",
        "an extension of the module `Mid` cannot include `Wrap`",
    );
}

/// #960: when no overload matches and one fits but for a type bound,
/// the list leads with it, naming the bound as declared, the type that
/// fails it with the call's arguments, and, for `Shareable`, why; the
/// other candidates follow as before; several such candidates are each
/// listed with their bounds.
#[test]
fn an_overload_failing_only_a_bound_is_named_first() {
    let store = "class Store\n  def put(name: Symbol, value: Int) -> Void = nil\n  def put(name: Symbol, value: String) -> Void = nil\n  def put[T <: Shareable](name: Symbol, value: T, *, kept: Bool) -> Void = nil\nend\n";
    let errs = diagnostics(&format!(
        "{store}class Owner\n  var @count: Int = 0\nend\nStore.new.put(:o, Owner.new, kept: true)"
    ));
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert_eq!(
        errs[0],
        "no overload of `put` on Store matches (Symbol, Owner, kept: Bool):\n    put(name: Symbol, value: T, kept: Bool) -> Void: `T <: Shareable`: `Owner` is not Shareable (its field `@count` is `var`)\n    put(name: Symbol, value: Int) -> Void has no parameter `kept`\n    put(name: Symbol, value: String) -> Void has no parameter `kept`"
    );
    err(
        &format!("{store}class Plain\nend\nStore.new.put(:o, Plain.new, kept: true)"),
        "`T <: Shareable`: `Plain` is not Shareable (a class that does not include `Shareable`)",
    );
    // Another bound; two candidates failing bounds, each listed, first.
    let errs = diagnostics("class Owner\nend\nclass Ranker\n  def rank(x: Int) -> Int = x\n  def rank[T <: Comparable[T]](x: T, *, desc: Bool) -> Int = 0\n  def rank[T <: Shareable](x: T, *, desc: Bool, up: Bool = true) -> Int = 1\nend\nRanker.new.rank(Owner.new, desc: true)");
    assert_eq!(errs.len(), 1, "{errs:?}");
    let lines: Vec<&str> = errs[0].lines().collect();
    assert_eq!(lines[1], "    rank(x: T, desc: Bool) -> Int: `T <: Comparable[T]`: `Owner` is not a `Comparable[Owner]`", "{errs:?}");
    assert!(lines[2].starts_with("    rank(x: T, desc: Bool, up: Bool = ...) -> Int: `T <: Shareable`: `Owner` is not Shareable"), "{errs:?}");
    assert_eq!(
        lines[3], "    rank(x: Int) -> Int has no parameter `desc`",
        "{errs:?}"
    );
    // A bound whose name is no capitalized word (a tuple): "a", whatever
    // its first character.
    err(
        "class A\nend\nxs = [[1, A.new], [2, A.new]]\np xs.sort",
        "`[Int, A]` is not a `Comparable[[Int, A]]`",
    );
    err(
        "class Box\n  def put(x: Int) -> Int = x\n  def put[T <: [Int, String]](x: T, *, kept: Bool) -> Int = 0\nend\nBox.new.put(1, kept: true)",
        "`T <: [Int, String]`: `Int` is not a `[Int, String]`",
    );
}

/// #1993: a block given an overloaded call is checked once more for each
/// level of a nest, not once more per overload at every level.
#[test]
fn a_nest_of_overloaded_calls_with_blocks_checks_each_block_a_few_times() {
    let checked = |src: &str| {
        let prelude = parse(PRELUDE_SOURCE);
        let parsed = parse_with_bases(src, unit_base(0), unit_base(0));
        let (checked, diags) = check(&prelude.program, &parsed.program);
        let errors: Vec<_> = diags.iter().filter(|(_, d)| d.is_error()).collect();
        assert!(errors.is_empty(), "{src}: {errors:?}");
        checked.expect("no errors").world.blocks_checked.get()
    };
    // (The last overload fits, and does not come first.)
    let last = "class A\n  def initialize; end\n  def go -> Int = 0\n  def go(&blk: (Int) -> Int) -> Int = blk.call(1)\nend\n";
    // (A class's own method over its module's.)
    let own = "module M\n  abstract def go(&: (Int) -> Int) -> Int\nend\nclass A\n  include M\n  def initialize; end\n  override def go(&: (Int) -> Int) -> Int = yield 1\nend\n";
    for (decls, open) in [
        ("", "[1].each do |X|"),
        ("", "[1].map do |X|"),
        ("", "[1].select do |X|"),
        ("", "{ 1 => 2 }.each do |X, y|"),
        ("", "(1..2).each do |X|"),
        (last, "A.new.go do |X|"),
        (own, "A.new.go do |X|"),
    ] {
        let nest = |levels: usize| {
            let opens: String = (0..levels)
                .map(|i| open.replace('X', &format!("x{i}")) + "\n")
                .collect();
            // (`select`'s block gives a `Bool`; the others' any value.)
            let inner = if open.contains("select") { "true" } else { "1" };
            let closes = if open.contains("select") {
                "end.empty?\n"
            } else {
                "end\n"
            };
            format!("{decls}{opens}{inner}\n{}", closes.repeat(levels))
        };
        let (six, twelve) = (checked(&nest(6)), checked(&nest(12)));
        // (What the prelude's own blocks take is in both.)
        assert!(twelve - six <= 12, "{open}: {six}, then {twelve}");
    }
}

/// #1999: where the receiver's type arguments are not known yet, a fit is
/// not undone for a candidate that is refused before anything is checked
/// (one that takes no block, here): the lone candidate that takes the block
/// was checked twice in each of the call's passes, four times a level.
/// What stays is twice a level, the passes of a call whose receiver a
/// conditional extension's bound cannot be decided for.
#[test]
fn a_fit_stands_when_the_next_candidate_is_refused_unchecked_1999() {
    let checked = |src: &str| {
        let prelude = parse(PRELUDE_SOURCE);
        let parsed = parse_with_bases(src, unit_base(0), unit_base(0));
        let (checked, diags) = check(&prelude.program, &parsed.program);
        let errors: Vec<_> = diags.iter().filter(|(_, d)| d.is_error()).collect();
        assert!(errors.is_empty(), "{src}: {errors:?}");
        checked.expect("no errors").world.blocks_checked.get()
    };
    // (A class of the program's own with the same two shapes.)
    let own = "class G[T]\n  def initialize; end\n  def self.make -> G[T] = G[T].new\n  def self.make(n: Int, &: (Int) -> T) -> G[T] = G[T].new\nend\n";
    for (decls, open) in [("", "Array.new(3) do |X|"), (own, "G.make(3) do |X|")] {
        let nest = |levels: usize| {
            let opens: String = (0..levels)
                .map(|i| open.replace('X', &format!("x{i}")) + "\n")
                .collect();
            format!("{decls}a = {opens}0\n{}p a\n", "end\n".repeat(levels))
        };
        let (none, six) = (
            checked(&nest(0).replace("a = 0", "a = 1")),
            checked(&nest(6)),
        );
        assert!(six - none <= 400, "{open}: {none}, then {six}");
    }
    // With two fits of an undecided receiver the kept one is still undone
    // at the refused candidate: the choice between them compares their
    // parameters, and reads nothing of what a fit inferred
    // (`the_choice_among_fits_reads_the_receiver_as_before_the_call_2055`).
    let two = |k: &str, c: &str| {
        format!("class G[T]\n  var @v: T? = nil\n  def initialize; end\n  def set(x: T) -> Void\n    @v = x\n  end\n  def go(a: Int) -> String = \"R\"\n  {k}\n  {c}\nend\ng = G.new\np(g.go(1) {{ |x| 2 }})\ng.set(3)\n")
    };
    let k = "def go(a: Int, &b: (Int) -> T) -> String = \"K\"";
    err(
        &two("def go(a: T?, &b: (Int) -> Object) -> String = \"C\"", k),
        "the call of `go` is ambiguous",
    );
    ok(&two(
        k,
        "def go(a: T | Int, &b: (Int) -> Object) -> String = \"C\"",
    ));
}

/// #2055: the choice among the overloads that fit a call compares their
/// parameters with the receiver's type arguments as decided before the
/// call. What the last fit tried inferred for an undecided one was read,
/// so the verdict depended on the order of the declarations. A matrix:
/// the other block-taking overload's parameter (rows), with and without
/// a third overload the call cannot take (blockless, or private), in
/// every order of the declarations. The expectation is the rule's: with
/// `T` undecided, `Int` is within `T | Int` whatever `T` is and the first
/// overload is the more specific; it is within none of `T?`, `T | String`,
/// `Comparable[T]` and `T`, nor they within it, and the call is ambiguous.
/// With the receiver annotated (`T` = `Int`) the same calls are decided
/// by the decided type, in every order as well. Then the same question
/// for a class and an extension of it, and for a call without a block.
#[test]
fn the_choice_among_fits_reads_the_receiver_as_before_the_call_2055() {
    let k = "def go(a: Int, &b: (Int) -> T) -> String = \"K\"";
    let thirds = [
        None,
        Some("def go(a: Int) -> String = \"R\""),
        Some("private def go(a: Int, b: Int, &c: (Int) -> Int) -> String = \"P\""),
    ];
    // (The other overload's parameter, whether the call is accepted with
    // `T` undecided, and with `T` = `Int`.)
    let rows = [
        ("T | Int", true, false),
        ("T?", false, true),
        ("T | String", false, true),
        ("Comparable[T]", false, true),
        ("T", false, false),
    ];
    for (param, undecided, decided) in rows {
        let c = format!("def go(a: {param}, &b: (Int) -> Object) -> String = \"C\"");
        for third in thirds {
            let mut decls: Vec<&str> = vec![k, &c];
            decls.extend(third);
            // (Every order: the rotations of the list and of its reverse.)
            let mut orders: Vec<Vec<&str>> = Vec::new();
            for i in 0..decls.len() {
                let mut o = decls.clone();
                o.rotate_left(i);
                orders.push(o.clone());
                o.reverse();
                orders.push(o);
            }
            for order in orders {
                for (new, accepted) in [("G.new", undecided), ("G[Int].new", decided)] {
                    let src = format!(
                        "class G[T]\n  var @v: T? = nil\n  def initialize; end\n  def set(x: T) -> Void\n    @v = x\n  end\n  {}\nend\ng = {new}\np(g.go(1) {{ |x| 2 }})\ng.set(3)\n",
                        order.join("\n  ")
                    );
                    let errors = diagnostics(&src);
                    if accepted {
                        assert!(errors.is_empty(), "{src}: {errors:?}");
                    } else {
                        assert_eq!(errors.len(), 1, "{src}: {errors:?}");
                        assert!(
                            errors[0].contains("the call of `go` is ambiguous"),
                            "{src}: {errors:?}"
                        );
                    }
                }
            }
        }
    }
    // The two overloads in a class and an extension of it, each way
    // round, and a blockless pair (the kept fit is the first candidate
    // there). With `T` undecided neither `Int` and `T`, nor `Int` and
    // `T?`, is within the other: ambiguous, where the trial's `T` = `Int`
    // once made them tie and let the extension's win, or `Int` win. With
    // `T` = `Int` the tie goes to the extension's, and `Int` is within
    // `Int?`.
    let c = "def go(a: T, &b: (Int) -> Object) -> String = \"C\"";
    let placed = [
        (k, c, "extension G[T]", "g.go(1) { |x| 2 }"),
        (c, k, "extension G[T]", "g.go(1) { |x| 2 }"),
        (
            "def go(a: Int) -> String = \"K\"",
            "def go(a: T?) -> String = \"C\"",
            "extension G[T <: Int]",
            "g.go(1)",
        ),
        (
            "def go(a: T?) -> String = \"C\"",
            "def go(a: Int) -> String = \"K\"",
            "extension G[T <: Int]",
            "g.go(1)",
        ),
    ];
    for (own, extended, extension, call) in placed {
        for (new, accepted) in [("G.new", false), ("G[Int].new", true)] {
            let src = format!(
                "class G[T]\n  var @v: T? = nil\n  def initialize; end\n  def set(x: T) -> Void\n    @v = x\n  end\n  {own}\nend\n{extension}\n  {extended}\nend\ng = {new}\np({call})\ng.set(3)\n"
            );
            let errors = diagnostics(&src);
            if accepted {
                assert!(errors.is_empty(), "{src}: {errors:?}");
            } else {
                assert_eq!(errors.len(), 1, "{src}: {errors:?}");
                assert!(
                    errors[0].contains("the call of `go` is ambiguous"),
                    "{src}: {errors:?}"
                );
            }
        }
    }
}

/// #1993: a fit other than the first candidate's is kept only where the
/// call has a literal block; with a procedure passed by `&f` the winner is
/// checked again alone, as on main. These are the programs whose refusal
/// a kept fit once lost (an extension's overload declared first, the
/// native task method the one that fits, a procedure that is not
/// `shareable`). They pin the refusal, not the rule: since #2008 it is
/// reported with any check, and no program is known that tells a kept
/// fit from one checked again where there is no literal block.
#[test]
fn a_winner_other_than_the_first_is_checked_alone_without_a_literal_block() {
    let boxed = "class Box\n  var @v: Int = 0\n  def initialize; end\n  def bump -> Int\n    @v += 1\n    @v\n  end\nend\n";
    for (ext, call) in [
        ("def self.spawn(x: Int) -> Int = x", "Task.spawn(&f).await"),
        ("def self.blocking(x: Int) -> Int = x", "Task.blocking(&f)"),
    ] {
        let errors = diagnostics(&format!("{boxed}extension Task[T]\n  {ext}\nend\nb = Box.new\nf = -> {{ b.bump }}\nputs {call}\nputs b.bump\n"));
        assert_eq!(errors.len(), 1, "{call}: {errors:?}");
        assert!(
            errors[0].contains("runs the block in a task: pass a `shareable () -> Int`"),
            "{call}: {errors:?}"
        );
    }
}

/// #1993: the order a call's overloads are tried in shows in no message
/// (but for how an argument is described where none fits):
/// the failures are listed as declared, an overridden method's not, and
/// two overloads that fit equally stay ambiguous though one of them
/// overrides a third.
#[test]
fn the_order_overloads_are_tried_in_does_not_show() {
    let decls = "class A\n  def initialize; end\n  def go(&blk: (Object) -> Object) -> String = \"a\"\nend\nclass B < A\n  override def go(&blk: (Object) -> Object) -> String = \"b\"\n  def go(n: Int, &blk: (Int) -> Object) -> String = \"n\"\nend\n";
    err(
        &format!("{decls}B.new.go(\"s\") {{ |x| x }}\n"),
        "no overload of `go` on B matches (String, { block }):\n    go(&blk: (Object) -> Object) -> String takes 0 positional argument(s)\n    argument `n` of go(n: Int, &blk: (Int) -> Object) -> String expects Int but found String",
    );
    let tie = "class A\n  def initialize; end\n  def go(a: Int, b: Object, &blk: (Int) -> Int) -> String = \"1\"\n  def go(a: Object, b: Int, &blk: (Int) -> Int) -> String = \"2\"\nend\nclass B < A\n  override def go(a: Object, b: Int, &blk: (Int) -> Int) -> String = \"3\"\nend\n";
    err(
        &format!("{tie}B.new.go(1, 2) {{ |x| x }}\n"),
        "the call of `go` is ambiguous",
    );
    ok(&format!("{tie}B.new.go(\"s\", 2) {{ |x| x }}\n"));
    // What the block of the first does in `initialize` is reported, though
    // another overload is checked after it.
    let early = "class A\n  def initialize; end\n  def go(a: Object, b: Int, &blk: (Int) -> Int) -> String = \"y\"\nend\nclass B < A\n  override def go(a: Object, b: Int, &blk: (Int) -> Int) -> String = \"x\"\n  def go(a: String, b: Object, &blk: (Int) -> Int) -> String = \"z\"\nend\ndef use(o: Object) -> Int = 1\nclass K\n  @f: Int\n  def initialize\n    B.new.go(1, 1) { |x| BODY; \"s\" }\n    @f = 1\n  end\nend\nK.new\n";
    err(
        &early.replace("BODY", "use(self)"),
        "the object is used before field `@f` is assigned",
    );
    err(
        &early.replace("BODY", "p @f"),
        "field `@f` is read before it is assigned",
    );
    // On a type parameter, a method another one overrides still counts:
    // `M`'s extension's ties with `N`'s.
    err(
        "module M; end\nmodule N; end\nmodule P\n  include M\n  def go(&blk: (Int) -> Int) -> String = \"P\"\nend\nextension M\n  def go(&blk: (Int) -> Int) -> String = \"M ext\"\nend\nextension N\n  def go(&blk: (Int) -> Int) -> String = \"N ext\"\nend\ndef f[T <: N & P](t: T) -> String\n  t.go { |x| x }\nend\n",
        "the call of `go` is ambiguous",
    );
}

/// #1993: an argument whose type differs between the checks of the block
/// around it (once for each type of its receiver) is marked so
/// (`Output::varied_types`), where an overriding overload is tried first
/// too: the marks bound what the call may reach at compile time.
#[test]
fn an_overloaded_calls_arguments_are_marked_where_their_types_vary() {
    let src = "class A\n  def initialize; end\n  def go(a: Object, b: Object, &blk: (Int) -> Int) -> String = \"a\"\nend\nclass B < A\n  override def go(a: Object, b: Object, &blk: (Int) -> Int) -> String = \"b\"\nend\ndef f(u: Array[Int] | Array[String]) -> Void\n  u.each { |x| B.new.go(1, [x]) { |y| y } }\nend\n";
    let prelude = parse(PRELUDE_SOURCE);
    let base = unit_base(0);
    let parsed = parse_with_bases(src, base, base);
    let (checked, diags) = check(&prelude.program, &parsed.program);
    assert!(diags.iter().all(|(_, d)| !d.is_error()), "{diags:?}");
    let out = checked.expect("checked").output;
    use quarz_syntax::ast::{Arg, ExprKind};
    let ExprKind::MethodDef(f) = &parsed.program.body.last().unwrap().kind else {
        panic!("the last statement is `f`");
    };
    let ExprKind::Call(each) = &f.body.as_ref().unwrap()[0].kind else {
        panic!("`f` calls `each`");
    };
    let ExprKind::Call(go) = &each.block.as_ref().unwrap().body[0].kind else {
        panic!("the block calls `go`");
    };
    let Arg::Positional(x) = &go.args[1] else {
        panic!("`[x]` is positional");
    };
    assert!(out.varied_types.contains(&x.id));
}

#[test]
fn builder_sort_without_a_block_takes_comparable_elements_only() {
    // #560: `Array::Builder#sort!` without a block is bounded as
    // `Array#sort` is, so elements not known to be comparable (which
    // could reach a `<=>` by name with an argument it does not take) are
    // refused; with a block it sorts any elements.
    err(
        "class C\n  include Comparable[C]\n  def initialize; end\n  def <=>(other: C) -> Int = 0\nend\nb = Array::Builder[Object].new\nb << 1\nb << C.new\nb.sort!",
        "`T <: Comparable[T]`: `Object` is not a `Comparable[Object]`",
    );
    ok("b = Array::Builder[Object].new\nb << 1\nb.sort! { |x, y| 0 }");
    // Comparable only through a scoped extension, which is not active
    // where `sort!` is called.
    err(
        "class S\n  def initialize; end\nend\nmodule Sc\n  extension S\n    include Comparable[S]\n    def <=>(o: S) -> Int = 0\n  end\nend\nb = Array::Builder[S].new\nb << S.new\nb.sort!",
        "`T <: Comparable[T]`: `S` is not a `Comparable[S]`",
    );
}

#[test]
fn the_preludes_classes_are_checked_as_overrides() {
    // #622: the prelude's classes are checked as overrides like any
    // other (its methods once went unchecked): an instance method that
    // renames the parameter of the module method it overrides, and one
    // that returns another type, are refused there too.
    let src = format!(
        "{PRELUDE_SOURCE}\nclass PreludeBag\n  include Enumerable[Int]\n  def initialize; end\n  def each(&: (Int) -> Void) -> Void\n  end\n  def include?(key: Object) -> Bool = false\n  def count -> String = \"none\"\nend\n"
    );
    let prelude = parse(&src);
    let empty = parse("");
    let (_, diags) = check(&prelude.program, &empty.program);
    let errors: Vec<String> = diags
        .iter()
        .filter(|(_, d)| d.is_error())
        .map(|(_, d)| d.message.clone())
        .collect();
    assert!(
        errors
            .iter()
            .any(|m| m.contains("`include?` renames parameter `value` to `key`")),
        "{errors:?}"
    );
    assert!(
        errors
            .iter()
            .any(|m| m.contains("`count` returns String but `Enumerable#count`")),
        "{errors:?}"
    );
}

/// The safety net's error stage (#644): a row the net could not put in a
/// frame (`Verdict::NoFrame`) refuses the program with an internal error,
/// placed like the others (here at the class: its own include).
#[test]
fn a_row_with_no_frame_is_an_error() {
    use quarz_types::witness_net::{errors, Checked as Row, Verdict};
    let prelude = parse(PRELUDE_SOURCE);
    let src = "module M\n  abstract def m -> Int\nend\nclass K\n  include M\n  def initialize; end\n  def m -> Int = 1\nend\n";
    let base = unit_base(0);
    let parsed = parse_with_bases(src, base, base);
    let (checked, _) = check(&prelude.program, &parsed.program);
    let world = checked.expect("checks").world;
    let class = |n: &str| {
        world
            .classes
            .iter()
            .position(|c| c.name == n)
            .expect("class") as u32
    };
    let method = |owner: u32| {
        world
            .methods
            .iter()
            .position(|m| m.owner == owner && m.name == "m")
            .expect("method") as u32
    };
    let (k, m) = (class("K"), class("M"));
    let row = Row {
        table: "override",
        class: k,
        req: method(m),
        by: method(k),
        verdict: Verdict::NoFrame,
    };
    let diags = errors(&world, &[row], &|_| true, false);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(
        diags[0].1.message,
        "internal error: no frame to check `K`'s row for `M#m` in (what runs: `K#m`); please report"
    );
}

/// #536 step 7: `testable::seen`, the run-time test of a type and whether
/// it sees all of it, on representative shapes (the commit that made it
/// one traversal compared every shape nested two deep with the previous
/// two recursions): the built-in collections check their elements, another
/// class only its class (whole when its arguments are `Object` where the
/// parameter admits it), a class value its class (whole when not generic),
/// tuples and unions their members; a type parameter is never seen.
#[test]
fn one_traversal_decides_a_run_time_test() {
    use quarz_ir::RtType;
    use quarz_types::testable::seen;
    use quarz_types::Type;
    let prelude = parse(PRELUDE_SOURCE);
    let src = "class Box[T]\n  def initialize; end\nend\nclass Out[out T]\n  def initialize; end\nend\nclass Model\nend\n";
    let base = unit_base(0);
    let parsed = parse_with_bases(src, base, base);
    let (checked, _) = check(&prelude.program, &parsed.program);
    let world = checked.expect("checks").world;
    let class = |n: &str| {
        world
            .classes
            .iter()
            .position(|c| c.name == n)
            .unwrap_or_else(|| panic!("class {n}")) as u32
    };
    let (object, int, string, model) = (
        class("Object"),
        class("Int"),
        class("String"),
        class("Model"),
    );
    let (array, hash) = (class("Array"), class("Hash"));
    let (bx, out) = (class("Box"), class("Out"));
    let c = |id: u32, args: Vec<Type>| Type::Class(id, args);
    let param = Type::Param(0);
    let cases: Vec<(Type, RtType, bool)> = vec![
        (
            c(array, vec![c(int, vec![])]),
            RtType::Elems(array, vec![RtType::Class(int)]),
            true,
        ),
        (
            c(array, vec![c(object, vec![])]),
            RtType::Class(array),
            true,
        ),
        (c(array, vec![param.clone()]), RtType::Class(array), false),
        (
            c(hash, vec![c(string, vec![]), c(int, vec![])]),
            RtType::Elems(hash, vec![RtType::Class(string), RtType::Class(int)]),
            true,
        ),
        (c(bx, vec![c(int, vec![])]), RtType::Class(bx), false),
        (c(bx, vec![c(object, vec![])]), RtType::Class(bx), false),
        (c(out, vec![c(object, vec![])]), RtType::Class(out), true),
        (
            Type::ClassObject(model, vec![]),
            RtType::ClassOf(model),
            true,
        ),
        (Type::ClassObject(bx, vec![]), RtType::ClassOf(bx), false),
        (Type::ClassObject(object, vec![]), RtType::ClassObject, true),
        (
            Type::Tuple(vec![c(int, vec![]), c(array, vec![c(string, vec![])])]),
            RtType::Tuple(vec![
                RtType::Class(int),
                RtType::Elems(array, vec![RtType::Class(string)]),
            ]),
            true,
        ),
        (
            Type::Union(vec![c(int, vec![]), c(array, vec![param.clone()])]),
            RtType::Union(vec![RtType::Class(int), RtType::Class(array)]),
            false,
        ),
        (param.clone(), RtType::Any, false),
        (Type::TypeOf(Box::new(param)), RtType::ClassObject, false),
    ];
    for (t, test, whole) in cases {
        assert_eq!(seen(&world, &t), (test, whole), "{t:?}");
    }
}

/// #801: a row with no implementation of a class whose conformance is
/// deferred past its statements is skipped by a compile-time round's net
/// only; the final net reports it, so a class left in
/// `World::conformance_deferred` (by a bug: the deferred check empties
/// it) is still refused.
#[test]
fn only_a_rounds_net_skips_a_deferred_class() {
    use quarz_types::witness_net::{errors, Checked as Row, Verdict};
    let prelude = parse(PRELUDE_SOURCE);
    let src = "module M\n  abstract def m -> Int\nend\nclass K\n  include M\n  def initialize; end\n  def m -> Int = 1\nend\n";
    let base = unit_base(0);
    let parsed = parse_with_bases(src, base, base);
    let (checked, _) = check(&prelude.program, &parsed.program);
    let mut world = checked.expect("checks").world;
    let class = |world: &quarz_types::World, n: &str| {
        world
            .classes
            .iter()
            .position(|c| c.name == n)
            .expect("class") as u32
    };
    let (k, m) = (class(&world, "K"), class(&world, "M"));
    let req = world
        .methods
        .iter()
        .position(|x| x.owner == m && x.name == "m")
        .expect("method") as u32;
    let row = Row {
        table: "override",
        class: k,
        req,
        by: req,
        verdict: Verdict::NoImplementation,
    };
    // (The forced state: `K` still in the deferred list.)
    world.conformance_deferred.push(k);
    let round = errors(&world, std::slice::from_ref(&row), &|_| true, true);
    assert!(round.is_empty(), "{round:?}");
    let last = errors(&world, &[row], &|_| true, false);
    assert_eq!(last.len(), 1, "{last:?}");
    assert_eq!(
        last[0].1.message,
        "`K`'s conformance to `M` has no implementation of `M#m` (internal error: the checker accepted it)"
    );
}
