//! The REPL keeps declarations, variables and tasks across inputs.

use std::io::Write;
use std::sync::{Arc, Mutex};

use quarz_cli::session::{needs_more, unfinished, Outcome, Repl, Unfinished};

struct Shared(Arc<Mutex<Vec<u8>>>);

impl Write for Shared {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        self.0.lock().unwrap().extend_from_slice(buf);
        Ok(buf.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

fn values(lines: &[&str]) -> (Vec<String>, String) {
    let buffer = Arc::new(Mutex::new(Vec::new()));
    let mut repl = Repl::new(Box::new(Shared(buffer.clone()))).unwrap();
    let mut out = Vec::new();
    for line in lines {
        match repl.feed_line(line) {
            Outcome::Incomplete => out.push("...".to_string()),
            Outcome::Errors(errs) => out.push(format!(
                "error: {}",
                errs.join("").lines().next().unwrap_or("")
            )),
            Outcome::Value(Some(v)) => out.push(format!("=> {v}")),
            Outcome::Value(None) => out.push(String::new()),
            Outcome::Exit(code) => out.push(format!("exit {code}")),
        }
    }
    let printed = String::from_utf8_lossy(&buffer.lock().unwrap()).into_owned();
    (out, printed)
}

/// #1430: a constant defined in an earlier input and first reached from
/// a block's first check in a later one: its refusal is reported where
/// it is defined, and a constant whose initializer is refused is not
/// kept for the later input.
#[test]
fn a_constant_first_reached_from_a_block_keeps_its_refusal() {
    let (out, _) = values(&[
        "extension Array[T <: Int]",
        "  def tag -> Int = sum",
        "end",
        "extension Array[T <: String]",
        "  def tag -> Int = join.size",
        "end",
        "def pick(b: Bool) -> Array[Int] | Array[String] = b ? [1, 2] : [\"ab\", \"c\"]",
        "A = [1].map { |v| R }; R = pick(false).tag; A",
    ]);
    let last = out.last().unwrap();
    assert!(
        last.starts_with("error:") && last.contains("which `tag` to call"),
        "{out:?}"
    );
}

/// #1710: a constant refused in a failed input does not refuse a later
/// input's statement. The failed input's constants are rolled back, and
/// their ids are reused by the next input's, which a statement there
/// reaches (`T`): it runs. A constant refused in the statement's own
/// input still refuses it.
#[test]
fn a_failed_inputs_constant_does_not_refuse_a_later_statement() {
    let (out, _) = values(&[
        "class Gen; def self.v -> Int = 0; static def self.mk -> Void; k = v; def_class_method(:got) { k }; end; end",
        "BAD = [1].first + 1",
        "class Use < Gen; T = [7, 8].size; override def self.v -> Int = T; mk; end",
        "Use.got",
        "BAD2 = [1].first + 1; class Use2 < Gen; override def self.v -> Int = BAD2; mk; end",
    ]);
    assert_eq!(out[0], "");
    assert!(
        out[1].contains("undefined method `+` for Nil"),
        "{}",
        out[1]
    );
    assert_eq!(out[2..4], ["", "=> 2"]);
    assert!(
        out[4].contains("undefined method `+` for Nil"),
        "{}",
        out[4]
    );
}

/// #1949: the guard of the `deinitialize` queue's run is the task's,
/// and a task an earlier input spawned is still that task when a later
/// input's interpreter resumes it (the scheduler's id, not the
/// interpreter's last): while `Slow#deinitialize` waits, another task of
/// an earlier input finalizes what it releases at its own points, and a
/// `deinitialize` resumed by a later input starts no run inside itself.
#[test]
fn a_waiting_deinitialize_across_inputs() {
    let (_, printed) = values(&[
        "class Slow; include Shareable; @started: Channel[Int]; @gate: Channel[Int]; def initialize(@started: Channel[Int], @gate: Channel[Int]); end; def deinitialize; puts \"Slow starts\"; @started.send(1); @gate.receive; puts \"Slow ends\"; end; def go -> Task[Int]; Task.spawn { hash; 0 }; end; end",
        "class Loud; include Shareable; @n: Int; def initialize(@n: Int); end; def deinitialize; puts \"Loud #{@n} released\"; end; end",
        "started = Channel[Int].new(capacity: 1)",
        "gate = Channel[Int].new(capacity: 1)",
        "go = Channel[Int].new(capacity: 1)",
        "done = Channel[Int].new(capacity: 1)",
        "def local(n: Int) -> Int; l = Loud.new(n); l.hash; n; end",
        "t = Slow.new(started, gate).go; u = Task.spawn { go.receive; x = local(2); puts \"after local\"; x + local(3) }; 1",
        "started.receive",
        "go.send(1)",
        "puts u.await",
        "gate.send(1)",
        "puts t.await",
    ]);
    assert_eq!(
        printed,
        "Slow starts\nLoud 2 released\nafter local\nLoud 3 released\n5\nSlow ends\n0\n"
    );
    let (_, printed) = values(&[
        "class Loud; include Shareable; @n: Int; def initialize(@n: Int); end; def deinitialize; puts \"Loud #{@n} starts\"; if @n < 53; l = Loud.new(@n + 1); l.hash; end; puts \"Loud #{@n} ends\"; end; end",
        "def local(n: Int) -> Int; l = Loud.new(n); l.hash; n; end",
        "class Slow; include Shareable; @started: Channel[Int]; @gate: Channel[Int]; def initialize(@started: Channel[Int], @gate: Channel[Int]); end; def deinitialize; puts \"Slow starts\"; @started.send(1); @gate.receive; puts local(50); puts \"Slow ends\"; end; def go -> Task[Int]; Task.spawn { hash; 0 }; end; end",
        "started = Channel[Int].new(capacity: 1)",
        "gate = Channel[Int].new(capacity: 1)",
        "t = Slow.new(started, gate).go; started.receive",
        "gate.send(1)",
        "puts t.await",
    ]);
    assert_eq!(
        printed,
        "Slow starts\n50\nSlow ends\nLoud 50 starts\nLoud 50 ends\nLoud 51 starts\nLoud 51 ends\nLoud 52 starts\nLoud 52 ends\nLoud 53 starts\nLoud 53 ends\n0\n"
    );
}

/// #1417, decided (1): an input declaring a subclass of `Random` is
/// refused once, at the superclass, and the session goes on.
#[test]
fn a_subclass_of_random_input_is_refused() {
    let (out, _) = values(&["class MyR < Random", "end", "x: Int = 1", "x + 1"]);
    let refused: Vec<&String> = out
        .iter()
        .filter(|l| l.contains("cannot inherit from the built-in class `Random`"))
        .collect();
    assert_eq!(refused.len(), 1, "{out:?}");
    assert_eq!(out.last().unwrap(), "=> 2", "{out:?}");
}

/// #1373, decided (a): an input declaring a type alias that refers to
/// itself is refused at the alias (the check overflowed the stack), and
/// the session goes on.
#[test]
fn a_self_referential_alias_input_is_refused() {
    let (out, _) = values(&["type J = Array[J]", "x: Int = 1", "x + 1"]);
    assert!(
        out.iter().any(|l| l.contains(
            "a type alias cannot refer to itself: `J` is expanded inside its own definition"
        )),
        "{out:?}"
    );
    assert_eq!(out.last().unwrap(), "=> 2", "{out:?}");
}

/// #1601 (decided (a), 2026-12-14): a range test accepted while its
/// element type was exact, then an input whose conditional extension
/// makes it inexact. The test is not checked again: the rows, refreshed
/// with the input, raise `TypeError` at the next run; a test of that
/// range written after it is refused (#1831's second review, 3).
#[test]
fn a_range_test_made_inexact_by_a_later_input_raises() {
    let (out, _) = values(&[
        "module M",
        "  include Comparable[M]",
        "  def <=>(other: M) -> Int = 0",
        "end",
        "class K",
        "  def initialize; end",
        "end",
        "extension K",
        "  include M",
        "end",
        "def mk -> M = K.new",
        "def t(r: Range[M], x: Object) -> Bool = r === x",
        "t(mk..mk, K.new)",
        "class Gc[T]",
        "  def initialize; end",
        "end",
        "extension Gc[T <: Int]",
        "  include M",
        "end",
        "begin",
        "  t(mk..mk, K.new).to_s",
        "rescue TypeError => e",
        "  e.message",
        "end",
        "def t2(r: Range[M], x: Object) -> Bool = r === x",
    ]);
    let n = out.len();
    assert_eq!(out[12], "=> true", "{out:?}");
    assert_eq!(
        out[n - 2],
        "=> \"cannot test a K against a range of K here: its class does not tell whether `M#<=>` takes it\"",
        "{out:?}"
    );
    assert!(
        out[n - 1].starts_with("error:") && out[n - 1].contains("a range of M cannot be tested"),
        "{out:?}"
    );
}

/// #1428, decided (a): a later input whose extension lets `nil` meet a
/// range bound an earlier input was accepted with (`may_be_nil`) is
/// refused at that extension, naming the first such bound; the earlier
/// inputs still run. A bound typed by a type parameter is read by the
/// declared view (#1418's approximation, as in a file): accepted, with
/// `MakeRange`'s guard at run time.
#[test]
fn an_extension_letting_nil_meet_an_earlier_range_bound_is_refused() {
    let module = [
        "module M",
        "  include Comparable[M]",
        "  include Shareable",
        "  def <=>(other: M) -> Int = 0",
        "end",
        "data K = ()",
        "extension K",
        "  include M",
        "end",
        "def mk -> M = K.new",
    ];
    let nil_m = ["extension Nil", "  include M", "end"];
    let refused = |out: &[String]| {
        out.iter()
            .any(|l| l.starts_with("error:") && l.contains("this extension lets `nil` be a `M`"))
    };
    let session = |earlier: &[&str], after: &[&str]| {
        let mut lines: Vec<&str> = module.to_vec();
        lines.extend_from_slice(earlier);
        lines.extend_from_slice(&nil_m);
        lines.extend_from_slice(after);
        values(&lines).0
    };
    // A function's range (2), a class's method (4), a block's body (7).
    for earlier in [
        &["def g(a: M, b: M) -> Range[M] = a..b"][..],
        &[
            "class Bx",
            "  def initialize(@a: M, @b: M); end",
            "  def r -> Range[M] = @a..@b",
            "end",
        ][..],
        &["def k(a: M, b: M) -> Array[Range[M]] = [1].map { |_| a..b }"][..],
    ] {
        let out = session(earlier, &[]);
        assert!(refused(&out), "{earlier:?}: {out:?}");
    }
    // A range pattern's bound (3): its bound is a constant, so `M` is
    // `Shareable`, and a range of a module promising `Shareable` cannot be
    // tested (#1601): the pattern is refused where it is written, before
    // the extension.
    let out = session(
        &[
            "LIM = mk",
            "def h(x: Object) -> String",
            "  case x",
            "  in ..LIM then \"a\"",
            "  else \"b\"",
            "  end",
            "end",
        ],
        &[],
    );
    assert!(
        out.iter().any(|l| l.starts_with("error:")
            && l.contains(
                "a range of M cannot be tested: whether a value of type Object is Shareable"
            )),
        "{out:?}"
    );
    // Two earlier inputs (8): the first is named; both still run.
    let out = session(
        &[
            "def f1(a: M, b: M) -> Range[M] = a..b",
            "def f2(a: M, b: M) -> Range[M] = a..b",
        ],
        &["f1(mk, mk).class", "f2(mk, mk).class"],
    );
    let at = out
        .iter()
        .position(|l| refused(std::slice::from_ref(l)))
        .expect("refused");
    assert!(out[at].contains("(the function `f1`)"), "{out:?}");
    assert_eq!(&out[out.len() - 2..], ["=> Range", "=> Range"], "{out:?}");
    // An extension that does not let `nil` meet the bound (5).
    let mut lines: Vec<&str> = module.to_vec();
    lines.extend([
        "module Other",
        "end",
        "def g(a: M, b: M) -> Range[M] = a..b",
        "extension Nil",
        "  include Other",
        "end",
        "g(mk, mk).class",
    ]);
    let (out, _) = values(&lines);
    assert!(!out.iter().any(|l| l.starts_with("error:")), "{out:?}");
    assert_eq!(out.last().unwrap(), "=> Range", "{out:?}");
    // The extension first (6): the range itself is refused, as in a file.
    let mut lines: Vec<&str> = module.to_vec();
    lines.extend(nil_m);
    lines.push("def g(a: M, b: M) -> Range[M] = a..b");
    let (out, _) = values(&lines);
    assert!(
        out.last()
            .unwrap()
            .contains("a range's bound may be `nil` here"),
        "{out:?}"
    );
    // A type parameter's bound (1): accepted, as in a file (#1418).
    let (out, _) = values(&[
        "def f[T <: Comparable[T]](a: T, b: T) -> Range[T] = a..b",
        "extension Nil",
        "  include Comparable[Nil]",
        "  def <=>(other: Nil) -> Int = 0",
        "end",
        "f(1, 2)",
    ]);
    assert_eq!(out.last().unwrap(), "=> 1..2", "{out:?}");
    assert!(!out.iter().any(|l| l.starts_with("error:")), "{out:?}");
}

/// #1599, decided (a): an input that raises declares nothing. Its new
/// variables are gone for later inputs ("undefined"), whatever it
/// assigned before the raise; one it only reassigned keeps its earlier
/// value and its declared type, without the narrowing the input's
/// statements gave it. Its `def`s and classes stay, as in a file, where
/// they exist before any statement runs. A later variable never reads a
/// dropped one's slot.
#[test]
fn an_input_that_raises_declares_nothing() {
    let undefined = |l: &String, name: &str| {
        l.starts_with("error:")
            && l.contains(&format!("undefined local variable or method `{name}`"))
    };
    let (out, _) = values(&[
        "def g(n: Int) -> Int",
        "  raise \"e\" if n > 0",
        "  n",
        "end",
        // The issue's: a new variable.
        "y = g(1)",
        "y + 1",
        "y = 5",
        // A reassignment that raises.
        "z = 1",
        "z = g(1)",
        "z",
        // A narrowing the raised input gave.
        "x: String? = nil",
        "g(1); x = \"a\"",
        "x.size",
        // A multiple assignment whose second value raises.
        "a, b = 1, g(1)",
        "a",
        "b",
        // Two variables, the first assigned before the raise.
        "p1 = 7; q1 = g(1)",
        "p1",
        "q1",
        // A method defined in the input that raised.
        "def h -> Int = 9; w = g(1)",
        "h",
        "w",
        // A dropped variable's slot.
        "s = \"stale\"; g(1)",
        "if false then u = 1 end; u",
    ]);
    let at = |i: usize| &out[4 + i];
    assert!(undefined(at(1), "y"), "{out:?}");
    assert_eq!(at(2), "=> 5", "{out:?}");
    assert_eq!(at(5), "=> 1", "{out:?}");
    assert!(at(8).starts_with("error:"), "{out:?}");
    assert!(undefined(at(10), "a") && undefined(at(11), "b"), "{out:?}");
    assert!(
        undefined(at(13), "p1") && undefined(at(14), "q1"),
        "{out:?}"
    );
    assert_eq!(at(16), "=> 9", "{out:?}");
    assert!(undefined(at(17), "w"), "{out:?}");
    assert_eq!(at(19), "=> nil", "{out:?}");
}

/// #1435: an input whose `static(...)` reaches a constant refused through
/// `ambiguous` (an error reported once checking is done): the expression
/// is not run, and the refusal is the input's one error.
#[test]
fn a_static_expression_does_not_run_past_a_refusal_held_aside() {
    let (out, printed) = values(&[
        "extension Array[T <: Int]",
        "  def tag -> Int = sum",
        "end",
        "extension Array[T <: String]",
        "  def tag -> Int = join.size",
        "end",
        "def pick(b: Bool) -> Array[Int] | Array[String] = b ? [1, 2] : [\"ab\", \"c\"]",
        "K = pick(true).tag; A = [1].map { |v| static(K.to_s) }",
    ]);
    let last = out.last().unwrap();
    assert!(
        last.starts_with("error:") && last.contains("which `tag` to call"),
        "{out:?}"
    );
    assert!(!printed.contains("raised"), "{printed}");
}

/// #1450 (#1501's review): an extension of `Int` defining `+`, made in a
/// later input and chosen by no check, leaves `1 + x` over `Int` and
/// `Float` elements one native, as before it: no error, the natives run.
#[test]
fn an_extension_defining_the_name_leaves_one_natives_overloads_one() {
    let (out, printed) = values(&[
        "def pk(i: Int) -> Array[Int] | Array[Float] = i > 0 ? [3, 2] : [1.5]",
        "extension Int; def +(o: String) -> String = \"ext:\" + o; end",
        "pk(1).each { |x| p(1 + x) }",
        "pk(0).each { |x| p(1 + x) }",
    ]);
    assert!(out.iter().all(|o| !o.starts_with("error:")), "{out:?}");
    assert!(printed.contains("4\n3\n2.5\n"), "{printed}");
}

#[test]
fn require_loads_libraries_once() {
    let (out, printed) = values(&[
        "require \"json\"",
        "JSON.parse(\"[1, 2]\").size",
        "require \"json\"",
        "require \"nope\"",
        "JSON.generate([1, nil])",
        "require_relative \"../../examples/geometry\"",
        "Geometry.distance(Point.new(3.0, 4.0), Geometry::ORIGIN)",
        "require_relative \"../../examples/geometry\"",
    ]);
    assert_eq!(
        out,
        vec![
            "",
            "=> 2",
            "",
            "error: <repl>:1:1: error: unknown library `nope`",
            "=> \"[1,null]\"",
            "",
            "=> 5.0",
            "",
        ]
    );
    assert_eq!(printed, "geometry loaded\n");
}

/// A standard module's `Kernel` functions in the REPL (#936): an input
/// naming the module's constant loads it and has them, as a `require`
/// does.
/// #1129: a symbol literal a later input writes makes that symbol one of
/// the program's from then on (the inputs extend the list), and not
/// before.
#[test]
fn a_later_input_declares_a_symbol_for_json_decode() {
    let (out, _) = values(&[
        "require \"json\"",
        "JSON.decode?[Hash[Symbol, Int]](\"{\\\"zz_plum\\\": 1}\")",
        "x = :zz_plum",
        "JSON.decode?[Hash[Symbol, Int]](\"{\\\"zz_plum\\\": 1}\")",
    ]);
    assert_eq!(out, vec!["", "=> nil", "=> :zz_plum", "=> {zz_plum: 1}"]);
}

#[test]
fn a_standard_modules_kernel_functions_follow_what_an_input_names() {
    let (out, _) = values(&[
        "Decimal(\"1.50\").to_s",
        "Decimal(2).to_s",
        "require \"uri\"",
        "URI(\"http://example.com/a\").host",
    ]);
    assert_eq!(
        out,
        vec!["=> \"1.50\"", "=> \"2\"", "", "=> \"example.com\""]
    );
    // A module loaded already (`http` requires `uri`), required by an
    // input afterwards: no file is added, the input's group gains it.
    let (out, _) = values(&[
        "require \"http\"",
        "require \"uri\"",
        "Kernel.URI(\"http://example.com/a\").host",
    ]);
    assert_eq!(out, vec!["", "", "=> \"example.com\""]);
}
/// #1995: in these shapes a value is released where `quarz run` releases
/// it: the old value of a variable at its reassignment, a pass's variable
/// at each turn's end, a statement's value at its end. A REPL input's
/// functions get the pipeline's last step alone (where values move,
/// `quarz_lower::mark_moves`), each on its own, so a class that gets a
/// subclass with a `deinitialize` in a later input needs nothing done
/// again (`hold`). Not yet as `quarz run` (docs/03 §4 lists them): a value
/// a temporary or a captured variable still holds, the order at a
/// function's end, what an exception leaves; and the session's variables
/// live on (no `deinit top second` here).
#[test]
fn a_value_is_released_where_quarz_run_releases_it_1995() {
    let (out, printed) = values(&[
        "class Res",
        "  @name: String",
        "  def initialize(@name: String); end",
        "  def deinitialize -> Void",
        "    puts \"  deinit #{@name}\"",
        "  end",
        "end",
        "def reassigned -> Void",
        "  a = Res.new(\"first\")",
        "  a = Res.new(\"second\")",
        "  puts \"end\"",
        "end",
        "reassigned",
        "def pass_end -> Void",
        "  [1, 2].each do |i|",
        "    t = Res.new(\"pass #{i}\")",
        "    puts \"body #{i}\"",
        "  end",
        "  puts \"after\"",
        "end",
        "pass_end",
        "def method_end -> Void",
        "  a = Res.new(\"a\")",
        "  Res.new(\"temp\")",
        "  puts \"last\"",
        "end",
        "method_end",
        "x = Res.new(\"top first\")",
        "x = Res.new(\"top second\")",
        "puts \"top\"",
        "class Base",
        "  def initialize; end",
        "end",
        "def hold(b: Base) -> Void",
        "  c = b",
        "  c = Base.new",
        "  puts \"held\"",
        "end",
        "hold(Base.new)",
        "class Sub < Base",
        "  def deinitialize -> Void",
        "    puts \"  deinit sub\"",
        "  end",
        "end",
        "hold(Sub.new)",
        "puts \"after hold\"",
        "def make -> Res = Res.new(\"made one\")",
        "def caller -> Void",
        "  r = make",
        "  r = make",
        "  puts \"caller end\"",
        "end",
        "caller",
    ]);
    assert!(out.iter().all(|o| !o.starts_with("error")), "{out:?}");
    // (What `quarz run` prints for the same lines as a file.)
    assert_eq!(
        printed,
        concat!(
            "  deinit first
",
            "end
",
            "  deinit second
",
            "body 1
",
            "  deinit pass 1
",
            "body 2
",
            "  deinit pass 2
",
            "after
",
            "  deinit temp
",
            "last
",
            "  deinit a
",
            "  deinit top first
",
            "top
",
            "held
",
            "held
",
            "  deinit sub
",
            "after hold
",
            "  deinit made one
",
            "caller end
",
            "  deinit made one
"
        )
    );
}

/// #2334: a constant's initializer and a `static` statement of a later
/// input read the class as the enclosing `self` from a block with a
/// receiver, each input's its own.
#[test]
fn an_initializers_self_is_read_from_a_block_with_a_receiver_2334() {
    let (out, _) = values(&[
        "class R; def initialize; end; end",
        "class Base; static def self.named(s: String) -> Void; def_class_method(:given) { s }; end; def self.tag -> String = \"tag of #{self.name}\"; end",
        "class A < Base; named R.new.instance_exec { tag }; T = R.new.instance_exec { tag }; end",
        "class B < Base; T = R.new.instance_exec { a = 1; \"#{tag} #{a}\" }; end",
        "[A.given, A::T, B::T]",
    ]);
    assert_eq!(out[4], "=> [\"tag of A\", \"tag of A\", \"tag of B 1\"]");
}

/// A block with a receiver in another, both run in place at the prompt's
/// top level, whose own frame keeps every variable: the inner one's call
/// on the outer's receiver, which a register keeps (#2334).
#[test]
fn a_receiver_blocks_self_is_read_from_another_at_the_prompt_2334() {
    let (out, _) = values(&[
        "class R; def initialize; end; def r -> Int = 1; end",
        "class S; def initialize; end; def s -> Int = 2; end",
        "R.new.instance_exec { S.new.instance_exec { r + s } }",
        "z = 5",
        "R.new.instance_exec { [1].map { |i| S.new.instance_exec { r + s + i + z } } }",
        "R.new.instance_exec { f = -> { S.new.instance_exec { r + s + z } }; f.call }",
        "z",
    ]);
    assert_eq!(out[2..], ["=> 3", "=> 5", "=> [9]", "=> 8", "=> 5"]);
}

/// The `inherited` hook in the REPL (docs/14 §5, #421): a subclass
/// entered in a later input than the class declaring the hook gets it
/// run when its input is entered; one in the same input is refused by the
/// staging rule of the REPL (§2).
#[test]
fn an_inherited_hook_runs_for_a_later_input() {
    let (out, _) = values(&[
        "class Base; static def self.inherited -> Void; n = self.name; def_class_method(:made_by) { \"Base for #{n}\" }; end; end",
        "class A < Base; end",
        "A.made_by",
        "class B2; static def self.inherited -> Void; puts 1; end; end; class C2 < B2; end",
    ]);
    assert_eq!(out[..3], ["", "", "=> \"Base for A\""]);
    assert_eq!(
        out[3],
        "error: <repl>:1:64: error: `C2` is a subclass of `B2`, whose `static def self.inherited` runs for each subclass at compile time (docs/14 §5), and a `static def` of this input cannot run here (the staging rule, §2): enter `C2` in an input after `B2`'s"
    );
}

/// #1833: a class entered in a later input than an extension that
/// includes a Shareable module is held to the extension's promise when it
/// is below the target, as one in the same input is.
#[test]
fn a_later_subclass_is_held_to_an_earlier_shareable_extension_1833() {
    let (out, _) = values(&[
        "module M; include Shareable; def tag -> String = \"m\"; end",
        "class Counter; var @n: Int = 0; def initialize; end; end",
        "class Base; def initialize; end; end",
        "extension Base; include M; end",
        "class Sub < Base; var @c: Counter = Counter.new; def initialize; end; end",
    ]);
    assert!(
        out[4].contains("`Base` (through its subclass `Sub`) cannot include `M`, which is Shareable: its field `@c` is `var`"),
        "{out:?}"
    );
    // The extension in a later input than the classes.
    let (out, _) = values(&[
        "module M; include Shareable; def tag -> String = \"m\"; end",
        "class Counter; var @n: Int = 0; def initialize; end; end",
        "class Base; def initialize; end; end",
        "class Sub < Base; var @c: Counter = Counter.new; def initialize; end; end",
        "extension Base; include M; end",
    ]);
    assert!(
        out[4].contains("`Base` (through its subclass `Sub`) cannot include `M`, which is Shareable: its field `@c` is `var`"),
        "{out:?}"
    );
}

/// #1838 (a): a class entered in a later input than a conditional
/// extension that reaches it below its target is held to the extension's
/// include, and the extension entered after the class is held to it, as
/// in one input.
#[test]
fn a_later_subclass_is_held_to_an_earlier_conditional_extension_1838() {
    let head = [
        "module N; def hi -> String = \"N#hi\"; end",
        "module M; include N; abstract def k -> Int; override def hi -> String = \"M#hi\"; end",
        "abstract class AG[T]; abstract def mv -> T; end",
    ];
    let ext = "extension AG[T <: Int]; include M; def k -> Int = mv; end";
    let sub =
        "class AT[T] < AG[T]; include N; @x: T; def initialize(@x: T); end; def mv -> T = @x; end";
    let want = "`AT` already conforms to `N` through its own `include`: a top-level `extension AG` cannot bring it (`M` brings it), as it reaches `AT` below its target";
    for (first, second) in [(ext, sub), (sub, ext)] {
        let mut inputs = head.to_vec();
        inputs.push(first);
        inputs.push(second);
        let (out, _) = values(&inputs);
        assert!(out[4].contains(want), "{out:?}");
    }
    // The third side: the class and the conditional extension first, then
    // an unconditional extension that gives the class, a class between,
    // or (#1865) a class above the target the module, refused at that
    // extension; nothing of the extension's then runs for a value outside
    // its bounds.
    let plain = "class AT[T] < AG[T]; @x: T; def initialize(@x: T); end; def mv -> T = @x; end";
    let between = [
        "abstract class AB[T] < AG[T]; end",
        "class AT[T] < AB[T]; @x: T; def initialize(@x: T); end; def mv -> T = @x; end",
    ];
    let cases: [(Vec<&str>, &str, &str); 3] = [
        (
            vec![plain],
            "extension AT[T]; include N; end",
            "`AT` already conforms to `N` through a top-level `extension AT`: a top-level `extension AG` cannot bring it (`M` brings it), as it reaches `AT` below its target",
        ),
        (
            between.to_vec(),
            "extension AB[T]; include N; end",
            "`AB` already conforms to `N` through a top-level `extension AB`: a top-level `extension AG` cannot bring it (`M` brings it), as it reaches `AB` below its target",
        ),
        (
            vec![],
            "extension A0; include N; end",
            "`AG` already conforms to `N` through a top-level `extension A0`: a conditional extension cannot include it again (`M` brings it)",
        ),
    ];
    for (classes, later, want) in cases {
        let mut inputs = vec![head[0], head[1]];
        let above = "class A0; end";
        let target = "abstract class AG[T] < A0; abstract def mv -> T; end";
        let concrete = "class AG[T] < A0; @x: T; def initialize(@x: T); end; def mv -> T = @x; end";
        inputs.push(above);
        inputs.push(if classes.is_empty() { concrete } else { target });
        inputs.extend(classes.iter().copied());
        inputs.push(ext);
        let at = inputs.len();
        inputs.push(later);
        let (out, _) = values(&inputs);
        assert!(out[at].contains(want), "{later}: {out:?}");
        assert_eq!(out[at].matches(": error: ").count(), 1, "{later}: {out:?}");
    }
}

/// #1864 (decided 2026-12-15, option 1): scoped extensions entered in
/// separate inputs, the conditional one first and the unconditional one
/// of a class it reaches below its target after it (the third side), or
/// the other way round: refused at the later input, as in one input
/// (diagnostics `an_appended_conditional_extension_holds_the_classes_it_reaches_1864`).
#[test]
fn a_later_appended_extension_is_held_to_an_earlier_conditional_one_1864() {
    let head = [
        "module N; def hi -> String = \"N#hi\"; end",
        "module M; include N; abstract def k -> Int; override def hi -> String = \"M#hi\"; end",
        "abstract class AG[T]; abstract def mv -> T; end",
        "class AT[T] < AG[T]; @x: T; def initialize(@x: T); end; def mv -> T = @x; end",
    ];
    let cond = "module S1; extension AG[T <: Int]; include M; def k -> Int = mv; end; end";
    let plain = "module S2; extension AT[T]; include N; end; end";
    let want = "`AT` already conforms to `N` through `extension AT` in `S2`: `extension AG` in `S1` cannot bring it (`M` brings it), as it reaches `AT` below its target";
    for (first, second, at) in [
        (cond, plain, "<repl>:1:37: error: "),
        (plain, cond, "<repl>:1:22: error: "),
    ] {
        let mut inputs = head.to_vec();
        inputs.push(first);
        inputs.push(second);
        let (out, _) = values(&inputs);
        assert!(!out[4].contains("error"), "{out:?}");
        assert!(out[5].contains(&format!("{at}{want}")), "{out:?}");
        assert_eq!(out[5].matches(": error: ").count(), 1, "{out:?}");
    }
}

/// #1873 (decided 2026-12-16): the run-time table judges a conditional
/// extension's bound with every extension's include counted, so an `AF <
/// AG[Foo]` whose `Foo` is a `Showy` only through a scoped extension given
/// in a later input is an `M` at run time, whichever input comes first
/// and whether or not the later input uses the scope (main: `false`).
#[test]
fn a_later_scoped_include_meets_a_conditional_extensions_bound_at_run_time_1873() {
    let head = [
        "module Showy; def show -> String = \"showy\"; end",
        "class Foo; def initialize; end; end",
        "module M; def hi -> String = \"M#hi\"; end",
        "abstract class AG[T]; abstract def mv -> T; end",
    ];
    let cond = "extension AG[T <: Showy]; include M; def hi -> String = \"ext#hi #{mv.show}\"; end";
    let class = "class AF < AG[Foo]; def initialize; end; def mv -> Foo = Foo.new; end";
    let scoped = "module S; extension Foo; include Showy; end; end";
    for order in [
        [cond, class, scoped],
        [class, scoped, cond],
        [scoped, cond, class],
    ] {
        let mut inputs = head.to_vec();
        inputs.extend(order);
        inputs.push("x: Object = AF.new");
        inputs.push("x.is_a?(M)");
        let (out, _) = values(&inputs);
        assert_eq!(out[8], "=> true", "{order:?}: {out:?}");
    }
}

/// A conditional extension's own method dispatches only for the classes
/// the extension applies to, whichever input brings the class, the
/// extension or the class's other conformance (#1870): `AS < AG[String]`,
/// given `N` by a scoped extension (after the target in its row), answers
/// `N`'s method through `N`; `AI < AG[Int]` the extension's.
/// In the REPL too, with the tests' switch off, an `include` in a bounded
/// extension is refused (#1899) and the input discarded whole: the next
/// input writes the extension without the bound, and its module serves the
/// class.
/// A note about an earlier input's declaration shows that input's line,
/// not the current input's (#1905): every input is `<repl>`, told apart
/// by its spans' offsets.
#[test]
fn a_note_about_an_earlier_input_shows_that_inputs_line_1905() {
    let buffer = Arc::new(Mutex::new(Vec::new()));
    let mut repl = Repl::new(Box::new(Shared(buffer))).unwrap();
    let mut errors = Vec::new();
    for line in [
        "class Base; def f -> String = \"x\"; end",
        "1 + 1",
        "class C < Base; override def f -> Int = 1; end",
    ] {
        if let Outcome::Errors(errs) = repl.feed_line(line) {
            errors.push(errs.join(""));
        }
    }
    assert_eq!(errors.len(), 1, "{errors:?}");
    let want =
        "<repl>:1:26: error: `f` returns Int but `Base#f`, which it overrides, returns String
  class C < Base; override def f -> Int = 1; end
                           ^^^^^^^^^^^^^^^^
<repl>:1:13: note: the overridden method is here
  class Base; def f -> String = \"x\"; end
              ^^^^^^^^^^^^^^^^^^^^^
";
    assert_eq!(errors[0], want);
}

#[test]
fn a_bounded_extensions_include_is_refused_at_the_prompt_1899() {
    let (out, _) = quarz_types::with_bounded_include(false, || {
        values(&[
            "module M; def hi -> String = \"hi\"; end",
            "class G[T]; def initialize; end; end",
            "extension G[T <: Int]; include M; end",
            "extension G[T]; include M; end",
            "G[Int].new.hi",
        ])
    });
    assert!(
        out[2].starts_with("error: <repl>:1:32: error: `extension G[T <: Int]` cannot include `M`: an `include` in an extension whose type parameters have bounds is not supported yet (#1899)"),
        "{out:?}"
    );
    assert_eq!(out[3], "", "{out:?}");
    assert_eq!(out[4], "=> \"hi\"", "{out:?}");
}

#[test]
fn a_later_input_keeps_a_conditional_extensions_method_to_its_classes_1870() {
    let head = [
        "module N; def hi -> String = \"N#hi\"; end",
        "module M; include N; end",
        "abstract class AG[T]; abstract def mv -> T; end",
        "def n(x: N) -> String = x.hi",
    ];
    let cond = "extension AG[T <: Int]; include M; def hi -> String = \"ext#hi #{mv + 1}\"; end";
    let classes = "class AS < AG[String]; def mv -> String = \"s\"; end; class AI < AG[Int]; def mv -> Int = 1; end";
    let plain = "module S2; extension AS; include N; end; end; using S2";
    for order in [
        [cond, classes, plain],
        [classes, cond, plain],
        [classes, plain, cond],
    ] {
        let mut inputs = head.to_vec();
        inputs.extend(order);
        inputs.push("n(AS.new)");
        inputs.push("n(AI.new)");
        let (out, _) = values(&inputs);
        assert_eq!(out[7], "=> \"N#hi\"", "{order:?}: {out:?}");
        assert_eq!(out[8], "=> \"ext#hi 2\"", "{order:?}: {out:?}");
    }
}

/// A later input's extension that changes an earlier input's class row is
/// followed by a new check of that class's abstract requirements, as the
/// class would be checked in one file (#1895): the input is refused, the
/// error at the earlier class, and the call through the abstract class is
/// never run (it faulted: "abstract method `k` called on C, which no check
/// saw implemented"). With a conditional extension's target above the
/// abstract class (x1) and below it (#1890's shape), and an unconditional
/// extension of a plain class above it; a class the extension changes
/// nothing for is not reported.
#[test]
fn a_later_inputs_extension_rechecks_an_earlier_classs_requirements_1895() {
    let m = "module M; def k -> Object = \"M#k\"; end";
    let tail = ["def viaaf(x: AF) -> String = \"#{x.k}\"", "viaaf(C.new)"];
    for (shape, want) in [
        (
            [
                "abstract class AG[T]; end",
                "abstract class AF < AG[Int]; def initialize; end; abstract def k -> Object; end",
                "class C < AF; include M; def initialize; end; end",
            ],
            "`C` must implement `k` (abstract in `AF`): the module `M`'s `k`, which comes after it, is hidden by the abstract declaration; define it in `C` or in a module it includes",
        ),
        (
            [
                "abstract class AF; def initialize; end; abstract def k -> Object; end",
                "abstract class AG[T <: Int] < AF; end",
                "class C < AG[Int]; include M; def initialize; end; end",
            ],
            "`C` must implement `k` (abstract in `AF`): `M#k` does not take its place, since `C` is a `M` through a top-level `extension AG`, whose `include` takes no part in dynamic dispatch; define `k` in `C`",
        ),
        // (An unconditional extension of a plain class above the abstract
        // one: ordinary code.)
        (
            [
                "abstract class AG; end",
                "abstract class AF < AG; def initialize; end; abstract def k -> Object; end",
                "class C < AF; include M; def initialize; end; end",
            ],
            "`C` must implement `k` (abstract in `AF`): the module `M`'s `k`, which comes after it, is hidden by the abstract declaration; define it in `C` or in a module it includes",
        ),
    ] {
        let mut inputs = vec![m];
        inputs.extend(shape);
        inputs.push(if shape[0] == "abstract class AG; end" {
            "extension AG; include M; end"
        } else {
            "extension AG[T <: Int]; include M; end"
        });
        inputs.extend(tail);
        let (out, _) = values(&inputs);
        assert!(out[4].starts_with("error: ") && out[4].contains(want), "{out:?}");
        // (The input is discarded: `C` keeps its earlier row, and its own
        // `M#k` runs.)
        assert_eq!(out[6], "=> \"M#k\"", "{out:?}");
    }
    // An extension of an unrelated class: nothing said again.
    let (out, _) = values(&[
        m,
        "abstract class AF; def initialize; end; abstract def k -> Object; end",
        "class C < AF; include M; def initialize; end; end",
        "class U[T]; end",
        "extension U[T <: Int]; include M; end",
        "C.new.k",
    ]);
    assert_eq!(out[4], "", "{out:?}");
    assert_eq!(out[5], "=> \"M#k\"", "{out:?}");
}

/// #1895 through files: a pass is the unit, not the input. An extension in
/// a file a later input requires (`require_relative`) rechecks the earlier
/// input's class (r1), and the session goes on (`1 + 1`, then a sound
/// extension); a file required at the prompt then the same input's
/// extension (r3); a required file whose extension is sound (r4's `w`)
/// and then one that is not; later inputs after a refused one (r5); a
/// required file whose extension reaches the classes of a file it
/// requires (declared first, in a pass of its own): one error.
#[test]
fn a_later_passs_extension_rechecks_an_earlier_passs_class_1895() {
    let dir = std::env::temp_dir().join(format!("quarz-repl-1895-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let w = |name: &str, text: &str| std::fs::write(dir.join(name), text).unwrap();
    w("ext.qz", "extension AG; include M; end\n");
    w("good.qz", "extension AG; def w -> Int = 9; end\n");
    w("lib.qz", "module M2; def k -> Object = \"M2#k\"; end\nabstract class AG2; def initialize; end; end\nabstract class AF2 < AG2; abstract def k -> Object; end\nclass C2 < AF2; include M2; end\n");
    w(
        "top.qz",
        "require_relative \"cls3\"\nextension AG3; include M3; end\n",
    );
    w("cls3.qz", "module M3; def k -> Object = \"M3#k\"; end\nabstract class AG3; def initialize; end; end\nabstract class AF3 < AG3; abstract def k -> Object; end\nclass C3 < AF3; include M3; end\n");
    let req = |name: &str| format!("require_relative \"{}\"", dir.join(name).display());
    let hidden = |c: &str, a: &str, m: &str| {
        format!("`{c}` must implement `k` (abstract in `{a}`): the module `{m}`'s `k`, which comes after it, is hidden by the abstract declaration")
    };
    let classes = [
        "module M; def k -> Object = \"M#k\"; end",
        "abstract class AG; def initialize; end; end",
        "abstract class AF < AG; abstract def k -> Object; end",
        "class C < AF; include M; end",
        "def via(x: AF) -> String = \"#{x.k}\"",
    ];
    // r1: the required file's extension; the session goes on.
    let mut inputs: Vec<String> = classes.iter().map(|s| s.to_string()).collect();
    inputs.extend([
        req("ext"),
        "via(C.new)".into(),
        "1 + 1".into(),
        req("good"),
        "C.new.w".into(),
    ]);
    let refs: Vec<&str> = inputs.iter().map(|s| s.as_str()).collect();
    let (out, _) = values(&refs);
    assert!(
        out[5].starts_with("error: ") && out[5].contains(&hidden("C", "AF", "M")),
        "{out:?}"
    );
    assert_eq!(&out[6..], ["=> \"M#k\"", "=> 2", "", "=> 9"], "{out:?}");
    // r3, r5: the file's classes, then the input's own extension.
    let (out, _) = values(&[
        &format!("{}; extension AG2; include M2; end", req("lib")),
        "x = 1",
        "def via2(x: AF2) -> String = \"#{x.k}\"",
        "extension AF2; def z -> Int = 7; end",
        "x",
    ]);
    assert!(
        out[0].starts_with("error: ") && out[0].contains(&hidden("C2", "AF2", "M2")),
        "{out:?}"
    );
    assert_eq!(out[1], "=> 1", "{out:?}");
    assert_eq!(out[4], "=> 1", "{out:?}");
    // A required file requiring the extension's: one error, and the note
    // at the class keeps its place though `cls3.qz` is rolled back with
    // the unit (round two's p12).
    let (out, _) = values(&[&req("top"), "1"]);
    assert!(out[0].contains(&hidden("C3", "AF3", "M3")), "{out:?}");
    assert_eq!(out[0].matches(": error: ").count(), 1, "{out:?}");
    assert_eq!(out[1], "=> 1", "{out:?}");
    let full = |inputs: &[String]| -> Vec<String> {
        let mut repl = Repl::new(Box::new(Shared(Arc::new(Mutex::new(Vec::new()))))).unwrap();
        let mut errors = Vec::new();
        for i in inputs {
            if let Outcome::Errors(errs) = repl.feed_line(i) {
                errors.push(errs.join(""));
            }
        }
        errors
    };
    let errors = full(&[req("top")]);
    let note = format!(
        "{}:4:1: note: `C3` is declared here\n  class C3 < AF3",
        dir.join("cls3.qz").display()
    );
    assert!(errors[0].contains(&note), "{errors:?}");
    // Of two extensions reaching the class, the error is at the one
    // nearest it in its row, `AF`, not `Object` before it; a note names
    // the other (round two's p53).
    w(
        "two.qz",
        "extension Object; def zz -> Int = 1; end; extension AF; include M; end\n",
    );
    let mut inputs: Vec<String> = classes.iter().map(|s| s.to_string()).collect();
    inputs.push(req("two"));
    let errors = full(&inputs);
    let two = dir.join("two.qz").display().to_string();
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].starts_with(&format!("{two}:1:53: error: {}", hidden("C", "AF", "M"))),
        "{errors:?}"
    );
    assert!(
        errors[0].contains(&format!(
            "{two}:1:11: note: the extension of `Object` here changes the row of `C` too"
        )),
        "{errors:?}"
    );
    std::fs::remove_dir_all(&dir).ok();
}

/// #1902: a later input's extension that makes an include pair for an
/// earlier input's class is checked as the class would be in one file:
/// a module's method over a superclass's with a body (#1533), and the
/// pair's types, on the instance side (d6, d7: through `Base` and the
/// module) and the class side (d5); the input is refused.
#[test]
fn a_later_inputs_extension_checks_an_earlier_classs_include_pairs_1902() {
    let refused = |inputs: &[&str], want: &str| {
        let (out, _) = values(inputs);
        let at = inputs
            .iter()
            .position(|i| i.starts_with("extension"))
            .unwrap();
        assert!(
            out[at].starts_with("error: ") && out[at].contains(want),
            "{out:?}"
        );
        out
    };
    // d3: the bodies' pair, same types.
    let out = refused(
        &["module M; def f -> String = \"M#f\"; end", "class Base; def f -> String = \"Base#f\"; end", "class C < Base; end", "extension C; include M; end", "C.new.f"],
        "`include M` makes `M#f` replace `Base#f`, which has a body: a module's method does not replace a superclass's",
    );
    assert_eq!(out[4], "=> \"Base#f\"", "{out:?}");
    // d6: the types differ too.
    refused(
        &["module M; def f -> Int = 42; end", "class Base; def f -> String = \"Base#f\"; end", "class C < Base; end", "extension C; include M; end"],
        "`f` returns Int but `Base#f`, which it overrides in `C`, which includes `M`, returns String",
    );
    // d5: the class side.
    refused(
        &["module M; def self.f -> Int = 42; end", "class Base; def self.f -> String = \"Base.f\"; end", "class C < Base; end", "extension C; include M; end"],
        "`f` returns Int but `Base.f`, which it overrides in `C`, which includes `M`, returns String",
    );
}

/// #1914: an input's extension of a standard-library class whose include
/// would make a module's method replace an inherited one with a body is
/// refused and rolled back, whether the class was used before or after:
/// the session goes on with the inherited method.
#[test]
fn an_inputs_extension_of_a_std_class_replaces_no_body_1914() {
    let want = "`include M` makes `M#message` replace `Exception#message`, which has a body, in `ArgumentError`, a class of the standard library";
    for inputs in [
        [
            "module M; def message -> Int = 42; end",
            "ArgumentError.new(\"x\").message",
            "extension ArgumentError; include M; end",
            "ArgumentError.new(\"y\").message",
        ],
        [
            "module M; def message -> Int = 42; end",
            "extension ArgumentError; include M; end",
            "ArgumentError.new(\"x\").message",
            "ArgumentError.new(\"y\").message",
        ],
    ] {
        let (out, _) = values(&inputs);
        let at = inputs
            .iter()
            .position(|i| i.starts_with("extension"))
            .unwrap();
        assert!(
            out[at].starts_with("error: ") && out[at].contains(want),
            "{out:?}"
        );
        assert_eq!(out[3], "=> \"y\"", "{out:?}");
    }
    // A later input's extension of a superclass brings the method an
    // earlier one's module replaces: refused as in one file, in either
    // order.
    let want = "`include M` makes `M#foo` replace `K#foo`, which has a body, in `StandardError`";
    let m = [
        "module M; def foo -> String = \"M\"; end",
        "extension StandardError; include M; end",
    ];
    let k = [
        "module K; def foo -> String = \"K\"; end",
        "extension Exception; include K; end",
    ];
    for inputs in [[m[0], m[1], k[0], k[1]], [k[0], k[1], m[0], m[1]]] {
        let (out, _) = values(&inputs);
        assert!(
            out[3].starts_with("error: ") && out[3].contains(want),
            "{out:?}"
        );
    }
    // Where the include is an earlier input's, the error shows it in a
    // note, with that input's text (#1913's mapping).
    let mut repl = Repl::new(Box::new(Shared(Arc::new(Mutex::new(Vec::new()))))).unwrap();
    for line in [m[0], m[1], k[0]] {
        assert!(
            !matches!(repl.feed_line(line), Outcome::Errors(_)),
            "{line}"
        );
    }
    let Outcome::Errors(errs) = repl.feed_line(k[1]) else {
        panic!("not refused: {}", k[1]);
    };
    let all = errs.join("");
    assert!(
        all.contains("note: here, in an earlier input\n  extension StandardError; include M; end"),
        "{all}"
    );
}

/// A word over nothing entered at the prompt is refused, and one over a
/// method the input's statement generates is accepted (#1257: an input
/// flushes the kept "replaces nothing" errors after its statements ran).
#[test]
fn an_override_over_nothing_at_the_prompt_is_refused() {
    let (out, _) = values(&["class Loud; override def louder -> Int = 1; end"]);
    assert_eq!(
        out[0],
        "error: <repl>:1:22: error: `override def louder`, but `Loud` inherits no method `louder` to replace"
    );
    // A word over a method this input's statement generates is accepted.
    let (out, _) = values(&[
        "class Base; static def self.gen -> Void; def_method(:title) { \"gen\" }; end; end",
        "class Post < Base; gen; end; class Sub < Post; override def title -> String = \"sub\"; end",
        "Sub.new.title",
    ]);
    assert_eq!(out[2], "=> \"sub\"");
}

/// A generated method an earlier input made is judged again when a later
/// input generates the body it replaces into its superclass (#552): that
/// input is refused, at its own start (the earlier input's statement is
/// not shown again).
#[test]
fn a_later_input_generating_the_body_needs_override_true_on_the_earlier() {
    let (out, _) = values(&[
        "class Base; static def self.me -> Meta::ClassDef[Base] = self; static def self.gen_f -> Void; def_method(:f) { \"gen\" }; end; end",
        "class Z; static def self.put -> Void; Base.me.def_method(:f) { \"base\" }; end; end",
        "class A < Base; gen_f; end",
        "class Y2 < Z; put; end",
    ]);
    assert_eq!(
        out[3],
        "error: <repl>:1:1: error: `def_method(:f)`: `A#f` replaces `Base#f`, which has a body: pass `override: true`"
    );
}

/// A generated `override: true` whose method another statement of the
/// same input generates later is accepted (#1262: an input's statements
/// all run before its words are judged); one an input leaves overriding
/// nothing is refused, as a written `override def` is.
#[test]
fn an_input_generating_the_overridden_method_later_is_accepted() {
    let lib = "class Base; static def self.me -> Meta::ClassDef[Base] = self; static def self.gen_f -> Void; def_method(:f, override: true) { \"gen\" }; end; end";
    let z = "class Z; static def self.put -> Void; Base.me.def_method(:f) { \"base\" }; end; end";
    let (out, _) = values(&[
        lib,
        z,
        "class A < Base; gen_f; end; class Y2 < Z; put; end",
        "A.new.f",
    ]);
    assert_eq!(out[3], "=> \"gen\"");
    let (out, _) = values(&[lib, "class B < Base; gen_f; end"]);
    assert_eq!(
        out[1],
        "error: <repl>:1:17: error: `def_method(:f)`: `override: true`, but `B` inherits no method `f` to override"
    );
}

/// A class entered at the prompt is checked as a file's (#552): one whose
/// `to_s` replaces `Object#to_s` without `override` is refused, and
/// accepted with it.
#[test]
fn a_class_at_the_prompt_says_override() {
    let (out, printed) = values(&[
        "class Loud; def to_s -> String = \"LOUD\"; end",
        "class Quiet; override def to_s -> String = \"quiet\"; end",
        "puts Quiet.new",
    ]);
    assert_eq!(
        out[0],
        "error: <repl>:1:13: error: `Loud#to_s` replaces `Object#to_s`, which has a body: write `override def` (docs/01 §3)"
    );
    assert_eq!(out[1..], ["", "=> nil"], "{out:?}");
    assert_eq!(printed, "quiet\n");
}

/// The runner's kept answers in the REPL (#1057): an input adds a class
/// and an override of a method an earlier input's statement reached; a
/// later statement reaching that method sees the override.
#[test]
fn a_later_inputs_override_reaches_a_later_statement() {
    let dir = std::env::temp_dir().join(format!("quarz-repl-kept-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("lib.qz"),
        "class Base\n  def greet -> String = \"base\"\n  static def self.ask -> Void\n    s = Base.new.greet\n    def_class_method(:asked) { s }\n  end\nend\n",
    )
    .unwrap();
    let lib = dir.join("lib").display().to_string();
    let (out, _) = values(&[
        &format!("require_relative \"{lib}\""),
        "class A < Base; ask; end",
        "class Sub < Base; override def greet -> String = File.read(\"/etc/hostname\"); end",
        "class C < Base; ask; end",
    ]);
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(out[..3], ["", "", ""], "{out:?}");
    assert_eq!(
        out[3],
        "error: <repl>:1:17: error: `ask` reaches `File.read` (via Sub#greet), which cannot run at compile time"
    );
}

#[test]
fn static_statements_run_in_the_session() {
    // docs/14 §2: an input's statements run when it is entered, with the
    // `static def`s of earlier inputs and of required files.
    let dir = std::env::temp_dir().join(format!("quarz-repl-static-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("lib.qz"),
        "class Model\n  static def self.prop(n: Symbol) -> Void\n    def_method(n) { n.to_s.upcase }\n  end\nend\n",
    )
    .unwrap();
    // A file and the file it requires are told apart (each its own
    // index), so the statement's callee is of another file.
    std::fs::write(
        dir.join("app.qz"),
        "require_relative \"lib\"\nclass Post < Model\n  prop :title\nend\n",
    )
    .unwrap();
    let app = dir.join("app").display().to_string();
    let (out, printed) = values(&[
        "X = begin; puts \"init\"; [1]; end",
        "X",
        &format!("require_relative \"{app}\""),
        "Post.new.title",
        "class Gen",
        "  static def self.make(n: Symbol, v: Int) -> Void",
        "    p n",
        "    def_method(n) { v }",
        "    def_field(:hits, Int, 0, var: true, reader: true)",
        "  end",
        "end",
        "class Use < Gen",
        "  make :answer, 42",
        "end",
        "Use.new.answer + Use.new.hits",
        "X",
        "Gen.make(:no, 1)",
        "class Own",
        "  static def self.own -> Void",
        "  end",
        "  own",
        "end",
        "class Foo",
        "  puts 1",
        "end",
        "class Boom < Gen",
        "  make :answer, 1",
        "  make :answer, 2",
        "end",
        "1 + 1",
    ]);
    let _ = std::fs::remove_dir_all(&dir);
    let expected: Vec<&str> = vec![
        "",
        "=> [1]",
        "",
        "=> \"TITLE\"",
        "...",
        "...",
        "...",
        "...",
        "...",
        "...",
        "",
        "...",
        "...",
        "",
        "=> 42",
        "=> [1]",
        "error: <repl>:1:1: error: `make` runs at compile time only (it reflects on a class or builds one): call it in a `static def` or a `static` statement",
        "...",
        "...",
        "...",
        "...",
        "error: <repl>:4:3: error: `own` is a `static def` of this input: a `static` statement runs only those of the files required or the inputs entered before",
        "...",
        "...",
        "error: <repl>:2:3: error: a statement in a class body must call a `static def` class method; `puts` is not one",
        "...",
        "...",
        "...",
        "error: <repl>:3:3: error: `def_method(:answer)`: `Boom` already has a method `answer` (generated by an earlier `static` statement)",
        "=> 2",
    ];
    assert_eq!(out, expected);
    // What a statement prints goes to the session's output; the earlier
    // input's constant was not initialized again by `def_field`.
    assert_eq!(printed, "init\n:answer\n:answer\n:answer\n");
}

#[test]
fn static_statements_with_requires_and_failures() {
    let dir = std::env::temp_dir().join(format!("quarz-repl-static2-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("lib.qz"),
        "class Model\n  static def self.prop(n: Symbol) -> Void\n    def_method(n) { n.to_s.upcase }\n  end\nend\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("app.qz"),
        "require_relative \"lib\"\nclass A < Model\n  prop :aaa\nend\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("bad.qz"),
        "require_relative \"lib\"\nputs \"bad top level\"\nModel.prop(:x)\n",
    )
    .unwrap();
    let at = |name: &str| dir.join(name).display().to_string();
    let (out, printed) = values(&[
        &format!("require_relative \"{}\"", at("lib")),
        // A file required by an input is parsed after it: each its own
        // statements.
        &format!("require_relative \"{}\"; class B < Model", at("app")),
        "  prop :bbb",
        "end",
        "[A.new.aaa, B.new.bbb]",
        // A compile-time-only call in a required file stops it before its
        // top level runs.
        &format!("require_relative \"{}\"", at("bad")),
        // The statements of an input that failed do not run later.
        "class Gen",
        "  static def self.g(n: Symbol) -> Void",
        "    p n",
        "    def_method(n) { 1 }",
        "  end",
        "end",
        "class U < Gen; g :failed; def x -> Nope = 1; end",
        "class V < Gen; g :v; end",
        "V.new.v",
    ]);
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(out[4], "=> [\"AAA\", \"BBB\"]", "{out:?}");
    assert!(
        out[5].contains("`prop` runs at compile time only"),
        "{out:?}"
    );
    assert!(out[12].contains("unknown constant `Nope`"), "{out:?}");
    assert_eq!(out[14], "=> 1", "{out:?}");
    assert_eq!(printed, ":v\n");
}

/// A subclass reached through an inherited class method's `new` is built
/// with the `initialize` the checker recorded for it (#536 step 6), in
/// the session too, where a later input may change what an earlier one's
/// classes are built with. The expected values follow the rule (the first
/// of the overloads, from the class up to the method's, that takes what
/// `new` passes, docs/01 §3), not a run.
#[test]
fn inherited_constructors_follow_the_inputs() {
    // An input's statement generates an `initialize` into a class of an
    // earlier input: `Mid` and `Sub` below it are built with it from then
    // on, at run time (the input's own pass checks their pairs again).
    let (out, printed) = values(&[
        "class Base; @n: Int; def initialize(@n: Int); end; def self.mk(n: Int) -> Self = new(n); def n -> Int = @n; end",
        "class Mid < Base; static def self.gen_init -> Void; def_initialize(:n) do |n: Int|; puts \"gen\"; @n = n * 10; end; end; end",
        "class Sub < Mid; end",
        "Sub.mk(4).n",
        "module Go; static def self.go -> Void; Mid.gen_init; end; end",
        "class Driver; include Go; go; end",
        "Sub.mk(4).n",
        "Mid.mk(4).n",
    ]);
    assert_eq!(out[3], "=> 4", "{out:?}");
    assert_eq!(out[6], "=> 40", "{out:?}");
    assert_eq!(out[7], "=> 40", "{out:?}");
    assert_eq!(printed, "gen\ngen\n");
    // An extension and a statement in one input: the extension makes `X`,
    // of an earlier input, conform to `M`, whose class method's `new`
    // builds it at compile time (the pass before the run checks every
    // pair again when an extension came since).
    let (out, printed) = values(&[
        "module M; def self.make -> Self = new; def hi -> String = \"hi\"; end",
        "class X; def initialize; puts \"X\"; end; end",
        "class Y; include M; def initialize; puts \"Y\"; end; end",
        "class Runner; static def self.go_t(k: Type[M]) -> Void; k.make; def_class_method(:r) { 1 }; end; end",
        "class W < Runner; go_t Y; end",
        "extension X; include M; end; class Z < Runner; go_t X; end",
        "X.make.hi",
    ]);
    assert_eq!(out[6], "=> \"hi\"", "{out:?}");
    assert_eq!(printed, "Y\nX\nX\n");
    // A failed input whose statement ran is rolled back with what the
    // pass before the run had seen: the next input's classes take its
    // classes' places and are checked as new.
    let (out, _) = values(&[
        "class Base; @n: Int; def initialize(@n: Int); end; def self.mk(n: Int) -> Self = new(n); def n -> Int = @n; static def self.probe -> Void; v = mk(4).n; def_class_method(:v) { v }; end; end",
        "class P < Base; probe; end; class P2 < Base; end; class P3 < Base; end; nosuch",
        "class Q < Base; probe; end",
        "Q.v",
    ]);
    assert!(
        out[1].contains("undefined local variable or method `nosuch`"),
        "{out:?}"
    );
    assert_eq!(out[3], "=> 4", "{out:?}");
}

/// An extension a later input declares counts where an earlier input's
/// subclass declares its overloads (the REPL's inputs are one file of the
/// application's group), as in the program of the same lines: `Sub` is
/// built with `initialize(x: N)` (docs/01 §3, #871).
#[test]
fn a_later_inputs_extension_changes_an_inherited_new() {
    let (out, printed) = values(&[
        "module N; end",
        "class V; end",
        "class Base; def initialize(x: V); end; def self.mk(x: V) -> Self = new(x); end",
        "class Sub < Base; def initialize(x: N); puts \"N\"; end; def initialize(x: Object); puts \"Object\"; end; end",
        "Sub.mk(V.new); nil",
        "extension V; include N; end",
        "Sub.mk(V.new); nil",
    ]);
    assert!(out.iter().all(|o| !o.starts_with("error")), "{out:?}");
    assert_eq!(printed, "Object\nN\n");
}

#[test]
fn a_failed_inputs_classes_are_checked_with_it() {
    // A class whose conformance waits for its input's statements (docs/14
    // §5) is checked with that input when the input fails to declare, not
    // reported by the next one.
    let dir = std::env::temp_dir().join(format!("quarz-repl-conf-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("lib.qz"),
        "abstract class Shape\n  abstract def side -> Int\n  static def self.a(m: Symbol) -> Void\n    def_method(m) { 1 }\n  end\nend\n",
    )
    .unwrap();
    let lib = dir.join("lib").display().to_string();
    let (out, _) = values(&[
        &format!("require_relative \"{lib}\""),
        "class Bad < Shape; a :side; def x -> Nope = 1; end",
        "2 + 2",
    ]);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(out[1].contains("unknown constant `Nope`"), "{out:?}");
    assert!(!out[2].contains("must implement"), "{out:?}");
}

#[test]
fn a_failed_input_is_rolled_back() {
    // docs/05 §7: what a failed input declared, checked or assigned does
    // not stay (a method whose body failed its check cannot be called).
    let (out, _) = values(&[
        "class Q; def m -> Int = \"s\"; end",
        "Q.new.m",
        "class Q; def m -> Int = 1; end",
        "Q.new.m",
        "x = 5; y: Int = \"s\"",
        "x",
        "class Gen",
        "  static def self.g(n: Symbol) -> Void",
        "    def_method(n) { 1 }",
        "    def_field(:k, Int, 3, reader: true)",
        "  end",
        "end",
        "class A < Gen; g :one; def bad -> Int = \"s\"; end",
        "class A < Gen; g :two; end",
        "A.new.two + A.new.k",
        "A.new.one",
        "K = 1",
        "class B; def q -> Nope = 1; end; J = 2",
        "K + 1",
    ]);
    assert!(
        out[0].contains("method `m` returns Int but its body has type String"),
        "{out:?}"
    );
    assert!(out[1].contains("unknown constant `Q`"), "{out:?}");
    assert_eq!(out[3], "=> 1", "{out:?}");
    assert!(out[4].contains("cannot assign String"), "{out:?}");
    assert!(
        out[5].contains("undefined local variable or method `x`"),
        "{out:?}"
    );
    assert!(out[12].contains("method `bad` returns Int"), "{out:?}");
    assert_eq!(out[14], "=> 4", "{out:?}");
    assert!(out[15].contains("undefined method `one` for A"), "{out:?}");
    assert!(out[17].contains("unknown constant `Nope`"), "{out:?}");
    assert_eq!(out[18], "=> 2", "{out:?}");
}

#[test]
fn the_kept_tables_follow_the_inputs() {
    // #717's kept tables in a session, every sync compared with the tables
    // built from nothing (`QUARZ_VERIFY_STATIC_TABLES`, set for the tests).
    // A statement runs only in the body of a class its input declares, so
    // each input's static phase starts on another class graph and builds
    // the tables again (`Kept::fits`); its rounds then keep them. Between:
    // an input of functions only, or of a constant (the graph key's
    // declared methods); a refused input, rolled back with the tables
    // (`Lowerer::forget` drops them: the next input's are built from
    // nothing); and an extension a later input declares (the graph key's
    // extensions), which a later class's statements then see.
    let (out, _) = values(&[
        "class Gen",
        "  static def self.g(n: Symbol) -> Void",
        "    def_method(n) { 1 }",
        "  end",
        "  static def self.f -> Void",
        "    def_field(:k, Int, 3, reader: true)",
        "  end",
        "end",
        "class A < Gen; g :one; end",
        "def twice(x: Int) -> Int = x * 2",
        "K2 = 7",
        "twice(A.new.one) + K2",
        "class B < A; f; g :two; end",
        "B.new.k + B.new.one + B.new.two",
        "class C < Gen; g :c; def bad -> Int = \"s\"; end",
        "class C < Gen; g :c2; end",
        "C.new.c2",
        "module Tw; def tw -> Int = 2; end",
        "extension A; include Tw; end",
        "class D < A; g :d; end",
        "D.new.tw + D.new.d + twice(B.new.k)",
    ]);
    assert_eq!(out[11], "=> 9", "{out:?}");
    assert_eq!(out[13], "=> 5", "{out:?}");
    assert!(out[14].contains("method `bad` returns Int"), "{out:?}");
    assert_eq!(out[16], "=> 1", "{out:?}");
    assert_eq!(out[20], "=> 9", "{out:?}");
}

#[test]
fn a_failed_inputs_objects_do_not_meet_the_next_ones_classes() {
    // An object a failed input's `static` statement made, left in a cycle,
    // is collected when the input is rolled back: the class that reuses
    // its class's id does not run its `deinitialize` on it.
    let (out, printed) = values(&[
        "class Gen; var @other: Gen? = nil; def link(o: Gen) -> Void; @other = o; end; static def self.mk -> Void; x = self.new; x.link(x); end; end",
        "class X < Gen; @s: String = \"held by X\"; mk; def bad -> Int = \"s\"; end",
        "class Y < Gen; @n: Int = 5; def deinitialize -> Void; puts \"Y #{@n}\"; end; end",
        "20000.times { g = Gen.new; g.link(g) }",
        "1",
    ]);
    assert!(out[1].contains("method `bad` returns Int"), "{out:?}");
    assert_eq!(out[4], "=> 1", "{out:?}");
    assert!(!printed.contains("held by X"), "{printed}");
}

#[test]
fn a_later_inputs_deinitialize_runs_before_an_earlier_methods_caller_handler() {
    // #1247: a small method of an earlier input, which may raise while
    // holding what its block makes, meets a later input's class with a
    // `deinitialize`. The REPL runs no QIR passes, so nothing is ever
    // copied into a caller: the object goes when the method raises,
    // before the caller's `rescue`, as for a call (docs/03 §4). Its
    // twin, the same call through `blk.call`, prints the same.
    let (out, printed) = values(&[
        "class Base; def initialize; end; end",
        "class Maker; def initialize; end; def hold(n: Int, &f: () -> Base) -> Int; b = yield; raise ArgumentError, \"x\" if n > 0; b.hash; end; def hold_call(n: Int, &f: () -> Base) -> Int; b = f.call; raise ArgumentError, \"x\" if n > 0; b.hash; end; end",
        "class Res < Base; def deinitialize -> Void; puts \"deinit\"; end; end",
        "begin; Maker.new.hold(1) { Res.new }; rescue ArgumentError; puts \"rescued\"; end; 1",
        "begin; Maker.new.hold_call(1) { Res.new }; rescue ArgumentError; puts \"rescued\"; end; 2",
    ]);
    assert_eq!(out, ["", "", "", "=> 1", "=> 2"], "{out:?}");
    assert_eq!(printed, "deinit\nrescued\ndeinit\nrescued\n", "{printed}");
}

#[test]
fn a_failed_require_can_be_retried() {
    let dir = std::env::temp_dir().join(format!("quarz-repl-retry-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let lib = dir.join("lib.qz");
    std::fs::write(&lib, "class L\n  def v -> Int = \"bad\"\nend\n").unwrap();
    let buffer = Arc::new(Mutex::new(Vec::new()));
    let mut repl = Repl::new(Box::new(Shared(buffer.clone()))).unwrap();
    let req = format!("require_relative \"{}\"", dir.join("lib").display());
    let first = match repl.feed_line(&req) {
        Outcome::Errors(e) => e.join(""),
        _ => String::new(),
    };
    assert!(
        first.contains("lib.qz:2:18: error: method `v` returns Int"),
        "{first}"
    );
    std::fs::write(&lib, "class L\n  def v -> Int = 7\nend\n").unwrap();
    assert!(matches!(repl.feed_line(&req), Outcome::Value(None)));
    let v = match repl.feed_line("L.new.v") {
        Outcome::Value(Some(v)) => v,
        _ => String::new(),
    };
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(v, "7");
}

#[test]
fn top_level_defs_of_required_files_are_one_set() {
    // docs/01 §1: the input's top-level `def`s and those of the files it
    // required are one set of overloads, in whichever order they come.
    let dir = std::env::temp_dir().join(format!("quarz-repl-defs-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("lib.qz"), "def helper(x: Int) -> Int = x * 10\n").unwrap();
    std::fs::write(dir.join("lib2.qz"), "def helper(x: Int) -> Int = x\n").unwrap();
    let req = |f: &str| format!("require_relative \"{}\"", dir.join(f).display());
    let (out, _) = values(&[
        &req("lib"),
        "def helper(x: Int) -> Int = x + 1",
        "def helper(s: String) -> String = s",
        "[helper(1), helper(\"a\")]",
        "def other(x: Int) -> Int = x",
        &req("lib2"),
        "other(4)",
    ]);
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(out[0], "");
    assert!(
        out[1].contains("`helper` is already defined with the same parameters in")
            && out[1].contains("lib.qz"),
        "{out:?}"
    );
    assert_eq!(out[2..5], ["", "=> [10, \"a\"]", ""], "{out:?}");
    assert!(
        out[5].contains("lib2.qz:1:1: error: `helper` is already defined"),
        "{out:?}"
    );
    assert_eq!(out[6], "=> 4");
}

#[test]
fn a_task_suspended_in_a_call_outlives_inputs() {
    // A task an earlier input started, suspended in a call, while later
    // inputs load their functions into the interpreter's tables.
    let (out, printed) = values(&[
        "t = Task.spawn { Task.sleep(1.ms); puts \"ran\"; 7 }",
        "i = 0",
        "while i < 200000; i += 1; end",
        "def later -> Int = 1",
        "t.await + later",
    ]);
    assert_eq!(out[4], "=> 8", "{out:?}");
    assert!(printed.contains("ran"), "{printed}");
}

#[test]
fn static_expressions_in_the_session() {
    // docs/14 §8: `static(...)` of an earlier input's `static def`.
    let (out, _) = values(&[
        "class K; static def self.v(n: Int) -> Int = n * 10; end",
        "static(K.v(4)) + 1",
        // (Of the same input too, #2275: an expression runs when its
        // input is checked.)
        "class J; static def self.w -> Int = 1; def x -> Int = static(J.w); end; J.new.x",
        "def tw(n: Int) -> Int = n * 2; static(tw(4)) + static([1].map { |i| tw(i) })[0]",
    ]);
    assert_eq!(out[1], "=> 41", "{out:?}");
    assert_eq!(out[2], "=> 1", "{out:?}");
    assert_eq!(out[3], "=> 10", "{out:?}");
    // A field default's value is baked, not computed on each `new`.
    let (out2, printed) = values(&[
        "class K2; static def self.v(n: Int) -> Int; puts \"ran\"; n * 10; end; end",
        "class H2; @f: Int = static(K2.v(3)); def f -> Int = @f; end",
        "H2.new.f + H2.new.f",
    ]);
    assert_eq!(out2[2], "=> 60", "{out2:?}");
    assert_eq!(printed.matches("ran").count(), 1, "printed: {printed:?}");
}

#[test]
fn state_persists_across_inputs() {
    let (out, printed) = values(&[
        "x = 1",
        "def double(n: Int) -> Int = n * 2",
        "double(x) + 40",
        "data P = (a: Int)",
        "p = P.new(3)",
        "p.a + x",
        "y = [",
        " 1,",
        " 2",
        "]",
        "y.sum",
        "puts \"side effect\"",
        "x = \"s\"",
        "xs = []",
        "xs = xs.push(1)",
        "xs",
    ]);
    assert_eq!(
        out,
        vec![
            "=> 1",
            "",
            "=> 42",
            "",
            "=> P(a: 3)",
            "=> 4",
            "...",
            "...",
            "...",
            "=> [1, 2]",
            "=> 3",
            "=> nil",
            "error: <repl>:1:5: error: cannot assign String to `x` of type Int",
            "=> []",
            "=> [1]",
            "=> [1]",
        ]
    );
    assert_eq!(printed, "side effect\n");
}

#[test]
fn tasks_outlive_inputs() {
    let (out, _) = values(&[
        "t = Task.spawn { Task.sleep(5.ms); 99 }",
        "t.await",
        "ch = Channel[Int].new(capacity: 1)",
        "ch.send(5)",
        "ch.receive",
        "raise \"boom\"",
        "1 + 1",
    ]);
    assert_eq!(out[1], "=> 99");
    assert_eq!(out[4], "=> 5");
    assert_eq!(out[5], "");
    assert_eq!(out[6], "=> 2");
}

#[test]
fn errors_and_exit() {
    let (out, _) = values(&[
        "undefined_thing",
        "class C\n",
        "end",
        "C.new.class.name",
        "exit(3)",
    ]);
    assert!(out[0].starts_with("error: <repl>:1:1: error: undefined local variable or method"));
    assert_eq!(out[1], "...");
    assert_eq!(out[2], "");
    assert_eq!(out[3], "=> \"C\"");
    assert_eq!(out[4], "exit 3");
}

/// #1981: a result's `inspect` runs in the input's task: it may be the
/// first to read a constant, sleep, or spawn a task, and the session goes
/// on.
#[test]
fn a_results_inspect_runs_in_a_task() {
    for (inspect, shown) in [
        ("\"T(#{NAMES.first})\"", "=> T(A)"),
        (
            "begin; Task.sleep(1.milliseconds); \"slept\"; end",
            "=> slept",
        ),
        ("Task.scope { |s| s.spawn { \"T\" }.await }", "=> T"),
    ] {
        let class = format!(
            "class T; NAMES = [\"a\", \"b\"].map(&:upcase); override def inspect -> String = {inspect}; end"
        );
        let (out, _) = values(&[&class, "t = T.new", "[t]", "t.is_a?(T)"]);
        let in_array = format!("=> [{}]", &shown[3..]);
        assert_eq!(out, ["", shown, &in_array, "=> true"], "{inspect}");
    }
}

/// An `inspect` that raises shows `?`; the input itself did not raise, so
/// its variables stay (#1599). One that exits ends the session, as an
/// `exit` in the input does.
#[test]
fn a_results_inspect_that_raises_or_exits() {
    let (out, printed) = values(&[
        "class T; override def inspect -> String; raise ArgumentError, \"no\"; end; end",
        "x = T.new",
        "x.is_a?(T)",
    ]);
    assert_eq!(out, ["", "=> ?", "=> true"], "{printed}");
    let (out, _) = values(&[
        "class T; override def inspect -> String; exit 3; end; end",
        "T.new",
    ]);
    assert_eq!(out, ["", "exit 3"]);
    // An `exit` of another task, delivered while the `inspect` waits.
    let (out, _) = values(&[
        "class T; override def inspect -> String; Task.spawn { exit 5 }; Channel[String].new.receive; end; end",
        "T.new",
    ]);
    assert_eq!(out, ["", "exit 5"]);
    // One nothing wakes is a deadlock, as in an input.
    let (out, _) = values(&[
        "class T; override def inspect -> String = Channel[String].new.receive; end",
        "T.new",
    ]);
    assert_eq!(out, ["", "exit 1"]);
}

/// A value nested too deeply to show raises in its `inspect` (#437), on
/// the task's stack, whose end is watched: it shows `?`, where the
/// prompt's own stack overflowed and the process aborted. (A million
/// levels: a hundred thousand fit the stack of an optimized build, a
/// release one or a development one at `opt-level = 1`, and are shown.)
#[test]
fn a_result_nested_too_deeply_shows_a_question_mark() {
    let (out, _) = values(&[
        "a: Array[Object] = []",
        "1000000.times { a = [a] }; nil",
        "a",
        "1 + 1",
    ]);
    assert_eq!(out, ["=> []", "=> nil", "=> ?", "=> 2"]);
}

/// The value shown is released after its input has ended: its
/// `deinitialize` runs in the next input's task, at the first point that
/// looks for one, as before #1981.
#[test]
fn a_shown_value_is_released_after_its_input() {
    let (out, printed) = values(&[
        "class R; def deinitialize -> Void; puts \"deinit\"; end; override def inspect -> String; puts \"inspecting\"; \"R\"; end; end",
        "R.new",
        "puts \"next\"",
    ]);
    assert_eq!(out, ["", "=> R", "=> nil"]);
    assert_eq!(printed, "inspecting\nnext\ndeinit\n");
}

/// #1982: `quarz repl` refuses an argument, a file name or an option,
/// and starts no session.
#[test]
fn the_repl_command_refuses_arguments() {
    for args in [&["lib.qz"][..], &["--foo"], &["lib.qz", "--foo"]] {
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
            .arg("repl")
            .args(args)
            .stdin(std::process::Stdio::null())
            .output()
            .expect("quarz");
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert_eq!(String::from_utf8_lossy(&out.stdout), "", "{args:?}");
        assert_eq!(
            String::from_utf8_lossy(&out.stderr),
            format!(
                "quarz: `quarz repl` takes no arguments, but was given `{}`\n",
                args[0]
            ),
        );
    }
}

#[test]
fn line_editor_continues_unfinished_inputs() {
    // What the line editor asks: does the entry go on on the next line?
    for text in [
        "def f",
        "def f(n: Int) -> Int\n  n",
        "[1,",
        "foo(",
        "\"abc",
        "1 +",
        "Task.scope do |s|",
    ] {
        assert!(needs_more(text, &[]), "{text:?} should go on");
    }
    for text in [
        "",
        "1 + 2",
        "def f = 1",
        "def f\nend",
        "[1,\n 2]",
        "1)",
        "end",
    ] {
        assert!(!needs_more(text, &[]), "{text:?} should not");
    }
    // Code goes on indented as wide as the prompt; a string as it is.
    assert_eq!(
        unfinished("class Foo\n         def bar", &[]),
        Unfinished::Code
    );
    assert_eq!(unfinished("x = \"one", &[]), Unfinished::String);
    // Inside an interpolation it is code again.
    assert_eq!(unfinished("def f\n  \"a #{1", &[]), Unfinished::Code);
    assert_eq!(unfinished("def f\n  \"a #{1} b", &[]), Unfinished::String);
}

#[test]
fn completion_offers_what_the_session_knows() {
    let buffer = Arc::new(Mutex::new(Vec::new()));
    let mut repl = Repl::new(Box::new(Shared(buffer.clone()))).unwrap();
    for line in [
        "class Point\n  @x: Int\n  def initialize(@x: Int); end\n  def x_value -> Int = @x\n  def self.origin -> Point = Point.new(0)\nend",
        "name = \"quarz\"",
        "pt = Point.new(1)",
        "maybe: String? = nil",
        "def greet(who: String) -> String = \"hi #{who}\"",
    ] {
        let _ = repl.feed_line(line);
    }
    let c = repl.completions();
    let has = |line: &str, start: usize, want: &[&str]| {
        let (s, names) = c.complete(line, line.len());
        assert_eq!(s, start, "where {line:?} completes");
        for w in want {
            assert!(
                names.iter().any(|n| n == w),
                "{line:?}: {w} not in {names:?}"
            );
        }
    };
    // Locals, top-level methods, keywords and constants.
    has("na", 0, &["name"]);
    has("gre", 0, &["greet"]);
    has("wh", 0, &["when", "while"]);
    has("Poi", 0, &["Point"]);
    // A modifier after the visibility (#552).
    has("private ov", 8, &["override"]);
    // Methods of a local's type (declared, `String?` here), of a class,
    // of literals.
    has("name.up", 5, &["upcase"]);
    has("x = name.st", 9, &["strip", "start_with?"]);
    has("pt.x_", 3, &["x_value"]);
    has("maybe.emp", 6, &["empty?"]);
    has("Point.or", 6, &["origin"]);
    has("Point.ne", 6, &["new"]);
    has("\"a\".len", 4, &["length"]);
    has("[1].fir", 4, &["first"]);
    has("3.ti", 2, &["times"]);
    has(":ab.to_", 4, &["to_s"]);
    // Constants inside a class or module.
    has("Task::", 6, &["Cancelled", "Timeout"]);
    has("Result::O", 8, &["Ok"]);
    // Only names that complete the word; operators are not offered.
    let (_, names) = c.complete("pt.", 3);
    assert!(
        names
            .iter()
            .all(|n| !n.starts_with(|ch: char| !ch.is_alphabetic() && ch != '_')),
        "{names:?}"
    );
    assert!(
        c.complete("name", 4).1.is_empty(),
        "a complete word has nothing to add"
    );
}

#[test]
fn highlighting_colors_tokens() {
    use quarz_cli::highlight::highlight;
    let h = highlight("def f = \"n=#{x + 1}\" # note");
    assert!(h.starts_with("\x1b[35mdef\x1b[0m"), "{h:?}");
    assert!(
        h.contains("\x1b[32m\"n=#{\x1b[0mx + \x1b[36m1\x1b[0m\x1b[32m}\"\x1b[0m"),
        "{h:?}"
    );
    assert!(h.ends_with("\x1b[90m# note\x1b[0m"), "{h:?}");
    let h = highlight("Foo.new(:sym, nil, @iv)");
    for part in [
        "\x1b[1;34mFoo",
        "\x1b[33m:sym",
        "\x1b[1;36mnil",
        "\x1b[34m@iv",
    ] {
        assert!(h.contains(part), "{part:?} in {h:?}");
    }
    // In a type parameter list, `T<:Shape` is `<:` and a constant; out
    // of one, `a <:b` is `<` and a symbol.
    let h = highlight("def f[T<:Shape, U>:T](x: T) -> T = x");
    assert!(h.contains("<:\x1b[1;34mShape\x1b[0m"), "{h:?}");
    assert!(h.contains(">:\x1b[1;34mT\x1b[0m"), "{h:?}");
    let h = highlight("a <:b");
    assert!(h.contains("\x1b[33m:b"), "{h:?}");
    // An unfinished input is highlighted as far as it goes; the text is
    // kept as it is.
    let h = highlight("\"open #{");
    assert!(h.contains("\x1b[32m"), "{h:?}");
    let plain: String = {
        let mut out = String::new();
        let mut esc = false;
        for ch in highlight("x = [1, \"é\", :a] # ü").chars() {
            match (esc, ch) {
                (false, '\x1b') => esc = true,
                (true, 'm') => esc = false,
                (true, _) => {}
                (false, c) => out.push(c),
            }
        }
        out
    };
    assert_eq!(plain, "x = [1, \"é\", :a] # ü");
}

#[test]
fn prelude_methods_first_used_in_a_later_input() {
    // The prelude is lowered as far as the inputs so far reach: what a
    // later input first calls (directly, by `&:name`, or through another
    // prelude method) is lowered then.
    let (out, _) = values(&[
        "x = 1",
        "[1, 1, 2].tally",
        "[1, 2, 3, 4].partition { |n| n.even? }",
        "[1, 2, 4, 5].chunk_while { |a, b| b == a + 1 }",
        "[:x, :y].map(&:to_s).group_by(&:size)",
    ]);
    assert_eq!(
        out,
        [
            "=> 1",
            "=> {1 => 2, 2 => 1}",
            "=> [[2, 4], [1, 3]]",
            "=> [[1, 2], [4, 5]]",
            "=> {1 => [\"x\", \"y\"]}",
        ]
    );
}

#[test]
fn standard_library_without_require() {
    let (out, _) = values(&[
        "JSON.generate([1, 2])",
        "require \"json\"",
        "JSON.parse(\"[3]\")[0].as_i",
    ]);
    assert_eq!(out, vec!["=> \"[1,2]\"", "", "=> 3"]);
}

/// A library required by a later input: its methods that only natives
/// call by name (`to_s` from `puts`) are lowered too.
#[test]
fn a_library_required_later_is_lowered() {
    let (_, printed) = values(&["x = 1", "require \"json\"", "puts JSON.parse(\"[1]\")"]);
    assert_eq!(printed, "[1]\n");
}

/// Ending the session runs the `at_exit` blocks, as a program's end does:
/// at Ctrl-D (`finish(0)`) or after an `exit`, whose status they may change.
#[test]
fn ending_the_session_runs_at_exit_blocks() {
    let buffer = Arc::new(Mutex::new(Vec::new()));
    let mut repl = Repl::new(Box::new(Shared(buffer.clone()))).unwrap();
    let _ = repl.feed_line("at_exit { puts \"bye\" }");
    let _ = repl.feed_line("puts \"working\"");
    assert_eq!(repl.finish(0), 0);
    let printed = String::from_utf8_lossy(&buffer.lock().unwrap()).into_owned();
    assert_eq!(printed, "working\nbye\n");

    let buffer = Arc::new(Mutex::new(Vec::new()));
    let mut repl = Repl::new(Box::new(Shared(buffer.clone()))).unwrap();
    let _ = repl.feed_line("at_exit { puts \"bye\"; exit 5 }");
    let code = match repl.feed_line("exit 3") {
        Outcome::Exit(code) => code,
        _ => panic!("no exit"),
    };
    assert_eq!(repl.finish(code), 5);
    let printed = String::from_utf8_lossy(&buffer.lock().unwrap()).into_owned();
    assert_eq!(printed, "bye\n");
}

#[test]
fn expansive_inheritance_closed_by_a_later_input() {
    // An extension in a later input closes an earlier class's expansive
    // cycle: refused at the extension (it hung).
    let (out, _) = values(&[
        "module N[in Z]; end",
        "class D[Y]; end",
        "module C[X]\n  include N[N[D[D[X]]] | N[D[X]]]\nend",
        "extension D[Y]\n  include C[Y]\nend",
    ]);
    assert!(out[3].contains("expansive inheritance"), "{out:?}");
}

/// The session's top-level object is the same in every input; a
/// top-level `def`, a function, has no `self` (docs/01 §2).
#[test]
fn the_sessions_top_level_object_is_one() {
    let (out, _) = values(&[
        "x = self",
        "x.equal?(self)",
        "[1].map { |_| self }[0].equal?(x)",
        "self.class.name",
        "def me -> Object = self",
    ]);
    assert_eq!(out[1..4], ["=> true", "=> true", "=> \"main\""], "{out:?}");
    assert!(out[4].contains("a function has no `self`"), "{out:?}");
}

/// A rolled-back input's top-level object does not outlive it: a file
/// that later reuses its index (and a class its main class's id) gets a
/// new one, at compile time too.
#[test]
fn a_rolled_back_inputs_toplevel_object_is_not_reused() {
    let dir = std::env::temp_dir().join(format!("quarz-repl-unit-self-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let file = |name: &str, text: &str| std::fs::write(dir.join(name), text).unwrap();
    file(
        "alib.qz",
        "K = \"#{self.class}\"\nclass X\n  static def self.v -> Void\n    K\n  end\nend\n",
    );
    file(
        "a.qz",
        "require_relative \"alib\"\nclass W < X\n  v\nend\noops_undefined_name\n",
    );
    file("blib.qz", "def who(s: String) -> String\n  puts \"who: #{s}\"\n  \"x\"\nend\nM = self.to_s\nclass Y\n  static def self.v -> Void\n    who(M)\n  end\nend\n");
    file("b.qz", "require_relative \"blib\"\nclass Z < Y\n  v\nend\n");
    let a = format!("require_relative \"{}\"", dir.join("a").display());
    let b = format!("require_relative \"{}\"", dir.join("b").display());
    let (out, printed) = values(&[
        &a,
        "class Foo\n  @s: String\n  def initialize(@s: String); end\n  def to_s -> String = @s.upcase\nend",
        &b,
    ]);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(out[0].starts_with("error:"), "{out:?}");
    assert_eq!(out[2], "", "{out:?}");
    assert_eq!(printed, "who: main\n");
}

/// Keyword parameters in procedure types (docs/02 §1) across inputs: a
/// lambda, a method yielding keywords and a block given in a later input.
/// #704: a `data` local's field read on one input is not that local's
/// last read when a later input reads the local again: the field is not
/// taken, and the later input sees the value as it was.
#[test]
fn a_data_fields_read_is_not_last_across_inputs() {
    let (out, _) = values(&[
        "data D = (xs: Array[Int])",
        "d = D.new([1, 2])",
        "ys = d.xs.push(3)",
        "d.xs",
        "ys",
    ]);
    assert_eq!(out[3], "=> [1, 2]", "{out:?}");
    assert_eq!(out[4], "=> [1, 2, 3]", "{out:?}");
}

#[test]
fn keyword_procedures_across_inputs() {
    let (out, _) = values(&[
        "f = ->(x: Int, *, k: Int = 2) { x * k }",
        "f.call(3)",
        "f.call(3, k: 5)",
        "def run(&: (Int, *, k: Int) -> Int) -> Int = yield(4, k: 10)",
        "run { |x, *, k| x + k }",
        "run { |x| x }",
        "g: (Int, *, k: Int) -> Int = f",
        "g.call(1, k: 7)",
    ]);
    assert_eq!(out[1], "=> 6");
    assert_eq!(out[2], "=> 15");
    assert_eq!(out[4], "=> 14");
    assert!(
        out[5].contains("passes the block the keyword `k`"),
        "{out:?}"
    );
    assert_eq!(out[7], "=> 7");
}

#[test]
fn generated_initializes_in_the_session() {
    // docs/14 §5: an input's `def_initialize` runs when it is entered; a
    // later input's `new` sees the overloads.
    let (out, printed) = values(&[
        "class Base",
        "  @n: Int",
        "  def initialize(@n: Int); end",
        "  def n -> Int = @n",
        "  static def self.ctor -> Void",
        "    def_initialize(:s) { |s: String| @n = s.size }",
        "  end",
        "end",
        "class C < Base",
        "  ctor",
        "end",
        "C.new(\"abc\").n",
        "C.new(1)",
    ]);
    let mut expected = vec!["..."; 7];
    expected.extend(["", "...", "...", "", "=> 3"]);
    assert_eq!(&out[..12], &expected[..]);
    assert!(
        out[12]
            .contains("argument `s` of initialize(s: String) -> Void expects String but found Int"),
        "{out:?}"
    );
    assert_eq!(printed, "");
}

#[test]
fn a_failed_inputs_generated_news_are_rolled_back() {
    // A failed input's generated `Self.new` is forgotten with it: a later
    // input's `def_initialize` does not check its class against it.
    let (out, _) = values(&[
        "class Base",
        "  @n: Int",
        "  def initialize(@n: Int); end",
        "  def n -> Int = @n",
        "  static def self.dupper -> Void",
        "    def_method(:dup2) do -> Self",
        "      Self.new(n + 1)",
        "    end",
        "  end",
        "  static def self.ctor -> Void",
        "    def_initialize(:s) { |s: String| @n = s.size }",
        "  end",
        "end",
        "class S < Base",
        "  def a -> Int = 1",
        "  def b -> Int = 2",
        "  dupper",
        "end; undefined_thing_xyz",
        "class T < Base",
        "  ctor",
        "end",
        "T.new(\"ab\").n",
    ]);
    assert!(out[17].starts_with("error: "), "{out:?}");
    assert_eq!(&out[18..], &["...", "...", "", "=> 2"], "{out:?}");
}

#[test]
fn quoted_sites_differ_across_inputs() {
    // docs/14 §6: each input's sites are numbered after the previous
    // inputs', so no two sites of a session share a number.
    let (out, _) = values(&[
        "def site(&q: Quoted[shareable (Int) -> Bool]) -> Int = q.site",
        "a = site { |x| x > 0 }",
        "b = site { |x| x > 0 }",
        "def again -> Int = site { |x| x > 1 }",
        "[a == b, a == again, again == again, [a, b].include?(site { |x| x > 2 })]",
    ]);
    assert_eq!(
        out.last().unwrap(),
        "=> [false, false, true, false]",
        "{out:?}"
    );
}

#[test]
fn a_signature_meets_the_bounds_as_in_a_program() {
    // What an input declares is checked as a program's declarations are
    // (#1514, #1502): its written types against the classes' bounds.
    let (out, _) = values(&[
        "class Span[T <: Comparable[T]]; def initialize; end; end",
        "class NC; end",
        "def f(k: Type[Span[NC]]) -> Int = 0",
        "def g[U](x: Span[U]?) -> Int = 0",
        "def h[U <: Comparable[U]](x: Span[U]?) -> Int = 1",
        "h[Int](nil)",
    ]);
    assert!(
        out[2].contains("type argument NC for `T` of `Span` must be Comparable[NC]"),
        "{out:?}"
    );
    assert!(
        out[3].contains("type argument U for `T` of `Span` must be Comparable[U]"),
        "{out:?}"
    );
    assert_eq!(out[5], "=> 1", "{out:?}");
}

#[test]
fn an_inherited_new_checks_the_subclass_initialize() {
    // A class method calling `new`, or an instance method calling
    // `Self.new`, inherited by a subclass whose `initialize` does not take
    // its arguments: refused in the REPL as in a program (the input is
    // discarded); a subclass keeping them is accepted.
    let (out, _) = values(&[
        "class A; @x: Int; def initialize(@x: Int); end; def self.build -> A = new(1); def copy -> Self = Self.new(@x); def x -> Int = @x; end",
        "class B < A; def initialize(s: String); super(s.size); end; end",
        "class C < A; @y: Int = 0; def initialize(x: Int, y: Int = 2); @y = y; super(x); end; end",
        "C.build.x + C.new(3).copy.x",
        "B",
    ]);
    assert!(
        out[1].contains("does not take the arguments of `new` in `A.build`, which `B` inherits"),
        "{out:?}"
    );
    assert_eq!(out[2], "", "{out:?}");
    assert_eq!(out[3], "=> 4", "{out:?}");
    assert!(out[4].starts_with("error:"), "{out:?}");
    // `Self.new` alone.
    let (out, _) = values(&[
        "class P; @x: Int; def initialize(@x: Int); end; def copy -> Self = Self.new(@x); end",
        "class Q < P; def initialize(s: String); super(s.size); end; end",
    ]);
    assert!(
        out[1]
            .contains("does not take the arguments of `Self.new` in `P#copy`, which `Q` inherits"),
        "{out:?}"
    );
}

#[test]
fn class_end_hooks_run_when_the_class_is_entered() {
    // docs/14 §5: the hooks of an input's class run when the input is
    // entered, after its statements.
    let dir = std::env::temp_dir().join(format!("quarz-repl-hooks-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("lib.qz"),
        "class Endpoint\n  static def self.plug(n: Symbol) -> Void\n    statement_values[Symbol](:plugs).add(n)\n    at_class_end(:plugs) do |cls|\n      ns = cls.statement_values[Symbol](:plugs).values\n      cls.def_class_method(:plugs) { ns }\n    end\n  end\nend\n",
    )
    .unwrap();
    let lib = dir.join("lib").display().to_string();
    let (out, _) = values(&[
        &format!("require_relative \"{lib}\""),
        "class Api < Endpoint",
        "  plug :auth",
        "  plug :log",
        "end",
        "Api.plugs",
    ]);
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(out, vec!["", "...", "...", "...", "", "=> [:auth, :log]"]);
}

#[test]
fn a_name_reached_before_finds_a_library_method_required_with_a_statement() {
    // `&:as_s` reached the name in an earlier input; a later one requires
    // `json` together with a file whose `static` statement runs. The
    // statement's rounds do not lower `JSON::Value#as_s` (it does not
    // reach it), and the input's own lowering still does: it reaches the
    // methods new since its previous one whose name was reached (#387).
    let dir = std::env::temp_dir().join(format!("quarz-repl-names-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("libdef.qz"),
        "class Mk\n  static def self.mark -> Void\n    def_class_method(:marked) { 1 }\n  end\nend\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("lib.qz"),
        "require \"json\"\nrequire_relative \"libdef\"\nclass D < Mk\n  mark\nend\n",
    )
    .unwrap();
    let lib = dir.join("lib").display().to_string();
    let (out, _) = values(&[
        "class P1",
        "  def as_s -> String = \"p1\"",
        "end",
        "class P2",
        "  def as_s -> String = \"p2\"",
        "end",
        "a: Array[P1 | P2] = [P1.new, P2.new]",
        "a.map(&:as_s)",
        &format!("require_relative \"{lib}\""),
        "D.marked",
        "v: Array[P1 | JSON::Value] = [P1.new, JSON.parse(\"\\\"x\\\"\")]",
        "v.map(&:as_s)",
    ]);
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(
        out.last().map(String::as_str),
        Some("=> [\"p1\", \"x\"]"),
        "{out:?}"
    );
}

#[test]
fn a_failed_input_with_static_rounds_leaves_nothing_for_the_next() {
    // The failed input's rounds lowered `K`'s field default (calling
    // methods of `K`) without reaching it; the input's methods are
    // forgotten, and the next input's lowering must not follow that
    // function's references to them (#390's review).
    let dir = std::env::temp_dir().join(format!("quarz-repl-unwalked-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("libdef.qz"),
        "class G\n  static def self.gen -> Void\n    def_class_method(:v) { 1 }\n  end\nend\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("lib.qz"),
        "require_relative \"libdef\"\nclass K\n  @x: Int = K.helper1 + K.helper2 + K.helper3\n  def self.helper1 -> Int = 1\n  def self.helper2 -> Int = 1\n  def self.helper3 -> Int = 1\nend\nclass H < G\n  gen\nend\nclass Bad\n  def f -> Int = \"s\"\nend\n",
    )
    .unwrap();
    let lib = dir.join("lib").display().to_string();
    let (out, _) = values(&[&format!("require_relative \"{lib}\""), "1 + 1"]);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(out[0].starts_with("error: "), "{out:?}");
    assert_eq!(out[1], "=> 2", "{out:?}");
}

#[test]
fn a_failed_input_keeps_what_an_earlier_declarations_only_input_lowered() {
    // An input of declarations only runs its static rounds but has no
    // final lowering; the field default its round lowered without
    // reaching waits for the next one, which a failed input in between
    // must not drop: `Array#tally` is still lowered (#390's review).
    let dir = std::env::temp_dir().join(format!("quarz-repl-unwalked2-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("libdef.qz"),
        "class G\n  static def self.gen -> Void\n    def_class_method(:v) { 1 }\n  end\nend\n",
    )
    .unwrap();
    let lib = dir.join("libdef").display().to_string();
    let (out, _) = values(&[
        &format!("require_relative \"{lib}\""),
        "class K; @x: Int = [1, 2, 2].tally.size; def x -> Int = @x; end; class H < G; gen; end",
        "class Bad; def f -> Int = \"s\"; end",
        "K.new.x",
    ]);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(out[2].starts_with("error: "), "{out:?}");
    assert_eq!(out[3], "=> 2", "{out:?}");
}

#[test]
fn an_earlier_class_without_its_own_make_is_refused_before_the_extension() {
    // #514's review, with `R` given no `make` of its own: `R` inherits
    // `P.make`, whose `new` its `initialize` does not take, so its own
    // input is refused, as in a program, before `extension Q; include M`
    // makes `P.make` the witness of `M.make` (with its own `make`, see
    // the next test).
    let (out, _) = values(&[
        "class P; def initialize; end; def self.make -> Self = new; end",
        "class Q < P; end",
        "class R < Q; @x: Int; def initialize(@x: Int); end; def x -> Int = @x; end",
        "module M; abstract def self.make -> Self; end",
        "extension Q; include M; end",
    ]);
    assert!(
        out[2].contains(
            "`R#initialize` does not take the arguments of `new` in `P.make`, which `R` inherits"
        ),
        "{out:?}"
    );
    assert_eq!(out[4], "", "{out:?}");
}

#[test]
fn a_later_extensions_witness_gives_way_to_an_earlier_subclasss_own_make() {
    // #681's (c) (the user's decision, 2026-11-15): `R`, declared in an
    // earlier input, has its own `make`, which takes the place of the
    // witness `P.make` (recorded for `Q` by a later input's extension) for
    // `R`: its `new(1)` fits, and `P.make`'s `new` is not reached with `R`
    // for `self`. Accepted, as in a program; through `Type[M]`, `Q` runs
    // the witness and `R` its own.
    let (out, _) = values(&[
        "class P; def initialize; end; def self.make -> Self = new; end",
        "class Q < P; end",
        "class R < Q; @x: Int; def initialize(@x: Int); end; override def self.make -> Self = new(1); def x -> Int = @x; end",
        "module M; abstract def self.make -> Self; end",
        "extension Q; include M; end",
        "def f(t: Type[M]) -> String = t.make.class.name",
        "f(Q) + \",\" + f(R) + \",\" + R.make.x.to_s",
    ]);
    assert_eq!(out[4], "", "{out:?}");
    assert_eq!(out[6], "=> \"Q,R,1\"", "{out:?}");
}

#[test]
fn an_earlier_inputs_class_method_implements_a_later_includers_requirement() {
    // #749: a superclass's class method declared in an earlier input than
    // the class including the module implements its abstract class method
    // when the override table pairs them; one of another parameter type
    // does not, and the includer's input is refused with "must implement",
    // as in a program.
    let (out, _) = values(&[
        "class B; def self.make(x: Int) -> String = \"b\"; end",
        "class P; def self.make(x: String) -> String = \"p\"; end",
        "module M; abstract def self.make(x: Int) -> String; end",
        "class C1 < B; include M; end",
        "class C2 < P; include M; end",
        "def f(t: Type[M]) -> String = t.make(1)",
        "f(C1)",
    ]);
    assert_eq!(out[3], "", "{out:?}");
    assert!(
        out[4].contains("`C2` must implement `self.make` (abstract in the included module `M`)"),
        "{out:?}"
    );
    assert!(!out[4].contains("internal error"), "{out:?}");
    assert_eq!(out[6], "=> \"b\"", "{out:?}");
}

#[test]
fn an_inputs_near_miss_in_a_conforming_extension_leaves_the_next_input_working() {
    // #751: an input whose extension has a near miss of an abstract method
    // is refused with the one "nothing here implements" error naming it;
    // a later input that implements it is accepted and runs.
    let (out, _) = values(&[
        "module M; abstract def greet(x: Int) -> String; end",
        "class C1; def initialize; end; end",
        "extension C1; include M; def greet(x: String) -> String = \"s\"; end",
        "class C2; def initialize; end; end",
        "extension C2; include M; def greet(x: Int) -> String = \"c2\"; end",
        "def f(m: M) -> String = m.greet(1)",
        "f(C2.new)",
    ]);
    assert!(
        out[2].contains("nothing here implements `greet` (`greet(x: String) -> String` here does not take the place of `M#greet(x: Int) -> String`: another overload)"),
        "{out:?}"
    );
    assert_eq!(
        out[2].matches("nothing here implements").count(),
        1,
        "{out:?}"
    );
    assert!(!out[2].contains("which it overrides"), "{out:?}");
    assert_eq!(out[4], "", "{out:?}");
    assert_eq!(out[6], "=> \"c2\"", "{out:?}");
}

#[test]
fn a_later_inputs_class_under_a_re_abstraction_is_refused() {
    // #687's option 1: an abstract class declared in one input hides its
    // superclass's `m`; a concrete subclass in a later input must
    // implement it, as in a program; one that does is accepted.
    let (out, _) = values(&[
        "class Base; def initialize; end; def m -> Int = 1; end",
        "abstract class A < Base; abstract override def m -> Int; end",
        "class C < A; def initialize; super; end; end",
        "class D < A; def initialize; super; end; override def m -> Int = 4; end",
        "D.new.m",
    ]);
    assert!(
        out[2].contains("`C` must implement `m` (abstract in `A`): `Base#m`, a superclass's"),
        "{out:?}"
    );
    assert_eq!(out[3], "", "{out:?}");
    assert_eq!(out[4], "=> 4", "{out:?}");
}

#[test]
fn an_inputs_extension_leaves_an_earlier_classs_own_conformance() {
    // #536 step 3's S2 (#662): the rows read the witness record, made
    // again for each input's world: `K` includes `M` itself in one input,
    // a later input's scoped extension of `K` includes `N` (bringing `M`)
    // with its own `m`; through `M`, `K`'s own `m` runs.
    let (out, _) = values(&[
        "module M; abstract def m -> String; end",
        "module N; include M; abstract def n -> String; end",
        "class K; include M; def initialize; end; def m -> String = \"own\"; end",
        "module X; extension K; include N; def m -> String = \"ext-m\"; def n -> String = \"ext-n\"; end; def self.as_n(k: K) -> N = k; end",
        "def via_m(x: M) -> String = x.m",
        "via_m(K.new) + \",\" + X.as_n(K.new).n",
    ]);
    assert!(out[5].contains("own,ext-n"), "{out:?}");
}

#[test]
fn a_failed_inputs_witness_record_is_not_kept() {
    // #684's review: the lowerer keeps the witness record between
    // compile-time rounds while the world's sizes stay the same; an input
    // that fails after a static round set it is rolled back, and a later
    // input reaching the same sizes with other declarations must not read
    // it (`Lowerer::forget` drops it).
    let (out, _) = values(&[
        "module M; abstract def m -> String; def mm -> String = m + \"!\"; end",
        "class Gen; static def self.make(n: Symbol, v: Int) -> Void; p n; def_method(n) { v }; end; static def self.show(x: M) -> Void; puts x.mm; end; end",
        "class K; def initialize; end; def m -> String = \"k\"; end; class Z < Gen; make :a, 1; make :a, 2; end",
        "class K; include M; def initialize; end; def m -> String = \"k2\"; def x -> Int = 1; end; class Z < Gen; show K.new; end",
        "1 + 1",
    ]);
    // (The third input fails on its second `def_method`; the fourth is
    // accepted, its static statement printing `k2!` at compile time.)
    assert!(out[2].contains("already has a method `a`"), "{out:?}");
    assert!(!out[3].contains("error"), "{out:?}");
    assert_eq!(out[4], "=> 2", "{out:?}");
}

#[test]
fn a_declarations_only_input_checks_new_through_an_extension() {
    // #514's review: an input of declarations alone activates no
    // extension, yet `S` conforms to `N` through `G`'s extension wherever
    // a `Type[N]` goes: `N.make`'s `new` is checked against `S`.
    let (out, _) = values(&[
        "module N; def self.make -> Self = new; end",
        "class G; def initialize; end; end",
        "class S < G; @x: Int; def initialize(@x: Int); end; def x -> Int = @x; end",
        "extension G; include N; end",
    ]);
    assert!(
        out[3].contains("`S#initialize` does not take the arguments of `new` in `N.make`"),
        "{out:?}"
    );
}

#[test]
fn a_later_input_that_breaks_an_accepted_runtime_test_is_refused() {
    // #515 (A): an earlier input's `is_a?` against a module is accepted;
    // a later input's extension with bounds bringing that module would
    // make it unanswerable at run time, so that input is refused (and
    // discarded: the next one may use the earlier test).
    let (out, _) = values(&[
        "module Marker; def m -> Int = 1; end",
        "def marked(x: Object) -> Bool = x.is_a?(Marker)",
        "class Box[T]; def initialize; end; end",
        "extension Box[T <: Int]; include Marker; end",
        "marked(1)",
    ]);
    assert!(
        out[3].starts_with("error: ")
            && out[3].contains("makes a run-time test of the function `marked` unanswerable"),
        "{out:?}"
    );
    assert_eq!(out[4], "=> false", "{out:?}");
}

#[test]
fn a_later_unconditional_extension_that_breaks_a_test_is_refused() {
    // #515 (A), from the review: an unconditional extension including a
    // module an extension with bounds makes conform would make the earlier
    // test `x: Bx[Int]` answer wrongly. Since rule B the module's extension
    // with bounds (`extension Seq[T <: Int]; include Num`) is refused at
    // its input, so the later one cannot break the test.
    let (out, _) = values(&[
        "module Num; def n -> Int = 1; end",
        "module Seq[T]; end",
        "extension Seq[T <: Int]; include Num; end",
    ]);
    assert!(
        out[2].starts_with("error: ")
            && out[2].contains("an extension of the module `Seq` cannot include"),
        "{out:?}"
    );
}

#[test]
fn a_later_extension_that_would_change_a_layout_is_refused() {
    // #809 (E1): `D` is held in place in `E`, which an earlier input
    // lowered and made a value of. A later unconditional extension whose
    // include gives `D` an `==` would hold `D` by reference: refused at
    // its input, which leaves no trace. `D` still compares by its fields,
    // `E` reads and writes as before, and the value made before is intact.
    // A file required at the prompt is refused the same way, and again
    // when required once more.
    let dir = std::env::temp_dir().join(format!("quarz-repl-809-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let ext = dir.join("ext.qz");
    std::fs::write(&ext, "extension D\n  include Loose\nend\n").unwrap();
    let require = format!("require_relative \"{}\"", ext.with_extension("").display());
    let (out, _) = values(&[
        "data D = (x: Int)",
        "data E = (d: D, n: Int)",
        "def mk(a: Int) -> E = E.new(D.new(a), 3)",
        "old = mk(1)",
        "module Loose; override def ==(other: Object) -> Bool = true; override def hash -> Int = 0; end",
        "extension D; include Loose; end",
        &require,
        &require,
        "D.new(1) == D.new(2)",
        "Set[D.new(1), D.new(2)].size",
        "old.d.x",
        "old == mk(2)",
        "mk(5).d.x",
    ]);
    let refusal = "error: `include Loose` in `extension D` would make `D` compared and hashed by `Loose#==`, but `D` is already stored in place in the field `@d` of `E`: declare the extension in the program's files, so that it is seen before `E` is laid out";
    assert!(out[5].contains(refusal), "{out:?}");
    assert!(out[6].contains(refusal), "{out:?}");
    // Rolled back with its input: required again, refused again (its top
    // level never ran, and it is not taken as loaded).
    assert!(out[7].contains(refusal), "{out:?}");
    assert_eq!(
        &out[8..],
        ["=> false", "=> 2", "=> 1", "=> false", "=> 5"],
        "{out:?}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_later_extension_names_the_field_whose_type_it_changes() {
    // #809 (E1): the refusal names the field holding the type the
    // extension's include gives an `==`, not a holder further out that
    // changes with it (`H` holds `E`, declared before it, which holds
    // `D`); an enum variant's field; a field a superclass declares, named
    // at its class.
    let refusal = |field: &str, holder: &str| {
        format!("error: `include Loose` in `extension D` would make `D` compared and hashed by `Loose#==`, but `D` is already stored in place in the field `@{field}` of `{holder}`: declare the extension in the program's files, so that it is seen before `{holder}` is laid out")
    };
    let loose = "module Loose; override def ==(other: Object) -> Bool = true; override def hash -> Int = 0; end";
    let extend = "extension D; include Loose; end";
    let (out, _) = values(&[
        "class H; @e: E; def initialize(@e: E); end; end; data E = (d: D, n: Int); data D = (x: Int)",
        "h = H.new(E.new(D.new(1), 2))",
        loose,
        extend,
    ]);
    assert!(out[3].contains(&refusal("d", "E")), "{out:?}");
    let (out, _) = values(&[
        "data D = (x: Int)",
        "enum Shape; variant Dot(p: D); end",
        "s = Shape::Dot.new(D.new(1))",
        loose,
        extend,
    ]);
    assert!(out[4].contains(&refusal("p", "Shape::Dot")), "{out:?}");
    let (out, _) = values(&[
        "data D = (x: Int)",
        "class Base; @d: D; def initialize(@d: D); end; end",
        "class Sub < Base; end",
        "s = Sub.new(D.new(1))",
        loose,
        extend,
    ]);
    assert!(out[5].contains(&refusal("d", "Base")), "{out:?}");
}

#[test]
fn a_file_required_at_the_prompt_is_declared_after_its_requires() {
    // #809 (E1), a limit of the REPL the maintainer accepted: `app.qz`
    // requires `lib.qz`, which holds `D` in place in `E` and makes one at
    // its top level, and then extends `D` with `Loose`. As one program it
    // is accepted (`quarz run`); required at the prompt, `lib.qz` is
    // declared and run first, so `app.qz`'s extension is refused, and the
    // input is rolled back with what it declared.
    let dir = std::env::temp_dir().join(format!("quarz-repl-809r-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("lib.qz"),
        "module Loose\n  override def ==(other: Object) -> Bool = true\n  override def hash -> Int = 0\nend\ndata D = (x: Int)\ndata E = (d: D, n: Int)\nTOP = E.new(D.new(1), 3)\n",
    )
    .unwrap();
    let app = dir.join("app.qz");
    std::fs::write(
        &app,
        "require_relative \"lib\"\nextension D\n  include Loose\nend\nputs TOP == E.new(D.new(2), 3)\n",
    )
    .unwrap();
    let run = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .args(["run", app.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), "true\n");
    let require = format!("require_relative \"{}\"", dir.join("app").display());
    let (out, _) = values(&[&require, "TOP.d.x"]);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        out[0].contains("app.qz:2:1: error: `include Loose` in `extension D` would make `D` compared and hashed by `Loose#==`"),
        "{out:?}"
    );
    assert!(out[1].contains("unknown constant `TOP`"), "{out:?}");
}

/// #814 in the session: an input whose class a statement of its own
/// generates into, and which then fails, gives the class's warning once
/// among its errors (`Session::feed`'s `dedup_diagnostics`).
#[test]
fn an_input_s_warnings_are_given_once_with_its_errors() {
    let mut repl = Repl::new(Box::new(Shared(Arc::new(Mutex::new(Vec::new()))))).unwrap();
    let gen = "module GenFoo; static def self.gen_foo -> Void; def_method(:foo) { 1 }; end; end";
    assert!(matches!(repl.feed_line(gen), Outcome::Value(_)));
    let Outcome::Errors(errs) = repl.feed_line(
        "class Own; include GenFoo; def ==(o: Object) -> Bool = true; gen_foo; end; nope",
    ) else {
        panic!("the input should fail");
    };
    let text = errs.join("");
    assert_eq!(
        text.matches("warning: `Own` defines `==` but not `hash`")
            .count(),
        1,
        "{text}"
    );
    assert_eq!(text.matches("error: ").count(), 1, "{text}");
}

#[test]
fn generated_equality_and_holders_across_inputs() {
    // #796 (C) in the session. `==` generated into a type no field holds
    // in place is accepted, and a holder a later input declares holds the
    // type by reference (L1, docs/14 §5): it compares by the generated
    // `==`. A generation into a type an earlier input holds in place is
    // refused at its statement, and the holder and the type are as they
    // were. An input that generated `==` into a type and declared a holder
    // and then failed leaves neither: the next one sees the type without
    // `==`, held in place again.
    let gen = "module GenEq; static def self.gen_eq -> Void; def_method(:==, :other, override: true) { |other: Object| true }; def_method(:hash, override: true) { 42 }; end; end";
    let (out, _) = values(&[
        gen,
        "data D(x: Int); include GenEq; end",
        "module Go; static def self.go -> Void; D.gen_eq; end; end",
        "class C; include Go; go; end",
        "data E = (d: D, n: Int)",
        "E.new(D.new(1), 3) == E.new(D.new(2), 3)",
        "Set[E.new(D.new(1), 3), E.new(D.new(2), 3)].size",
        // Held in place first, then refused.
        "data D2(x: Int); include GenEq; end",
        "data E2 = (d: D2, n: Int)",
        "old = E2.new(D2.new(1), 3)",
        "module Go2; static def self.go -> Void; D2.gen_eq; end; end",
        "class C2; include Go2; go; end",
        "D2.new(1) == D2.new(2)",
        "old.d.x",
        "old == E2.new(D2.new(2), 3)",
        // Generated, held, then the input fails: rolled back.
        "data D3(x: Int); include GenEq; end",
        "module Go3; static def self.go -> Void; D3.gen_eq; end; end",
        "class C3; include Go3; go; end; data E3 = (d: D3, n: Int); nope",
        "D3.new(1) == D3.new(2)",
        "data E3 = (d: D3, n: Int)",
        "E3.new(D3.new(1), 3).d.x",
        "E3.new(D3.new(1), 3) == E3.new(D3.new(2), 3)",
    ]);
    assert_eq!(&out[3..7], ["", "", "=> true", "=> 1"], "{out:?}");
    assert!(
        out[11].contains("`def_method(:==)`: `D2` is stored in place in the field `@d` of `E2`"),
        "{out:?}"
    );
    assert_eq!(&out[12..15], ["=> false", "=> 1", "=> false"], "{out:?}");
    assert!(out[17].starts_with("error: "), "{out:?}");
    assert_eq!(&out[18..], ["=> false", "", "=> 1", "=> false"], "{out:?}");
}

#[test]
fn an_input_that_makes_a_refused_row_is_refused() {
    // The safety net's error stage (#536, #642): an input whose extension
    // makes a row the net refuses is refused there, and the session goes
    // on without it.
    let (out, _) = values(&[
        "module M; def m -> Int = 1; end",
        "module N; def m -> String = \"N\"; def nn -> String = m + \"!\"; end",
        "extension Int; include N; include M; end",
        "extension Int; include N; end",
        "5.nn",
    ]);
    assert!(
        out[2].starts_with("error: ")
            && out[2].contains("`Int`'s conformance to `N` runs `M#m` for `N#m`"),
        "{out:?}"
    );
    assert_eq!(out[4], "=> \"N!\"", "{out:?}");
}

/// A compile-time run's refusal in the REPL is a `Meta::CompileTimeError`
/// (#959): `rescue RuntimeError` does not take it, so the input is
/// refused with the message; `rescue Exception` does.
#[test]
fn a_compile_time_refusal_in_the_repl_is_not_a_runtime_error() {
    let dir = std::env::temp_dir().join(format!("quarz-repl-959-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("lib.qz"),
        "class Slow\n  include Comparable[Slow]\n  def <=>(o: Slow) -> Int = STDIN.read_bytes(1).size\nend\nstatic def sorted -> Int = [Slow.new, Slow.new].sort.size\nstatic def runtime -> Int\n  begin\n    sorted\n  rescue RuntimeError\n    0\n  end\nend\nstatic def exception -> Int\n  begin\n    sorted\n  rescue Exception => e\n    e.message.size\n  end\nend\n",
    )
    .unwrap();
    let lib = dir.join("lib");
    let (out, _) = values(&[
        &format!("require_relative \"{}\"", lib.display()),
        "static(runtime)",
        "static(exception)",
    ]);
    std::fs::remove_dir_all(&dir).ok();
    assert!(
        out[1].starts_with("error: ")
            && out[1].contains(
                "`runtime` raised Meta::CompileTimeError: `Process.stdin` cannot run at compile time"
            ),
        "{out:?}"
    );
    assert_eq!(
        out[2],
        format!("=> {}", "`Process.stdin` cannot run at compile time".len()),
        "{out:?}"
    );
}

#[test]
fn a_compile_time_run_reaching_a_refused_row_does_not_run() {
    // #645: the REPL's compile-time runs (`static(...)` in an input) go
    // through the runner's rounds, where the safety net checks each
    // round's rows before anything runs; the input is refused and rolled
    // back, and the next input's run runs.
    let dir = std::env::temp_dir().join(format!("quarz-repl-645-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("lib.qz"),
        "module M\n  def m -> Int = 1\nend\nmodule N\n  def m -> String = \"N\"\n  def nn -> String = m + \"!\"\nend\nstatic def nnx(v: N) -> String = v.nn\nstatic def two -> Int = 2\n",
    )
    .unwrap();
    let lib = dir.join("lib");
    let (out, _) = values(&[
        &format!("require_relative \"{}\"", lib.display()),
        "extension Int; include N; include M; end; static(nnx(5))",
        "static(two) + 1",
    ]);
    std::fs::remove_dir_all(&dir).ok();
    assert!(
        out[1].starts_with("error: ")
            && out[1].contains("`Int`'s conformance to `N` runs `M#m` for `N#m`"),
        "{out:?}"
    );
    assert_eq!(out[2], "=> 3", "{out:?}");
}
