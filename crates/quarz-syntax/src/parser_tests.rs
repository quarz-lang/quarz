use crate::parser::parse;
use crate::sexp::program_to_sexp;

fn sexp(src: &str) -> String {
    let parsed = parse(src);
    let errors: Vec<String> = parsed
        .diagnostics
        .iter()
        .filter(|d| d.is_error())
        .map(|d| d.message.clone())
        .collect();
    assert!(errors.is_empty(), "errors for {src:?}: {errors:?}");
    program_to_sexp(&parsed.program).trim_end().to_string()
}

fn errors(src: &str) -> Vec<String> {
    parse(src)
        .diagnostics
        .into_iter()
        .filter(|d| d.is_error())
        .map(|d| d.message)
        .collect()
}

#[test]
fn precedence() {
    assert_eq!(sexp("1 + 2 * 3"), "(call 1 + (call 2 * 3))");
    assert_eq!(sexp("1 * 2 + 3"), "(call (call 1 * 2) + 3)");
    assert_eq!(sexp("-2 ** 2"), "(call (call 2 ** 2) -@)");
    assert_eq!(sexp("2 ** -1"), "(call 2 ** -1)");
    assert_eq!(sexp("-2.abs"), "(call -2 abs)");
    assert_eq!(sexp("-x.abs"), "(call (call (call _ x) abs) -@)");
    assert_eq!(
        sexp("a || b && c"),
        "(or (call _ a) (and (call _ b) (call _ c)))"
    );
    // No `and`, `or`, `not` (#1073): one error each, at the keyword.
    let and = "Quarz has no `and`: write `&&` (it binds tighter than `=`, where `and` bound looser: `(x = a) && b` keeps that reading)";
    let or = "Quarz has no `or`: write `||` (it binds tighter than `=`, where `or` bound looser: `(x = a) || b` keeps that reading)";
    let not = "Quarz has no `not`: write `!` (it binds tighter than `==`, where `not` bound looser: `!(a == b)` keeps that reading)";
    assert_eq!(errors("a and b or c"), vec![and, or]);
    assert_eq!(errors("x = a or b"), vec![or]);
    assert_eq!(errors("not a == b"), vec![not]);
    assert_eq!(errors("if not x\n  1\nend"), vec![not]);
    // Still names after `.`, symbols and labels.
    assert_eq!(sexp("x.not"), "(call (call _ x) not)");
    assert_eq!(sexp(":and"), ":and");
    assert_eq!(sexp("f(or: 1)"), "(call _ f or: 1)");
    assert_eq!(sexp("!a == b"), "(call (not (call _ a)) == (call _ b))");
    assert_eq!(
        sexp("a ? b : c"),
        "(if (call _ a) (then (call _ b)) (else (call _ c)))"
    );
    assert_eq!(sexp("1..10"), "(range 1 .. 10)");
    assert_eq!(sexp("x = 1...y"), "(= x (range 1 ... (call _ y)))");
    assert_eq!(sexp("(1..)"), "(range 1 .. )");
    assert_eq!(sexp("a = b = 1"), "(= a (= b 1))");
    assert_eq!(sexp("x = 1\nx += 2"), "(= x 1)\n(+= x 2)");
    assert_eq!(
        sexp("a <=> b == c"),
        "(call (call (call _ a) <=> (call _ b)) == (call _ c))"
    );
}

#[test]
fn anonymous_block_parameter() {
    assert_eq!(
        sexp("def f(&: (Int) -> Int) -> Int = g(&)"),
        "(def f (params &&:(Int) -> Int) -> Int (call _ g (blockpass &)))"
    );
}

#[test]
fn shareable_procedure_types() {
    assert_eq!(
        sexp("def f(&h: shareable (Int) -> Nil, g: (shareable () -> Int)? = nil) -> Nil = nil"),
        "(def f (params &h:shareable (Int) -> Nil g:shareable () -> Int?=nil) -> Nil nil)"
    );
    assert_eq!(
        sexp("def f(&: (Int) -> Void) -> Void = nil"),
        "(def f (params &&:(Int) -> Void) -> Void nil)"
    );
    assert_eq!(
        errors("x: shareable Int = 1"),
        vec!["`shareable` applies to a procedure type"]
    );
}

#[test]
fn bytes_literals() {
    assert_eq!(sexp("b\"\\x00a\\n\\377\""), "(bytes 00610aff)");
    // Single quotes as Ruby's: only `\\` and `\'` are escapes.
    assert_eq!(sexp("b'\\x41\\\\\\''"), "(bytes 5c7834315c27)");
    assert_eq!(sexp("b\"\\u0041\\\"\""), "(bytes 4122)");
    // Beyond ASCII, written or escaped, is text, not bytes.
    for src in ["b\"é\"", "b'é'", "b\"\\u00e9\""] {
        assert!(
            errors(src)[0].contains("a Bytes literal holds ASCII"),
            "{src}"
        );
    }
}

#[test]
fn locals_versus_calls() {
    assert_eq!(sexp("x = 1\nx"), "(= x 1)\nx");
    assert_eq!(sexp("x"), "(call _ x)");
    assert_eq!(sexp("x = 1\nx(2)"), "(= x 1)\n(call _ x 2)");
    assert_eq!(sexp("x = 1\nx [1]"), "(= x 1)\n(call x [] 1)");
    assert_eq!(sexp("foo [1]"), "(call _ foo (array 1))");
    assert_eq!(sexp("foo[1]"), "(call (call _ foo) [] 1)");
    assert_eq!(sexp("y = 2\ny /2"), "(= y 2)\n(call y / 2)");
}

#[test]
fn command_calls() {
    assert_eq!(sexp("puts 1, 2"), "(call _ puts 1 2)");
    assert_eq!(sexp("puts(1)"), "(call _ puts 1)");
    assert_eq!(sexp("puts (1)"), "(call _ puts 1)");
    assert_eq!(sexp("foo -x"), "(call _ foo (call (call _ x) -@))");
    assert_eq!(sexp("foo - x"), "(call (call _ foo) - (call _ x))");
    assert_eq!(sexp("foo-x"), "(call (call _ foo) - (call _ x))");
    assert_eq!(sexp("foo *x"), "(call _ foo (splat (call _ x)))");
    assert_eq!(sexp("foo &blk"), "(call _ foo (blockpass (call _ blk)))");
    assert_eq!(
        sexp("obj.meth x, y: 1"),
        "(call (call _ obj) meth (call _ x) y: 1)"
    );
    assert_eq!(
        sexp("raise Foo, \"m\" unless x"),
        "(if (not (call _ x)) (then (call _ raise Foo (str \"m\"))))"
    );
    assert_eq!(sexp("return 1, 2"), "(return (array 1 2))");
    assert_eq!(sexp("return if x"), "(if (call _ x) (then (return)))");
    assert_eq!(sexp("yield a, b"), "(yield (call _ a) (call _ b))");
    assert_eq!(sexp("super"), "(super zsuper)");
    assert_eq!(sexp("super(1)"), "(super 1)");
}

#[test]
fn forwarding_arguments() {
    // `...` as a call's whole argument list forwards the method's
    // arguments (docs/01 §9), in any call, the next line and a block too.
    assert_eq!(sexp("f(...)"), "(call _ f ...)");
    assert_eq!(sexp("super(...)"), "(super ...)");
    assert_eq!(sexp("@inner.m(...)"), "(call @inner m ...)");
    assert_eq!(sexp("Self.new(...)"), "(call Self new ...)");
    assert_eq!(sexp("f(\n  ...\n)"), "(call _ f ...)");
    assert_eq!(
        sexp("f(...) { |x| x }"),
        "(call _ f ... (block (params x) x))"
    );
    assert_eq!(sexp("super(...) do end"), "(super ... (block (params)))");
    // Anywhere else, `...` is still the exclusive range.
    assert_eq!(sexp("f(...b)"), "(call _ f (range ... (call _ b)))");
    assert_eq!(
        sexp("f(a...b)"),
        "(call _ f (range (call _ a) ... (call _ b)))"
    );
    assert_eq!(sexp("f(a...)"), "(call _ f (range (call _ a) ... ))");
    assert_eq!(sexp("x = n..."), "(= x (range (call _ n) ... ))");
    // A local variable, a space and `...`: the endless range, as before.
    assert_eq!(sexp("n = 1\nx = n ...\n"), "(= n 1)\n(= x (range n ... ))");
    assert_eq!(sexp("n = 1\n(n ...)\n"), "(= n 1)\n(range n ... )");
    // Not taken: `...` beside other arguments, or without parentheses.
    let alone = "`...` forwards the method's arguments and is written alone: `f(...)`";
    assert_eq!(errors("f(1, ...)"), vec![alone]);
    assert_eq!(errors("f(..., k: 1)"), vec![alone]);
    assert_eq!(errors("f(\n  1,\n  ...\n)"), vec![alone]);
    assert_eq!(
        errors("f ..."),
        vec!["`f ...` is not a call: write `f(...)` to forward the method's arguments (an endless range is written `f...`)"]
    );
    assert_eq!(
        errors("super ...\n"),
        vec!["`super ...` is not a call: write `super(...)` to forward the method's arguments (an endless range is written `super...`)"]
    );
}

#[test]
fn blocks_and_do_binding() {
    assert_eq!(
        sexp("foo bar do |x| x end"),
        "(call _ foo (call _ bar) (block (params x) x))"
    );
    assert_eq!(
        sexp("foo bar { |x| x }"),
        "(call _ foo (call _ bar (block (params x) x)))"
    );
    assert_eq!(
        sexp("foo(bar) do |x| x end"),
        "(call _ foo (call _ bar) (block (params x) x))"
    );
    assert_eq!(sexp("while x do y end"), "(while (call _ x) (call _ y))");
    assert_eq!(
        sexp("a.b(c) { 1 }.d"),
        "(call (call (call _ a) b (call _ c) (block (params) 1)) d)"
    );
    assert_eq!(sexp("f { }"), "(call _ f (block (params)))");
    assert_eq!(sexp("x = {}"), "(= x (hash))");
    assert_eq!(sexp("f({})"), "(call _ f (hash))");
    assert_eq!(sexp("map(&:to_s)"), "(call _ map (blockpass :to_s))");
    assert_eq!(
        sexp("xs.each { |x: Int, *rest, k: Int| }"),
        "(call (call _ xs) each (block (params x:Int *rest kw:k:Int)))"
    );
    // (A block's `&b` is refused, #2089; it still parses.)
    assert!(errors("xs.each { |x, &b| }")[0].contains("a block takes no `&block`"));
    assert_eq!(
        sexp("f = ->(x: Int) { x }\nf.(1)\nf.call(2)"),
        "(= f (lambda (params x:Int) x))\n(call f call 1)\n(call f call 2)"
    );
    assert_eq!(sexp("-> { 1 }"), "(lambda (params) 1)");
    assert_eq!(sexp("-> x { x }"), "(lambda (params x) x)");
}

#[test]
fn labels_hashes_and_keywords() {
    assert_eq!(
        sexp("{ a: 1, \"b c\": 2, \"d\" => 3, e => 4, **h }"),
        "(hash (pair :a 1) (pair :\"b c\" 2) (pair (str \"d\") 3) (pair (call _ e) 4) (splat2 (call _ h)))"
    );
    assert_eq!(
        sexp("x = 1\n{ x:, y: }"),
        "(= x 1)\n(hash (pair :x x) (pair :y (call _ y)))"
    );
    assert_eq!(sexp("f(a: 1, b:2)"), "(call _ f a: 1 b: 2)");
    assert_eq!(sexp("f(if: 1)"), "(call _ f if: 1)");
    assert_eq!(sexp("x: Int? = nil"), "(decl x:Int? nil)");
    assert_eq!(
        sexp("a ? b : c"),
        "(if (call _ a) (then (call _ b)) (else (call _ c)))"
    );
}

#[test]
fn multiple_assignment() {
    assert_eq!(sexp("a, b = 1, 2"), "(masgn (targets a b) (array 1 2))");
    assert_eq!(sexp("a, *b = xs"), "(masgn (targets a *b) (call _ xs))");
    assert_eq!(sexp("*a, b = xs"), "(masgn (targets *a b) (call _ xs))");
    assert_eq!(
        sexp("a, (b, c) = xs"),
        "(masgn (targets a (nested b c)) (call _ xs))"
    );
    assert_eq!(
        sexp("@a, b.c = 1, 2"),
        "(masgn (targets @a (attr (call _ b) .c)) (array 1 2))"
    );
    assert_eq!(
        sexp("a, b = 1, 2\na"),
        "(masgn (targets a b) (array 1 2))\na"
    );
}

#[test]
fn assignment_targets() {
    assert_eq!(sexp("a.b = 1"), "(= (attr (call _ a) .b) 1)");
    assert_eq!(sexp("a[1] = 2"), "(= (index (call _ a) 1) 2)");
    assert_eq!(sexp("a[1] += 2"), "(+= (index (call _ a) 1) 2)");
    assert_eq!(sexp("a[1]?"), "(call (call _ a) []? 1)");
    assert_eq!(
        sexp("def []?(i: Int) -> Int? = nil"),
        "(def []? (params i:Int) -> Int? nil)"
    );
    assert_eq!(sexp("@x ||= 1"), "(||= @x 1)");
    assert_eq!(sexp("Foo = 1"), "(const Foo 1)");
    // No `rescue` modifier (#1074), after an assignment's value or a
    // statement; one error each, the next statement parsed.
    let removed = "Quarz has no `rescue` modifier: it would rescue every `StandardError` the expression raises; write `begin ... rescue K ... end` naming the class, or use the method's `?` variant where there is one (`[]?`, `first?`, `Date.parse?`)";
    assert_eq!(errors("x = risky rescue 0"), vec![removed]);
    assert_eq!(errors("risky rescue nil"), vec![removed]);
    assert_eq!(
        errors("@x = f(1) rescue g(2)\ny = 1 +"),
        vec![removed, "expected an expression, found end of file"]
    );
    assert!(!errors("1 = 2").is_empty());
    assert!(!errors("x += 1").is_empty());
}

#[test]
fn control_flow() {
    assert_eq!(
        sexp("if a then 1 elsif b then 2 else 3 end"),
        "(if (call _ a) (then 1) (else (if (call _ b) (then 2) (else 3))))"
    );
    assert_eq!(sexp("unless a\n1\nend"), "(if (not (call _ a)) (then 1))");
    assert_eq!(sexp("x = 1 if a"), "(if (call _ a) (then (= x 1)))");
    assert_eq!(
        sexp("begin\n1\nend while a"),
        "(do-while (call _ a) (begin 1))"
    );
    assert_eq!(sexp("until a\n1\nend"), "(until (call _ a) 1)");
    assert_eq!(
        sexp("case x\nwhen 1, 2 then :a\nwhen String\n:b\nelse :c\nend"),
        "(case (call _ x) (when (conds 1 2) :a) (when (conds String) :b) (else :c))"
    );
    assert_eq!(
        sexp("begin\nf\nrescue A, B => e\ng\nrescue\nh\nelse\ni\nensure\nj\nend"),
        "(begin (call _ f) (rescue A B => e (call _ g)) (rescue (call _ h)) (else (call _ i)) (ensure (call _ j)))"
    );
    assert_eq!(
        sexp("def f\n1\nrescue => e\n2\nend"),
        "(def f (params) (begin 1 (rescue => e 2)))"
    );
    assert_eq!(
        sexp("loop { break 1 }"),
        "(call _ loop (block (params) (break 1)))"
    );
    assert_eq!(sexp("(a; b)"), "(seq (call _ a) (call _ b))");
}

#[test]
fn patterns() {
    assert_eq!(
        sexp("x = 1\ncase v\nin Int => n if n > 0 then 1\nin [a, *rest] then 2\nin {name: String => s, age:} then 3\nin Point(x:, y: 0) then 4\nin Foo[a, b] then 5\nin ^x | nil then 6\nin 1..5 then 7\nin [*, :x, *post] then 8\nend"),
        "(= x 1)\n(case-in (call _ v) (in (capture Int n) (if (call n > 0)) 1) (in (arr a *rest) 2) (in (hash name: (capture String s) age:) 3) (in (Point x: y: 0) 4) (in (Foo a b) 5) (in (alt ^x nil) 6) (in (range 1 .. 5) 7) (in (find * :x *post) 8))"
    );
    assert_eq!(sexp("v => [a, b]"), "(=> (call _ v) (arr a b))");
    assert_eq!(sexp("v => Point(x:, y:)"), "(=> (call _ v) (Point x: y:))");
    assert_eq!(
        sexp("if v in Int then 1 end"),
        "(if (in (call _ v) Int) (then 1))"
    );
    assert_eq!(
        sexp("case v\nin a, b then 1\nend"),
        "(case-in (call _ v) (in (arr a b) 1))"
    );
    assert_eq!(
        sexp("case v\nin x:, y: then 1\nend"),
        "(case-in (call _ v) (in (hash x: y:) 1))"
    );
    // Pattern variables are locals afterwards.
    assert_eq!(sexp("v => [a]\na"), "(=> (call _ v) (arr a))\na");
}

/// #1411 (decided 2026-12-04): after an `in` arm's pattern (and its guard),
/// `then` or the end of the line; another token was silently the first of
/// the body (`in nil..5` read as `in nil` with the body `..5`).
#[test]
fn an_in_patterns_line_ends_at_then_or_the_line_end() {
    let arm = |line: &str| format!("case s\n{line}\n  1\nelse\n  0\nend\n");
    let not_part = |tok: &str| {
        format!("after the pattern of an `in`, write `then` or end the line: `{tok}` is not part of the pattern")
    };
    for (line, tok) in [
        ("in nil..nil", ".."),
        ("in nil..5", ".."),
        ("in nil...nil", "..."),
        ("in 1..nil", "nil"),
        // (A keyword after `..`; `true..` itself is no range pattern's
        // bound, #1418, an error of its own before this one.)
        ("in 1..false", "false"),
        ("in lo..hi", ".."),
        ("in 1..hi", "hi"),
        ("in Integer 5", "5"),
        ("in 1..5 if true 7", "7"),
        ("in [a] x", "x"),
        ("in Integer => n n", "n"),
        ("in {x:} x", "x"),
        ("in 1 | 2 3", "3"),
    ] {
        let errs = errors(&arm(line));
        assert_eq!(errs.first(), Some(&not_part(tok)), "{line}: {errs:?}");
    }
    // Accepted: `then`, the end of the line, a comment, `;` (a line end).
    for line in [
        "in 1..5",
        "in ..5",
        "in 1..",
        "in Integer then 5",
        "in Integer # a comment",
        "in Integer; 5",
        "in 1..5 if true then 5",
        "in 1..5 if true",
        "in Integer => n",
        "in [a, b] then a",
        "in 1 | 2",
    ] {
        sexp(&arm(line));
    }
    sexp("p(case 2 in 1 then :a else :b end)");
    // `else` or `end` right after a pattern on its line: an empty arm on
    // main, a parse error by the rule (as in Ruby).
    for (src, tok) in [
        ("x = 2\np(case x\nin 1 else 0 end)", "else"),
        ("x = 1\np(case x\nin 1 end)", "end"),
    ] {
        let errs = errors(src);
        assert_eq!(errs.first(), Some(&not_part(tok)), "{src}: {errs:?}");
    }
    // An arm's names are its own, even when its line is refused: the next
    // arm parses as usual.
    let errs = errors("case s\nin [a] x\n  1\nin [b]\n  b\nend\n");
    assert_eq!(errs.len(), 1, "{errs:?}");
}

#[test]
fn declarations() {
    assert_eq!(
        sexp("class Foo[T] < Bar[T]\n@x: Int\nvar @y: T? = nil\nattr_reader :x, :y\ninclude Comparable[Foo[T]]\nprivate\ndef initialize(@x: Int, k: Bool = false, *, opt: Int? = nil, **rest: String, &blk: (Int) -> Nil) -> Nil\nend\nend"),
        "(class Foo (tparams T) < Bar[T] (field x:Int) (var y:T?=nil) (attr_reader x y) (include Comparable[Foo[T]]) (private) (def initialize (params @x:Int k:Bool=false kw:opt:Int?=nil **rest:String &blk:(Int) -> Nil) -> Nil))"
    );
    assert_eq!(
        sexp("abstract class A\nabstract def f -> Int\nend"),
        "(abstract-class A (def abstract f (params) -> Int))"
    );
    // `override def` (#552), with the other modifiers, the visibility
    // first.
    assert_eq!(
        sexp("class B < A\noverride def f -> Int = 1\nprivate override def g -> Int = 2\noverride def self.h(x: Int) -> Int = x\nabstract override def k -> Int\noverride def ==(o: Object) -> Bool = true\nend"),
        "(class B < A (def override f (params) -> Int 1) (def override Private g (params) -> Int 2) (defs override h (params x:Int) -> Int x) (def abstract override k (params) -> Int) (def override == (params o:Object) -> Bool true))"
    );
    // The other modifiers keep their free order.
    assert_eq!(
        sexp("override abstract def k -> Int"),
        sexp("abstract override def k -> Int")
    );
    assert_eq!(
        errors("class B < A\noverride private def f -> Int = 1\nend"),
        ["the visibility comes before `override`: write `private override def`"]
    );
    assert_eq!(
        errors("override class C\nend")[0],
        "`override` marks a method, not a class: a class replaces nothing"
    );
    // `override` followed by a name on its line enters the modifiers and
    // falls back to a call when no `def` comes (#552).
    assert_eq!(
        sexp("override y\noverride y do\n  1\nend\noverride y { 2 }\noverride self.x"),
        // (A brace block binds to `y`, as in any command call.)
        sexp("override(y)\noverride(y) do\n  1\nend\noverride(y { 2 })\noverride(self.x)")
    );
    // `override` stays a name elsewhere: not reserved (#552). A line
    // break ends the modifiers: `override` alone on a line is the local
    // assigned above it, and the `def` after it is an ordinary one.
    assert_eq!(
        sexp("def override(x: Int) -> Int = x\noverride 1\noverride(2)\noverride = 3\nx.override\nf(override: true)\n@override = 4\noverride\ndef g -> Int = 5"),
        "(def override (params x:Int) -> Int x)\n(call _ override 1)\n(call _ override 2)\n(= override 3)\n(call (call _ x) override)\n(call _ f override: true)\n(= @override 4)\noverride\n(def g (params) -> Int 5)"
    );
    // `native class` (#677); `native` stays a name elsewhere.
    assert_eq!(
        sexp("native class Box\nnative def size -> Int\nend"),
        "(native-class Box (def native size (params) -> Int))"
    );
    assert_eq!(
        sexp("private def f -> Int = 1"),
        "(def Private f (params) -> Int 1)"
    );
    assert_eq!(
        sexp("def to_s -> String = \"x\""),
        "(def to_s (params) -> String (str \"x\"))"
    );
    assert_eq!(
        sexp("def self.create(x: Int) -> Self = new(x)"),
        "(defs create (params x:Int) -> self (call _ new x))"
    );
    assert_eq!(
        sexp("def ==(o: Foo) -> Bool = true"),
        "(def == (params o:Foo) -> Bool true)"
    );
    assert_eq!(
        sexp("def []=(k: Int, v: Int)\nend"),
        "(def []= (params k:Int v:Int))"
    );
    assert_eq!(
        sexp("def -@ -> Foo = self"),
        "(def -@ (params) -> Foo self)"
    );
    assert_eq!(
        sexp("def name=(v: String)\n@name = v\nend"),
        "(def name= (params v:String) (= @name v))"
    );
    assert_eq!(sexp("module M[out T]\nend"), "(module M (tparams out T))");
    assert_eq!(
        sexp("def push[U >: T](value: U) -> Array[U]\nend"),
        "(def push (tparams U>:T) (params value:U) -> Array[U])"
    );
    assert_eq!(
        sexp("xs.each { |x: Int| x }"),
        "(call (call _ xs) each (block (params x:Int) x))"
    );
    assert_eq!(
        sexp("data P = (x: Int, y: Int = 0)"),
        "(data P (fields x:Int y:Int=0))"
    );
    assert_eq!(
        sexp("data P(x: Int)\ndef f -> Int = x\nend"),
        "(data P (fields x:Int) (def f (params) -> Int (call _ x)))"
    );
    assert_eq!(
        sexp("enum E[T]\n  variant A\n  variant B(v: T)\ndef f -> Int = 1\nend"),
        "(enum E (tparams T) (A) (B v:T) (def f (params) -> Int 1))"
    );
    // The one-line form: variants separated by `|`, as in a union type.
    assert_eq!(sexp("enum C = A | B(x: Int)"), "(enum C (A) (B x:Int))");
    // `data Name = (fields)` is the form without a body, like `enum Name
    // = A | B`; without `=` a body follows and `end` closes it.
    assert_eq!(
        sexp("data Pair[A, B] = (first: A, second: B)\nx = 1"),
        "(data Pair (tparams A B) (fields first:A second:B))\n(= x 1)"
    );
    assert_eq!(sexp("data U = ()"), "(data U (fields))");
    assert_eq!(
        sexp("data C = (\n  host: String,\n  port: Int = 80\n)"),
        "(data C (fields host:String port:Int=80))"
    );
    assert_eq!(sexp("data P(x: Int)\nend"), "(data P (fields x:Int))");
    // A forgotten `=` takes the rest of the file for the body.
    assert!(errors("data P(x: Int)\np P.new(1)")[0]
        .contains("a data type without a body is written `data P = (...)`"));
    assert!(errors("data P = (x: Int) is")[0].contains("end of line after the fields"));
    // `for` comprehensions desugar to filter / flat_map / map.
    assert_eq!(
        sexp("for x in xs when x.even?, y in ys do [x, y] end"),
        "(call (call (call _ xs) filter (block (params x) (call x even?))) flat_map (block (params x) (call (call _ ys) map (block (params y) (array x y)))))"
    );
    assert_eq!(
        sexp("for k, v in h do k end"),
        "(call (call _ h) map (block (params k v) k))"
    );
    assert!(errors("for x in xs do break end")[0].contains("`break` cannot be used"));
    // Without `do`, the body starts on the next line.
    assert_eq!(sexp("for x in xs\n  x\nend"), sexp("for x in xs do x end"));
    assert_eq!(
        sexp("for x in xs, y in ys do x end"),
        "(call (call _ xs) flat_map (block (params x) (call (call _ ys) map (block (params y) x))))"
    );
    assert!(errors("for x in xs x end")[0].contains("`do` or a new line"));
    assert!(errors("for x in xs then x end")[0].contains("`do` or a new line"));
    assert_eq!(sexp("for(1)"), "(call _ for 1)");
    // `Self` is the self type; `self` is a value only.
    assert_eq!(
        sexp("def d -> Self = self"),
        sexp("def d -> Self\n  self\nend")
    );
    assert!(!errors("def d -> self = self").is_empty());
    // The one-line form continues after a `|` that ends a line.
    assert_eq!(
        sexp("enum C = A |\n  B(x: Int) |\n  D"),
        "(enum C (A) (B x:Int) (D))"
    );
    assert_eq!(
        sexp("enum C\n  variant A, B\n  variant D\n  def f -> Int = 1\nend"),
        "(enum C (A) (B) (D) (def f (params) -> Int 1))"
    );
    assert_eq!(
        sexp("enum C\n  variant Only(x: Int)\nend"),
        "(enum C (Only x:Int))"
    );
    // Variants and other declarations can be mixed, and `variant` is a
    // keyword only before a constant.
    assert_eq!(
        sexp("enum C\n  variant A\n  def f -> Int = 1\n  variant B(\n    x: Int\n  ),\n    D\nend"),
        "(enum C (A) (B x:Int) (D) (def f (params) -> Int 1))"
    );
    assert_eq!(sexp("variant = 1"), "(= variant 1)");
    assert!(errors("enum C =\nputs 1")[0].contains("a variant after `=`"));
    assert_eq!(
        sexp("extension Array[T <: Comparable[T]]\ndef m -> Int = 1\nend"),
        "(extension Array[T] (tparams T<:Comparable[T]) (def m (params) -> Int 1))"
    );
    assert_eq!(sexp("type Id = Int"), "(type Id Int)");
    assert_eq!(
        sexp("type H[K] = Hash[K, Int | Nil]"),
        "(type H (tparams K) Hash[K, Int | Nil])"
    );
    assert_eq!(sexp("using Foo::Bar"), "(using Foo::Bar)");
    assert_eq!(sexp("require \"json\""), "(require \"json\")");
    assert_eq!(sexp("alias to_str to_s"), "(alias to_str to_s)");
    assert_eq!(
        sexp("extern \"C\"\ndef strlen(s: CString) -> SizeT\nend"),
        "(extern \"C\" (def native strlen (params s:CString) -> SizeT))"
    );
    // Contextual keywords remain usable as identifiers.
    assert_eq!(sexp("data = 1\ntype = data"), "(= data 1)\n(= type data)");
}

#[test]
fn types_in_expressions() {
    assert_eq!(sexp("Array[Int].new"), "(call (type Array[Int]) new)");
    assert_eq!(
        sexp("Hash[String, Int].new"),
        "(call (type Hash[String, Int]) new)"
    );
    assert_eq!(sexp("ARGV[0]"), "(call ARGV [] 0)");
    assert_eq!(sexp("Set[1, 2]"), "(call Set [] 1 2)");
    assert_eq!(sexp("x.as(Int)"), "(call (call _ x) as Int)");
    assert_eq!(
        sexp("max_by[Int, String](xs)"),
        "(call _ max_by[Int, String] (call _ xs))"
    );
    assert_eq!(sexp("Foo::Bar.new"), "(call Foo::Bar new)");
    assert_eq!(sexp("Foo::bar"), "(call Foo bar)");
    assert_eq!(sexp("::Foo"), "::Foo");
    assert_eq!(sexp("Integer(\"3\")"), "(call _ Integer (str \"3\"))");
}

#[test]
fn literals() {
    assert_eq!(sexp("\"a#{b}c\""), "(str \"a\" (interp (call _ b)) \"c\")");
    assert_eq!(sexp("\"a\" \"b\""), "(str \"ab\")");
    assert_eq!(sexp(":\"a b\""), ":\"a b\"");
    assert_eq!(sexp(":\"a#{b}\""), "(dsym \"a\" (interp (call _ b)))");
    assert_eq!(sexp("/a#{b}/i"), "(regexp \"a\" (interp (call _ b)) /i)");
    assert_eq!(sexp("%w[a b]"), "(array (str \"a\") (str \"b\"))");
    assert_eq!(sexp("%i[a b]"), "(array :a :b)");
    assert_eq!(sexp("[1, *xs, 3]"), "(array 1 (splat (call _ xs)) 3)");
    assert_eq!(
        sexp("x = <<~EOS\n  hi #{y}\nEOS\n"),
        "(= x (str \"hi \" (interp (call _ y)) \"\\n\"))"
    );
    assert_eq!(sexp("__FILE__"), "File");
    assert_eq!(sexp("a\n  .b\n  .c"), "(call (call (call _ a) b) c)");
    assert_eq!(sexp("a&.b"), "(call&. (call _ a) b)");
    assert_eq!(sexp("a.:b"), "(methodref (call _ a) b)");
    // #1980: `.:b` where an expression begins; after a value it is the
    // value's, a space before it or on the next line.
    assert_eq!(sexp(".:b"), "(funcref b)");
    assert_eq!(sexp("x = .:b"), "(= x (funcref b))");
    assert_eq!(sexp("f(.:b, .:c?)"), "(call _ f (funcref b) (funcref c?))");
    assert_eq!(sexp("[.:+, .:b!]"), "(array (funcref +) (funcref b!))");
    assert_eq!(
        sexp("xs.map(&.:b)"),
        "(call (call _ xs) map (blockpass (funcref b)))"
    );
    assert_eq!(sexp("f(&.:b)"), "(call _ f (blockpass (funcref b)))");
    assert_eq!(sexp("a .:b"), "(methodref (call _ a) b)");
    assert_eq!(sexp("a\n  .:b"), "(methodref (call _ a) b)");
    assert_eq!(sexp("x = 1\n.:b"), "(= x (methodref 1 b))");
    assert_eq!(sexp("a&.b"), "(call&. (call _ a) b)");
    assert_eq!(
        errors("a&.:b"),
        ["there is no `&.:`: `x.:name` needs a value that is not `nil`; test it for `nil` first"]
    );
    assert_eq!(sexp("0x1f"), "1fr16");
}

#[test]
fn error_recovery() {
    let errs = errors("x = (1 + \ny = 2\nz = )\nw = 3");
    assert!(!errs.is_empty());
    // Parsing continues after an error.
    let parsed = parse("def f(\nend\nx = 1");
    assert!(!parsed.diagnostics.is_empty());
    assert!(!parsed.program.body.is_empty());
}

#[test]
fn cog_keyword() {
    assert_eq!(sexp("cog::Response"), "cog::Response");
    assert_eq!(sexp("cog::A::B.new"), "(call cog::A::B new)");
    assert_eq!(sexp("cog"), "cog");
    assert_eq!(sexp("cog.get(1)"), "(call cog get 1)");
    // `cog.name` and `cog.version` are the manifest's, as literals.
    assert_eq!(sexp("cog.name"), "(str \"main\")");
    assert_eq!(sexp("cog.version.size"), "(call (str \"0.0.0\") size)");
    assert_eq!(sexp("cog.module_name"), "(str \"Main\")");
    let meta = crate::parser::CogMeta {
        name: "httpx".into(),
        version: "1.4.0".into(),
        module: "Httpx".into(),
    };
    let parsed = crate::parser::parse_cog_file("puts cog.name + cog.version", 0, 0, &meta);
    assert_eq!(
        program_to_sexp(&parsed.program).trim_end(),
        "(call _ puts (call (str \"httpx\") + (str \"1.4.0\")))"
    );
    assert!(sexp("def f(x: cog::T) -> cog::U = x").contains("cog::T"));
    assert_eq!(
        sexp("case x\nin cog::A then 1\nend"),
        "(case-in (call _ x) (in cog::A 1))"
    );
    assert!(!errors("cog = 1").is_empty());
}

#[test]
fn type_param_bounds() {
    assert_eq!(sexp("class A[T<:X]\nend"), "(class A (tparams T<:X))");
    assert_eq!(sexp("class A[T <: X]\nend"), "(class A (tparams T<:X))");
    assert_eq!(sexp("class A[T <:X]\nend"), "(class A (tparams T<:X))");
    assert_eq!(
        sexp("def f[U>:T<:Object](x: U) -> U = x"),
        "(def f (tparams U>:T<:Object) (params x:U) -> U x)"
    );
    assert_eq!(
        sexp("def f[U <: Object >: T](x: U) -> U = x"),
        "(def f (tparams U>:T<:Object) (params x:U) -> U x)"
    );
    assert_eq!(
        sexp("class A[out T <: Shape, in U]\nend"),
        "(class A (tparams out T<:Shape in U))"
    );
    assert_eq!(
        sexp("def f[T <: Comparable[T] & Describable](x: T) -> T = x"),
        "(def f (tparams T<:Comparable[T]&Describable) (params x:T) -> T x)"
    );
    assert_eq!(
        sexp("def f[T<:M::Shape?](x: T) -> T = x"),
        "(def f (tparams T<:M::Shape?) (params x:T) -> T x)"
    );
    assert_eq!(
        sexp("class Box[T <: Shape] < Base[T]\nend"),
        "(class Box (tparams T<:Shape) < Base[T])"
    );
    // Outside a type parameter list `<:` is still `<` and a symbol.
    assert_eq!(sexp("a <:b"), "(call (call _ a) < :b)");

    let old = errors("def f[T: Comparable[T]](x: T) -> T = x");
    assert!(
        old[0].contains("upper bound is written `T <: X`, not `T: X`"),
        "{old:?}"
    );
    for src in [
        "class A[T < : X]\nend",
        "class A[T < :X]\nend",
        "def f[U > : T](x: U) -> U = x",
    ] {
        let errs = errors(src);
        assert!(
            errs[0].contains("is written without a space"),
            "{src}: {errs:?}"
        );
    }
    assert!(errors("class A[T <: X <: Y]\nend")[0].contains("two upper bounds"));
    assert!(errors("def f[U >: X >: Y](x: U) -> U = x")[0].contains("two lower bounds"));
    assert!(errors("class A[T < X]\nend")[0].contains("expected `<:` or `>:`"));
    assert!(errors("class A[T :X]\nend")[0].contains("upper bound is written `T <: X`"));
    // Without spaces, the same errors as with them.
    for (tight, spaced) in [
        ("T<::X", "T <: :X"),
        ("T<:<=>", "T <: <=>"),
        ("T<:\"X\"", "T <: \"X\""),
        ("T<:X=", "T <: X ="),
        ("T<:x=", "T <: x ="),
        ("T<:[]=", "T <: [] ="),
        ("U>:X>:Y=", "U >: X >: Y ="),
        ("T<:X>:Y<:Z", "T <: X >: Y <: Z"),
        ("T<:X<Y", "T <: X < Y"),
        ("U>:X>Y", "U >: X > Y"),
        ("T<:X<:\"Y\"", "T <: X <: \"Y\""),
        ("T<\"Y\"", "T < \"Y\""),
        ("T<:X>\"Y\"", "T <: X > \"Y\""),
    ] {
        let (a, b) = (
            errors(&format!("class A[{tight}]\nend")),
            errors(&format!("class A[{spaced}]\nend")),
        );
        assert_eq!(a[0], b[0], "{tight} / {spaced}");
    }
    assert!(errors("class A[T :\"X\"]\nend")[0].contains("upper bound is written `T <: X`"));
    for src in [
        "class A[T<:X=]\nend",
        "class A[T<:[]=]\nend",
        "class A[T<:::X=]\nend",
    ] {
        let errs = errors(src);
        assert!(
            errs[0].contains("expected `,` or `]`, found `=`"),
            "{src}: {errs:?}"
        );
    }
    assert_eq!(sexp("class A[T<:[]]\nend"), sexp("class A[T <: []]\nend"));
    assert_eq!(sexp("class A[T<:::X]\nend"), sexp("class A[T <: ::X]\nend"));
    assert_eq!(
        sexp("def f[U>:cog::A](x: U) -> U = x"),
        "(def f (tparams U>:cog::A) (params x:U) -> U x)"
    );
}

/// A block's result type after its parameters, and the `->` that starts
/// a lambda instead (`parse_block_result_type`'s table).
#[test]
fn block_result_type() {
    assert_eq!(
        sexp("xs.map do |x: Int| -> String\n  x.to_s\nend"),
        "(call (call _ xs) map (block (params x:Int) -> String (call x to_s)))"
    );
    assert_eq!(
        sexp("xs.map { |x| -> Int x + 1 }"),
        "(call (call _ xs) map (block (params x) -> Int (call x + 1)))"
    );
    assert_eq!(
        sexp("f do -> Void\n  1\nend"),
        "(call _ f (block (params) -> Void 1))"
    );
    assert_eq!(
        sexp("f { -> Void 1 }"),
        "(call _ f (block (params) -> Void 1))"
    );
    assert_eq!(
        sexp("f { |x| -> Int | String x }"),
        "(call _ f (block (params x) -> Int | String x))"
    );
    assert_eq!(
        sexp("f { |x| -> Foo [1] }"),
        "(call _ f (block (params x) -> Foo (array 1)))"
    );
    assert_eq!(
        sexp("f { -> ::Foo 1 }"),
        "(call _ f (block (params) -> ::Foo 1))"
    );
    assert_eq!(
        sexp("f { -> [Int, String] [1, \"a\"] }"),
        "(call _ f (block (params) -> [Int, String] (array 1 (str \"a\"))))"
    );
    assert_eq!(
        sexp("f { -> (Int) -> Bool nil }"),
        "(call _ f (block (params) -> (Int) -> Bool nil))"
    );
    assert_eq!(
        sexp("f { -> () -> Int nil }"),
        "(call _ f (block (params) -> () -> Int nil))"
    );
    assert_eq!(
        sexp("f { -> shareable (Int) -> Int nil }"),
        "(call _ f (block (params) -> shareable (Int) -> Int nil))"
    );
    assert_eq!(
        sexp("f { -> ((Int) -> Int)? nil }"),
        "(call _ f (block (params) -> (Int) -> Int? nil))"
    );
    // The body's first statement is a lambda.
    assert_eq!(
        sexp("f do ->(y) { y } end"),
        "(call _ f (block (params) (lambda (params y) y)))"
    );
    assert_eq!(
        sexp("f do -> x { x } end"),
        "(call _ f (block (params) (lambda (params x) x)))"
    );
    assert_eq!(
        sexp("f do -> { 1 } end"),
        "(call _ f (block (params) (lambda (params) 1)))"
    );
    assert_eq!(
        sexp("f do -> do 1 end end"),
        "(call _ f (block (params) (lambda (params) 1)))"
    );
    assert_eq!(
        sexp("f do -> shareable { shareable } end"),
        "(call _ f (block (params) (lambda (params shareable) shareable)))"
    );
    assert_eq!(
        sexp("f do ->() -> Int { 1 } end"),
        "(call _ f (block (params) (lambda (params) -> Int 1)))"
    );
    // (A lambda's `*rest` is refused, #2075; it still parses.)
    assert!(errors("f do ->(*a) { a } end")[0].contains("a lambda takes no `*rest`"));
    assert_eq!(
        sexp("f do |x| ->() { x } end"),
        "(call _ f (block (params x) (lambda (params) x)))"
    );
    // A `->` beginning a line begins the body, with or without
    // parameters.
    assert_eq!(
        sexp("f do\n  -> { 1 }\nend"),
        "(call _ f (block (params) (lambda (params) 1)))"
    );
    assert_eq!(
        sexp("f do |x|\n  -> { x }\nend"),
        "(call _ f (block (params x) (lambda (params) x)))"
    );
    assert_eq!(
        sexp("f do ->(shareable) { shareable } end"),
        "(call _ f (block (params) (lambda (params shareable) shareable)))"
    );
    assert_eq!(
        sexp("f { -> (shareable (Int) -> Int) nil }"),
        "(call _ f (block (params) -> shareable (Int) -> Int nil))"
    );
    assert_eq!(
        errors("f { -> 1 }"),
        vec!["expected a type after `->` (the block's result type) or a lambda"]
    );
}

/// `y := e` and `y: T = e` declare a local in the innermost scope, also
/// where an outer `y` exists; the value is read before the declaration.
#[test]
fn local_declarations() {
    assert_eq!(sexp("y := 1"), "(decl y:= 1)");
    assert_eq!(sexp("y:=1"), "(decl y:= 1)");
    assert_eq!(
        sexp("y = 1\ny := y + 1"),
        "(= y 1)\n(decl y:= (call y + 1))"
    );
    assert_eq!(sexp("y = 1\ny: Int = 2"), "(= y 1)\n(decl y:Int 2)");
    // Not yet a local in its own value: `y` there is a call.
    assert_eq!(sexp("y := y"), "(decl y:= (call _ y))");
    assert_eq!(
        sexp("f { |x| y := x }"),
        "(call _ f (block (params x) (decl y:= x)))"
    );
    // `:==` and `:=~` stay the operators' symbols.
    assert_eq!(sexp("p :==, :=~"), "(call _ p :== :\"=~\")");
    // A name declared in a `case/in` arm or a rescue clause is out of
    // scope after it (a call there); one assigned there stays.
    assert_eq!(
        sexp("case 1\nin Int\n  k := 2\n  j = 3\nend\nk\nj"),
        "(case-in 1 (in Int (decl k:= 2) (= j 3)))\n(call _ k)\nj"
    );
    assert_eq!(
        sexp("begin\n  1\nrescue\n  k := 2\nend\nk"),
        "(begin 1 (rescue (decl k:= 2)))\n(call _ k)"
    );
    // ... unless it was one before.
    assert_eq!(
        sexp("k = 0\ncase 1\nin Int\n  k := 2\nend\nk"),
        "(= k 0)\n(case-in 1 (in Int (decl k:= 2)))\nk"
    );
    assert_eq!(errors("y : = 1"), vec!["expected end of line, found `:`"]);
    assert_eq!(
        errors("@x := 1"),
        vec!["`:=` declares a local variable, not a field: declare `@x` in the class body, or with `@x: T = value` in `initialize`"]
    );
    assert_eq!(
        errors("X := 1"),
        vec!["`:=` declares a local variable: a constant is assigned with `X = value`"]
    );
    assert_eq!(
        errors("a, b := 1, 2"),
        vec!["`:=` declares one local variable; assign several with `a, b = ...`"]
    );
}

/// `::name(...)`: a function call (docs/01 §1). `foo ::bar` passes it,
/// as `foo ::Bar` passes the constant; `x::bar` is a method call.
#[test]
fn function_calls() {
    assert_eq!(sexp("::puts \"x\""), "(call :: puts (str \"x\"))");
    assert_eq!(sexp("::f(1, 2)"), "(call :: f 1 2)");
    assert_eq!(sexp("::loop { 1 }"), "(call :: loop (block (params) 1))");
    assert_eq!(sexp("p ::f"), "(call _ p (call :: f))");
    assert_eq!(sexp("p ::Foo"), "(call _ p ::Foo)");
    assert_eq!(sexp("x = 1\nx::abs"), "(= x 1)\n(call x abs)");
    assert_eq!(sexp("::Integer(\"3\")"), "(call :: Integer (str \"3\"))");
    assert_eq!(sexp("Integer(\"3\")"), "(call _ Integer (str \"3\"))");
    assert_eq!(sexp("p ::Integer"), "(call _ p ::Integer)");
    assert_eq!(sexp("::Foo::Bar"), "::Foo::Bar");
    // A function call is no variable to assign.
    for src in ["::foo = 1", "::x += 1", "::q ||= 4", "::a, ::b = 1, 2"] {
        assert!(!errors(src).is_empty(), "{src}");
    }
}

#[test]
fn procedure_types_as_explicit_type_arguments() {
    // A `(` after a call's `[` starts types when `(` follows the `]`
    // (`method_ref[(Int) -> Int](:fact)`, docs/14 §5); otherwise an index.
    assert_eq!(
        sexp("f[(Int) -> Int](x)"),
        "(call _ f[(Int) -> Int] (call _ x))"
    );
    assert_eq!(
        sexp("f[(Int) -> Int, String](x)"),
        "(call _ f[(Int) -> Int, String] (call _ x))"
    );
    assert_eq!(sexp("a[(1 + 2)]"), "(call (call _ a) [] (call 1 + 2))");
    assert_eq!(sexp("a[(1 + 2)]"), sexp("a[1 + 2]"));
    assert_eq!(sexp("h[(k)]"), sexp("h[k]"));
    assert!(errors("x = a[(1 + 2)]\ny = h[(k)]").is_empty());
}

#[test]
fn block_parameter_defaults_end_at_the_pipe() {
    // A block's parameters take no default (docs/01 §9): the error is that,
    // at the default, whatever it holds. A `|` at the default's own level
    // closes the parameters; inside brackets, parentheses, a block, an
    // interpolation, a body or a ternary's middle it is the operator, and
    // in the default's own parameters and types a union.
    let refused = "a block's parameters take no default: the block's type gives every argument";
    for src in [
        "f { |x = 1| x }",
        "f { |x = (1 | 2)| x }",
        "f { |x = [1 | 2].first| x }",
        "f { |x = g { |y| y | 1 }| x | 8 }",
        "f { |x = \"#{1 | 2}\"| x }",
        "f { |x = 3 > 2 ? 1 : 0| x }",
        "f { |x = foo do |y| y | 1 end| x }",
        "f { |x = -> do 1 | 2 end| x }",
        "f { |x = if c then 1 | 2 else 3 end| x }",
        "f { |x = begin 1 | 2 end| x }",
        "f { |x = true ? 1 | 2 : 3| 1 }",
        "f { |x = [1].map { |y| z: Int | Nil = y; z }| 1 }",
        "f { |x = if a | 2 == 3 then 1 else 2 end| x }",
        "f { |x = case a | 2 when 3 then 1 else 2 end| x }",
        "f { |x = while a | 2 == 0 do end| x }",
        "f { |x = for y in [a | 2] do y end| x }",
    ] {
        let errs = errors(src);
        assert!(
            errs.len() == 1 && errs[0].contains(refused),
            "{src}: {errs:?}"
        );
    }
    assert_eq!(errors("f do |x = 1, y = 2| x end").len(), 2);
    assert!(errors("l = ->(x: Int = 7) { x }")[0]
        .contains("a lambda's parameters take no default: each call gives every argument"));
    // A method's default keeps `|` as the operator, and a block without
    // defaults is as before.
    assert!(errors("def f(x: Int = 1 | 2) -> Int = x").is_empty());
    assert!(errors("f { |x| x | 2 }").is_empty());
    assert_eq!(sexp("a | b"), "(call (call _ a) | (call _ b))");
}

#[test]
fn a_list_names_each_parameter_once() {
    // #1335, #1352: the later of two parameters of one name would silently
    // win; an error at it, whatever the list and the parameters' kinds.
    for (src, name) in [
        ("def initialize(@a: Int, @a: Int); end", "parameter `a`"),
        ("def f(x: Int, x: Int) -> Int = x", "parameter `x`"),
        ("def f(x: Int, *, x: Int) -> Int = x", "parameter `x`"),
        ("def f(x: Int, *x: Int) -> Int = 1", "parameter `x`"),
        ("def f(x: Int, **x: Int) -> Int = 1", "parameter `x`"),
        (
            "def f(b: Int, &b: (Int) -> Int) -> Int = 1",
            "parameter `b`",
        ),
        ("def f a, a\n  a\nend", "parameter `a`"),
        ("f { |a, a| a }", "parameter `a`"),
        ("l = ->(x: Int, x: Int) { x }", "parameter `x`"),
        ("def m[T, T](x: T) -> T = x", "type parameter `T`"),
        ("class P[A, A]\nend", "type parameter `A`"),
        ("module M[A, out A]\nend", "type parameter `A`"),
        ("extension P[T, T]\nend", "type parameter `T`"),
        ("extension P[T, T <: Int]\nend", "type parameter `T`"),
    ] {
        let errs = errors(src);
        let expected = format!("the {name} is named twice in one list: give each its own name");
        assert!(
            errs.len() == 1 && errs[0].contains(&expected),
            "{src}: {errs:?}"
        );
    }
    // Different names, and one name in two lists, are as before.
    assert!(errors("def f[T](x: T, y: T) -> T = x").is_empty());
    assert!(errors("def f(x: Int) -> Int = [1].map { |x| x }.first").is_empty());
}

#[test]
fn a_block_or_lambda_parameter_cannot_be_a_field() {
    // `@x` on a parameter assigns the field in a method's parameter list
    // only (#1320): a block's or a lambda's, a `def_initialize` block's
    // included, is an error at the parameter.
    let block = |x: &str| {
        format!("a block's parameter cannot be `@{x}`: a field is assigned from a method's parameter only; write `|{x}| @{x} = {x}`")
    };
    for (src, x) in [
        ("f { |@x| x }", "x"),
        ("f { |@x: Int| x }", "x"),
        ("f do |a, @k| a end", "k"),
        ("class C\n  static def self.gen -> Void\n    def_initialize(:n) do |@m: String|\n    end\n  end\nend", "m"),
    ] {
        let errs = errors(src);
        assert!(errs.len() == 1 && errs[0].contains(&block(x)), "{src}: {errs:?}");
    }
    // (`-> @x { }` is no lambda at all: its parameters without
    // parentheses are names.)
    let errs = errors("l = ->(@x: Int) { x }");
    assert!(
        errs.len() == 1
            && errs[0].contains("a lambda's parameter cannot be `@x`: a field is assigned from a method's parameter only; write `->(x) { @x = x }`"),
        "{errs:?}"
    );
    // A method's `@x` parameter is as before.
    assert!(errors("class C\n  var @x: Int = 0\n  def set(@x: Int); end\nend").is_empty());
}

fn warnings(src: &str) -> Vec<String> {
    parse(src)
        .diagnostics
        .into_iter()
        .filter(|d| !d.is_error())
        .map(|d| d.message)
        .collect()
}

#[test]
fn implicit_it() {
    // A block declaring no parameters whose body says `it` takes it as
    // its one parameter.
    assert_eq!(
        sexp("xs.map { it * 2 }"),
        "(call (call _ xs) map (block (params it) (call it * 2)))"
    );
    assert_eq!(
        sexp("xs.each do puts it end"),
        "(call (call _ xs) each (block (params it) (call _ puts it)))"
    );
    let parsed = parse("xs.map { it }");
    let ast = format!("{:?}", parsed.program);
    assert!(ast.contains("implicit: true"), "{ast}");
    // Without `it`, no parameter; outside a block, `it` is a call; a local
    // `it` wins; `it(...)` and `it x` are calls.
    assert_eq!(
        sexp("xs.map { 1 }"),
        "(call (call _ xs) map (block (params) 1))"
    );
    assert_eq!(sexp("it"), "(call _ it)");
    assert!(sexp("xs.map { def f\n  it\nend }").contains("(call _ it)"));
    assert_eq!(
        sexp("it = 1\nxs.map { it }"),
        "(= it 1)\n(call (call _ xs) map (block (params) it))"
    );
    assert_eq!(
        sexp("xs.map { it(1) }"),
        "(call (call _ xs) map (block (params) (call _ it 1)))"
    );
    // A nested block's `it` is its own.
    assert_eq!(
        sexp("a.each { |x| b.map { it + x } }"),
        "(call (call _ a) each (block (params x) (call (call _ b) map (block (params it) (call it + x)))))"
    );
    assert!(warnings("a.each { |x| b.map { it + x } }").is_empty());
    // Not in a block with parameters, nor in a lambda.
    assert_eq!(
        errors("xs.each { |x| p it }"),
        ["`it` is not available in a block with parameters; use `x`"]
    );
    assert_eq!(
        errors("f = -> { it }"),
        ["`it` is not available in a lambda: a lambda declares its parameters (`->(x) { ... }`)"]
    );
    assert_eq!(
        errors("a.each { f = -> { it } }"),
        ["`it` is not available in a lambda: a lambda declares its parameters (`->(x) { ... }`)"]
    );
    // An inner block's `it` hides an enclosing block's, wherever the
    // enclosing one says it.
    let hidden = "`it` here is the inner block's argument and hides the enclosing block's `it`; give one of them a parameter";
    assert_eq!(warnings("a.each { p it; b.each { p it } }"), [hidden]);
    assert_eq!(warnings("a.each { b.each { p it }; p it }"), [hidden]);
    assert_eq!(
        warnings("a.each { b.each { |y| c.each { p it } }; p it }"),
        [hidden]
    );
    assert!(warnings("a.each { b.each { p it } }").is_empty());
    // `||` declares the block parameterless: no `it`.
    assert_eq!(
        errors("xs.map { || it }"),
        ["`it` is not available in a block declared with `||`: declare its parameter (`|x|`)"]
    );
    // The shorthands `f(it:)`, `{it:}` and a pin `^it` say `it` too.
    assert_eq!(
        sexp("xs.map { f(it:) }"),
        "(call (call _ xs) map (block (params it) (call _ f it: it)))"
    );
    assert!(sexp("xs.map { {it:} }").contains("(params it)"));
    assert!(sexp("xs.map { case 1\nin ^it then 2\nend }").contains("(params it)"));
    // A syntax error in a `def` inside a block leaves no scope behind.
    let _ = parse("xs.map { def f(\n }\nit");
    // A `def` inside starts afresh.
    assert!(errors("a.each { p it; class C\n  def f\n    it\n  end\nend }").is_empty());
}

#[test]
fn it_operator_hints() {
    // `it -1` in a block declaring no parameters calls a method `it`: a
    // hint for the error if there is none.
    let hints = |src: &str| -> Vec<String> {
        parse(src)
            .program
            .it_hints
            .into_iter()
            .map(|(_, h)| h)
            .collect()
    };
    assert_eq!(
        hints("xs.map { it -1 }"),
        ["`it -1` calls a method `it`; for the block's argument write `it - 1`"]
    );
    assert_eq!(
        hints("xs.map { it [0] }"),
        ["`it [0]` calls a method `it`; for the block's argument write `it[0]`"]
    );
    assert_eq!(
        hints("xs.map { it *2 }"),
        ["`it *2` calls a method `it`; for the block's argument write `it * 2`"]
    );
    // Not for `it - 1`, `it(1)`, `it x`, nor outside such a block.
    assert!(hints("xs.map { it - 1 }\nxs.map { it(1) }\nxs.map { it x }").is_empty());
    assert!(hints("it -1\nxs.each { |y| it -1 }").is_empty());
    assert_eq!(
        hints("xs.map { it -x }"),
        ["`it -x` calls a method `it`; for the block's argument write `it - x`"]
    );
    // Nor when the argument is no operand (a lambda, a regexp, `%w[]`, a
    // block pass), spans lines, or the call takes a block.
    assert!(hints("xs.map { it ->(x: Int) { x } }\nxs.map { it /2/ }\nxs.map { it %w[a b] }\nxs.map { it &:to_s }").is_empty());
    assert!(hints("xs.map { it -foo(1,\n  2) }\nxs.map { it -1 do\n  3\nend }").is_empty());
    assert!(hints("xs.map { it <<~EOS }\n  text\nEOS\n").is_empty());
}

#[test]
fn keyword_arguments_go_last() {
    // A positional argument or `*splat` after a keyword argument or
    // `**splat` is an error, as in Ruby.
    let msg = "positional argument after a keyword argument; keyword arguments go last";
    for src in [
        "g(a: 1, 2)",
        "g a: 1, 2",
        "g(b: 1, *xs)",
        "g(**h, 1)",
        "x.g(1, a: 2, 3)",
        "h[a: 1, 2]",
        "super(a: 1, 2)",
        "yield a: 1, 2",
    ] {
        let errs = errors(src);
        assert_eq!(errs.len(), 1, "for {src:?}: {errs:?}");
        assert!(errs[0].contains(msg), "for {src:?}: {errs:?}");
    }
    // Keywords, `**splat` and a block after the positional ones are fine.
    for src in [
        "g(2, b: \"x\")",
        "g 2, b: 1",
        "g(*xs, **h, &blk)",
        "g(1, a: 2, **h)",
        "g(a: 1) { 2 }",
    ] {
        assert!(errors(src).is_empty(), "for {src:?}: {:?}", errors(src));
    }
}
