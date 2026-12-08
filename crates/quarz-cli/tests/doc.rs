//! `quarz doc` and the examples in documentation comments
//! (docs/13-doc-comments.md): the API of `doc_cmd/app` as text, JSON and
//! HTML, `--check` and `--missing`, the examples run by `quarz test`
//! (passing, failing, not compiling, in a library), and a script's.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU32, Ordering};

fn app() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/doc_cmd/app")
}

fn quarz_in(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_quarz"))
        .args(args)
        .current_dir(dir)
        .output()
        .expect("run quarz")
}

fn stdout(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn expected(name: &str) -> String {
    std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/doc_cmd")
            .join(name),
    )
    .unwrap()
}

/// A temporary directory.
struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

impl Dir {
    fn new() -> Dir {
        static N: AtomicU32 = AtomicU32::new(0);
        let dir = std::env::temp_dir().join(format!(
            "quarz-doc-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        Dir(dir)
    }

    fn write(&self, rel: &str, text: &str) {
        let path = self.0.join(rel);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
}

#[test]
fn the_api_as_text() {
    let out = quarz_in(&app(), &["doc"]);
    assert!(out.status.success(), "{}", stderr(&out));
    assert_eq!(stdout(&out), expected("listing.out"));
    // A trailing comment documents nothing; `:nodoc:` hides.
    assert!(!stdout(&out).contains("debug_dump"));
    let out = quarz_in(&app(), &["doc", "Stack#pop"]);
    assert_eq!(stdout(&out), expected("pop.out"));
    let out = quarz_in(&app(), &["doc", "Stack.new"]);
    assert_eq!(
        stdout(&out),
        "Stack.new  def self.new(items: Array[T] = …) -> Stack[T]\n\n  An empty stack, or one holding items.\n"
    );
    let out = quarz_in(&app(), &["doc", "LIMIT"]);
    assert_eq!(
        stdout(&out),
        "LIMIT: Int\n\n  The largest stack size this program makes.\n"
    );
    // The standard library's names are found from a cog too.
    let out = quarz_in(&app(), &["doc", "JSON.parse"]);
    assert!(
        stdout(&out)
            .contains("def self.parse(text: String, *, max_nesting: Int = …) -> JSON::Value"),
        "{}",
        stdout(&out)
    );
    let out = quarz_in(&app(), &["doc", "Stack#nope"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(stderr(&out).contains("no documentation for `Stack#nope`"));
}

#[test]
fn check_and_missing() {
    let out = quarz_in(&app(), &["doc", "--check"]);
    assert!(out.status.success(), "{}", stderr(&out));
    let out = quarz_in(&app(), &["doc", "--missing"]);
    assert_eq!(out.status.code(), Some(1));
    let err = stderr(&out);
    for name in ["Point#x", "Point#y", "Stack#empty?", "Suit::Spades"] {
        assert!(
            err.contains(&format!("`{name}` has no documentation comment")),
            "{err}"
        );
    }
    assert!(!err.contains("Stack#size"), "{err}");
    let d = Dir::new();
    // (#881) A bracket names, a code span is code: `NOWAIT` and
    // `Nope2` warn of nothing, nor do `[sic]`, `a[i]` or `Array[Nope3]`.
    d.write("bad.qz", "# See [Nope#x] and [#size], [Array#push], [T], `NOWAIT`, `Nope2`, [sic], a[i], Array[Nope3].\n#\n# ```\n# puts 1 # => 1\n# ```\nclass Bag\n  # Unclosed:\n  #\n  # ```\n  # 1\n  def size -> Int = 0\nend\n");
    let out = quarz_in(&d.0, &["doc", "bad.qz", "--check"]);
    assert_eq!(out.status.code(), Some(1));
    let err = stderr(&out);
    assert!(
        err.contains("bad.qz:1: warning: `[Nope#x]` (in the doc of `Bag`) names nothing"),
        "{err}"
    );
    assert!(err.contains("`# =>` after `puts` or `print`"), "{err}");
    assert!(
        err.contains("bad.qz:7: warning: a code fence in the doc of `Bag#size` is not closed"),
        "{err}"
    );
    for quiet in [
        "#size",
        "Array#push",
        "T",
        "NOWAIT",
        "Nope2",
        "sic",
        "i",
        "Nope3",
    ] {
        assert!(
            !err.contains(&format!("`[{quiet}]`")) && !err.contains(&format!("`{quiet}`")),
            "{quiet}: {err}"
        );
    }
    assert_eq!(err.matches("names nothing").count(), 1, "{err}");
}

/// #881: `--convert-links` turns the code spans that link into brackets,
/// leaves the others and lists those it cannot convert, and the pages
/// then link as before. A README span that links on the root module's
/// page only (#920) is left, listed with the full name to write.
#[test]
fn convert_links_turns_linking_spans_into_brackets() {
    let d = Dir::new();
    d.write("Cog.toml", "[cog]\nname = \"bags\"\nversion = \"0.1.0\"\n");
    d.write("README.md", "See `Bags::Bag`, `Bag` and `NOWAIT`.\n");
    d.write(
        "src/bag.qz",
        "# A bag: `#size`, `size`, `Array#[]`, `x + 1`, `NOWAIT`, a`Bag`,\n# `Bag`(1) and `Bag\n# #size`.\nclass Bag\n  # The count; see `Bag`.\n  def size -> Int = 0\nend\n",
    );
    let out = quarz_in(&d.0, &["doc", "--convert-links"]);
    assert!(out.status.success(), "{}", stderr(&out));
    let err = stderr(&out);
    assert!(
        err.contains("converted 5 code span(s) in 2 file(s)"),
        "{err}"
    );
    for left in [
        "src/bag.qz:1: `Bag` follows a word character",
        "src/bag.qz:2: `Bag` is followed by a parenthesis",
        "README.md:1: `Bag` links on the page of `Bags` only, not on the front page: write [Bags::Bag]",
    ] {
        assert!(err.contains(left), "{left}: {err}");
    }
    let src = std::fs::read_to_string(d.0.join("src/bag.qz")).unwrap();
    assert!(
        src.starts_with("# A bag: [#size], [size], [Array#\\[\\]], `x + 1`, `NOWAIT`, a`Bag`,\n# `Bag`(1) and `Bag\n# #size`.\nclass Bag\n  # The count; see [Bag].\n"),
        "{src}"
    );
    assert_eq!(
        std::fs::read_to_string(d.0.join("README.md")).unwrap(),
        "See [Bags::Bag], `Bag` and `NOWAIT`.\n"
    );
    // The brackets link, as the spans did before #881; the spans left
    // are code.
    let site = d.0.join("site");
    let out = quarz_in(&d.0, &["doc", "--html", "-o", site.to_str().unwrap()]);
    assert!(out.status.success(), "{}", stderr(&out));
    let index = std::fs::read_to_string(site.join("index.html")).unwrap();
    assert!(
        index.contains("<p>See <a href=\"Bags--Bag.html\"><code>Bags::Bag</code></a>, <code>Bag</code> and <code>NOWAIT</code>.</p>"),
        "{index}"
    );
    let bag = std::fs::read_to_string(site.join("Bags--Bag.html")).unwrap();
    assert!(
        bag.contains("A bag: <a href=\"Bags--Bag.html#method-size\"><code>#size</code></a>, <a href=\"Bags--Bag.html#method-size\"><code>size</code></a>, <a href=\"https://api.quarz.dev/Array.html#method-"),
        "{bag}"
    );
    assert!(
        bag.contains("<code>x + 1</code>, <code>NOWAIT</code>, a<code>Bag</code>"),
        "{bag}"
    );
    let out = quarz_in(&d.0, &["doc", "--check"]);
    assert!(out.status.success(), "{}", stderr(&out));
}

#[test]
fn json() {
    let out = quarz_in(&app(), &["doc", "--json"]);
    assert!(out.status.success(), "{}", stderr(&out));
    let text = stdout(&out);
    assert!(text.starts_with("[\n") && text.ends_with("]\n"), "{text}");
    assert!(text.contains("\"name\": \"Stack#pop\""), "{text}");
    assert!(
        text.contains("\"signature\": \"def pop -> [Stack[T], T]\""),
        "{text}"
    );
    assert!(
        text.contains("\"summary\": \"The stack without its top, and the top.\""),
        "{text}"
    );
}

#[test]
fn html() {
    let d = Dir::new();
    let site = d.0.join("site");
    let out = quarz_in(&app(), &["doc", "--html", "-o", site.to_str().unwrap()]);
    assert!(out.status.success(), "{}", stderr(&out));
    for f in [
        "index.html",
        "Stack.html",
        "Stack--Empty.html",
        "Point.html",
        "Shout.html",
        "Suit.html",
        "style.css",
        "search.js",
        "search-index.js",
    ] {
        assert!(site.join(f).is_file(), "{f}");
    }
    let index = std::fs::read_to_string(site.join("index.html")).unwrap();
    // The README is the front page, its HTML shown as text.
    assert!(
        index.contains("&lt;script&gt;alert(1)&lt;/script&gt;"),
        "{index}"
    );
    assert!(!index.contains("<script>alert"), "{index}");
    assert!(
        index.contains("<a href=\"Stack.html#method-pop\"><code>Stack#pop</code></a>"),
        "{index}"
    );
    // (A standard library class links to api.quarz.dev, #448.)
    assert!(
        index.contains("<code>LIMIT: <a href=\"https://api.quarz.dev/Int.html\">Int</a></code>"),
        "{index}"
    );
    let stack = std::fs::read_to_string(site.join("Stack.html")).unwrap();
    assert!(
        stack.contains("<h1><code>class Stack[T]</code></h1>"),
        "{stack}"
    );
    assert!(stack.contains("id=\"method-pop\""), "{stack}");
    assert!(stack.contains("id=\"class-method-new\""), "{stack}");
    assert!(
        stack.contains("<a href=\"Stack--Empty.html\"><code>Empty</code></a>"),
        "{stack}"
    );
    assert!(!stack.contains("debug_dump"), "{stack}");
    // The list of pages folds, closed at first on a narrow screen: search
    // results stay outside it, and the script that folds it follows it.
    assert!(
        stack.contains(
            "<ul id=\"results\"></ul>\n<details id=\"pages\" open>\n<summary>Classes and modules</summary>"
        ),
        "{stack}"
    );
    assert!(
        stack.contains("</details>\n<script>(function () { var narrow = window.matchMedia(\"(max-width: 48rem)\")"),
        "{stack}"
    );
    let point = std::fs::read_to_string(site.join("Point.html")).unwrap();
    assert!(point.contains("<p class=\"admonition note\">"), "{point}");
    let index_js = std::fs::read_to_string(site.join("search-index.js")).unwrap();
    assert!(
        index_js.contains("[\"Stack#pop\",\"Stack.html#method-pop\"]"),
        "{index_js}"
    );
}

#[test]
fn examples_run_with_the_tests() {
    let out = quarz_in(&app(), &["test"]);
    assert!(out.status.success(), "{}{}", stdout(&out), stderr(&out));
    assert!(
        stdout(&out).contains("3 tests, 6 assertions, 0 failures, 0 errors"),
        "{}",
        stdout(&out)
    );
    let out = quarz_in(&app(), &["test", "--list"]);
    assert_eq!(
        stdout(&out),
        "Point#example 1\nString#shout#example 1\nStack#example 1\n"
    );
    let out = quarz_in(&app(), &["test", "--release"]);
    assert!(
        stdout(&out).contains("3 tests, 6 assertions, 0 failures, 0 errors"),
        "{}{}",
        stdout(&out),
        stderr(&out)
    );
}

#[test]
fn failing_and_broken_examples() {
    let d = Dir::new();
    d.write("Cog.toml", "[cog]\nname = \"calc\"\nversion = \"0.1.0\"\n");
    d.write("src/main.qz", "p Calc.add(1, 2)\n");
    d.write(
        "src/calc.qz",
        "# Sums.\n#\n# ```\n# Calc.add(1, 2)   # => 4\n# Calc.add(2, 2)   # => 4\n# ```\n#\n# ```quarz no_run\n# loop { sleep(1.seconds) }\n# ```\n#\n# ```text\n# not Quarz\n# ```\nmodule Calc\n  # Adds.\n  def self.add(a: Int, b: Int) -> Int = a + b\nend\n",
    );
    let out = quarz_in(&d.0, &["test"]);
    assert_eq!(out.status.code(), Some(1));
    let text = stdout(&out);
    assert!(
        text.contains("2 tests, 1 assertions, 1 failures, 0 errors"),
        "{text}"
    );
    assert!(text.contains("calc.qz:4: expected => 4, was 3"), "{text}");
    // A compile error is reported at its line in the comment.
    d.write(
        "src/calc.qz",
        "# Sums.\n#\n# ```\n# x = 1\n# Calc.nope(x)\n# ```\nmodule Calc\n  # Adds.\n  def self.add(a: Int, b: Int) -> Int = a + b\nend\n",
    );
    let out = quarz_in(&d.0, &["test"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(
        stderr(&out).contains("calc.qz:5: error: undefined method `nope`")
            && stderr(&out).contains("(in an example)"),
        "{}",
        stderr(&out)
    );
    let out = quarz_in(&d.0, &["test", "--no-doc"]);
    assert!(stderr(&out).contains("no test files"), "{}", stderr(&out));
}

#[test]
fn a_library_example_names_the_module() {
    let d = Dir::new();
    d.write("Cog.toml", "[cog]\nname = \"mathx\"\nversion = \"0.1.0\"\n");
    d.write(
        "src/mathx.qz",
        "# The square of `x`.\n#\n# ```\n# Mathx.square(3)   # => 9\n# ```\npublic def square(x: Int) -> Int = x * x\n\n# A pair.\n#\n# ```\n# Mathx::Pair.new(1, 2).b   # => 2\n# ```\ndata Pair = (a: Int, b: Int)\n",
    );
    d.write("test/mathx_test.qz", "class MathxTest < Test::Case\n  def test_square\n    assert_equal(4, Mathx.square(2))\n  end\nend\n");
    let out = quarz_in(&d.0, &["test"]);
    assert!(out.status.success(), "{}{}", stdout(&out), stderr(&out));
    assert!(
        stdout(&out).contains("3 tests, 3 assertions, 0 failures"),
        "{}",
        stdout(&out)
    );
    // The root module's functions are documented, and their examples run.
    let out = quarz_in(&d.0, &["test", "--doc"]);
    assert!(
        stdout(&out).contains("2 tests, 2 assertions, 0 failures"),
        "{}",
        stdout(&out)
    );
    let out = quarz_in(&d.0, &["doc"]);
    assert!(stdout(&out).contains("module Mathx"), "{}", stdout(&out));
    assert!(
        stdout(&out).contains("  Mathx.square  The square of x."),
        "{}",
        stdout(&out)
    );
    let out = quarz_in(&d.0, &["doc", "Mathx::Pair"]);
    assert!(
        stdout(&out).starts_with("data Mathx::Pair(a: Int, b: Int)"),
        "{}{}",
        stdout(&out),
        stderr(&out)
    );
}

/// #809 (E1): an example is declared after the program (an extra unit of
/// `quarz test`): its extension may not change how a `data` type the
/// program holds in place is laid out. Refused at the example, with its
/// own remedy; the same extension in the program's file is accepted.
#[test]
fn an_examples_extension_that_would_change_a_layout_is_refused() {
    let d = Dir::new();
    let lib = "module Loose\n  override def ==(other: Object) -> Bool = true\n  override def hash -> Int = 0\nend\ndata D = (x: Int)\ndata E = (d: D, n: Int)\n# Doubling.\n#\n# ```\n# extension D\n#   include Loose\n# end\n# Lib.twice(2)   # => 4\n# ```\nmodule Lib\n  def self.twice(x: Int) -> Int = x * 2\nend\n";
    d.write("lib.qz", lib);
    d.write("lib_test.qz", "require_relative \"lib\"\n\nclass LibTest < Test::Case\n  def test_e\n    assert_equal(true, E.new(D.new(1), 3) == E.new(D.new(2), 3))\n  end\nend\n");
    let out = quarz_in(&d.0, &["test", "lib_test.qz"]);
    assert!(!out.status.success());
    assert!(
        stderr(&out).contains("lib.qz:10: error: `include Loose` in `extension D` would make `D` compared and hashed by `Loose#==`, but `D` is already stored in place in the field `@d` of `E`: an extension that changes how a `data` type is compared must be declared in the program, not in an example"),
        "{}",
        stderr(&out)
    );
    // In the program, the extension is seen before `E` is laid out.
    d.write(
        "lib.qz",
        &lib.replace("# extension D\n#   include Loose\n# end\n", "")
            .replace("data E = ", "extension D\n  include Loose\nend\ndata E = "),
    );
    let out = quarz_in(&d.0, &["test", "lib_test.qz"]);
    assert!(
        stdout(&out).contains("2 tests, 2 assertions, 0 failures"),
        "{}{}",
        stdout(&out),
        stderr(&out)
    );
}

#[test]
fn a_scripts_examples() {
    let d = Dir::new();
    d.write("lib.qz", "# Twice `x`.\n#\n# ```\n# twice(2)  # => 4\n# ```\nmodule Lib\n  # Twice.\n  #\n  # ```\n  # Lib.twice(2)   # => 4\n  # ```\n  def self.twice(x: Int) -> Int = x * 2\nend\n");
    d.write("lib_test.qz", "require_relative \"lib\"\n\nclass LibTest < Test::Case\n  def test_twice\n    assert_equal(6, Lib.twice(3))\n  end\nend\n");
    // The module's example calls `twice` bare: an error, at its line.
    let out = quarz_in(&d.0, &["test", "lib_test.qz"]);
    assert!(
        stderr(&out).contains("lib.qz:4: error: undefined"),
        "{}",
        stderr(&out)
    );
    d.write("lib.qz", "# Doubling.\nmodule Lib\n  # Twice.\n  #\n  # ```\n  # Lib.twice(2)   # => 4\n  # ```\n  def self.twice(x: Int) -> Int = x * 2\nend\n");
    let out = quarz_in(&d.0, &["test", "lib_test.qz"]);
    assert!(
        stdout(&out).contains("2 tests, 2 assertions, 0 failures"),
        "{}{}",
        stdout(&out),
        stderr(&out)
    );
    let out = quarz_in(&d.0, &["doc", "lib.qz", "Lib.twice"]);
    assert_eq!(
        stdout(&out),
        "Lib.twice  def self.twice(x: Int) -> Int\n\n  Twice.\n\n      Lib.twice(2)   # => 4\n"
    );
}

#[test]
fn checks_on_any_statement() {
    let d = Dir::new();
    d.write(
        "e.qz",
        "# Checks.\n#\n# ```\n# [1, 2,\n#  3].sum # => 6\n# [1, 2,\n#  3].sum\n# # => 6\n# # a comment\n# [1, 2].map do |x|\n#   x * 2\n# end # => [2, 4]\n# LIMIT2 = 5 # => 5\n# s = 'a # => b'\n# s.size # => 8\n# \"\\\\\".size # => 1\n# /\"/.source # => \"\\\"\"\n# x = 1; y = 2 # => 2\n# raise ArgumentError.new(\"x\") # raises ArgumentError\n# ```\nmodule M\nend\n",
    );
    d.write("e_test.qz", "require_relative \"e\"\n");
    let out = quarz_in(&d.0, &["test", "e_test.qz"]);
    assert!(
        stdout(&out).contains("1 tests, 9 assertions, 0 failures, 0 errors"),
        "{}{}",
        stdout(&out),
        stderr(&out)
    );
    assert!(!stderr(&out).contains("warning"), "{}", stderr(&out));
    // A check that does not hold is reported, wherever its quotes are.
    d.write(
        "w.qz",
        "# Wrong.\n#\n# ```\n# \"\\\\\".size # => 99\n# ```\nmodule W\nend\n",
    );
    d.write("w_test.qz", "require_relative \"w\"\n");
    let out = quarz_in(&d.0, &["test", "w_test.qz"]);
    assert!(
        stdout(&out).contains("w.qz:4: expected => 99, was 1"),
        "{}",
        stdout(&out)
    );
}

#[test]
fn edge_cases_of_the_output() {
    let d = Dir::new();
    // Constants alone: valid JSON.
    d.write("k.qz", "# Limit.\nLIMIT = 3\np LIMIT\n");
    let out = quarz_in(&d.0, &["doc", "k.qz", "--json"]);
    assert_eq!(
        stdout(&out).split_whitespace().collect::<String>(),
        "[{\"doc\":\"Limit.\",\"kind\":\"constant\",\"location\":\"k.qz:2\",\"name\":\"LIMIT\",\"signature\":\"LIMIT:Int\",\"summary\":\"Limit.\"}]"
    );
    // `:nodoc:` on a constant and a variant; a shebang is no doc; a
    // `javascript:` link goes nowhere.
    d.write(
        "n.qz",
        "#!/usr/bin/env quarz\n# A [link](javascript:alert(1)) and [one](https://example.com).\nmodule N\n  # :nodoc:\n  HIDDEN = 1\n  SHOWN = 2\nend\n\n# Colors.\nenum Color\n  # :nodoc:\n  variant Hidden\n  variant Red\nend\n",
    );
    let out = quarz_in(&d.0, &["doc", "n.qz"]);
    let text = stdout(&out);
    assert!(
        text.contains("N::SHOWN") && !text.contains("HIDDEN"),
        "{text}"
    );
    assert!(
        text.contains("Color::Red") && !text.contains("Color::Hidden"),
        "{text}"
    );
    d.write("s.qz", "#!/usr/bin/env quarz\nclass Shebang\nend\n");
    let out = quarz_in(&d.0, &["doc", "s.qz"]);
    assert_eq!(stdout(&out), "class Shebang  \n");
    let site = d.0.join("site");
    let out = quarz_in(
        &d.0,
        &["doc", "n.qz", "--html", "-o", site.to_str().unwrap()],
    );
    assert!(out.status.success(), "{}", stderr(&out));
    let n = std::fs::read_to_string(site.join("N.html")).unwrap();
    assert!(n.contains("<a href=\"#\">link</a>"), "{n}");
    assert!(n.contains("<a href=\"https://example.com\">one</a>"), "{n}");
    // `:ditto:` holds for a method looked up by name.
    let out = quarz_in(&d.0, &["doc", "Int#ceil"]);
    assert!(
        stdout(&out).contains("Rounding to a negative number of digits"),
        "{}",
        stdout(&out)
    );
}

/// A `:nodoc:` module a type includes is not listed on the type's page
/// (text and HTML), unless `--private` (#864).
#[test]
fn a_nodoc_module_is_not_among_the_includes() {
    let d = Dir::new();
    d.write(
        "n.qz",
        "# :nodoc:\nmodule Helpers\n  private def twice(x: Int) -> Int = x * 2\nend\n\n# A public class.\nclass Shown\n  include Helpers\n  include Comparable[Shown]\n\n  def <=>(other: Shown) -> Int = 0\nend\n",
    );
    let out = quarz_in(&d.0, &["doc", "n.qz", "Shown"]);
    assert!(
        stdout(&out).starts_with("class Shown\n  include Comparable[Shown]\n"),
        "{}",
        stdout(&out)
    );
    let out = quarz_in(&d.0, &["doc", "n.qz", "Shown", "--private"]);
    assert!(
        stdout(&out).starts_with("class Shown\n  include Helpers, Comparable[Shown]\n"),
        "{}",
        stdout(&out)
    );
    let site = d.0.join("site");
    let out = quarz_in(
        &d.0,
        &["doc", "n.qz", "--html", "-o", site.to_str().unwrap()],
    );
    assert!(out.status.success(), "{}", stderr(&out));
    let page = std::fs::read_to_string(site.join("Shown.html")).unwrap();
    assert!(
        page.contains("<p>include <a ") && !page.contains("Helpers"),
        "{page}"
    );
}

/// A `:nodoc:` superclass is still named in a class's signature, in the
/// text, the HTML and `--json` (docs/13 §2, #865).
#[test]
fn a_nodoc_superclass_is_named_in_the_signature() {
    let d = Dir::new();
    d.write(
        "n.qz",
        "# :nodoc:\nclass Base\n  # Hi.\n  def hi -> Int = 1\nend\n\n# A public class.\nclass Shown < Base\nend\n",
    );
    let out = quarz_in(&d.0, &["doc", "n.qz", "Shown"]);
    assert!(
        stdout(&out).starts_with("class Shown < Base\n"),
        "{}",
        stdout(&out)
    );
    let out = quarz_in(&d.0, &["doc", "n.qz", "--json"]);
    assert!(
        stdout(&out).contains("\"signature\": \"class Shown < Base\""),
        "{}",
        stdout(&out)
    );
    let site = d.0.join("site");
    let out = quarz_in(
        &d.0,
        &["doc", "n.qz", "--html", "-o", site.to_str().unwrap()],
    );
    assert!(out.status.success(), "{}", stderr(&out));
    let page = std::fs::read_to_string(site.join("Shown.html")).unwrap();
    assert!(page.contains("class Shown &lt; Base"), "{page}");
}

#[test]
fn checks_that_go_where_they_can_and_cannot() {
    let d = Dir::new();
    let run = |code: &str| {
        let body: String = code.lines().map(|l| format!("# {l}\n")).collect();
        d.write(
            "z.qz",
            &format!("# Ex.\n#\n# ```\n{body}# ```\nmodule Z\nend\n"),
        );
        d.write("z_test.qz", "require_relative \"z\"\n");
        let out = quarz_in(&d.0, &["test", "z_test.qz"]);
        format!("{}{}", stdout(&out), stderr(&out))
    };
    // A declaration sharing a line with a statement; a heredoc.
    let out = run("X = 1; X # => 1\ndef ff -> Int = 1; ff # => 1\ns = <<~EOS # => \"hi\\n\"\n  hi\nEOS\ns.size # => 3");
    assert!(out.contains("1 tests, 4 assertions, 0 failures"), "{out}");
    // A check inside a block, or on a block's first line, checks nothing:
    // an error at its line.
    let out = run("a = 1\n[1].each do |x|\n  x + 1\n  # => 2\nend");
    assert!(
        out.contains("z.qz:7: error: a check (`# =>`, `# raises`) goes at the end"),
        "{out}"
    );
    let out = run("[1].map do |x| # => [2]\n  x * 2\nend");
    assert!(out.contains("z.qz:4: error: a check"), "{out}");
    let out = run("A = Integer.parse(\"x\") # raises ArgumentError");
    assert!(
        out.contains("z.qz:4: error: `# raises` goes after a statement, not a declaration"),
        "{out}"
    );
}

#[test]
fn a_librarys_root_and_extension_methods() {
    let d = Dir::new();
    d.write("Cog.toml", "[cog]\nname = \"mathx\"\nversion = \"0.1.0\"\n");
    d.write("README.md", "# mathx\n\nSquares.\n");
    d.write(
        "src/mathx.qz",
        "# The square.\npublic def square(x: Int) -> Int = x * x\n",
    );
    // The root module has no declaration to document: not missing.
    let out = quarz_in(&d.0, &["doc", "--missing"]);
    assert!(out.status.success(), "{}", stderr(&out));
    let out = quarz_in(&d.0, &["doc", "--json"]);
    assert!(!stdout(&out).contains("<prelude>"), "{}", stdout(&out));
    let site = d.0.join("site");
    quarz_in(&d.0, &["doc", "--html", "-o", site.to_str().unwrap()]);
    let page = std::fs::read_to_string(site.join("Mathx.html")).unwrap();
    assert!(
        page.contains("<p>Squares.</p>") && !page.contains("prelude"),
        "{page}"
    );
    let out = quarz_in(&app(), &["doc", "String#shout"]);
    assert!(
        stdout(&out).starts_with("String#shout  def shout -> String\n  (extension String)"),
        "{}",
        stdout(&out)
    );
}

#[test]
fn abstract_methods_and_headings_in_docs() {
    let d = Dir::new();
    d.write(
        "s.qz",
        "# A shape.\n#\n# ## Kinds\n#\n# Circles.\nabstract class Shape\n  # The area.\n  #\n  # ## Raises\n  #\n  # Nothing.\n  abstract def area -> Float\nend\n# A circle.\nclass Circle < Shape\n  def area -> Float = 1.0\nend\n",
    );
    // The signature says `abstract`, the listing marks it.
    let out = quarz_in(&d.0, &["doc", "s.qz"]);
    assert!(
        stdout(&out).contains("  Shape#area  (abstract) The area.\n"),
        "{}",
        stdout(&out)
    );
    let out = quarz_in(&d.0, &["doc", "s.qz", "Shape#area"]);
    assert!(
        stdout(&out).contains("abstract def area -> Float"),
        "{}",
        stdout(&out)
    );
    let out = quarz_in(&d.0, &["doc", "--json", "s.qz"]);
    assert!(
        stdout(&out).contains("\"abstract\": true, \"doc\": \"The area."),
        "{}",
        stdout(&out)
    );
    let site = d.0.join("site");
    quarz_in(
        &d.0,
        &["doc", "--html", "-o", site.to_str().unwrap(), "s.qz"],
    );
    let shape = std::fs::read_to_string(site.join("Shape.html")).unwrap();
    assert!(
        shape.contains(
            "<code>abstract def area -&gt; <a href=\"https://api.quarz.dev/Float.html\">Float</a></code>"
        ),
        "{shape}"
    );
    // A heading in a member's doc is below its signature (`<h4>`), one in
    // the page's own doc below the page's sections (`<h3>`).
    assert!(shape.contains("<h4>Raises</h4>"), "{shape}");
    assert!(shape.contains("<h3>Kinds</h3>"), "{shape}");
    // The implementation without a doc shows the abstract one's, from Shape.
    let circle = std::fs::read_to_string(site.join("Circle.html")).unwrap();
    assert!(
        circle.contains("<p>The area.</p>")
            && circle.contains("from <a href=\"Shape.html\">Shape</a>"),
        "{circle}"
    );
}

#[test]
fn functions_are_not_methods() {
    // Kernel's functions: `Kernel.puts`, found by every spelling.
    for name in ["Kernel.puts", "Kernel#puts", "::puts", "puts"] {
        let out = quarz_in(&app(), &["doc", name]);
        assert!(
            stdout(&out).starts_with("Kernel.puts  def puts(*args: Object) -> Void\n  (function)"),
            "{name}: {}",
            stdout(&out)
        );
    }
    let out = quarz_in(&app(), &["doc", "--std"]);
    assert!(
        stdout(&out).contains("\n  Kernel.puts  ") && !stdout(&out).contains("Kernel#"),
        "{}",
        stdout(&out)
    );
    // A library's public functions, `Mathx.square`, under Functions; a
    // private one only with `--private`, by its name alone.
    let d = Dir::new();
    d.write("Cog.toml", "[cog]\nname = \"mathx\"\nversion = \"0.1.0\"\n");
    d.write(
        "src/mathx.qz",
        "# The square.\npublic def square(x: Int) -> Int = helper(x) * x\n# A helper.\ndef helper(x: Int) -> Int = x\n",
    );
    let out = quarz_in(&d.0, &["doc"]);
    assert!(
        stdout(&out).contains("  Mathx.square  The square.") && !stdout(&out).contains("helper"),
        "{}",
        stdout(&out)
    );
    let out = quarz_in(&d.0, &["doc", "--private"]);
    assert!(
        stdout(&out).contains("\n  helper  A helper."),
        "{}",
        stdout(&out)
    );
    let site = d.0.join("site");
    quarz_in(&d.0, &["doc", "--html", "-o", site.to_str().unwrap()]);
    let page = std::fs::read_to_string(site.join("Mathx.html")).unwrap();
    assert!(
        page.contains("<h2>Functions</h2>") && !page.contains("<h2>Methods</h2>"),
        "{page}"
    );
    // A script's top-level `def`s, on the index page.
    let s = Dir::new();
    s.write(
        "f.qz",
        "# Doubles `n`.\ndef twice(n: Int) -> Int = n * 2\nputs twice(2)\n",
    );
    let out = quarz_in(&s.0, &["doc", "f.qz"]);
    assert!(
        stdout(&out).contains("twice  Doubles n.\n"),
        "{}",
        stdout(&out)
    );
    let out = quarz_in(&s.0, &["doc", "f.qz", "twice"]);
    assert!(
        stdout(&out).starts_with("twice  def twice(n: Int) -> Int"),
        "{}",
        stdout(&out)
    );
    let site = s.0.join("site");
    quarz_in(
        &s.0,
        &["doc", "--html", "-o", site.to_str().unwrap(), "f.qz"],
    );
    let index = std::fs::read_to_string(site.join("index.html")).unwrap();
    assert!(
        index.contains("<h2>Functions</h2>") && index.contains("def twice"),
        "{index}"
    );
    // A program's function before Kernel's of its name, a class before
    // Kernel's `String()`; `Kernel.puts` in a doc is a link outside the
    // standard library too; a function's example does not break `quarz
    // test`.
    s.write(
        "g.qz",
        "# My own format.\ndef format(x: Int) -> String\n  \"n=#{x}\"\nend\n# Twice, unlike `Kernel.puts`.\n#\n# ```\n# twice(2)   # => 4\n# ```\ndef twice(x: Int) -> Int = x * 2\n",
    );
    for (name, shown) in [
        ("format", "format  def format(x: Int) -> String"),
        ("::format", "format  def format(x: Int) -> String"),
        ("String", "class String"),
        ("puts", "Kernel.puts  def puts"),
    ] {
        let out = quarz_in(&s.0, &["doc", "g.qz", name]);
        assert!(stdout(&out).starts_with(shown), "{name}: {}", stdout(&out));
    }
    // A capitalized name is a class even beside a function of its name,
    // `::String` too; `::name` is no method of `Object`'s.
    s.write(
        "h.qz",
        "# My String.\ndef String(x: Int) -> String\n  \"s\"\nend\nputs \"x\"\n",
    );
    for name in ["String", "::String"] {
        let out = quarz_in(&s.0, &["doc", "h.qz", name]);
        assert!(
            stdout(&out).starts_with("class String"),
            "{name}: {}",
            stdout(&out)
        );
    }
    let out = quarz_in(&s.0, &["doc", "h.qz", "::to_s"]);
    assert!(!out.status.success(), "{}", stdout(&out));
    // A top-level `static def` is marked as a class's is.
    s.write("st.qz", "# Top static.\nstatic def topf -> Int = 1\n");
    let out = quarz_in(&s.0, &["doc", "st.qz"]);
    assert!(
        stdout(&out).contains("topf  (static) Top static."),
        "{}",
        stdout(&out)
    );
    let out = quarz_in(&s.0, &["doc", "--json", "st.qz"]);
    assert!(
        stdout(&out).contains("{\"static\": true, \"doc\": \"Top static."),
        "{}",
        stdout(&out)
    );
    let out = quarz_in(&s.0, &["doc", "g.qz", "--check"]);
    assert!(out.status.success(), "{}", stderr(&out));
    let out = quarz_in(&s.0, &["test", "g.qz"]);
    assert!(out.status.success(), "{}{}", stdout(&out), stderr(&out));
}

#[test]
fn a_static_def_says_so() {
    // A `static def` (docs/14) stays among the class methods, its
    // signature saying `static`; here in a file the script requires.
    let d = Dir::new();
    d.write(
        "lib.qz",
        "# A base.\nclass Base\n  # Defines a counter.\n  static def self.counter(name: Symbol) -> Void\n    def_method(name) { 1 }\n  end\nend\n",
    );
    d.write(
        "app.qz",
        "require_relative \"lib\"\n# An item.\nclass Item < Base\n  counter :hits\nend\np Item.new.hits\n",
    );
    let out = quarz_in(&d.0, &["doc", "app.qz"]);
    assert!(
        stdout(&out).contains("  Base.counter  (static) Defines a counter.\n"),
        "{}",
        stdout(&out)
    );
    let out = quarz_in(&d.0, &["doc", "app.qz", "Base.counter"]);
    assert!(
        stdout(&out).starts_with("Base.counter  static def self.counter(name: Symbol) -> Void"),
        "{}",
        stdout(&out)
    );
    let out = quarz_in(&d.0, &["doc", "--json", "app.qz"]);
    assert!(
        stdout(&out).contains("\"static\": true, \"doc\": \"Defines a counter."),
        "{}",
        stdout(&out)
    );
    let site = d.0.join("site");
    quarz_in(
        &d.0,
        &["doc", "--html", "-o", site.to_str().unwrap(), "app.qz"],
    );
    let page = std::fs::read_to_string(site.join("Base.html")).unwrap();
    assert!(
        page.contains("<h2>Class methods</h2>")
            && page.contains("<code>static def self.counter(name: <a href=\"https://api.quarz.dev/Symbol.html\">Symbol</a>) -&gt; Void</code>"),
        "{page}"
    );
}

#[test]
fn html_colors_quarz_code_blocks() {
    // #446: a Quarz block (no info string, `quarz no_run`) has a span per
    // token kind; `text` and a block the lexer rejects are plain.
    let d = Dir::new();
    d.write(
        "h.qz",
        "# Colors.\n#\n# ```\n# x = :sym # a comment\n# puts \"n=#{x} <b>\" if true\n# ```\n#\n# ```Crystal\n# Hl.new\n# ```\n#\n# ```text\n# if x then \"y\"\n# ```\n#\n# ```quarz no_run\n# s = \"open\n# ```\nmodule Hl\nend\n",
    );
    let site = d.0.join("site");
    let out = quarz_in(
        &d.0,
        &["doc", "h.qz", "--html", "-o", site.to_str().unwrap()],
    );
    assert!(out.status.success(), "{}", stderr(&out));
    let page = std::fs::read_to_string(site.join("Hl.html")).unwrap();
    for want in [
        "<span class=\"i\">x</span>",
        "<span class=\"y\">:sym</span>",
        "<span class=\"c\"># a comment</span>",
        "<span class=\"k\">if</span>",
        "<span class=\"l\">true</span>",
        "<span class=\"s\">&quot;n=#{</span>",
        "<span class=\"s\">} &lt;b&gt;&quot;</span>",
        "<span class=\"t\">Hl</span>",
        "<pre><code class=\"language-text\">if x then \"y\"\n</code></pre>",
        "<pre><code class=\"quarz\">s = &quot;open\n</code></pre>",
    ] {
        assert!(page.contains(want), "no {want:?} in\n{page}");
    }
}

#[test]
fn html_links_the_standard_librarys_source() {
    // #449: a standard library declaration's location links to its line
    // in quarz-lang/quarz at the commit (`--source-rev` for the std).
    let d = Dir::new();
    let site = d.0.join("site");
    let out = quarz_in(
        &d.0,
        &[
            "doc",
            "--std",
            "--html",
            "-o",
            site.to_str().unwrap(),
            "--source-rev",
            "deadbeef",
        ],
    );
    assert!(out.status.success(), "{}", stderr(&out));
    let json = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/json.qz"),
    )
    .unwrap();
    let line = json
        .lines()
        .position(|l| l.starts_with("module JSON"))
        .unwrap()
        + 1;
    let page = std::fs::read_to_string(site.join("JSON.html")).unwrap();
    let want = format!(
        "<a href=\"https://github.com/quarz-lang/quarz/blob/deadbeef/std/json.qz#L{line}\">&lt;std:json&gt;:{line}</a>"
    );
    assert!(page.contains(&want), "no {want} in\n{page}");
}

#[test]
fn html_links_an_enums_other_variants_from_its_page() {
    // A signature on an enum's page links its other variants, not the
    // variant whose heading it is (#450).
    let d = Dir::new();
    d.write(
        "e.qz",
        "# Shapes.\nenum Shape\n  # A circle.\n  variant Circle(radius: Int)\n  # A square.\n  variant Square(side: Int)\n  # The unit circle.\n  def self.unit -> Shape::Circle = Shape::Circle.new(1)\nend\n",
    );
    let site = d.0.join("site");
    let out = quarz_in(
        &d.0,
        &["doc", "e.qz", "--html", "-o", site.to_str().unwrap()],
    );
    assert!(out.status.success(), "{}", stderr(&out));
    let page = std::fs::read_to_string(site.join("Shape.html")).unwrap();
    assert!(
        page.contains("-&gt; <a href=\"Shape.html#variant-Circle\">Shape::Circle</a>"),
        "{page}"
    );
    assert!(
        page.contains("<h3><code>variant Shape::Circle(radius:"),
        "{page}"
    );
}

#[test]
fn html_of_a_cog_headings_locations_and_variants() {
    // #460: a data type's heading without its fields (a variant's keeps
    // them); #458: a location by its path in the cog; #452: a variant in
    // the text links to it on its enum's page.
    let d = Dir::new();
    d.write(
        "Cog.toml",
        "[cog]\nname = \"shapes\"\nversion = \"0.1.0\"\n",
    );
    d.write(
        "src/shapes.qz",
        "# A point; see [Shape::Circle], [Shape::Circle.new] and `Shape::Hidden`.\ndata Point = (x: Int, y: Int = 0)\n\n# Shapes.\nenum Shape\n  # A circle.\n  variant Circle(radius: Int)\n  # :nodoc:\n  variant Hidden(x: Int)\nend\n",
    );
    let site = d.0.join("site");
    let out = quarz_in(&d.0, &["doc", "--html", "-o", site.to_str().unwrap()]);
    assert!(out.status.success(), "{}", stderr(&out));
    let point = std::fs::read_to_string(site.join("Shapes--Point.html")).unwrap();
    assert!(
        point.contains("<h1><code>data Shapes::Point</code></h1>"),
        "{point}"
    );
    assert!(point.contains(">src/shapes.qz:2</"), "{point}");
    // (A `:nodoc:` variant stays text.)
    assert!(
        point.contains("<code>Shape::Hidden</code>") && !point.contains("Shape::Hidden</code></a>"),
        "{point}"
    );
    assert!(
        point.contains(
            "<a href=\"Shapes--Shape.html#variant-Circle\"><code>Shape::Circle</code></a>"
        ),
        "{point}"
    );
    assert!(
        point.contains(
            "<a href=\"Shapes--Shape.html#variant-Circle\"><code>Shape::Circle.new</code></a>"
        ),
        "{point}"
    );
    let shape = std::fs::read_to_string(site.join("Shapes--Shape.html")).unwrap();
    assert!(
        shape.contains("<h3><code>variant Shapes::Shape::Circle(radius: "),
        "{shape}"
    );
}

#[test]
fn function_examples_run_in_a_library_and_a_script() {
    // #321: a library's public function's example runs as its users call
    // it, and fails when the function is broken; a private function's is
    // not gathered (its users cannot call it).
    let d = Dir::new();
    d.write("Cog.toml", "[cog]\nname = \"mathx\"\nversion = \"0.1.0\"\n");
    let lib = |body: &str| {
        format!("# The square of `x`.\n#\n# ```\n# Mathx.square(3)   # => 9\n# ```\npublic def square(x: Int) -> Int = {body}\n\n# Twice `x`.\n#\n# ```\n# twice(4)   # => 8\n# ```\ndef twice(x: Int) -> Int = x * 2\n")
    };
    d.write("src/mathx.qz", &lib("x * x"));
    let out = quarz_in(&d.0, &["test", "--doc"]);
    assert!(out.status.success(), "{}{}", stdout(&out), stderr(&out));
    assert!(
        stdout(&out).contains("1 tests, 1 assertions, 0 failures"),
        "{}",
        stdout(&out)
    );
    d.write("src/mathx.qz", &lib("x + x"));
    let out = quarz_in(&d.0, &["test", "--doc"]);
    assert!(!out.status.success());
    assert!(
        stdout(&out).contains("1 tests, 1 assertions, 1 failures"),
        "{}",
        stdout(&out)
    );

    // A script's function: its example sees the script's `def`s, and those
    // of what the script requires.
    let s = Dir::new();
    s.write("util.qz", "def double(x: Int) -> Int = x * 2\n");
    s.write(
        "main.qz",
        "require_relative \"util\"\n\n# Six times `x`.\n#\n# ```\n# sextuple(2)   # => 12\n# double(sextuple(1))   # => 12\n# ```\ndef sextuple(x: Int) -> Int = double(x) * 3\np sextuple(1)\n",
    );
    let out = quarz_in(&s.0, &["test", "--doc", "main.qz"]);
    assert!(out.status.success(), "{}{}", stdout(&out), stderr(&out));
    assert!(
        stdout(&out).contains("1 tests, 2 assertions, 0 failures"),
        "{}",
        stdout(&out)
    );

    // An application's: every file of the application's.
    let a = Dir::new();
    a.write("Cog.toml", "[cog]\nname = \"app\"\nversion = \"0.1.0\"\n");
    a.write(
        "src/main.qz",
        "# ```\n# sextuple(2)   # => 12\n# double(1)   # => 2\n# ```\ndef sextuple(x: Int) -> Int = double(x) * 3\np sextuple(1)\n",
    );
    a.write(
        "src/util.qz",
        "# ```\n# double(4)   # => 8\n# sextuple(1) # => 6\n# ```\ndef double(x: Int) -> Int = x * 2\n",
    );
    let out = quarz_in(&a.0, &["test", "--doc"]);
    assert!(out.status.success(), "{}{}", stdout(&out), stderr(&out));
    assert!(
        stdout(&out).contains("2 tests, 4 assertions, 0 failures"),
        "{}",
        stdout(&out)
    );
}
