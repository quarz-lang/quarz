//! `quarz check --tree`: the checked program as JSON, for formal/'s
//! differential tests.

use serde_json::Value;

fn tree(name: &str, source: &str) -> (bool, String, Value) {
    let dir = std::env::temp_dir().join(format!("quarz-tree-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("main.qz");
    std::fs::write(&path, source).unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .args(["check", "--tree"])
        .arg(&path)
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let v = serde_json::from_str(&stdout).unwrap_or(Value::Null);
    (out.status.success(), stdout, v)
}

/// The expressions of a tree, by id: (kind, node).
fn nodes<'a>(v: &'a Value, out: &mut Vec<(u64, &'a Value)>) {
    match v {
        Value::Object(o) => {
            if let (Some(id), true) = (o.get("id").and_then(Value::as_u64), o.contains_key("kind"))
            {
                if o.contains_key("span") {
                    out.push((id, v));
                }
            }
            o.values().for_each(|x| nodes(x, out));
        }
        Value::Array(a) => a.iter().for_each(|x| nodes(x, out)),
        _ => {}
    }
}

fn class_id(v: &Value, name: &str) -> u64 {
    v["classes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|c| c["name"] == name)
        .and_then(|c| c["id"].as_u64())
        .unwrap()
}

/// Format 15 (#1517): a compound assignment's node carries its reader's
/// and its operator's call nodes, and the operator's resolution is
/// recorded under `op_id`, not under the node.
#[test]
fn a_compound_assignment_carries_its_operator_node() {
    let (ok, _, v) = tree("opassign", "x = 1\nx += 2\np x\n");
    assert!(ok);
    assert_eq!(v["format"], 15);
    let mut all = Vec::new();
    nodes(&v["units"], &mut all);
    let op = all
        .iter()
        .find_map(|(_, n)| n["kind"].get("OpAssign"))
        .expect("an OpAssign node");
    let op_id = op["op_id"].as_u64().expect("op_id");
    let reader_id = op["reader_id"].as_u64().expect("reader_id");
    assert_ne!(op_id, reader_id);
    let call = &v["calls"][op_id.to_string()];
    assert_eq!(call["t"], "method", "{call}");
}

#[test]
fn a_narrowed_read_has_the_narrowed_type() {
    let (ok, _, v) = tree(
        "narrowed",
        "def f(x: Int?) -> Int\n  if x\n    x + 1\n  else\n    0\n  end\nend\np f(1)\n",
    );
    assert!(ok);
    assert_eq!(v["format"], 15);
    let mut all = Vec::new();
    nodes(&v["definitions"], &mut all);
    let int = class_id(&v, "Int");
    let nil = class_id(&v, "Nil");
    // The reads of `x`: the test sees `Int?`, the `then` branch `Int`.
    let reads: Vec<&Value> = all
        .iter()
        .filter(|(_, n)| n["kind"] == serde_json::json!({ "Local": "x" }))
        .map(|(id, _)| &v["node_types"][id.to_string()])
        .collect();
    assert_eq!(reads.len(), 2, "{reads:?}");
    let members: Vec<u64> = reads[0]["members"]
        .as_array()
        .unwrap()
        .iter()
        .map(|m| m["id"].as_u64().unwrap())
        .collect();
    assert!(
        members.contains(&int) && members.contains(&nil),
        "{:?}",
        reads[0]
    );
    assert_eq!(reads[1]["t"], "class");
    assert_eq!(reads[1]["id"].as_u64(), Some(int));
    // The method, with its signature.
    let f = v["methods"]
        .as_array()
        .unwrap()
        .iter()
        .find(|m| m["name"] == "f")
        .unwrap();
    assert_eq!(f["ret"]["id"].as_u64(), Some(int));
}

/// Each unit says whether it is a standard library module's (#1813), which
/// its name cannot: a program's file may be named `<std:...>.qz` too.
#[test]
fn a_unit_says_whether_it_is_the_standard_librarys() {
    let dir = std::env::temp_dir().join(format!("quarz-tree-std-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("<std:mine>.qz"), "def mine -> Int = 1\n").unwrap();
    std::fs::write(
        dir.join("main.qz"),
        "require \"json\"\nrequire_relative \"<std:mine>\"\np JSON.generate(mine)\n",
    )
    .unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .args(["check", "--tree", "main.qz"])
        .current_dir(&dir)
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    let units: Vec<(&str, bool)> = v["units"]
        .as_array()
        .unwrap()
        .iter()
        .map(|u| (u["name"].as_str().unwrap(), u["std"].as_bool().unwrap()))
        .collect();
    assert_eq!(
        units,
        [
            ("<std:json>", true),
            ("<std:mine>.qz", false),
            ("main.qz", false)
        ]
    );
}

/// A program's unit named exactly as a module's (a main file `<std:json>`,
/// given without `.qz`) comes after the standard library's units, which
/// come first (`load::std_first`, #1813).
#[test]
fn the_standard_librarys_units_come_first() {
    let dir = std::env::temp_dir().join(format!("quarz-tree-std-first-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("<std:json>"),
        "require \"base64\"\nrequire \"json\"\np Base64.encode(\"ABC\")\np JSON.generate(1)\n",
    )
    .unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .args(["check", "--tree", "<std:json>"])
        .current_dir(&dir)
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    let flags: Vec<bool> = v["units"]
        .as_array()
        .unwrap()
        .iter()
        .map(|u| u["std"].as_bool().unwrap())
        .collect();
    assert_eq!(flags, [true, true, false]);
}

#[test]
fn a_program_that_does_not_check_has_no_tree() {
    let (ok, stdout, _) = tree("fails", "x: Int = nil\n");
    assert!(!ok);
    assert_eq!(stdout, "");
}

#[test]
fn constants_and_field_defaults_are_there() {
    let (ok, _, v) = tree(
        "consts",
        "LIMIT = 3 + 4\nclass C\n  @n: Int = 1 + 2\nend\np LIMIT\np C.new\n",
    );
    assert!(ok);
    for (key, at) in [("consts", "value"), ("field_defaults", "value")] {
        let entries = v[key].as_array().unwrap();
        assert_eq!(entries.len(), 1, "{key}");
        let mut all = Vec::new();
        nodes(&entries[0][at], &mut all);
        assert!(!all.is_empty(), "{key}");
        for (id, _) in all {
            assert!(v["node_types"].get(id.to_string()).is_some(), "{key} {id}");
        }
    }
}

/// A block literal's declared result type (`{ |x| -> T ... }`) is in
/// `block_results`, by the id of the call it is given to: the body is
/// checked against it, not against the callee's result.
#[test]
fn a_declared_block_result_is_in_the_tree() {
    let (ok, out, v) = tree(
        "block_result",
        "p([1, 2].map { |x| -> Int | String x })\n[1].each { |x| x }\n",
    );
    assert!(ok, "{out}");
    let results = v["block_results"].as_object().unwrap();
    assert_eq!(results.len(), 1, "{results:?}");
    let mut all = Vec::new();
    nodes(&v["definitions"], &mut all);
    nodes(&v["units"], &mut all);
    let (id, t) = results.iter().next().unwrap();
    let call = all
        .iter()
        .find(|(n, _)| n.to_string() == *id)
        .map(|(_, n)| *n)
        .unwrap();
    assert_eq!(call["kind"]["Call"]["name"], "map", "{call}");
    let members: Vec<u64> = t["members"]
        .as_array()
        .unwrap()
        .iter()
        .map(|m| m["id"].as_u64().unwrap())
        .collect();
    assert_eq!(
        members,
        vec![class_id(&v, "Int"), class_id(&v, "String")],
        "{t}"
    );
}

#[test]
fn each_class_lists_its_method_names() {
    // A module's methods, whether or not the program calls them.
    let (ok, out, v) = tree(
        "method_names",
        "class A\n  def g -> Int = 1\n  def f -> Int = 2\nend\np A.new.f\n",
    );
    assert!(ok, "{out}");
    let names = |name: &str| -> Vec<String> {
        let c = v["classes"]
            .as_array()
            .unwrap()
            .iter()
            .find(|c| c["name"] == name)
            .unwrap();
        c["method_names"]
            .as_array()
            .unwrap()
            .iter()
            .map(|n| n.as_str().unwrap().to_string())
            .collect()
    };
    assert_eq!(names("A"), vec!["f", "g"]);
    let comparable = names("Comparable");
    assert!(comparable.iter().any(|n| n == "between?"), "{comparable:?}");
}

/// Each class's `ancestors` is the order the run time looks methods up in
/// (formal/'s translator takes it as given: design §16.4): for each shape
/// of includes, the first class or module in it that defines `who` is the
/// one the program runs.
#[test]
fn the_ancestors_are_the_lookup_order() {
    let source = "\
module G
  def who -> String = \"G\"
end
module P
  include G
  override def who -> String = \"P\"
end
module Q
  def who -> String = \"Q\"
end
class A
  include G
  override def who -> String = \"A\"
end
class C1
  include P
  include Q
end
class C2
  include G
  include P
end
class C3
  include P
  include G
end
class B < A
  include G
end
abstract class A2
  abstract def who -> String
end
class D < A2
  include Q
end
class E < B
end
puts C1.new.who
puts C2.new.who
puts C3.new.who
puts B.new.who
puts D.new.who
puts E.new.who
";
    let (ok, out, v) = tree("ancestors", source);
    assert!(ok, "{out}");
    let classes = v["classes"].as_array().unwrap();
    let by_id = |id: u64| classes.iter().find(|c| c["id"] == id).unwrap();
    let first_who = |name: &str| -> String {
        let c = classes.iter().find(|c| c["name"] == name).unwrap();
        c["ancestors"]
            .as_array()
            .unwrap()
            .iter()
            .map(|a| by_id(a["id"].as_u64().unwrap()))
            .find(|k| {
                k["method_names"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|n| n == "who")
            })
            .map(|k| k["name"].as_str().unwrap().to_string())
            .unwrap()
    };
    let dir = std::env::temp_dir().join(format!("quarz-tree-{}-ancestors-run", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("main.qz");
    std::fs::write(&path, source).unwrap();
    let run = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .arg("run")
        .arg(&path)
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let printed = String::from_utf8_lossy(&run.stdout).into_owned();
    let expected: Vec<String> = ["C1", "C2", "C3", "B", "D", "E"]
        .iter()
        .map(|c| first_who(c))
        .collect();
    assert_eq!(printed.lines().collect::<Vec<_>>(), expected);
    assert_eq!(expected, ["Q", "P", "P", "A", "Q", "A"]);
}

/// A tree checked with the cache off, then twice with a cache of its own
/// (cold, warm): the same three times. A narrowed parameter whose base is
/// itself narrowed (`T & Tag & Tug`) must be cached after its base; a
/// top-level extension's module is among its class's `ancestors` each time.
#[test]
fn the_cache_gives_the_same_tree() {
    let dir = std::env::temp_dir().join(format!("quarz-tree-{}-cache", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("main.qz");
    std::fs::write(
        &path,
        "module Tag
  def tag -> Int
    1
  end
end
module Tug
  def tug -> Int
    2
  end
end
\
         class P
  include Tag
  include Tug
end
class G[T]
  @x: T
  @y: T
\
         def initialize(@x: T, @y: T)
  end
  def b1 -> Int
    z = @x
    if z.is_a?(Tag)
\
         t = z.tag
      if z.is_a?(Tug)
        u: T = z
        u = @y
        return t + z.tug
\
         end
    end
    1 + 0
  end
end
module Ex
  def ex -> Int = 3
end
extension P
  include Ex
end
module Req
  abstract def req -> Int
end
class Up
  def req -> Int = 4
end
class Down < Up
  include Req
end
class Other
end
extension Other
  include Req
  def req -> Int = 5
end
def cov(x: Int | String) -> Int
  case x
  when Int then 1
  when String then 2
  end
end
p G.new(P.new, P.new).b1 + P.new.ex + Down.new.req + Other.new.req + cov(1)
",
    )
    .unwrap();
    let cache = dir.join("cache");
    let run = |env: (&str, &str)| {
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
            .args(["check", "--tree"])
            .arg(&path)
            .env_remove("QUARZ_NO_CACHE")
            .env(env.0, env.1)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let off = run(("QUARZ_NO_CACHE", "1"));
    let cold = run(("QUARZ_CACHE_DIR", cache.to_str().unwrap()));
    let warm = run(("QUARZ_CACHE_DIR", cache.to_str().unwrap()));
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(off, cold);
    assert_eq!(off, warm);
}

/// The witness record's rows for a program's module: the method that runs
/// for an abstract method on each conforming class's values, where the
/// declaration is in front of it (a superclass's method, by type too), a
/// subclass's own below, the module's own overload of a wider parameter,
/// an extension's method for its own conformance, an inheriting
/// subclass's, and none for an abstract class without one.
#[test]
fn the_witnesses_are_the_methods_that_run() {
    let (ok, out, v) = tree(
        "witnesses",
        "module M
  abstract def who(x: Int) -> Int
end
class P
  def who(x: Int | String) -> Int = 1
end
class C < P
  include M
end
class D < C
  override def who(x: Int) -> Int = 2
end
module W
  abstract def who(x: Int) -> Int
  def who(x: Int | String) -> Int = 3
end
class E
  include W
end
class F
end
extension F
  include M
  def who(x: Int) -> Int = 4
end
class D2 < C
end
abstract class A
  include M
end
puts C.new.who(1) + D.new.who(1) + E.new.who(1) + F.new.who(1) + D2.new.who(1)
",
    );
    assert!(ok, "{out}");
    let class = |name: &str| {
        v["classes"]
            .as_array()
            .unwrap()
            .iter()
            .find(|c| c["name"] == name)
            .unwrap_or_else(|| panic!("no class {name}"))["id"]
            .clone()
    };
    let method = |id: &Value| {
        v["methods"]
            .as_array()
            .unwrap()
            .iter()
            .find(|m| &m["id"] == id)
            .unwrap_or_else(|| panic!("no method {id}"))
    };
    // (class, the requirement's module) -> the witness's owner, whether
    // the witness is a class's own method (not an extension's), and
    // whether the conformance is the class's own.
    let row = |c: &str, module: &str| {
        let rows: Vec<&Value> = v["witnesses"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|w| {
                w["class"] == class(c) && method(&w["requirement"])["owner"] == class(module)
            })
            .collect();
        assert_eq!(rows.len(), 1, "{c} {module}: {rows:?}");
        let w = method(&rows[0]["witness"]);
        assert_eq!(method(&rows[0]["requirement"])["abstract"], true);
        assert_eq!(w["abstract"], false, "{w}");
        (
            w["owner"].clone(),
            w["extension"].is_null(),
            rows[0]["extension"].is_null(),
        )
    };
    assert_eq!(row("C", "M"), (class("P"), true, true));
    assert_eq!(row("D", "M"), (class("D"), true, true));
    assert_eq!(row("E", "W"), (class("W"), true, true));
    assert_eq!(row("F", "M"), (class("F"), false, false));
    // A subclass that only inherits has its own row, of the same method;
    // an abstract class with no implementation has a row with none.
    assert_eq!(row("D2", "M"), (class("P"), true, true));
    let none: Vec<&Value> = v["witnesses"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|w| w["class"] == class("A"))
        .collect();
    assert_eq!(none.len(), 1, "{none:?}");
    assert!(none[0]["witness"].is_null(), "{none:?}");
    // (Only the units' requirements: none of the prelude's modules.)
    assert!(v["witnesses"].as_array().unwrap().iter().all(|w| {
        let o = &method(&w["requirement"])["owner"];
        *o == class("M") || *o == class("W")
    }));
}

/// The overrides the run time dispatches by: a subclass's method over
/// its superclass's of the same parameters, and of wider ones (two
/// signatures); a module's method over a superclass's (abstract: over one
/// with a body, the include is refused, #1533) in the class that includes
/// the module, with that class; not an overload the subclass leaves
/// alone.
#[test]
fn the_overrides_are_in_the_tree() {
    let (ok, out, v) = tree(
        "overrides",
        "class A
  def f(x: Int) -> Int = 1
  def f(x: String) -> Int = 2
  def g(x: Int) -> Int = 3
end
class B < A
  override def f(x: Int) -> Int = 4
  override def g(x: Int | String) -> Int = 5
end
module M
  def h(x: Int | String) -> Int = 6
end
abstract class P
  abstract def h(x: Int) -> Int
end
class C < P
  include M
end
p B.new.f(1) + B.new.g(1) + C.new.h(1)
",
    );
    assert!(ok, "{out}");
    let class = |name: &str| class_id(&v, name);
    let method = |id: &Value| {
        v["methods"]
            .as_array()
            .unwrap()
            .iter()
            .find(|m| m["id"] == *id)
            .unwrap()
            .clone()
    };
    // (by's owner, by's name, overridden's owner, the class) of each row.
    let mut rows: Vec<(u64, String, u64, Option<u64>)> = v["overrides"]
        .as_array()
        .unwrap()
        .iter()
        .map(|r| {
            let (by, o) = (method(&r["by"]), method(&r["overridden"]));
            assert_eq!(by["name"], o["name"], "{r}");
            (
                by["owner"].as_u64().unwrap(),
                by["name"].as_str().unwrap().to_string(),
                o["owner"].as_u64().unwrap(),
                r["class"].as_u64(),
            )
        })
        .collect();
    rows.sort();
    let mut expected = vec![
        (class("B"), "f".to_string(), class("A"), None),
        (class("B"), "g".to_string(), class("A"), None),
        (class("M"), "h".to_string(), class("P"), Some(class("C"))),
    ];
    expected.sort();
    assert_eq!(rows, expected);
    // `B#f(Int)` overrides `A#f(Int)`, not `A#f(String)`.
    let f = v["overrides"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| method(&r["by"])["name"] == "f")
        .unwrap();
    assert_eq!(
        method(&f["by"])["params"][0]["type"],
        method(&f["overridden"])["params"][0]["type"]
    );
}

/// The `case … when` without `else` the checker took as covering their
/// subject (`Output::covering_cases`), by node: one that covers, also
/// where the arms' type holds `nil` (the `case`'s type does not show the
/// cover); not one that does not cover, nor one with an `else`.
#[test]
fn the_covering_cases_are_in_the_tree() {
    let (ok, out, v) = tree(
        "covering",
        "def a(x: Int | String) -> Int
  case x
  when Int then 1
  when String then 2
  end
end
def b(x: Int | String) -> Nil
  case x
  when Int then nil
  when String then nil
  end
end
def c(x: Int | String) -> Int?
  case x
  when Int then 1
  end
end
def d(x: Int | String) -> Int
  case x
  when Int then 1
  else 2
  end
end
p a(1)
b(1)
p c(1)
p d(1)
",
    );
    assert!(ok, "{out}");
    let mut all = Vec::new();
    nodes(&v, &mut all);
    // The `case` nodes in source order: a, b, c, d.
    let mut cases: Vec<u64> = all
        .iter()
        .filter(|(_, n)| n["kind"].get("Case").is_some())
        .map(|(id, _)| *id)
        .collect();
    cases.sort_unstable();
    cases.dedup();
    assert_eq!(cases.len(), 4, "{cases:?}");
    let covering: Vec<u64> = v["covering_cases"]
        .as_array()
        .unwrap()
        .iter()
        .map(|n| n.as_u64().unwrap())
        .collect();
    assert_eq!(covering, vec![cases[0], cases[1]]);
}

/// A block that says `it` (docs/01 §9) is in the tree as a block with
/// one parameter `it`, like `{ |it| ... }`: nothing marks it implicit.
#[test]
fn an_implicit_it_is_a_plain_parameter() {
    let (ok, out, v) = tree("implicit_it", "p([1, 2].map { it * 2 })\n");
    assert!(ok, "{out}");
    let (_, out2, w) = tree("explicit_it", "p([1, 2].map { |it| it * 2 })\n");
    assert!(!out.contains("\"implicit\""), "{out}");
    let block = |v: &Value| {
        let mut all = Vec::new();
        nodes(&v["units"], &mut all);
        all.iter()
            .find(|(_, n)| n["kind"]["Call"]["name"] == "map")
            .map(|(_, n)| n["kind"]["Call"]["block"]["params"].clone())
            .unwrap()
    };
    let (implicit, explicit) = (block(&v), block(&w));
    assert_eq!(implicit["list"][0]["name"], "it", "{out}");
    let strip_spans = |p: &Value| {
        let mut p = p.clone();
        p["list"][0]["span"] = Value::Null;
        p
    };
    assert_eq!(strip_spans(&implicit), strip_spans(&explicit), "{out2}");
}

#[test]
fn a_generic_methods_call_has_its_type_arguments() {
    // The checker's instantiation, not what the expected type would give.
    let (ok, out, v) = tree(
        "call_type_args",
        "class Box\n  def wrap[T](x: T) -> Array[T] = [x]\nend\nys: Array[Int | String] = Box.new.wrap(1)\np ys\n",
    );
    assert!(ok, "{out}");
    let int = class_id(&v, "Int");
    let wrap = v["calls"]
        .as_object()
        .unwrap()
        .values()
        .find(|c| {
            c.get("type_args").is_some() && c["t"] == "method" && {
                let m = c["method"].as_u64().unwrap();
                v["methods"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|x| x["id"].as_u64() == Some(m) && x["name"] == "wrap")
            }
        })
        .expect("wrap's call");
    let args = wrap["type_args"].as_array().unwrap();
    assert_eq!(args.len(), 1);
    assert_eq!(args[0]["type"]["t"], "class");
    assert_eq!(args[0]["type"]["id"].as_u64(), Some(int));
}

#[test]
fn a_calls_type_arguments_are_its_own_frames() {
    // `A`'s initializer checks `B`'s in the middle: its call keeps `Int`.
    let (ok, out, v) = tree(
        "call_type_args_frames",
        "class Util\n  def self.id[T](x: T) -> T = x\nend\nA = Util.id(1) + B.size\nB = Util.id(\"s\")\np A\n",
    );
    assert!(ok, "{out}");
    let (int, string) = (class_id(&v, "Int"), class_id(&v, "String"));
    let mut found: Vec<u64> = v["calls"]
        .as_object()
        .unwrap()
        .values()
        .filter(|c| {
            v["methods"]
                .as_array()
                .unwrap()
                .iter()
                .any(|m| m["id"] == c["method"] && m["name"] == "id")
        })
        .map(|c| c["type_args"][0]["type"]["id"].as_u64().unwrap())
        .collect();
    found.sort();
    let mut want = vec![int, string];
    want.sort();
    assert_eq!(found, want);
}

/// The method recorded for the first call named `name`: its owner's name
/// and its parameter count.
fn call_target(v: &Value, name: &str) -> (String, usize) {
    let mut all = Vec::new();
    nodes(&v["definitions"], &mut all);
    nodes(&v["units"], &mut all);
    let id = all
        .iter()
        .find(|(_, n)| n["kind"]["Call"]["name"] == name)
        .map(|(id, _)| id.to_string())
        .unwrap();
    let method = v["calls"][id.as_str()]["method"].as_u64().unwrap();
    let m = v["methods"]
        .as_array()
        .unwrap()
        .iter()
        .find(|m| m["id"].as_u64() == Some(method))
        .unwrap();
    let owner = v["classes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|c| c["id"] == m["owner"])
        .unwrap();
    assert_eq!(m["name"], name, "{m}");
    (
        owner["name"].as_str().unwrap().to_string(),
        m["params"].as_array().unwrap().len(),
    )
}

#[test]
fn a_call_records_the_root_of_its_dispatch() {
    // #1485, decided (2): the recorded target is the overload chosen, the
    // root of the call's dispatch, not always the method that runs:
    // `Object#to_s` (more specific) for a receiver typed `A`, whose
    // `to_s(*xs)` overrides it and runs, and for one typed by a module
    // declaring such an override. (What runs:
    // fixtures/static_target_is_the_dispatch_root.qz.)
    for (name, src) in [
        (
            "root_class",
            "class A\n  override def to_s(*xs: Int) -> String = \"a\"\nend\ndef t(o: A) -> String = o.to_s\nputs t(A.new)\n",
        ),
        (
            "root_module",
            "module M\n  override def to_s(*xs: Int) -> String = \"m\"\nend\nclass D\n  include M\nend\ndef t(o: M) -> String = o.to_s\nputs t(D.new)\n",
        ),
    ] {
        let (ok, out, v) = tree(name, src);
        assert!(ok, "{name}: {out}");
        assert_eq!(call_target(&v, "to_s"), ("Object".to_string(), 0), "{name}");
    }
}

#[test]
fn a_union_call_records_the_overload_its_members_override() {
    // `Cat | Dog` both override `Animal#speak`, beside an overload
    // `speak(n: Int)`: the call is recorded as the one they override
    // (no parameters), as it runs.
    let (ok, out, v) = tree(
        "union_overload",
        "class Animal\n  def speak(n: Int) -> String = \"n\"\n  def speak -> String = \"...\"\nend\nclass Cat < Animal\n  override def speak -> String = \"meow\"\nend\nclass Dog < Animal\n  override def speak -> String = \"woof\"\nend\ndef f(x: Cat | Dog) -> String = x.speak\nputs f(Dog.new)\n",
    );
    assert!(ok, "{out}");
    let mut all = Vec::new();
    nodes(&v["definitions"], &mut all);
    nodes(&v["units"], &mut all);
    let id = all
        .iter()
        .find(|(_, n)| n["kind"]["Call"]["name"] == "speak")
        .map(|(id, _)| id.to_string())
        .unwrap();
    let method = v["calls"][id.as_str()]["method"].as_u64().unwrap();
    let m = v["methods"]
        .as_array()
        .unwrap()
        .iter()
        .find(|m| m["id"].as_u64() == Some(method))
        .unwrap();
    let animal = v["classes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|c| c["name"] == "Animal")
        .unwrap();
    assert_eq!(m["name"], "speak", "{m}");
    assert_eq!(m["owner"], animal["id"], "{m}");
    assert_eq!(m["params"].as_array().unwrap().len(), 0, "{m}");
}

#[test]
fn a_union_call_with_an_extension_member_records_no_common_method() {
    // `Cat`'s `speak` is an extension's, which a call of `Animal#speak`
    // would not run: the call is not recorded as one (it goes by the
    // members' table).
    let (ok, out, v) = tree(
        "union_extension",
        "class Animal\n  def speak -> String = \"...\"\nend\nclass Cat < Animal\nend\nclass Dog < Animal\n  override def speak -> String = \"woof\"\nend\nextension Cat\n  def speak -> String = \"ext meow\"\nend\ndef f(x: Cat | Dog) -> String = x.speak\nputs f(Cat.new)\n",
    );
    assert!(ok, "{out}");
    let mut all = Vec::new();
    nodes(&v["definitions"], &mut all);
    nodes(&v["units"], &mut all);
    let id = all
        .iter()
        .find(|(_, n)| n["kind"]["Call"]["name"] == "speak")
        .map(|(id, _)| id.to_string())
        .unwrap();
    let method = v["calls"][id.as_str()]["method"].as_u64().unwrap();
    let m = v["methods"]
        .as_array()
        .unwrap()
        .iter()
        .find(|m| m["id"].as_u64() == Some(method))
        .unwrap();
    let animal = v["classes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|c| c["name"] == "Animal")
        .unwrap();
    assert_ne!(m["owner"], animal["id"], "{m}");
}

#[test]
fn a_union_calls_table_is_in_the_order_it_is_tested() {
    // The members' extension methods differ, so the call goes by the
    // checker's table: one entry for each tested class, with the
    // member's type and its method, a subclass before its superclass
    // whatever the order the union is written in (the lowering tests the
    // entries in this order). (`Q` fixes `P`'s argument, so each test
    // tells its member, #1344: with `Q[T] < P[T]` and `P[String] | Q[Int]`
    // the call is refused.)
    let (ok, out, v) = tree(
        "union_table",
        "class P[T]\nend\nclass Q < P[Int]\nend\nclass Other\nend\nextension P[T]\n  def g -> Int = 1\nend\nextension Q\n  def g -> Int = 2\nend\nextension Other\n  def g -> Int = 3\nend\ndef f(x: Other | P[String] | Q) -> Int = x.g\nputs f(Other.new)\n",
    );
    assert!(ok, "{out}");
    assert_eq!(v["format"], 15);
    let mut all = Vec::new();
    nodes(&v["definitions"], &mut all);
    let id = all
        .iter()
        .find(|(_, n)| n["kind"]["Call"]["name"] == "g")
        .map(|(id, _)| id.to_string())
        .unwrap();
    let table = v["union_calls"][id.as_str()].as_array().unwrap();
    let (p, q, other) = (class_id(&v, "P"), class_id(&v, "Q"), class_id(&v, "Other"));
    let tested: Vec<u64> = table
        .iter()
        .map(|e| e["type"]["id"].as_u64().unwrap())
        .collect();
    assert_eq!(tested.len(), 3, "{table:?}");
    let at = |c: u64| tested.iter().position(|t| *t == c).unwrap();
    assert!(at(q) < at(p), "{table:?}");
    assert!(tested.contains(&other), "{table:?}");
    // Each entry's method is its member's own extension's, and is among
    // the tree's methods.
    let mut methods: Vec<u64> = table
        .iter()
        .map(|e| e["method"].as_u64().unwrap())
        .collect();
    for m in &methods {
        let info = v["methods"]
            .as_array()
            .unwrap()
            .iter()
            .find(|i| i["id"].as_u64() == Some(*m))
            .unwrap();
        assert_eq!(info["name"], "g", "{info}");
        assert!(!info["extension"].is_null(), "{info}");
    }
    methods.sort_unstable();
    methods.dedup();
    assert_eq!(methods.len(), 3, "{table:?}");
    assert!(v["union_conflicts"].as_array().unwrap().is_empty());
}

#[test]
fn an_extension_says_the_module_that_declares_it() {
    // An extension at a file's top level is active in its whole group; one
    // in a module's body only under `using`. The class's `ancestors` (the
    // order of dispatch) has the first one's module and not the second's,
    // `using` or not, and the tree says which extension is which.
    let (ok, out, v) = tree(
        "extension_module",
        "module X\n  def x -> Int = 1\nend\nclass C\nend\nextension C\n  include X\nend\nmodule Sc\n  module Y\n    def y -> Int = 2\n  end\n  extension C\n    include Y\n  end\nend\nusing Sc\nputs C.new.x + C.new.y\n",
    );
    assert!(ok, "{out}");
    assert_eq!(v["format"], 15);
    let class = |name: &str| {
        v["classes"]
            .as_array()
            .unwrap()
            .iter()
            .find(|c| c["name"] == name)
            .unwrap_or_else(|| panic!("no class {name}"))
    };
    let (c, x, y, sc) = (class("C"), class("X"), class("Sc::Y"), class("Sc"));
    let own: Vec<&Value> = v["extensions"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|e| e["target"] == c["id"])
        .collect();
    assert_eq!(own.len(), 2, "{own:?}");
    let of = |m: &Value| {
        *own.iter()
            .find(|e| e["includes"][0]["id"] == m["id"])
            .unwrap_or_else(|| panic!("no extension including {m}"))
    };
    assert!(of(x)["module"].is_null(), "{}", of(x));
    assert_eq!(of(y)["module"], sc["id"], "{}", of(y));
    let order: Vec<&Value> = c["ancestors"]
        .as_array()
        .unwrap()
        .iter()
        .map(|a| &a["id"])
        .collect();
    assert!(order.contains(&&x["id"]), "{order:?}");
    assert!(!order.contains(&&y["id"]), "{order:?}");
    // (A prelude's extension is declared at its file's top level too.)
    assert!(v["extensions"]
        .as_array()
        .unwrap()
        .iter()
        .all(|e| e.get("module").is_some()));
}

#[test]
fn a_rescue_clause_has_the_classes_the_checker_resolved() {
    // A name in a `rescue` clause may be a type alias of the enclosing
    // module, which the tree's syntax does not tell from a class of the
    // name: the tree gives the classes the checker resolved, by where
    // the clause starts, and `StandardError` for a bare `rescue`.
    let (ok, out, v) = tree(
        "rescue_classes",
        "class Foo < StandardError\nend\nmodule M\n  type Foo = ArgumentError\n  class C\n    def go -> Int\n      begin\n        raise ArgumentError, \"a\"\n      rescue Foo\n        1\n      end\n    end\n    def bare -> Int\n      begin\n        2\n      rescue\n        3\n      end\n    end\n  end\nend\nputs M::C.new.go\n",
    );
    assert!(ok, "{out}");
    assert_eq!(v["format"], 15);
    fn rescues<'a>(v: &'a Value, out: &mut Vec<&'a Value>) {
        match v {
            Value::Object(o) => {
                if let Some(Value::Array(rs)) = o.get("rescues") {
                    out.extend(rs.iter());
                }
                o.values().for_each(|x| rescues(x, out));
            }
            Value::Array(a) => a.iter().for_each(|x| rescues(x, out)),
            _ => {}
        }
    }
    let mut clauses = Vec::new();
    rescues(&v["definitions"], &mut clauses);
    assert_eq!(clauses.len(), 2, "{clauses:?}");
    let resolved = |named: bool| -> Vec<u64> {
        let c = clauses
            .iter()
            .find(|c| c["classes"].as_array().unwrap().is_empty() != named)
            .unwrap();
        let start = c["span"]["start"].as_u64().unwrap().to_string();
        v["rescue_classes"][start.as_str()]
            .as_array()
            .unwrap_or_else(|| panic!("no classes for the clause at {start}"))
            .iter()
            .map(|x| x.as_u64().unwrap())
            .collect()
    };
    assert_eq!(resolved(true), [class_id(&v, "ArgumentError")]);
    assert_eq!(resolved(false), [class_id(&v, "StandardError")]);
}
