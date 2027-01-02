//! Cogs (docs/10-cogs.md): applications whose dependencies are git
//! repositories, made here as local repositories in a temporary
//! directory and fetched through `file://` URLs into a private cache.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU32, Ordering};

struct World {
    dir: PathBuf,
}

impl Drop for World {
    fn drop(&mut self) {
        make_writable(&self.dir);
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn make_writable(dir: &Path) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        let Ok(ft) = entry.file_type() else {
            continue;
        };
        if ft.is_dir() {
            make_writable(&path);
        } else if !ft.is_file() {
            // A symbolic link: its target is not ours to change.
        } else if let Ok(meta) = std::fs::metadata(&path) {
            let mut perms = meta.permissions();
            #[allow(clippy::permissions_set_readonly_false)]
            perms.set_readonly(false);
            let _ = std::fs::set_permissions(&path, perms);
        }
    }
}

/// The output of a command: exit status, standard output, standard error.
struct Out {
    ok: bool,
    stdout: String,
    stderr: String,
}

impl World {
    fn new() -> World {
        static N: AtomicU32 = AtomicU32::new(0);
        let dir = std::env::temp_dir().join(format!(
            "quarz-cogs-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        World { dir }
    }

    fn path(&self, rel: &str) -> PathBuf {
        self.dir.join(rel)
    }

    fn url(&self, repo: &str) -> String {
        format!("file://{}", self.path(repo).display())
    }

    fn write(&self, rel: &str, text: &str) {
        let path = self.path(rel);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }

    fn git(&self, repo: &str, args: &[&str]) -> String {
        let out = Command::new("git")
            .args(args)
            .current_dir(self.path(repo))
            .env("GIT_AUTHOR_NAME", "t")
            .env("GIT_AUTHOR_EMAIL", "t@example.com")
            .env("GIT_COMMITTER_NAME", "t")
            .env("GIT_COMMITTER_EMAIL", "t@example.com")
            .output()
            .expect("git");
        assert!(
            out.status.success(),
            "git {args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).trim().to_string()
    }

    /// Commit everything in `repo` (creating it), tag the commit when
    /// `tag` is given, and return the commit id.
    fn commit(&self, repo: &str, tag: Option<&str>) -> String {
        if !self.path(repo).join(".git").exists() {
            self.git(repo, &["init", "-q", "-b", "main"]);
        }
        self.git(repo, &["add", "-A"]);
        self.git(repo, &["commit", "-q", "--allow-empty", "-m", "commit"]);
        if let Some(t) = tag {
            self.git(repo, &["tag", t]);
        }
        self.git(repo, &["rev-parse", "HEAD"])
    }

    fn quarz(&self, cwd: &str, args: &[&str]) -> Out {
        self.quarz_env(cwd, args, &[])
    }

    fn quarz_env(&self, cwd: &str, args: &[&str], env: &[(&str, &str)]) -> Out {
        let out = Command::new(env!("CARGO_BIN_EXE_quarz"))
            .args(args)
            .envs(env.iter().copied())
            .current_dir(self.path(cwd))
            .env("QUARZ_CACHE", self.path("cache"))
            .env("QUARZ_THREADS", "1")
            .output()
            .expect("quarz");
        Out {
            ok: out.status.success(),
            stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
            stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
        }
    }

    fn ok(&self, cwd: &str, args: &[&str]) -> String {
        let out = self.quarz(cwd, args);
        assert!(
            out.ok,
            "quarz {args:?} failed:\n{}{}",
            out.stdout, out.stderr
        );
        out.stdout
    }

    fn fails(&self, cwd: &str, args: &[&str]) -> String {
        let out = self.quarz(cwd, args);
        assert!(!out.ok, "quarz {args:?} succeeded:\n{}", out.stdout);
        out.stderr
    }

    fn locked_version(&self, app: &str, name: &str) -> String {
        let lock = std::fs::read_to_string(self.path(app).join("Cog.lock")).unwrap();
        let at = lock
            .find(&format!("name = \"{name}\""))
            .unwrap_or_else(|| panic!("{name} not in the lock:\n{lock}"));
        let rest = &lock[at..];
        let v = rest.find("version = \"").unwrap() + "version = \"".len();
        rest[v..v + rest[v..].find('"').unwrap()].to_string()
    }

    /// `tomlz` (tags v0.8.1, v0.8.3, v0.9.0 and an untagged commit after)
    /// and `httpx` v1.4.0, which depends on tomlz v0.8.1.
    fn libraries(&self) -> String {
        self.write(
            "tomlz/Cog.toml",
            "[cog]\nname = \"tomlz\"\nversion = \"0.8.1\"\n",
        );
        self.write(
            "tomlz/src/value.qz",
            "class Value\n  @text: String\n  def initialize(@text: String)\n  end\n  override def to_s -> String = \"Value(#{@text})\"\nend\n\npublic def parse(text: String) -> Value = Value.new(text.strip)\n",
        );
        self.commit("tomlz", Some("v0.8.1"));
        self.write(
            "tomlz/Cog.toml",
            "[cog]\nname = \"tomlz\"\nversion = \"0.8.3\"\n",
        );
        self.commit("tomlz", Some("v0.8.3"));
        self.write(
            "tomlz/Cog.toml",
            "[cog]\nname = \"tomlz\"\nversion = \"0.9.0\"\n",
        );
        self.commit("tomlz", Some("v0.9.0"));
        self.write("tomlz/src/more.qz", "LEVEL = 9\n");
        let untagged = self.commit("tomlz", None);
        self.write(
            "httpx/Cog.toml",
            &format!(
                "[cog]\nname = \"httpx\"\nversion = \"1.4.0\"\n\n[dependencies]\nTomlz = {{ git = \"{}\", tag = \"v0.8.1\" }}\n",
                self.url("tomlz")
            ),
        );
        self.write(
            "httpx/src/client.qz",
            "class Client\n  def get(url: String) -> Response = Response.new(url, Tomlz.parse(\" body \"))\nend\n\npublic def get(url: String) -> Response = Client.new.get(url)\n",
        );
        self.write(
            "httpx/src/response.qz",
            "class Response\n  @url: String\n  @body: Tomlz::Value\n  def initialize(@url: String, @body: Tomlz::Value)\n  end\n  def body -> Tomlz::Value = @body\n  override def to_s -> String = \"#{cog.name} #{cog.version} #{@url}\"\nend\n\nmodule Inner\n  def self.root -> String = cog::Response.name + \" \" + cog.get(\"i\").to_s\nend\n",
        );
        self.commit("httpx", Some("v1.4.0"));
        untagged
    }

    fn app(&self, deps: &str, main: &str) {
        self.write(
            "app/Cog.toml",
            &format!("[cog]\nname = \"app\"\nversion = \"0.1.0\"\n\n[dependencies]\n{deps}"),
        );
        self.write("app/src/main.qz", main);
    }
}

#[test]
fn an_application_uses_its_cogs_without_require() {
    let w = World::new();
    w.libraries();
    w.app(
        &format!("Httpx = {{ git = \"{}\", tag = \"v1.4.0\" }}\n", w.url("httpx")),
        "res = Httpx.get(\"u\")\nputs res\nputs res.body\nputs Httpx::Inner.root\nc: Httpx::Client = Httpx::Client.new\nputs c.get(\"x\").class.name\nputs cog.name + \" \" + cog.version\nputs JSON.generate([1])\n",
    );
    let expected = "httpx 1.4.0 u\nValue(body)\nHttpx::Response httpx 1.4.0 i\nHttpx::Response\napp 0.1.0\n[1]\n";
    assert_eq!(w.ok("app", &["run"]), expected);
    // The lock pins both cogs, with their versions and content hashes.
    assert_eq!(w.locked_version("app", "httpx"), "1.4.0");
    assert_eq!(w.locked_version("app", "tomlz"), "0.8.1");
    let lock = std::fs::read_to_string(w.path("app/Cog.lock")).unwrap();
    assert!(lock.contains("hash = \"h1:"), "{lock}");
    // The same from a directory argument and from the main file.
    assert_eq!(w.ok(".", &["run", "app"]), expected);
    assert_eq!(w.ok(".", &["run", "app/src/main.qz"]), expected);
    assert_eq!(
        w.ok("app", &["cog", "tree"]),
        format!(
            "app 0.1.0\n  httpx 1.4.0 ({})\n    tomlz 0.8.1 ({})\n",
            w.url("httpx"),
            w.url("tomlz")
        )
    );
    // Compiled, the application prints the same.
    let exe = w.path("app/app-bin");
    w.ok("app", &["build", "-o", exe.to_str().unwrap()]);
    let out = Command::new(&exe)
        .env("QUARZ_THREADS", "1")
        .output()
        .unwrap();
    assert_eq!(String::from_utf8_lossy(&out.stdout), expected);
}

/// #1182: classes are numbered in load order (the standard library, the
/// cogs dependencies first, the application last), and inline class
/// tests hold a class's number as a constant in a partition's text. So a
/// class the application adds leaves every partition of a library cog's
/// code as it was (this fails if the application's classes came first),
/// and a class a cog adds before others renumbers them: the partitions
/// testing them change, and are built again rather than reused (their
/// key is their text's hash).
#[test]
fn a_class_renumbers_only_the_partitions_that_test_later_classes() {
    let w = World::new();
    // (Its first line is empty, for a class put before the others without
    // moving a line or adding a file.)
    let shapes = "
abstract class Shape
  abstract def area -> Int
end

class Sq < Shape
  @s: Int
  def initialize(@s: Int)
  end
  def area -> Int = @s * @s
end

class Rect < Shape
  @w: Int
  @h: Int
  def initialize(@w: Int, @h: Int)
  end
  def area -> Int = @w * @h
end

public def total(xs: Array[Shape]) -> Int = xs.sum { |s| s.area }
";
    w.write(
        "shapes/Cog.toml",
        "[cog]\nname = \"shapes\"\nversion = \"1.0.0\"\n",
    );
    w.write("shapes/src/shapes.qz", shapes);
    w.commit("shapes", Some("v1.0.0"));
    // (Built from a local copy, which the test edits.)
    w.write(
        "shapes-dev/Cog.toml",
        "[cog]\nname = \"shapes\"\nversion = \"1.0.0\"\n",
    );
    w.write("shapes-dev/src/shapes.qz", shapes);
    w.app(
        &format!(
            "Shapes = {{ git = \"{}\", tag = \"v1.0.0\" }}\n",
            w.url("shapes")
        ),
        "p Shapes.total([Shapes::Sq.new(2), Shapes::Rect.new(2, 3)])\n",
    );
    w.write(
        "app/Cog.local.toml",
        "[patch]\nShapes = { path = \"../shapes-dev\" }\n",
    );
    // Each partition's text, and the output.
    let build = |name: &str| -> (Vec<String>, String) {
        let exe = w.path(&format!("app/{name}"));
        let out = w.quarz_env(
            "app",
            &["build", "-o", exe.to_str().unwrap()],
            &[("QUARZ_BUILD_PARTITION_BYTES", "1"), ("QUARZ_KEEP_IR", "1")],
        );
        assert!(out.ok, "{name}: {}", out.stderr);
        let mut dir = exe.as_os_str().to_owned();
        dir.push(".quarz-build");
        // (Partition `p`'s IR is `p<NNN>/<key>.ll`.)
        let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
            .unwrap()
            .flatten()
            .flat_map(|e| std::fs::read_dir(e.path()).into_iter().flatten().flatten())
            .map(|e| e.path())
            .filter(|p| p.extension().is_some_and(|e| e == "ll"))
            .collect();
        files.sort();
        let texts: Vec<String> = files
            .iter()
            .map(|f| std::fs::read_to_string(f).unwrap())
            .collect();
        let run = Command::new(&exe).output().unwrap();
        (texts, String::from_utf8_lossy(&run.stdout).into_owned())
    };
    let (base, base_out) = build("base");
    assert_eq!(base_out, "10\n");
    // (The tables, last, number everything.)
    let lost = |grown: &[String]| -> Vec<usize> {
        let kept: std::collections::HashSet<&String> = grown.iter().collect();
        (0..base.len() - 1)
            .filter(|&p| !kept.contains(&base[p]))
            .collect()
    };
    // A class the application adds, in a file of its own: nothing else
    // changes.
    w.write(
        "app/src/extra.qz",
        "class Extra\n  def f(x: Int) -> Int = x + 41\nend\n",
    );
    let (grown, out) = build("app_class");
    assert_eq!(out, "10\n");
    // (Partition 0 is the application's, its group first: the new file's
    // top-level code joins it.)
    let changed = lost(&grown);
    assert!(
        changed.iter().all(|&p| p == 0),
        "an application's class: {changed:?}"
    );
    std::fs::remove_file(w.path("app/src/extra.qz")).unwrap();
    // A class the cog adds before its others, on the empty first line (no
    // line moves, no file or top-level code is added): the partition
    // testing `Sq` and `Rect` holds their old numbers, and changes. (The
    // other numbers are each partition's own: only a class test's
    // constant can change a partition here.)
    w.write(
        "shapes-dev/src/shapes.qz",
        &format!("class Aaa; def f(x: Int) -> Int = x + 41; end{shapes}"),
    );
    let (grown, out) = build("cog_class");
    assert_eq!(out, "10\n");
    let changed = lost(&grown);
    assert!(
        changed.iter().any(|&p| p != 0),
        "a cog's class: {changed:?}"
    );
}

#[test]
fn check_takes_a_library_as_its_users_load_it() {
    // A cog without src/main.qz: `quarz check` checks its files, under its
    // root module and with its dependencies; `run` and `build` have
    // nothing to run.
    let w = World::new();
    w.libraries();
    for (cwd, args) in [("httpx", &["check"][..]), (".", &["check", "httpx"][..])] {
        let out = w.quarz(cwd, args);
        assert!(out.ok, "{}", out.stderr);
        assert_eq!(out.stdout, "");
        assert!(
            out.stderr
                .contains("quarz: checked `httpx` as a library: no src/main.qz\n"),
            "{}",
            out.stderr
        );
    }
    w.write(
        "httpx/src/bad.qz",
        "class Bad\n  def body -> String = Client.new.get(\"u\").body\nend\n",
    );
    let err = w.fails("httpx", &["check"]);
    assert!(
        err.contains("bad.qz:2:")
            && err.contains("returns String but its body has type Tomlz::Value"),
        "{err}"
    );
    w.write("httpx/src/bad.qz", "puts 1\n");
    let err = w.fails("httpx", &["check"]);
    assert!(
        err.contains("a cog's files hold declarations only"),
        "{err}"
    );
    std::fs::remove_file(w.path("httpx/src/bad.qz")).unwrap();
    for cmd in ["run", "build"] {
        let err = w.fails("httpx", &[cmd]);
        assert!(
            err.contains("the application `httpx` has no src/main.qz to run"),
            "{cmd}: {err}"
        );
    }
}

/// The warning for a builder copied at its last use is given for a
/// library's own files under `quarz check`, as for an application's, and
/// not for a dependency's (#2343).
#[test]
fn check_gives_a_librarys_own_drain_warnings_2343() {
    let w = World::new();
    w.libraries();
    let copies =
        "public def go(n: Int) -> Array[Int]\n  b = Array::Builder[Int].new\n  b << n\n  b.to_a\nend\n";
    let warning = "warning: this copies the builder's contents";
    // (The dependency as its directory has it.)
    w.write(
        "httpx/Cog.local.toml",
        "[patch]\nTomlz = { path = \"../tomlz\" }\n",
    );
    w.write("tomlz/src/copies.qz", copies);
    w.write(
        "httpx/src/uses.qz",
        "public def one -> Array[Int] = Tomlz.go(1)\n",
    );
    let out = w.quarz("httpx", &["check"]);
    assert!(out.ok && !out.stderr.contains(warning), "{}", out.stderr);
    w.write("httpx/src/copies.qz", copies);
    let out = w.quarz("httpx", &["check"]);
    assert!(out.ok, "{}", out.stderr);
    assert_eq!(out.stderr.matches(warning).count(), 1, "{}", out.stderr);
    assert!(
        out.stderr
            .contains(&format!("httpx/src/copies.qz:4:3: {warning}")),
        "{}",
        out.stderr
    );
}

/// A call in a block with a receiver that goes to the enclosing `self`,
/// the class, in the argument of a `static` statement and in a constant's
/// initializer, of the application and of a dependency: it got nil
/// (#2334). Also in the block of a call on two classes, and in a block's
/// keyword default, of a `static` statement's argument. The second run reads the checker's results from its cache.
#[test]
fn an_initializers_self_is_read_from_a_block_with_a_receiver_2334() {
    let w = World::new();
    w.write(
        "orm/Cog.toml",
        "[cog]\nname = \"orm\"\nversion = \"0.1.0\"\n",
    );
    w.write(
        "orm/src/model.qz",
        "class Recv\n  def initialize; end\nend\nclass One\n  def initialize; end\n  def with(&f: (Recv?) -> String) -> String = f.call(Recv.new)\nend\nclass Two\n  def initialize; end\n  def with(&f: (Nil) -> String) -> String = f.call(nil)\nend\npublic def pick(b: Bool) -> One | Two = b ? One.new : Two.new\nclass Model\n  static def self.table(name: String) -> Void\n    puts \"#{self.name} -> #{name}\"\n    def_class_method(:table_name) { name }\n  end\n  def self.tag -> String = \"tag of #{self.name}\"\n  TAG = Recv.new.instance_exec { tag }\nend\n",
    );
    w.commit("orm", Some("v0.1.0"));
    let orm = format!("Orm = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("orm"));
    w.write(
        "blog/Cog.toml",
        &format!("[cog]\nname = \"blog\"\nversion = \"0.1.0\"\n\n[dependencies]\n{orm}"),
    );
    w.write(
        "blog/src/entry.qz",
        "class Entry < Orm::Model\n  table Orm::Recv.new.instance_exec { tag }\n  OWN = Orm::Recv.new.instance_exec { a = 1; \"#{tag} #{a}\" }\nend\n",
    );
    w.commit("blog", Some("v0.1.0"));
    w.app(
        &format!(
            "{orm}Blog = {{ git = \"{}\", tag = \"v0.1.0\" }}\n",
            w.url("blog")
        ),
        "class Post < Orm::Model\n  table Orm::Recv.new.instance_exec { tag }\n  OWN = Orm::Recv.new.instance_exec { tag }\nend\nclass Each < Orm::Model\n  table Orm.pick(true).with { |x| q = x&.instance_exec { tag }; c = \"c\"; \"#{q} #{c} #{x&.instance_exec { tag }}\" }\nend\nclass Key < Orm::Model\n  table [1].map { |i, *, k: String = Orm::Recv.new.instance_exec { tag }| \"#{i} #{k}\" }.join\nend\nputs Post.table_name, Post::OWN, Blog::Entry.table_name, Blog::Entry::OWN, Orm::Model::TAG\n",
    );
    for run in ["cold", "warm"] {
        let out = w.quarz("app", &["run"]);
        assert!(out.ok, "{run}: {}", out.stderr);
        assert_eq!(
            out.stdout, "tag of Post\ntag of Post\ntag of Blog::Entry\ntag of Blog::Entry 1\ntag of Orm::Model\n",
            "{run}"
        );
        let said: Vec<&str> = (out.stderr.lines())
            .filter(|l| !l.starts_with("quarz: "))
            .collect();
        assert_eq!(
            said,
            [
                "Blog::Entry -> tag of Blog::Entry",
                "Post -> tag of Post",
                "Each -> tag of Each c tag of Each",
                "Key -> 1 tag of Key"
            ],
            "{run}"
        );
    }
}

#[test]
fn static_defs_run_from_dependency_cogs() {
    // A library cog's `static def` runs, at compile time, from a class
    // body of the application; one of the application's own cog does not
    // (docs/14 §2).
    let w = World::new();
    w.write(
        "orm/Cog.toml",
        "[cog]\nname = \"orm\"\nversion = \"0.1.0\"\n",
    );
    w.write(
        "orm/src/model.qz",
        "class Model\n  static def self.table(name: String) -> Void\n    puts \"#{self.name} -> #{name} (#{fields.size} fields)\"\n  end\nend\n",
    );
    w.commit("orm", Some("v0.1.0"));
    w.app(
        &format!("Orm = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("orm")),
        "class Post < Orm::Model\n  @title: String\n  def initialize(@title: String); end\n  table \"posts\"\nend\nputs Post.new(\"t\").class.name\n",
    );
    let out = w.quarz("app", &["run"]);
    assert!(out.ok, "{}", out.stderr);
    assert_eq!(out.stdout, "Post\n");
    // The statement's output, after the fetch's progress lines.
    let said: Vec<&str> = out
        .stderr
        .lines()
        .filter(|l| !l.starts_with("quarz: "))
        .collect();
    assert_eq!(said, ["Post -> posts (1 fields)"]);
    w.write(
        "app/src/main.qz",
        "class Base\n  static def self.own -> Void; end\nend\nclass K < Base\n  own\nend\n",
    );
    let out = w.quarz("app", &["check"]);
    assert!(!out.ok);
    assert!(
        out.stderr
            .contains("`own` is a `static def` of the application"),
        "{}",
        out.stderr
    );
}

/// The `inherited` hook (docs/14 §5, #421), the matrix of its cells, the
/// expected output derived from the rules: a class of a cog declaring
/// `static def self.inherited` has it run for each subclass in a cog
/// depending on it, after the subclass's statements. Cells:
/// - target: a class (`Post`), an abstract class (`Draft`), a generic
///   class (`Box[T]`);
/// - path: a direct subclass (`Post`, `Box`), an indirect one (`Draft`,
///   `Note` below `Post`), the hook's class in another cog than the
///   subclass (`orm`'s `Model`, `mid`'s `Mid` and the application);
/// - definition: one declaring class; an override calling `super` (`Mid`:
///   `Model`'s runs for `Mid` itself, `Mid`'s for `Leaf`, `super` between
///   its two lines); an override without `super` (`Quiet`: `Model`'s runs
///   for `Quiet`, not for `Hush`, as the compile-time lines show);
/// - backend: the VM and the compiled program print the same.
///
/// Elsewhere: the same-cog refusal (`an_inherited_hook_runs_only_from_another_cog`),
/// the REPL (`repl.rs`), a warm cache and scripts (`static.rs`).
#[test]
fn an_inherited_hook_runs_for_each_subclass() {
    let w = World::new();
    w.write(
        "orm/Cog.toml",
        "[cog]\nname = \"orm\"\nversion = \"0.1.0\"\n",
    );
    w.write(
        "orm/src/model.qz",
        "class Model\n  static def self.inherited -> Void\n    puts \"Model.inherited for #{self.name}\"\n    n = self.name\n    def_class_method(:made_by) { \"Model for #{n}\" }\n  end\nend\n",
    );
    w.commit("orm", Some("v0.1.0"));
    let orm = format!("Orm = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("orm"));
    w.write(
        "mid/Cog.toml",
        &format!("[cog]\nname = \"mid\"\nversion = \"0.1.0\"\n\n[dependencies]\n{orm}"),
    );
    w.write(
        "mid/src/mid.qz",
        "class Mid < Orm::Model\n  static override def self.inherited -> Void\n    puts \"Mid.inherited for #{self.name}, before super\"\n    super\n    puts \"Mid.inherited for #{self.name}, after super\"\n  end\nend\nclass Quiet < Orm::Model\n  static override def self.inherited -> Void\n    puts \"Quiet.inherited for #{self.name}\"\n  end\nend\n",
    );
    w.commit("mid", Some("v0.1.0"));
    w.app(
        &format!(
            "{orm}Mid = {{ git = \"{}\", tag = \"v0.1.0\" }}\n",
            w.url("mid")
        ),
        "class Post < Orm::Model\nend\nabstract class Draft < Post\nend\nclass Note < Draft\nend\nclass Box[T] < Orm::Model\n  @v: T\n  def initialize(@v: T); end\nend\nclass Leaf < Mid::Mid\nend\nclass Hush < Mid::Quiet\nend\nputs Post.made_by\nputs Draft.made_by\nputs Note.made_by\nputs Box[Int].made_by\nputs Mid::Mid.made_by\nputs Leaf.made_by\nputs Hush.name\n",
    );
    let expected = "Model for Post\nModel for Draft\nModel for Note\nModel for Box\nModel for Mid::Mid\nModel for Leaf\nHush\n";
    let out = w.quarz("app", &["run"]);
    assert!(out.ok, "{}", out.stderr);
    assert_eq!(out.stdout, expected);
    // What the hooks printed while compiling: `mid`'s cog first (its
    // classes get `Model`'s), then the application's in order.
    let said: Vec<&str> = out
        .stderr
        .lines()
        .filter(|l| !l.starts_with("quarz: "))
        .collect();
    assert_eq!(
        said,
        [
            "Model.inherited for Mid::Mid",
            "Model.inherited for Mid::Quiet",
            "Model.inherited for Post",
            "Model.inherited for Draft",
            "Model.inherited for Note",
            "Model.inherited for Box",
            "Mid.inherited for Leaf, before super",
            "Model.inherited for Leaf",
            "Mid.inherited for Leaf, after super",
            "Quiet.inherited for Hush",
        ]
    );
    // Compiled, the program prints the same.
    w.write(
        "app/src/main.qz",
        "class Post < Orm::Model\nend\nabstract class Draft < Post\nend\nclass Note < Draft\nend\nclass Box[T] < Orm::Model\n  @v: T\n  def initialize(@v: T); end\nend\nclass Leaf < Mid::Mid\nend\nclass Hush < Mid::Quiet\nend\nputs Post.made_by\nputs Draft.made_by\nputs Note.made_by\nputs Box[Int].made_by\nputs Mid::Mid.made_by\nputs Leaf.made_by\nputs Hush.name\n",
    );
    let exe = w.path("app/app-bin");
    w.ok("app", &["build", "-o", exe.to_str().unwrap()]);
    let out = Command::new(&exe)
        .env("QUARZ_THREADS", "1")
        .output()
        .unwrap();
    assert_eq!(String::from_utf8_lossy(&out.stdout), expected);
}

/// The `inherited` hook among a class's statements (docs/14 §5, #421),
/// the expected output derived from the rules:
/// - order: the statements written in the subclass's body, then the
///   hook, then the class-end hooks in the order registered (the written
///   statement's, then the hook's own);
/// - the hook sees what the written statements generated (`method?`),
///   registers a class-end hook and adds statement values of its own;
/// - a generic declaring class (`GBase[T]`, `GSub < GBase[Int]`);
/// - two declaring classes in a chain with a plain class between them
///   (`Model`, `Plainmid` declaring none, `Second` its own without
///   `super`): `Model`'s runs for `Plainmid` and `Second`, `Second`'s for
///   `Third`;
/// - a module's `static def self.inherited` is not run for the classes
///   that include it, nor for their subclasses;
/// - `quarz doc` names what the hook generated.
#[test]
fn an_inherited_hook_runs_after_the_written_statements() {
    let w = World::new();
    w.write(
        "lib/Cog.toml",
        "[cog]\nname = \"lib\"\nversion = \"0.1.0\"\n",
    );
    w.write(
        "lib/src/lib.qz",
        "class Model\n  static def self.title_of(t: String) -> Void\n    puts \"title for #{self.name}\"\n    def_method(:title) { t }\n    at_class_end(:done) { |cls| puts \"class end for #{cls.name}\" }\n  end\n  static def self.inherited -> Void\n    puts \"Model.inherited for #{self.name}, sees title: #{self.method?(:title)}\"\n    statement_values[String](:seen).add(self.name)\n    def_class_method(:seen_by) { \"Model\" }\n    at_class_end(:seen) { |cls| puts \"hook's class end for #{cls.name}: #{cls.statement_values[String](:seen).values}\" }\n  end\nend\nclass GBase[T]\n  static def self.inherited -> Void\n    puts \"GBase.inherited for #{self.name}\"\n  end\nend\nmodule Hookm\n  static def self.inherited -> Void\n    puts \"Hookm.inherited for #{self.name}\"\n  end\nend\n",
    );
    w.commit("lib", Some("v0.1.0"));
    let lib = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
    w.write(
        "two/Cog.toml",
        &format!("[cog]\nname = \"two\"\nversion = \"0.1.0\"\n\n[dependencies]\n{lib}"),
    );
    w.write(
        "two/src/two.qz",
        "class Plainmid < Lib::Model\nend\nclass Second < Plainmid\n  static override def self.inherited -> Void\n    puts \"Second.inherited for #{self.name}\"\n  end\nend\n",
    );
    w.commit("two", Some("v0.1.0"));
    w.app(
        &format!("{lib}Two = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("two")),
        "class Post < Lib::Model\n  title_of \"hello\"\nend\nclass GSub < Lib::GBase[Int]\nend\nclass Third < Two::Second\nend\nclass Inc\n  include Lib::Hookm\nend\nclass SubInc < Inc\nend\nputs Post.new.title\nputs Post.seen_by\n",
    );
    let out = w.quarz("app", &["run"]);
    assert!(out.ok, "{}", out.stderr);
    assert_eq!(out.stdout, "hello\nModel\n");
    let said: Vec<&str> = out
        .stderr
        .lines()
        .filter(|l| !l.starts_with("quarz: "))
        .collect();
    assert_eq!(
        said,
        [
            "Model.inherited for Two::Plainmid, sees title: false",
            "hook's class end for Two::Plainmid: [\"Two::Plainmid\"]",
            "Model.inherited for Two::Second, sees title: false",
            "hook's class end for Two::Second: [\"Two::Second\"]",
            "title for Post",
            "Model.inherited for Post, sees title: true",
            "class end for Post",
            "hook's class end for Post: [\"Post\"]",
            "GBase.inherited for GSub",
            "Second.inherited for Third",
        ]
    );
    let doc = w.ok("app", &["doc", "Post.seen_by"]);
    assert!(
        doc.contains("(generated by `Lib::Model.inherited (run for Post)` at src/main.qz:1)"),
        "{doc}"
    );
}

/// `Type#constructors` read by an `inherited` hook in another cog (#1045,
/// #421): a job class whose constructors all take a required argument is
/// told from one `new` can build with none (no `initialize`, or one whose
/// parameters all have defaults). The expected output is derived from the
/// rule: `Mailer`, `Either` and `Keyed` (a keyword without a default,
/// #1060) need arguments; `Tick`, `Retry` and `Tuned` (a keyword with a
/// default) do not.
#[test]
fn an_inherited_hook_tells_a_class_new_cannot_build_bare() {
    let w = World::new();
    w.write(
        "jobs/Cog.toml",
        "[cog]\nname = \"jobs\"\nversion = \"0.1.0\"\n",
    );
    w.write("jobs/src/job.qz", "class Job\n  static def self.inherited -> Void\n    cs = constructors\n    needs = cs.size > 0 && cs.all? { |c| c.params.any? { |p| !p.default } }\n    puts \"#{self.name} needs arguments: #{needs}\"\n    def_class_method(:needs_arguments) { needs }\n  end\nend\n");
    w.commit("jobs", Some("v0.1.0"));
    w.app(
        &format!("Jobs = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("jobs")),
        "class Mailer < Jobs::Job\n  @to: String\n  def initialize(@to: String); end\nend\nclass Tick < Jobs::Job\nend\nclass Retry < Jobs::Job\n  @n: Int\n  def initialize(@n: Int = 3); end\nend\nclass Either < Jobs::Job\n  @n: Int\n  def initialize(@n: Int); end\n  def initialize(s: String); @n = s.size; end\nend\nclass Keyed < Jobs::Job\n  @c: String\n  def initialize(*, @c: String); end\nend\nclass Tuned < Jobs::Job\n  @r: Int\n  def initialize(*, @r: Int = 3); end\nend\nputs [Mailer.needs_arguments, Tick.needs_arguments, Retry.needs_arguments, Either.needs_arguments, Keyed.needs_arguments, Tuned.needs_arguments]\n",
    );
    let out = w.quarz("app", &["run"]);
    assert!(out.ok, "{}", out.stderr);
    assert_eq!(out.stdout, "true\nfalse\nfalse\ntrue\ntrue\nfalse\n");
    let said: Vec<&str> = out
        .stderr
        .lines()
        .filter(|l| !l.starts_with("quarz: "))
        .collect();
    assert_eq!(
        said,
        [
            "Mailer needs arguments: true",
            "Tick needs arguments: false",
            "Retry needs arguments: false",
            "Either needs arguments: true",
            "Keyed needs arguments: true",
            "Tuned needs arguments: false",
        ]
    );
}

/// The staging rule (docs/14 §2) for the `inherited` hook (#421): a
/// subclass in the hook's own cog, abstract or not, an override of it
/// included, is an error at its `class` line naming the hook's class.
/// The hook's form is checked at its declaration, and so is a class
/// method `inherited` that is not `static` below one (an instance method
/// `inherited`, and a class method one with no hook above, are any
/// method's). An exception the hook raises is an error at the subclass's
/// `class` line naming the hook and the class.
#[test]
fn an_inherited_hook_runs_only_from_another_cog() {
    let w = World::new();
    w.write(
        "orm/Cog.toml",
        "[cog]\nname = \"orm\"\nversion = \"0.1.0\"\n",
    );
    w.write(
        "orm/src/model.qz",
        "class Model\n  static def self.inherited -> Void\n    raise ArgumentError.new(\"#{self.name} is refused\") if self.name == \"Bad\"\n  end\nend\nabstract class Same < Model\nend\nclass Mid < Model\n  static override def self.inherited -> Void\n    super\n  end\nend\n",
    );
    let err = w.fails("orm", &["check"]);
    for (at, class) in [("6:10", "Orm::Same"), ("8:1", "Orm::Mid")] {
        assert!(
            err.contains(&format!("model.qz:{at}: error: `{class}` is a subclass of `Orm::Model`, whose `static def self.inherited` runs for each subclass at compile time (docs/14 §5), and a `static def` of this cog cannot run here (the staging rule, §2): declare `{class}` in a cog that depends on `Orm::Model`'s")),
            "{err}"
        );
    }
    w.write(
        "orm/src/model.qz",
        "class Model\n  static def self.inherited -> Void\n    raise ArgumentError.new(\"#{self.name} is refused\") if self.name == \"Bad\"\n  end\nend\n",
    );
    w.commit("orm", Some("v0.1.0"));
    w.app(
        &format!("Orm = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("orm")),
        "class Args\n  static def self.inherited(x: Int) -> Void; end\nend\nclass Ret\n  static def self.inherited -> Int = 1\nend\nclass Plain < Orm::Model\n  override def self.inherited -> Void; end\nend\nclass Inst < Orm::Model\n  def inherited -> Int = 2\nend\nclass Free\n  def self.inherited -> Void; end\nend\nclass Blocked\n  static def self.inherited(&: () -> Void) -> Void; end\nend\n",
    );
    let err = w.fails("app", &["check"]);
    let form = "error: `inherited` is the hook run for each subclass (docs/14 §5): declare it `static def self.inherited -> Void`, with no parameters";
    assert!(err.contains(&format!("main.qz:2:10: {form}")), "{err}");
    assert!(err.contains(&format!("main.qz:5:10: {form}")), "{err}");
    assert!(err.contains(&format!("main.qz:17:10: {form}")), "{err}");
    assert!(
        err.contains("main.qz:8:12: error: a class method `inherited` that is not `static` would stop `Orm::Model`'s hook for the classes below `Plain` (docs/14 §5): declare it `static def self.inherited -> Void`, calling `super` to run `Orm::Model`'s, or give it another name"),
        "{err}"
    );
    assert_eq!(err.matches(": error:").count(), 4, "{err}");
    w.write(
        "app/src/main.qz",
        "class Good < Orm::Model\nend\nclass Bad < Orm::Model\nend\nputs 1\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("main.qz:3:1: error: `Orm::Model.inherited`, run for `Bad`, raised ArgumentError: Bad is refused"),
        "{err}"
    );
}

/// #1322: a class of another cog whose method keeps its block cannot be
/// made the implementation of a `&:` method there by an `include`: in a
/// subclass in the application (another file, another cog), refused at
/// the subclass; nor through an extension of the class there.
#[test]
fn a_cog_class_keeping_its_block_implements_no_anonymous_method_elsewhere() {
    let w = World::new();
    w.write(
        "box/Cog.toml",
        "[cog]\nname = \"box\"\nversion = \"0.1.0\"\n",
    );
    w.write(
        "box/src/box.qz",
        "class Holder\n  def each(&blk: (Int) -> Void)\n    blk.call(1)\n  end\nend\n",
    );
    w.commit("box", Some("v0.1.0"));
    w.app(
        &format!("Box = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("box")),
        "class Sub < Box::Holder\n  include Enumerable[Int]\nend\nclass Other\nend\nextension Box::Holder\n  include Enumerable[Int]\nend\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("main.qz:6:1: error: this extension makes `Box::Holder#each`, which keeps its block (`&blk`), run for `Enumerable#each` on `Box::Holder`, which only yields to it (`&:`), and callers rely on that"),
        "the extension's include: {err}"
    );
    // (`Sub`'s own include makes the pair too, whatever the extension.)
    assert!(
        err.contains("main.qz:1:1: error: `Sub` gets `Enumerable#each`"),
        "{err}"
    );
    assert_eq!(err.matches(": error:").count(), 2, "{err}");
    w.write(
        "app/src/main.qz",
        "class Sub < Box::Holder\n  include Enumerable[Int]\nend\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("main.qz:1:1: error: `Sub` gets `Enumerable#each`, which only yields to its block (`&:`), and its implementation is `Box::Holder#each`, which keeps it (`&blk`)"),
        "{err}"
    );
}

/// #1455's decision (n): an extension in a dependency cog (its root
/// module's body, so scoped to the cog) makes `Nil` the cog's `Mo`: in the application, a branch
/// that would be dead if `nil` were never an `Mo` is checked (`x` stays
/// a `Dep::Mo` there), and a `&.` on an `Mo` may skip. Acceptance stays
/// lexical (`nil` is not an `Mo` argument in the application).
#[test]
fn a_negative_judgment_sees_a_dependency_cogs_extension() {
    let w = World::new();
    w.write(
        "dep/Cog.toml",
        "[cog]\nname = \"dep\"\nversion = \"0.1.0\"\n",
    );
    w.write(
        "dep/src/dep.qz",
        "module Mo\n  def n -> Int = 1\nend\nextension Nil\n  include Mo\nend\n",
    );
    w.commit("dep", Some("v0.1.0"));
    w.app(
        &format!("Dep = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("dep")),
        "def f(x: Dep::Mo) -> Int = x ? 1 : x.size\ndef g(x: Dep::Mo) -> Int? = x&.n\nputs 0\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("main.qz:1:36: error: undefined method `size` for Dep::Mo"),
        "the branch: {err}"
    );
    assert!(!err.contains("cannot be nil"), "the `&.`: {err}");
    assert_eq!(err.matches(": error:").count(), 1, "{err}");
}

#[test]
fn a_library_conditional_extensions_bound_is_judged_with_every_include_1873() {
    // #1873 (decided 2026-12-16, option 1): the run-time table judges a
    // conditional extension's bound with every extension's include
    // counted, whoever lowers the class. `AF < AG[Foo]`, the library's
    // `extension AG[T <: Showy]; include M`, `Foo` a `Showy` through an
    // extension of `Foo` in the library or in the application: an `AF` is
    // an `M` for the application too (main: `false` when the application
    // lowers it), run twice (cold, warm) and built. The other columns:
    // fixtures/conditional_extension_runtime_view_1873.qz.
    let head = "module Showy\n  def show -> String = \"showy\"\nend\nclass Foo\n  def initialize; end\nend\n";
    let tail = "module M\n  def hi -> String = \"M#hi\"\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\nclass AF < AG[Foo]\n  def initialize; end\n  def mv -> Foo = Foo.new\nend\nextension AG[T <: Showy]\n  include M\n  def hi -> String = \"ext#hi #{mv.show}\"\nend\npublic def isit(o: Object) -> Bool = o.is_a?(M)\n";
    let ext_foo = "extension Foo\n  include Showy\nend\n";
    let calls = "puts Lib.isit(Lib::AF.new), Lib.isit(Lib::Foo.new)\n";
    for (label, lib, app) in [
        (
            "the library's extension",
            format!("{head}{ext_foo}{tail}"),
            calls.to_string(),
        ),
        (
            "the application's extension",
            format!("{head}{tail}"),
            format!("extension Lib::Foo\n  include Lib::Showy\nend\n{calls}"),
        ),
    ] {
        let w = World::new();
        w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
        w.write("lib/src/lib.qz", &lib);
        w.commit("lib", Some("v0.1.0"));
        let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
        w.app(&dep, &app);
        let expected = "true\nfalse\n";
        for _ in 0..2 {
            assert_eq!(w.ok("app", &["run"]), expected, "{label}");
        }
        w.ok("app", &["build", "-o", "app.bin"]);
        let run = std::process::Command::new(w.path("app/app.bin"))
            .output()
            .unwrap();
        assert_eq!(String::from_utf8_lossy(&run.stdout), expected, "{label}");
    }
}

#[test]
fn a_library_class_own_method_over_a_conditional_module_runs_in_an_application_1873() {
    // #1873 (#1881's review, F1): the library's `AF < AG[Foo]` with its own
    // `k` over the module `extension AG[T <: Showy]` includes, `Foo` a
    // `Showy` through the application's extension: `AF#k` runs, through
    // the module's `viak` too, whoever lowers the class, cold, warm and
    // built (main: `M#k` warm and built).
    let lib = "module Showy\n  def show -> String = \"showy\"\nend\nclass Foo\n  def initialize; end\nend\nmodule M\n  def k -> String = \"M#k\"\n  def viak -> String = \"viak #{k}\"\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\nclass AF < AG[Foo]\n  def initialize; end\n  def mv -> Foo = Foo.new\n  def k -> String = \"AF#k\"\nend\nextension AG[T <: Showy]\n  include M\nend\npublic def g(x: Object) -> String\n  case x\n  in M then \"m #{x.k} / #{x.viak}\"\n  else \"other\"\n  end\nend\n";
    let w = World::new();
    w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
    w.write("lib/src/lib.qz", lib);
    w.commit("lib", Some("v0.1.0"));
    let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
    w.app(
        &dep,
        "extension Lib::Foo\n  include Lib::Showy\nend\nputs Lib.g(Lib::AF.new)\n",
    );
    let expected = "m AF#k / viak AF#k\n";
    for _ in 0..2 {
        assert_eq!(w.ok("app", &["run"]), expected);
    }
    w.ok("app", &["build", "-o", "app.bin"]);
    let run = std::process::Command::new(w.path("app/app.bin"))
        .output()
        .unwrap();
    assert_eq!(String::from_utf8_lossy(&run.stdout), expected);
}

#[test]
fn a_scoped_include_in_one_test_file_counts_for_the_whole_run_1873() {
    // #1873's F4 (accepted 2026-12-16): a scoped extension's include
    // counts for the whole program's run-time tables, used or not. In a
    // `quarz test` run of two files, `a_test.qz`'s `module S; extension
    // Foo; include Showy` makes the library's `AF < AG[Foo]` an `M` for
    // `b_test.qz` too; `b_test.qz` run alone sees no such include.
    let w = World::new();
    w.write(
        "t/Cog.toml",
        "[cog]\nname = \"tlib\"\nversion = \"0.1.0\"\n",
    );
    w.write(
        "t/src/tlib.qz",
        "module Showy\n  def show -> String = \"showy\"\nend\nclass Foo\n  def initialize; end\nend\nmodule M\n  abstract def k -> String\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\nclass AF < AG[Foo]\n  def initialize; end\n  def mv -> Foo = Foo.new\nend\nextension AG[T <: Showy]\n  include M\n  def k -> String = \"ext#k #{mv.show}\"\nend\npublic def isit(o: Object) -> Bool = o.is_a?(M)\npublic def mk -> Object = AF.new\n",
    );
    w.write(
        "t/test/a_test.qz",
        "require \"test\"\nmodule S\n  extension Tlib::Foo\n    include Tlib::Showy\n  end\nend\nclass ATest < Test::Case\n  def test_a\n    assert_equal(true, Tlib.isit(Tlib.mk))\n  end\nend\n",
    );
    w.write(
        "t/test/b_test.qz",
        "require \"test\"\nclass BTest < Test::Case\n  def test_b\n    assert_equal(true, Tlib.isit(Tlib.mk))\n  end\nend\n",
    );
    for _ in 0..2 {
        let out = w.quarz("t", &["test"]);
        assert!(out.ok, "{}\n{}", out.stdout, out.stderr);
    }
    let out = w.quarz("t", &["test", "test/b_test.qz"]);
    assert!(!out.ok, "b_test.qz alone: {}\n{}", out.stdout, out.stderr);
}

/// #1576's warning under `quarz check`, in an application whose dependency
/// cog has `static` statements (the static rounds lower methods before the
/// sites are known): a site in the application's own method is warned once
/// (its method is lowered again to decide it); a site in the dependency's
/// file is not taken for the program's own (`World::file_groups`, the
/// checker's file id, not the span's unit number), so `check` leaves it to
/// `run`, which lowers the whole program and reports it.
#[test]
fn a_builders_last_conversion_is_told_to_drain_in_an_application() {
    let w = World::new();
    w.write(
        "gen/Cog.toml",
        "[cog]\nname = \"gen\"\nversion = \"0.1.0\"\n",
    );
    w.write(
        "gen/src/gen.qz",
        "class Base\n  static def self.tagged -> Void\n    def_method(:tag) { \"t\" }\n  end\nend\npublic def bytes_of(n: Int) -> Array[Int]\n  b = Array::Builder[Int].new\n  b << n\n  b.to_a\nend\n",
    );
    w.commit("gen", Some("v0.1.0"));
    w.app(
        &format!("Gen = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("gen")),
        "class K < Gen::Base\n  tagged\nend\ndef squares(n: Int) -> Array[Int]\n  b = Array::Builder[Int].new\n  n.times { |i| b << i * i }\n  b.to_a\nend\np squares(3)\np Gen.bytes_of(2)\n",
    );
    let warning =
        "this copies the builder's contents, and the builder is not used again: write `drain`";
    let out = w.quarz("app", &["check"]);
    assert!(out.ok, "{}", out.stderr);
    assert_eq!(
        out.stderr.matches(warning).count(),
        1,
        "check: {}",
        out.stderr
    );
    assert!(
        out.stderr.contains("main.qz:7:3: warning"),
        "check: {}",
        out.stderr
    );
    let out = w.quarz("app", &["run"]);
    assert!(out.ok, "{}", out.stderr);
    assert_eq!(
        out.stderr.matches(warning).count(),
        2,
        "run: {}",
        out.stderr
    );
    assert!(
        out.stderr.contains("gen.qz:9:3: warning"),
        "run: {}",
        out.stderr
    );
}

/// #513: a superclass declared in a file after its subclass's, in one
/// cog (files are declared in name order): its parameter-declared field is
/// still an inherited field of the subclass (the parameter fields are
/// declared superclass first).
#[test]
fn a_parameter_field_of_a_superclass_in_a_later_file_is_inherited() {
    let w = World::new();
    w.write(
        "lib/Cog.toml",
        "[cog]\nname = \"lib\"\nversion = \"0.1.0\"\n",
    );
    w.write(
        "lib/src/a_sub.qz",
        "class Sub < Base\n  def initialize(@x, @y: Int); end\n  def sum -> Int = @x + @y\nend\n",
    );
    w.write(
        "lib/src/z_base.qz",
        "class Base\n  def initialize(@x: Int); end\nend\n",
    );
    w.ok("lib", &["check"]);
}

/// An inherited `new` from another cog (docs/01 §9, #1065): a class
/// method of a library's class calls `new` with no block; a subclass in
/// the application whose `initialize` requires one is refused at that
/// `initialize`, as one requiring an argument is.
#[test]
fn an_inherited_new_from_a_cog_gives_no_required_block() {
    let w = World::new();
    w.write(
        "base/Cog.toml",
        "[cog]\nname = \"base\"\nversion = \"0.1.0\"\n",
    );
    w.write(
        "base/src/base.qz",
        "abstract class Base\n  def self.make -> Base = new\nend\n",
    );
    w.commit("base", Some("v0.1.0"));
    w.app(
        &format!("Base = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("base")),
        "class NeedsBlock < Base::Base\n  @tag: String\n  def initialize(&make: () -> String)\n    @tag = make.call\n  end\nend\nputs 1\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("main.qz:3:3: error: `NeedsBlock#initialize` does not take the arguments of `new` in `Base::Base.make`, which `NeedsBlock` inherits"),
        "{err}"
    );
}

/// A library cog's class cannot inherit from `Random` either (#1417): the
/// refusal runs for every unit, a dependency cog's included.
#[test]
fn a_cogs_subclass_of_random_is_refused() {
    let w = World::new();
    w.write(
        "base/Cog.toml",
        "[cog]\nname = \"base\"\nversion = \"0.1.0\"\n",
    );
    w.write("base/src/base.qz", "class MyR < Random\nend\n");
    w.commit("base", Some("v0.1.0"));
    w.app(
        &format!(
            "Base = {{ git = \"{}\", tag = \"v0.1.0\" }}\n",
            w.url("base")
        ),
        "puts 1\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("base.qz:1:13: error: cannot inherit from the built-in class `Random`"),
        "{err}"
    );
    assert_eq!(err.matches("error:").count(), 1, "{err}");
}

/// #1129: a symbol literal written only in a library cog (in a method
/// nothing calls, and in a `static def` the application's class body runs)
/// is a symbol of the program for `JSON.decode`; a string written nowhere
/// is not, nor a symbol a `static def` computes (`to_sym`) and bakes into
/// the method it generates, though the program holds it (decided on
/// #1129). The VM and the compiled program answer the same.
#[test]
fn json_decode_takes_a_symbol_written_only_in_a_cog() {
    let w = World::new();
    w.write(
        "syms/Cog.toml",
        "[cog]\nname = \"syms\"\nversion = \"0.1.0\"\n",
    );
    w.write(
        "syms/src/syms.qz",
        "def unused -> Symbol = :quince\nclass Holder\n  static def self.tag -> Void\n    t = :rhubarb\n    nil\n  end\n  static def self.bake -> Void\n    s = (\"baked_\" + \"sym\").to_sym\n    def_method(:baked) { s }\n    nil\n  end\nend\n",
    );
    w.commit("syms", Some("v0.1.0"));
    w.app(
        &format!("Syms = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("syms")),
        "require \"json\"\nclass Tagged < Syms::Holder\n  tag\n  bake\nend\nputs Tagged.new.baked.inspect\ndata Pick = (kind: Symbol)\n[\"quince\", \"rhubarb\", \"baked_sym\", \"zzz_nowhere\"].each do |s|\n  pick = JSON.decode?[Pick](\"{\\\"kind\\\": \\\"#{s}\\\"}\")\n  puts \"#{s}: #{pick ? pick.kind.inspect : \"refused\"}\"\nend\n",
    );
    let expected =
        ":baked_sym\nquince: :quince\nrhubarb: :rhubarb\nbaked_sym: refused\nzzz_nowhere: refused\n";
    assert_eq!(w.ok("app", &["run"]), expected);
    let exe = w.path("app/app-bin");
    w.ok("app", &["build", "-o", exe.to_str().unwrap()]);
    let out = Command::new(&exe)
        .env("QUARZ_THREADS", "1")
        .output()
        .unwrap();
    assert_eq!(String::from_utf8_lossy(&out.stdout), expected);
}

#[test]
fn a_generation_into_another_cogs_held_type_is_refused() {
    // #796 (C): a field of a library cog holds its `data` type `D` in
    // place; the application's statement, running the library's `static
    // def`, would give `D` an `==`. Refused at the statement, naming the
    // library's field (docs/14 §5).
    let w = World::new();
    w.write(
        "geo/Cog.toml",
        "[cog]\nname = \"geo\"\nversion = \"0.1.0\"\n",
    );
    w.write(
        "geo/src/geo.qz",
        "module GenEq\n  static def self.gen_eq -> Void\n    def_method(:==, :other) { |other: Object| true }\n  end\nend\ndata D(x: Int)\n  include GenEq\nend\ndata E = (d: D, n: Int)\nmodule Go\n  static def self.go -> Void\n    D.gen_eq\n  end\nend\n",
    );
    w.commit("geo", Some("v0.1.0"));
    w.app(
        &format!("Geo = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("geo")),
        "class C\n  include Geo::Go\n  go\nend\n",
    );
    let out = w.quarz("app", &["check"]);
    assert!(!out.ok, "{}", out.stderr);
    assert!(
        out.stderr.contains(
            "`def_method(:==)`: `Geo::D` is stored in place in the field `@d` of `Geo::E`"
        ),
        "{}",
        out.stderr
    );
}

#[test]
fn statements_run_after_their_ancestors() {
    // docs/14 §2: within a cog, a class's statements run after those of
    // its superclasses, wherever these are written; unrelated classes
    // keep file name order.
    let w = World::new();
    w.write(
        "orm/Cog.toml",
        "[cog]\nname = \"orm\"\nversion = \"0.1.0\"\n",
    );
    w.write(
        "orm/src/model.qz",
        "class Model\n  static def self.gen(n: Symbol) -> Void\n    def_method(n) { 1 }\n  end\n  static def self.gens(n: Symbol) -> Void\n    def_method(n) { \"s\" }\n  end\n  static def self.show -> Void\n    puts \"#{name}: #{methods.map(&:name).select { |m| m.to_s.start_with?(\"g_\") }.inspect}\"\n  end\nend\n",
    );
    w.commit("orm", Some("v0.1.0"));
    w.app(
        &format!("Orm = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("orm")),
        "p Sub.new.g_base\n",
    );
    // `a_sub.qz` sorts before the file declaring `Sub`'s superclass.
    w.write(
        "app/src/a_sub.qz",
        "class Sub < Base\n  show\nend\nclass Lone < Orm::Model\n  gen :g_lone\n  show\nend\n",
    );
    w.write(
        "app/src/b_base.qz",
        "class Base < Orm::Model\n  gen :g_base\nend\nclass Other < Orm::Model\n  show\nend\n",
    );
    let said = |out: &Out| -> Vec<String> {
        out.stderr
            .lines()
            .filter(|l| !l.starts_with("quarz: "))
            .map(str::to_string)
            .collect()
    };
    // `Sub`'s statement waits for `Base`'s, then runs before `Other`'s,
    // whose file sorts after its own.
    let expected = ["Lone: [:g_lone]", "Sub: [:g_base]", "Other: []"];
    // The same with the check cache cold and warm.
    for _ in 0..2 {
        let out = w.quarz("app", &["run"]);
        assert!(out.ok, "{}", out.stderr);
        assert_eq!(out.stdout, "1\n");
        assert_eq!(said(&out), expected);
    }
    // A subclass's statement generating an override of what its
    // superclass's generates is checked against it, though its file
    // sorts first.
    w.write(
        "app/src/a_sub.qz",
        "class Sub < Base\n  gens :g_base\nend\n",
    );
    for _ in 0..2 {
        let out = w.quarz("app", &["check"]);
        assert!(!out.ok);
        assert!(
            out.stderr.contains("a_sub.qz:2:3: error: `g_base` returns String but `Base#g_base`, which it overrides, returns Int"),
            "{}",
            out.stderr
        );
    }
}

#[test]
fn keys_name_cogs_and_scopes_are_closed() {
    let w = World::new();
    w.libraries();
    for who in ["a", "b"] {
        w.write(
            &format!("util-{who}/Cog.toml"),
            &format!("[cog]\nname = \"util-{who}\"\nmodule = \"Util\"\n"),
        );
        w.write(
            &format!("util-{who}/src/table.qz"),
            &format!("class Table\n  def who -> String = \"{who}\"\nend\n"),
        );
        w.commit(&format!("util-{who}"), Some("v1.0.0"));
    }
    w.app(
        &format!(
            "AUtil = {{ git = \"{}\", tag = \"v1.0.0\" }}\nBUtil = {{ git = \"{}\", tag = \"v1.0.0\" }}\nHttpx = {{ git = \"{}\", tag = \"v1.4.0\" }}\n",
            w.url("util-a"),
            w.url("util-b"),
            w.url("httpx")
        ),
        "puts AUtil::Table.new.who\nputs BUtil::Table.new.who\nputs AUtil::Table.name\n",
    );
    assert_eq!(w.ok("app", &["run"]), "a\nb\nUtil::Table\n");
    // With a key renamed, the unchanged main file names nothing (what was
    // checked and kept for it before is not used: docs/05 §2).
    let manifest = std::fs::read_to_string(w.path("app/Cog.toml")).unwrap();
    w.write("app/Cog.toml", &manifest.replace("AUtil =", "AaUtil ="));
    assert!(w
        .fails("app", &["check"])
        .contains("unknown constant `AUtil`"));
    w.write("app/Cog.toml", &manifest);
    // A dependency's dependency is not the application's.
    w.write("app/src/main.qz", "puts Tomlz.parse(\"x\")\n");
    assert!(w
        .fails("app", &["check"])
        .contains("unknown constant `Tomlz`"));
    // A library does not see the application's names (a patched copy).
    w.write("app/src/main.qz", "puts Httpx.get(\"u\")\n");
    w.write("app/src/user.qz", "class AppUser\nend\n");
    std::fs::create_dir_all(w.path("httpx-dev")).unwrap();
    for f in ["Cog.toml", "src/client.qz", "src/response.qz"] {
        w.write(
            &format!("httpx-dev/{f}"),
            &std::fs::read_to_string(w.path("httpx").join(f)).unwrap(),
        );
    }
    let manifest = std::fs::read_to_string(w.path("app/Cog.toml")).unwrap();
    w.write(
        "app/Cog.toml",
        &format!("{manifest}\n[patch]\nHttpx = {{ path = \"../httpx-dev\" }}\n"),
    );
    w.write(
        "httpx-dev/src/peek.qz",
        "class Peek\n  def peek -> String = AppUser.name\nend\n",
    );
    assert!(w
        .fails("app", &["check"])
        .contains("unknown constant `AppUser`"));
    // The patch is used, and is not locked.
    w.write(
        "httpx-dev/src/peek.qz",
        "public def patched -> String = \"patched\"\n",
    );
    w.write("app/src/main.qz", "puts Httpx.patched\n");
    assert_eq!(w.ok("app", &["run"]), "patched\n");
    let lock = std::fs::read_to_string(w.path("app/Cog.lock")).unwrap();
    assert!(!lock.contains("httpx"), "{lock}");
    assert!(lock.contains("tomlz"), "{lock}");
    // A key that would hide a standard constant is refused.
    w.write(
        "app/Cog.toml",
        &format!(
            "{manifest}JSON = {{ git = \"{}\", tag = \"v1.0.0\" }}\n",
            w.url("util-a")
        ),
    );
    assert!(w
        .fails("app", &["check"])
        .contains("name of a built-in or standard library constant"));
}

/// #1105: in a library, a bare name found through an ancestor (here a
/// superclass from another cog, with a nested class) and, later in the
/// walk, as a cog its manifest names, is an error naming both; the full
/// names are accepted.
#[test]
fn a_cog_key_and_an_inherited_name_are_ambiguous() {
    let w = World::new();
    w.write(
        "shapes/Cog.toml",
        "[cog]\nname = \"shapes\"\nversion = \"1.0.0\"\n",
    );
    w.write("shapes/src/circle.qz", "class Circle\nend\n");
    w.commit("shapes", Some("v1.0.0"));
    w.write(
        "frame/Cog.toml",
        "[cog]\nname = \"frame\"\nversion = \"1.0.0\"\n",
    );
    w.write(
        "frame/src/base.qz",
        "class Base\n  class Shape\n  end\nend\n",
    );
    w.commit("frame", Some("v1.0.0"));
    w.write(
        "client/Cog.toml",
        &format!(
            "[cog]\nname = \"client\"\nversion = \"1.0.0\"\n\n[dependencies]\nShape = {{ git = \"{}\", tag = \"v1.0.0\" }}\nFrame = {{ git = \"{}\", tag = \"v1.0.0\" }}\n",
            w.url("shapes"),
            w.url("frame")
        ),
    );
    w.write(
        "client/src/c.qz",
        "class C < Frame::Base\n  def self.n -> String = Shape.name\nend\n\npublic def n -> String = C.n\n",
    );
    w.commit("client", Some("v1.0.0"));
    w.app(
        &format!(
            "Client = {{ git = \"{}\", tag = \"v1.0.0\" }}\n",
            w.url("client")
        ),
        "puts Client.n\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("`Shape` names two things here: `Shapes`, a cog that `client`'s manifest names, and `Frame::Base::Shape`, inherited from `Frame::Base`; write the one you mean in full"),
        "{err}"
    );
}

/// #1121: a dependency's key is the program's own name for the cog (its
/// root module, made with file 0), not a built-in type: a type parameter
/// of that name shadows it, as it shadows the program's own types.
#[test]
fn a_type_parameter_may_be_named_like_a_dependency_key() {
    let w = World::new();
    w.write("t/Cog.toml", "[cog]\nname = \"t\"\nversion = \"1.0.0\"\n");
    w.write("t/src/v.qz", "V = 1\n");
    w.commit("t", Some("v1.0.0"));
    w.app(
        &format!("T = {{ git = \"{}\", tag = \"v1.0.0\" }}\n", w.url("t")),
        "class Box[T]\n  @x: T\n  def initialize(@x: T); end\n  def x -> T = @x\nend\np Box.new(1).x\np T::V\n",
    );
    assert_eq!(w.ok("app", &["run"]), "1\n1\n");
}

#[test]
fn cog_files_hold_declarations_only() {
    let w = World::new();
    w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
    w.write("lib/src/a.qz", "puts \"loading\"\n");
    w.commit("lib", Some("v0.1.0"));
    w.app(
        &format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib")),
        "puts 1\n",
    );
    assert!(w
        .fails("app", &["check"])
        .contains("a cog's files hold declarations only"));
    w.write("lib/src/a.qz", "require_relative \"b\"\n");
    w.commit("lib", Some("v0.1.1"));
    w.app(
        &format!("Lib = {{ git = \"{}\", tag = \"v0.1.1\" }}\n", w.url("lib")),
        "puts 1\n",
    );
    assert!(w
        .fails("app", &["check"])
        .contains("`require_relative` is not needed in a cog"));
    // The application's statements go in src/main.qz.
    w.app("", "puts 1\n");
    w.write("app/src/helper.qz", "puts 2\n");
    assert!(w
        .fails("app", &["check"])
        .contains("statements of the application go in src/main.qz"));
    w.write(
        "app/src/helper.qz",
        "def self_helper -> Int = 2\nclass Helper\n  def self.two -> Int = 2\nend\n",
    );
    w.write("app/src/main.qz", "puts Helper.two\np cog\n");
    assert!(w
        .fails("app", &["check"])
        .contains("`cog` is the top level here"));
    w.write("app/src/main.qz", "puts Helper.two\nputs cog::Helper.two\n");
    assert_eq!(w.ok("app", &["run"]), "2\n2\n");
}

#[test]
fn namespaces_are_added_to_not_reopened() {
    let w = World::new();
    w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
    // `a.qz` loads before the file declaring `Shapes`: the qualified
    // declaration waits for it.
    w.write(
        "lib/src/a.qz",
        "class Shapes::Line\n  def self.k -> Int = Shapes.k + 1\nend\n",
    );
    w.write(
        "lib/src/b.qz",
        "module Shapes\n  def self.k -> Int = 1\nend\n",
    );
    w.commit("lib", Some("v0.1.0"));
    let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
    w.app(&dep, "puts Lib::Shapes::Line.k\n");
    assert_eq!(w.ok("app", &["run"]), "2\n");
    // A dependency's root module is not the application's to add to.
    w.app(&dep, "module Lib\nend\nputs 1\n");
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("`Lib` is already defined; modules cannot be reopened"),
        "{err}"
    );
    assert!(!err.contains("declare `class"), "{err}");
    // Nor to a dependency's modules, nor the standard library's.
    w.app(&dep, "class Lib::Shapes::Q\nend\nputs 1\n");
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("cannot declare in `Lib::Shapes`: it is another cog's"),
        "{err}"
    );
    w.app(&dep, "class Lib::Q\nend\nputs 1\n");
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("cannot declare in `Lib`: it is another cog's"),
        "{err}"
    );
    w.app(&dep, "class JSON::Mine\nend\nputs 1\n");
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("cannot declare in `JSON`: it is in the standard library"),
        "{err}"
    );
    // A cog's files are its root module's body already.
    w.write("lib/src/c.qz", "module Lib\nend\n");
    w.commit("lib", Some("v0.1.1"));
    w.app(
        &format!("Lib = {{ git = \"{}\", tag = \"v0.1.1\" }}\n", w.url("lib")),
        "puts 1\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(err.contains("`Lib` is this cog's root module"), "{err}");
    // Also as `cog::Lib`.
    w.write("lib/src/c.qz", "module cog::Lib\nend\n");
    w.commit("lib", Some("v0.1.4"));
    w.app(
        &format!("Lib = {{ git = \"{}\", tag = \"v0.1.4\" }}\n", w.url("lib")),
        "puts 1\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(err.contains("`Lib` is this cog's root module"), "{err}");
    // Nor may a cog declare a module named like a dependency's key.
    w.write(
        "user/Cog.toml",
        &format!(
            "[cog]\nname = \"user\"\n\n[dependencies]\nLib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n",
            w.url("lib")
        ),
    );
    w.write("user/src/a.qz", "module Lib\nend\n");
    w.commit("user", Some("v0.1.0"));
    w.app(
        &format!(
            "User = {{ git = \"{}\", tag = \"v0.1.0\" }}\n",
            w.url("user")
        ),
        "puts 1\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(err.contains("`Lib` is a dependency of this cog"), "{err}");
    w.write("user/src/a.qz", "Lib = 5\n");
    w.commit("user", Some("v0.1.2"));
    w.app(
        &format!(
            "User = {{ git = \"{}\", tag = \"v0.1.2\" }}\n",
            w.url("user")
        ),
        "puts 1\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(err.contains("`Lib` is a dependency of this cog"), "{err}");
    // A cog declares nothing at the application's top level.
    w.write("user/src/a.qz", "class ::Leak\nend\n");
    w.commit("user", Some("v0.1.3"));
    w.app(
        &format!(
            "User = {{ git = \"{}\", tag = \"v0.1.3\" }}\n",
            w.url("user")
        ),
        "puts 1\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("a cog declares only in its root module"),
        "{err}"
    );
    w.write("user/src/a.qz", "class Lib\nend\n");
    w.commit("user", Some("v0.1.1"));
    w.app(
        &format!(
            "User = {{ git = \"{}\", tag = \"v0.1.1\" }}\n",
            w.url("user")
        ),
        "puts 1\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(err.contains("`Lib` is a dependency of this cog"), "{err}");
    // A class named after the cog is not its root module.
    w.write("lib/src/c.qz", "class Lib\n  def self.k -> Int = 3\nend\n");
    w.commit("lib", Some("v0.1.2"));
    w.app(
        &format!("Lib = {{ git = \"{}\", tag = \"v0.1.2\" }}\n", w.url("lib")),
        "puts Lib::Lib.k\n",
    );
    assert_eq!(w.ok("app", &["run"]), "3\n");
}

/// #1914 (decided 2026-12-18, option 2 narrowed): an application's
/// top-level extension of a dependency cog's class whose include makes a
/// module's method replace an inherited method with a body there is
/// refused at the application's `include` (#1533's rule, judged at the
/// extension). A module method of a new name, one below which the
/// subclass's own method stands (no pair), and one meeting an abstract
/// requirement are accepted and run (`build` too); a mistyped one meeting
/// it is refused by the pair's type check at the same `include` (main
/// said it in the cog's file). Round three's cells: a partial pair
/// against the class's own method, a redundant include of the replaced
/// method's module, a scoped extension's pair said in the application.
/// The
/// standard library's cells are tests/diagnostics.rs
/// `an_extension_of_a_class_declared_elsewhere_replaces_no_body_1914`.
#[test]
fn an_extension_of_a_cogs_class_replaces_no_body_1914() {
    let w = World::new();
    w.write(
        "dep/Cog.toml",
        "[cog]\nname = \"dep\"\nversion = \"0.1.0\"\n",
    );
    w.write(
        "dep/src/dep.qz",
        "class Base\n  def initialize; end\n  def m -> String = \"Base\"\nend\nclass C < Base\nend\nclass C2\n  def initialize; end\nend\nclass D2 < C2\n  def m -> String = \"D2\"\nend\nabstract class AB\n  abstract def m -> String\nend\nabstract class AC < AB\nend\nmodule LN\n  def m -> String = \"LN\"\nend\nclass C3 < Base\n  include LN\nend\nclass G[T]\n  def initialize(@v: T); end\n  def get(d: T) -> T = @v\nend\nmodule LK\n  def k -> String = \"LK\"\nend\nclass B2\n  def initialize; end\nend\nextension B2\n  include LK\nend\nclass C5 < B2\nend\npublic def use(b: Base) -> String = b.m\n",
    );
    w.commit("dep", Some("v0.1.0"));
    let deps = format!("Dep = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("dep"));
    let module = |ty: &str, body: &str| format!("module M\n  def m -> {ty} = {body}\nend\n");
    // Refused at the include.
    for (target, ty, body, want) in [
        ("C", "String", "\"M\"", "main.qz:5:11: error: `include M` makes `M#m` replace `Dep::Base#m`, which has a body, in `Dep::C`, a class of the cog `dep`: an extension does not replace a method of a class declared elsewhere; rename it, or define a function taking the value"),
        ("AC", "Int", "1", "main.qz:5:11: error: `M#m` returns Int but `Dep::AB#m`, which it overrides in `Dep::AC`, which includes `M`, returns String"),
    ] {
        w.app(&deps, &format!("{}extension Dep::{target}\n  include M\nend\nputs 0\n", module(ty, body)));
        let err = w.fails("app", &["check"]);
        assert!(err.contains(want), "{target}: {want}\n{err}");
        assert_eq!(err.matches(": error:").count(), 1, "{target}\n{err}");
    }
    // Round three: #602's partial pair against the class's own method; a
    // redundant include of the replaced method's module (`LK`, which the
    // cog's extension of `B2` brings) on the target, in another extension
    // before or after, or in the same one; a scoped extension's pair said
    // in the application (main's place).
    let lk = "the cog `dep`: an extension does not replace a method of a class declared elsewhere";
    for (main, want) in [
        ("module M\n  def get(d: Int) -> Int = 99\nend\nextension Dep::G[T]\n  include M\nend\nputs 0\n".to_string(), "main.qz:5:11: error: `include M` makes `Dep::G#get(d: T) -> T` replace `M#get(d: Int) -> Int` only for some type arguments of `Dep::G`".to_string()),
        ("module A\n  def k -> String = \"A\"\nend\nextension Dep::C5\n  include Dep::LK\nend\nextension Dep::C5\n  include A\nend\nputs 0\n".to_string(), format!("main.qz:8:11: error: `include A` makes `A#k` replace `Dep::LK#k`, which has a body, in `Dep::C5`, a class of {lk}")),
        ("module A\n  def k -> String = \"A\"\nend\nextension Dep::C5\n  include A\nend\nextension Dep::C5\n  include Dep::LK\nend\nputs 0\n".to_string(), format!("main.qz:5:11: error: `include A` makes `A#k` replace `Dep::LK#k`, which has a body, in `Dep::C5`, a class of {lk}")),
        ("module A\n  def k -> String = \"A\"\nend\nextension Dep::C5\n  include Dep::LK\n  include A\nend\nputs 0\n".to_string(), format!("main.qz:6:11: error: `include A` makes `A#k` replace `Dep::LK#k`, which has a body, in `Dep::C5`, a class of {lk}")),
        ("module Sc\n  module M\n    def m -> Int = 1\n  end\n  extension Dep::C3\n    include M\n  end\nend\nputs 0\n".to_string(), "main.qz:5:3: error: `Dep::LN#m` returns String but `Sc::M#m`, which it overrides in `Dep::C3`, which includes `Dep::LN`, returns Int".to_string()),
    ] {
        w.app(&deps, &main);
        let err = w.fails("app", &["check"]);
        assert!(err.contains(&want), "{main}\n{want}\n{err}");
        assert_eq!(err.matches(": error:").count(), 1, "{main}\n{err}");
    }
    // Accepted, and what runs.
    for (main, want) in [
        ("module M\n  def other -> String = \"M\"\nend\nextension Dep::C\n  include M\nend\nputs Dep::C.new.other, Dep::C.new.m\n", "M\nBase\n"),
        ("module M\n  def m -> String = \"M\"\nend\nextension Dep::C2\n  include M\nend\nputs Dep::D2.new.m, Dep::C2.new.m\n", "D2\nM\n"),
        ("module M\n  def m -> String = \"M\"\nend\nextension Dep::AC\n  include M\nend\nclass X < Dep::AC\n  def initialize; end\nend\nputs X.new.m\n", "M\n"),
        // (The cog's own include brings the module the extension's brings
        // again: the cog's pair, not the extension's.)
        ("module M\n  include Dep::LN\n  def other -> Int = 1\nend\nextension Dep::C3\n  include M\nend\nputs Dep.use(Dep::C3.new), Dep::C3.new.other\n", "LN\n1\n"),
    ] {
        w.app(&deps, main);
        assert_eq!(w.ok("app", &["run"]), want, "{main}");
        let exe = w.path("app/app-bin");
        w.ok("app", &["build", "-o", exe.to_str().unwrap()]);
        let out = Command::new(&exe).env("QUARZ_THREADS", "1").output().unwrap();
        assert_eq!(String::from_utf8_lossy(&out.stdout), want, "{main} (build)");
    }
    // A standard-library class, with the prelude's precompiled state (an
    // application's check): a generic target's partial pair (#602), and
    // the extension in a second file of the application.
    w.app(&deps, "module M\n  def unwrap_or(d: Int) -> Int = d + 99\nend\nextension Result::Ok[T, E]\n  include M\nend\nputs 0\n");
    let err = w.fails("app", &["check"]);
    assert!(err.contains("main.qz:5:11: error: `include M` makes `M#unwrap_or(d: Int) -> Int` replace `Result#unwrap_or(default: T) -> T` only for some type arguments of `Result::Ok`"), "{err}");
    assert_eq!(err.matches(": error:").count(), 1, "{err}");
    // A scoped extension bringing the module too, before or after the
    // top-level one (it makes no pair, and does not hide this one), with
    // the precompiled state.
    for main in [
        "module M\n  def message -> String = \"M\"\nend\nmodule Scope\n  extension StandardError\n    include M\n  end\nend\nextension ArgumentError\n  include M\nend\nputs 0\n",
        "module M\n  def message -> String = \"M\"\nend\nextension ArgumentError\n  include M\nend\nmodule Scope\n  extension StandardError\n    include M\n  end\nend\nputs 0\n",
    ] {
        w.app(&deps, main);
        let err = w.fails("app", &["check"]);
        assert!(err.contains("error: `include M` makes `M#message` replace `Exception#message`, which has a body, in `ArgumentError`, a class of the standard library"), "{main}\n{err}");
        assert_eq!(err.matches(": error:").count(), 1, "{main}\n{err}");
    }
    w.write("app/src/ext.qz", "module M\n  def message -> String = \"M\"\nend\nextension StandardError\n  include M\nend\n");
    w.app(&deps, "puts ArgumentError.new(\"x\").message\n");
    let err = w.fails("app", &["check"]);
    assert!(err.contains("ext.qz:5:11: error: `include M` makes `M#message` replace `Exception#message`, which has a body, in `StandardError`, a class of the standard library"), "{err}");
    assert_eq!(err.matches(": error:").count(), 1, "{err}");
}

#[test]
fn top_level_extensions_stay_in_their_cog() {
    let w = World::new();
    w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
    // A library's top-level extension is active in its files (another
    // file of it uses it), not in the application's.
    w.write(
        "lib/src/a.qz",
        "extension Int\n  def twice -> Int = self * 2\nend\n",
    );
    w.write(
        "lib/src/b.qz",
        "module Calc\n  def self.k -> Int = 21.twice\nend\n",
    );
    w.commit("lib", Some("v0.1.0"));
    let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
    w.app(&dep, "puts Lib::Calc.k\n");
    assert_eq!(w.ok("app", &["run"]), "42\n");
    w.app(&dep, "puts 1.twice\n");
    let err = w.fails("app", &["check"]);
    assert!(err.contains("undefined method `twice`"), "{err}");
    // The application's top-level extension is active in its own files,
    // and changes nothing in the library's.
    w.write(
        "app/src/ext.qz",
        "extension Int\n  def twice -> Int = self * 3\nend\n",
    );
    w.app(&dep, "puts 1.twice, Lib::Calc.k\n");
    assert_eq!(w.ok("app", &["run"]), "3\n42\n");
}

/// Two classes of one name in two cogs are two types: a subclass's method
/// taking the application's `Item` does not pair with its library
/// superclass's taking `Lib::Item` (the pairing rule compares by the
/// checker's type equality, #536 step 5), so it is an overload, and a call
/// with a library item runs the superclass's.
#[test]
fn same_named_classes_of_two_cogs_do_not_pair() {
    let w = World::new();
    w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
    w.write(
        "lib/src/lib.qz",
        "class Item\nend\nclass Base\n  def f(x: Item) -> String = \"Base#f\"\nend\n",
    );
    w.commit("lib", Some("v0.1.0"));
    let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
    w.app(
        &dep,
        "class Item\nend\nclass Sub < Lib::Base\n  def f(x: Item) -> String = \"Sub#f\"\nend\nb: Lib::Base = Sub.new\nputs b.f(Lib::Item.new)\nputs Sub.new.f(Item.new)\n",
    );
    assert_eq!(w.ok("app", &["run"]), "Base#f\nSub#f\n");
}

/// A library generates keywords of the full types of an application's
/// `data` type's fields, and an array of that type (`Meta::TypeRef`, #401,
/// divider#33's shape): a call with a wrong element type is an error at
/// the call, in the application. Interpreted and compiled.
#[test]
fn a_librarys_generated_keywords_take_full_types() {
    let w = World::new();
    w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
    w.write(
        "lib/src/job.qz",
        r##"class Job
  static def self.job_args(t: Type[Object]) -> Void
    ks = t.fields.map { |f| Meta::Keyword.typed(f.name, f.type_ref, true) }
    def_class_method(:enqueue, keywords: ks) do |given|
      "enqueue #{given.keys.join(",")}"
    end
    all = [Meta::Keyword.typed(:args, Meta::TypeRef.of(Array, [Meta::TypeRef.of(t)]), true)]
    def_class_method(:enqueue_all, keywords: all) do |given|
      "enqueue_all"
    end
  end
end
"##,
    );
    w.commit("lib", Some("v0.1.0"));
    let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
    let main = "data ExportArgs = (ids: Array[Int], note: String?)\nclass Export < Lib::Job\n  job_args ExportArgs\nend\n";
    w.app(
        &dep,
        &format!("{main}puts Export.enqueue(ids: [1, 2], note: nil)\nputs Export.enqueue_all(args: [ExportArgs.new([1], \"n\")])\n"),
    );
    let want = "enqueue ids,note\nenqueue_all\n";
    assert_eq!(w.ok("app", &["run"]), want);
    let exe = w.path("app/app-bin");
    w.ok("app", &["build", "-o", exe.to_str().unwrap()]);
    let run = Command::new(&exe).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run.stdout), want);
    for (call, expected) in [
        (
            "Export.enqueue(ids: [\"x\"], note: nil)",
            "array elements have type String but Int was expected",
        ),
        (
            "Export.enqueue_all(args: \"not an array\")",
            "expects Array[ExportArgs] but found String",
        ),
    ] {
        w.app(&dep, &format!("{main}{call}\n"));
        let err = w.fails("app", &["check"]);
        assert!(err.contains(expected), "{call}: {err}");
    }
}

/// #890: a library's base class gives each of an application's classes
/// a field per statement call, of the application's type, filled by its
/// initializer when the constructor the library generates once runs (the
/// class Shareable, the field not `var`). Interpreted and compiled.
#[test]
fn a_librarys_field_initializers_run_in_an_applications_classes() {
    let w = World::new();
    w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
    w.write(
        "lib/src/store.qz",
        r##"abstract class Store
  include Shareable
  @raw: Hash[Symbol, String] = {}
  def raw(n: Symbol) -> String? = @raw[n]?
  static def self.document[T](name: Symbol, type: Type[T]) -> Void
    n = name
    def_field(name, type, nil, nullable: true, reader: true) do -> T?
      (s = @raw[n]?) ? JSON.decode[T](s) : nil
    end
  end
  static def self.table -> Void
    def_initialize(:raw) do |raw: Hash[Symbol, String]|
      @raw = raw
    end
  end
end
"##,
    );
    w.commit("lib", Some("v0.1.0"));
    let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
    w.app(
        &dep,
        "data Settings = (theme: String)\ndata Prefs = (lang: String, size: Int = 3)\nclass Page < Lib::Store\n  document :settings, Settings\n  document :prefs, Prefs\n  table\nend\np = Page.new({settings: \"{\\\"theme\\\":\\\"dark\\\"}\", prefs: \"{\\\"lang\\\":\\\"ja\\\"}\"})\nif (s = p.settings) && (q = p.prefs)\n  puts s.theme, q.lang, q.size\nend\nputs Page.new({}).settings.nil?\n",
    );
    let want = "dark\nja\n3\ntrue\n";
    assert_eq!(w.ok("app", &["run"]), want);
    let exe = w.path("app/app-bin");
    w.ok("app", &["build", "-o", exe.to_str().unwrap()]);
    let run = Command::new(&exe).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run.stdout), want);
}

/// #921: a library's `data` type constructed in the application with
/// literal defaults left out (filled at the call from the library's
/// nodes), interpreted and compiled, twice (the second with the checks
/// read back).
#[test]
fn a_librarys_data_literal_defaults_fill_an_applications_construction() {
    let w = World::new();
    w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
    w.write(
        "lib/src/d.qz",
        "data D = (a: Int, b: Int = -3, c: Float = 1, e: Symbol = :s)\n",
    );
    w.commit("lib", Some("v0.1.0"));
    let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
    w.app(
        &dep,
        "d = Lib::D.new(1)\np d.b, d.c + 0.5, d.e, d == Lib::D.new(1, -3, 1.0, :s)\n",
    );
    let want = "-3\n1.5\n:s\ntrue\n";
    for _ in 0..2 {
        assert_eq!(w.ok("app", &["run"]), want);
        let exe = w.path("app/app-bin");
        w.ok("app", &["build", "-o", exe.to_str().unwrap()]);
        let run = Command::new(&exe).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&run.stdout), want);
    }
}

/// An inherited class method's `new` builds a subclass with the first of
/// its `initialize` overloads that takes what `new` passes, asked under the
/// extensions active where the overload is declared (docs/01 §3, #871):
/// not those of the file the checker happens to check last (the
/// application's). A library's top-level extension making `V` an `N`
/// counts for the library's `Sub`; an application's extension making it
/// one does not, as the library's files do not see it. Interpreted and
/// compiled.
#[test]
fn an_inherited_new_chooses_under_the_overloads_cog() {
    let w = World::new();
    let lib = |ext: &str| {
        format!("module N\nend\nclass V\nend\n{ext}class Base\n  def initialize(x: V); end\n  def self.mk(x: V) -> Self = new(x)\nend\nclass Sub < Base\n  def initialize(x: N)\n    puts \"N\"\n  end\n  def initialize(x: Object)\n    puts \"Object\"\n  end\nend\n")
    };
    for (version, lib_ext, app_ext, want) in [
        ("v0.1.0", "extension V\n  include N\nend\n", "", "N\n"),
        (
            "v0.2.0",
            "",
            "extension Lib::V\n  include Lib::N\nend\n",
            "Object\n",
        ),
    ] {
        w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
        w.write("lib/src/lib.qz", &lib(lib_ext));
        w.commit("lib", Some(version));
        let dep = format!(
            "Lib = {{ git = \"{}\", tag = \"{version}\" }}\n",
            w.url("lib")
        );
        w.app(&dep, &format!("{app_ext}Lib::Sub.mk(Lib::V.new)\n"));
        assert_eq!(w.ok("app", &["run"]), want, "{version}");
        let exe = w.path("app/app-bin");
        w.ok("app", &["build", "-o", exe.to_str().unwrap()]);
        let run = Command::new(&exe).output().unwrap();
        assert_eq!(
            String::from_utf8_lossy(&run.stdout),
            want,
            "{version}, compiled"
        );
    }
}

/// A generated `initialize` is chosen under the extensions active where
/// its generating block is written (docs/01 §3, #871): a library's block
/// sees the library's extension, not the application's, whatever the
/// class body the statement stands in sees. The library generates
/// `initialize(x: N)` then `initialize(x: Object)` into an application's
/// subclass; `V` is an `N` through an extension in the library, or only
/// in the application. Interpreted and compiled.
#[test]
fn a_generated_initialize_chooses_under_its_blocks_view() {
    let w = World::new();
    let lib = |ext: &str| {
        format!("module N\nend\nclass V\nend\n{ext}class Base\n  def initialize(x: V); end\n  def self.mk(x: V) -> Self = new(x)\n  static def self.gen_inits -> Void\n    def_initialize(:x) do |x: N|\n      puts \"N\"\n    end\n    def_initialize(:x) do |x: Object|\n      puts \"Object\"\n    end\n  end\nend\n")
    };
    for (version, lib_ext, app_ext, want) in [
        ("v0.1.0", "extension V\n  include N\nend\n", "", "N\n"),
        (
            "v0.2.0",
            "",
            "extension Lib::V\n  include Lib::N\nend\n",
            "Object\n",
        ),
    ] {
        w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
        w.write("lib/src/lib.qz", &lib(lib_ext));
        w.commit("lib", Some(version));
        let dep = format!(
            "Lib = {{ git = \"{}\", tag = \"{version}\" }}\n",
            w.url("lib")
        );
        w.app(
            &dep,
            &format!("{app_ext}class Sub < Lib::Base\n  gen_inits\nend\nSub.mk(Lib::V.new)\n"),
        );
        assert_eq!(w.ok("app", &["run"]), want, "{version}");
        let exe = w.path("app/app-bin");
        w.ok("app", &["build", "-o", exe.to_str().unwrap()]);
        let run = Command::new(&exe).output().unwrap();
        assert_eq!(
            String::from_utf8_lossy(&run.stdout),
            want,
            "{version}, compiled"
        );
    }
}

/// #1533's decision (ア): a dependency cog's class is not checked again
/// against the application's extensions. `Lib::Num`'s own include of
/// `Cmp` stands over `Mq#between?`, which `extension Object` brings, as on
/// main; the cog's include is not refused in the cog's file.
#[test]
fn a_cogs_own_include_is_not_checked_against_an_extension_of_object() {
    let w = World::new();
    w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
    w.write(
        "lib/src/lib.qz",
        "module Cmp\n  def between?(min: Int, max: Int) -> Bool = true\nend\n\
         class Num\n  include Cmp\n  def initialize; end\nend\n",
    );
    w.commit("lib", Some("v0.1.0"));
    let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
    w.app(
        &dep,
        "module Mq\n  def between?(min: Int, max: Int) -> Bool = false\nend\n\
         extension Object\n  include Mq\nend\n\
         def o(v: Object) -> Bool = v.between?(1, 9)\nputs o(Lib::Num.new)\nputs o(\"s\")\n",
    );
    assert_eq!(w.ok("app", &["run"]), "true\nfalse\n");
}

/// An extension's include at the top level of a library cog takes part in
/// the class's dispatch (here implementing an abstract superclass's
/// method) as one at the application's top level does; one in a module
/// body does not (docs/01 §7, #536). (Over a superclass's method with a
/// body, a top-level extension's include is refused, #1533.)
#[test]
fn a_librarys_top_level_extension_include_overrides() {
    let w = World::new();
    w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
    w.write(
        "lib/src/a.qz",
        "abstract class EB\n  def initialize; end\n  abstract def m(x: Int) -> String\nend\n\
         class XB\n  def initialize; end\n  def m(x: Int) -> String = \"base\"\nend\n\
         module EM\n  def m(x: Int) -> String = \"sub\"\nend\n\
         class EC < EB\n  def initialize; end\nend\n\
         extension EC\n  include EM\nend\n\
         class XC < XB\n  def initialize; end\nend\n\
         module Scope\n  extension XC\n    include EM\n  end\nend\n\
         module Calc\n  def self.via(b: EB) -> String = b.m(1)\n  def self.via_x(b: XB) -> String = b.m(1)\nend\n",
    );
    w.commit("lib", Some("v0.1.0"));
    let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
    w.app(
        &dep,
        "puts Lib::Calc.via(Lib::EC.new), Lib::Calc.via_x(Lib::XC.new)\n",
    );
    assert_eq!(w.ok("app", &["run"]), "sub\nbase\n");
    // Not on a class from outside the cog (std's here): a cog cannot
    // monkey-patch its users (docs/10).
    w.write(
        "lib/src/b.qz",
        "module PM\n  def message -> String = \"patched by lib\"\nend\n\
         extension ArgumentError\n  include PM\nend\n\
         public def touch -> Int = 0\n",
    );
    w.commit("lib", Some("v0.2.0"));
    let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.2.0\" }}\n", w.url("lib"));
    w.app(
        &dep,
        "Lib.touch\nbegin\n  raise ArgumentError.new(\"app's message\")\nrescue ArgumentError => e\n  puts e.message\nend\n\
         e2: Exception = ArgumentError.new(\"x\")\nputs e2.message\n",
    );
    assert_eq!(w.ok("app", &["run"]), "app's message\nx\n");
    // The application's top-level extension overrides on a library's
    // class; one in a module body does not.
    w.app(
        &dep,
        "module EM2\n  def m(x: Int) -> String = \"app sub\"\nend\n\
         class AC < Lib::EB\n  def initialize; end\nend\n\
         class BC < Lib::XB\n  def initialize; end\nend\n\
         extension AC\n  include EM2\nend\n\
         module App\n  extension BC\n    include EM2\n  end\nend\n\
         puts Lib::Calc.via(AC.new), Lib::Calc.via_x(BC.new)\n",
    );
    assert_eq!(w.ok("app", &["run"]), "app sub\nbase\n");
    // A std class's own method overrides a library extension's module
    // method of its name, checked at the library's extension (#536).
    w.write(
        "lib/src/c.qz",
        "module OM\n  def hash -> String = \"om-hash\"\nend\nextension Object\n  include OM\nend\n",
    );
    w.commit("lib", Some("v0.3.0"));
    let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.3.0\" }}\n", w.url("lib"));
    w.app(&dep, "puts Lib.touch\n");
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("`hash` returns Int but `Lib::OM#hash`, which it overrides as `Object#hash`, returns String")
            && err.contains("src/c.qz"),
        "{err}"
    );
}

#[test]
fn a_module_method_implements_a_librarys_generic_requirement() {
    // #1445: an application's class below a library's abstract class
    // includes a module whose method, without type parameters, implements
    // the library's requirement with one of its own: paired as the
    // override relation pairs them, so the library's call through its own
    // type runs it; one with another result is refused at the module's
    // method. (On main the first was accepted and its call through the
    // library's type an internal error: an abstract method no check saw
    // implemented.)
    let w = World::new();
    w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
    w.write(
        "lib/src/a.qz",
        "abstract class P\n  def initialize; end\n  abstract def who[U](n: Int) -> String\nend\n\
         module Calc\n  def self.via(p: P) -> String = p.who[Bool](1)\nend\n",
    );
    w.commit("lib", Some("v0.1.0"));
    let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
    w.app(
        &dep,
        "module MC\n  def who(n: Int) -> String = \"app\"\nend\n\
         class C < Lib::P\n  def initialize; end\n  include MC\nend\n\
         puts Lib::Calc.via(C.new), C.new.who(1)\n",
    );
    assert_eq!(w.ok("app", &["run"]), "app\napp\n");
    w.app(
        &dep,
        "module MC\n  def who(n: Int) -> Int = 0\nend\n\
         class C < Lib::P\n  def initialize; end\n  include MC\nend\n\
         puts Lib::Calc.via(C.new)\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("`who` returns Int but `Lib::P#who`, which it overrides"),
        "{err}"
    );
}

#[test]
fn an_include_pair_an_applications_extension_makes_is_reported_there() {
    // #683: an application's extension of a library's class includes two
    // of the library's modules, one's method overriding the other's with
    // another result. The library checks on its own; the error is at the
    // application's extension, which makes the pair, naming the method.
    let w = World::new();
    w.write(
        "mlib/Cog.toml",
        "[cog]\nname = \"mlib\"\nversion = \"1.0.0\"\nmodule = \"Mlib\"\n",
    );
    w.write(
        "mlib/src/m.qz",
        "module M\n  def m -> Int = 1\nend\nmodule N\n  def m -> String = \"N\"\n  def nn -> String = m + \"!\"\nend\nclass K\n  def initialize; end\nend\n",
    );
    w.commit("mlib", Some("v1.0.0"));
    w.ok("mlib", &["check"]);
    let dep = format!(
        "Mlib = {{ git = \"{}\", tag = \"v1.0.0\" }}\n",
        w.url("mlib")
    );
    w.app(
        &dep,
        "extension Mlib::K\n  include Mlib::N\n  include Mlib::M\nend\nputs 1\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("src/main.qz:1:1: error: `Mlib::M#m` returns Int but `Mlib::N#m`, which it overrides in `Mlib::K`, which includes `Mlib::M`, returns String"),
        "{err}"
    );
    // (Reported at the application; the library's declaration is named
    // by a note only, #1354.)
    assert!(
        !err.lines()
            .any(|l| l.contains("m.qz:") && l.contains(": error:")),
        "{err}"
    );
    // The same pair made in the file that declares the methods is
    // reported at the overriding method, as before.
    w.app(
        "",
        "module M\n  def m -> Int = 1\nend\nmodule N\n  def m -> String = \"N\"\n  def nn -> String = m + \"!\"\nend\nclass K\n  def initialize; end\nend\nextension K\n  include N\n  include M\nend\nputs 1\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("src/main.qz:2:3: error: `m` returns Int but `N#m`, which it overrides in `K`, which includes `M`, returns String"),
        "{err}"
    );
}

#[test]
fn top_level_defs_are_cog_wide() {
    let w = World::new();
    w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
    // A library's top-level `def` is callable from its other files, and
    // has no `self` there either; not from the application.
    w.write(
        "lib/src/a.qz",
        "def helper(x: Int) -> Int = x * 10\ndef same(x: Object) -> Bool = x.equal?(x)\n",
    );
    w.write(
        "lib/src/b.qz",
        "module Calc\n  def self.k -> Int = helper(4) + ::helper(0)\n  def self.same -> Bool = ::same(self)\nend\n",
    );
    w.commit("lib", Some("v0.1.0"));
    let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
    w.app(&dep, "p Lib::Calc.k, Lib::Calc.same\n");
    assert_eq!(w.ok("app", &["run"]), "40\ntrue\n");
    w.app(&dep, "p helper(1)\n");
    let err = w.fails("app", &["check"]);
    assert!(err.contains("undefined method `helper`"), "{err}");
    // The application's files see each other's.
    w.write("app/src/util.qz", "def twice(x: Int) -> Int = x * 2\n");
    w.app(
        &dep,
        "class C\n  def go -> Int = twice(5)\nend\np twice(2), C.new.go\n",
    );
    assert_eq!(w.ok("app", &["run"]), "4\n10\n");
    // One set per name: the same signature in two files is an error.
    w.write("app/src/again.qz", "def twice(x: Int) -> Int = x\n");
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("`twice` is already defined with the same parameters in"),
        "{err}"
    );
    std::fs::remove_file(w.path("app/src/again.qz")).unwrap();
    // A changed signature in one file checks the others again: with the
    // cache, cold then warm, as without it.
    let cache = w.path("checks").display().to_string();
    let run = |env: &[(&str, &str)]| {
        let out = w.quarz_env("app", &["check"], env);
        (out.ok, out.stderr)
    };
    let cached = [("QUARZ_CACHE_DIR", cache.as_str())];
    assert!(run(&cached).0);
    w.write(
        "app/src/util.qz",
        "def twice(x: String) -> String = x + x\n",
    );
    let warm = run(&cached);
    let off = run(&[("QUARZ_NO_CACHE", "1")]);
    assert!(!warm.0, "{}", warm.1);
    assert_eq!(warm, off);
}

#[test]
fn a_scripts_functions_reach_what_requires_it() {
    // A script sees the top-level `def`s of the files it requires, not
    // the other way round.
    let w = World::new();
    w.write(
        "s/lib.qz",
        "def helper(x: Int) -> Int = x * 10\ndef puts(s: String) -> Void = print(\"[lib] \", s, \"\\n\")\n",
    );
    w.write(
        "s/main.qz",
        "require_relative \"lib\"\nclass C\n  def go -> Int = helper(4)\nend\np helper(1), C.new.go\nputs \"hi\"\nputs 2\n::puts \"via\"\n::puts 3\nKernel.puts \"built-in\"\n",
    );
    assert_eq!(
        w.ok("s", &["run", "main.qz"]),
        "10\n40\n[lib] hi\n2\n[lib] via\n3\nbuilt-in\n"
    );
    w.write("s/back.qz", "def back -> Int = only_main\n");
    w.write(
        "s/main2.qz",
        "require_relative \"back\"\ndef only_main -> Int = 3\np back\n",
    );
    let err = w.fails("s", &["check", "main2.qz"]);
    assert!(err.contains("`only_main`"), "{err}");
    // With a standard library module loaded without `require` (loaded
    // first, before the files).
    w.write(
        "s/main3.qz",
        "require_relative \"lib\"\np helper(2)\np JSON.generate([1])\n",
    );
    assert_eq!(w.ok("s", &["run", "main3.qz"]), "20\n\"[1]\"\n");
    // Another file's `require_relative`s decide what a file sees: the
    // cache sees a change of them (warm as without it).
    w.write("s/d.qz", "def dfun -> Int = 7\n");
    w.write("s/c.qz", "require_relative \"d\"\ndef cfun -> Int = 1\n");
    w.write(
        "s/y.qz",
        "require_relative \"c\"\ndef yfun -> Int = dfun + cfun\n",
    );
    w.write(
        "s/x.qz",
        "require_relative \"d\"\nrequire_relative \"y\"\np yfun\n",
    );
    let cache = w.path("checks").display().to_string();
    let run = |env: &[(&str, &str)]| {
        let out = w.quarz_env("s", &["run", "x.qz"], env);
        (out.ok, out.stdout, out.stderr)
    };
    let cached = [("QUARZ_CACHE_DIR", cache.as_str())];
    assert_eq!(run(&cached).1, "8\n");
    w.write("s/c.qz", "def cfun -> Int = 1\n");
    let warm = run(&cached);
    assert!(!warm.0, "{}", warm.1);
    assert_eq!(warm, run(&[("QUARZ_NO_CACHE", "1")]));
}

#[test]
fn test_files_see_the_cogs_functions_one_way() {
    // A cog's test files see its top-level `def`s, their own and what
    // they require; the cog and the other test files do not see theirs.
    let w = World::new();
    w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
    w.write(
        "lib/src/a.qz",
        "def base -> Int = 100\ndef show(x: Object) -> String = \"obj\"\npublic def which -> String = show(1)\n",
    );
    for (f, n) in [("one", 1), ("two", 2)] {
        w.write(
            &format!("lib/test/{f}_test.qz"),
            &format!("require \"test\"\ndef make -> Int = base + {n}\ndef show(x: Int) -> String = \"int\"\nclass T{n} < Test::Case\n  def test_make -> Void\n    assert_equal(100 + {n}, make)\n    assert_equal(\"int\", show(1))\n    assert_equal(\"obj\", Lib.which)\n  end\nend\n"),
        );
    }
    let out = w.ok("lib", &["test"]);
    assert!(out.contains("2 tests, 6 assertions, 0 failures"), "{out}");
    // Its own `def` of a cog's signature is a duplicate.
    w.write("lib/test/three_test.qz", "def base -> Int = 0\n");
    let err = w.fails("lib", &["test"]);
    assert!(
        err.contains("`base` is already defined with the same parameters"),
        "{err}"
    );
}

#[test]
fn a_def_in_another_file_ties_as_in_its_own() {
    // An equally specific `def` beats `Kernel`'s built-in in every file
    // that sees it, and two files' `def`s that fit equally are ambiguous,
    // as two of one file are.
    let w = World::new();
    w.write(
        "app/src/util.qz",
        "def puts[T](*args: T) -> Void = Kernel.puts(\"mine\")\n",
    );
    w.app(
        "",
        "puts 1\n::puts 2\nclass D\n  def go -> Void = puts(3)\nend\nD.new.go\n",
    );
    assert_eq!(w.ok("app", &["run"]), "mine\nmine\nmine\n");
    w.write("app/src/a.qz", "def f[T](x: T) -> String = \"a\"\n");
    w.write("app/src/b.qz", "def f(x: Object) -> String = \"b\"\n");
    w.app("", "p f(1)\n");
    let err = w.fails("app", &["check"]);
    assert!(err.contains("the call of `f` is ambiguous"), "{err}");
}

#[test]
fn a_cogs_functions_come_after_selfs_methods_and_before_kernels() {
    // docs/01 §1: an implicit call finds a method of `self`, then the
    // cog's top-level `def`s, then `Kernel`'s built-in functions, inside
    // a class as at the top level, one set of overloads.
    let w = World::new();
    w.write(
        "app/src/out.qz",
        "def puts(s: String) -> Void = Kernel.puts(\"[cog] \" + s)\n",
    );
    w.app(
        "",
        "class A\n  def hi -> Void = puts(\"A\")\n  def blk -> Void = [1].each { |_| puts(\"block\") }\n  def exe -> Void = 5.instance_exec { puts(\"exec\") }\n  def int -> Void = puts(3)\nend\nclass B < A\n  def puts(s: String) -> Void = Kernel.puts(\"[B] \" + s)\n  def own -> Void = puts(\"B\")\nend\nclass N\n  def puts(n: Int) -> Void = Kernel.puts(\"[N] #{n}\")\n  def go -> Void\n    puts(1)\n    puts(\"s\")\n    puts(1.5)\n  end\nend\nN.new.go\na = A.new\na.hi\na.blk\na.exe\na.int\nB.new.own\nB.new.hi\nputs(\"top\")\nKernel.puts(\"built-in\")\n",
    );
    assert_eq!(
        w.ok("app", &["run"]),
        "[N] 1\n[cog] s\n1.5\n[cog] A\n[cog] block\n[cog] exec\n3\n[B] B\n[cog] A\n[cog] top\nbuilt-in\n"
    );
}

/// A function an `extension Kernel` gives is found bare where the
/// extension is active (#885): a library's module given by `using` in
/// the application, its top-level one in its own files only; and a
/// function of another cog that the call does not see makes no
/// ambiguity with it.
#[test]
fn a_kernel_extensions_functions_are_found_where_it_is_active() {
    let w = World::new();
    w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
    w.write(
        "lib/src/helpers.qz",
        "module Helpers\n  extension Kernel\n    def self.answer -> Int = 42\n  end\nend\n",
    );
    // The library's own function `answer`, which the application does
    // not see, and a top-level extension active in the library's files.
    w.write(
        "lib/src/own.qz",
        "def answer -> Int = 1\nextension Kernel\n  def self.inner -> Int = 7\nend\nmodule Calc\n  def self.k -> Int = answer + inner\nend\n",
    );
    w.commit("lib", Some("v0.1.0"));
    let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
    w.app(
        &dep,
        "using Lib::Helpers\nclass C\n  def go -> Int = [1].map { |x| x + answer }.sum\nend\np answer, ::answer, C.new.go, Lib::Calc.k\n",
    );
    assert_eq!(w.ok("app", &["run"]), "42\n42\n43\n8\n");
    // The library's top-level extension stays in its files.
    w.app(&dep, "p inner\n");
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("undefined local variable or method `inner`"),
        "{err}"
    );
}

/// A `using` at a library file's top level names what the rest of the file
/// does (#2356): its dependency's key and its own modules (`Name`,
/// `cog::Name`), whether the application has such names itself, another
/// cog's, or none; an application's name is not the library's.
/// Interpreted and compiled.
#[test]
fn a_library_files_using_is_resolved_in_its_cog_2356() {
    let w = World::new();
    let extension = |n: i32| {
        format!("module Ints\n  extension Int\n    def dbl -> Int = self * {n}\n  end\nend\n")
    };
    w.write("dep/Cog.toml", "[cog]\nname = \"dep\"\n");
    w.write("dep/src/ints.qz", &extension(2));
    w.commit("dep", Some("v0.1.0"));
    w.write("other/Cog.toml", "[cog]\nname = \"other\"\n");
    w.write("other/src/ints.qz", &extension(100));
    w.commit("other", Some("v0.1.0"));
    w.write(
        "lib/Cog.toml",
        &format!(
            "[cog]\nname = \"lib\"\n\n[dependencies]\nD = {{ git = \"{}\", tag = \"v0.1.0\" }}\n",
            w.url("dep")
        ),
    );
    w.write(
        "lib/src/by_key.qz",
        "using D::Ints\npublic def key(n: Int) -> Int = n.dbl\n",
    );
    w.write(
        "lib/src/own.qz",
        "module Own\n  extension Int\n    def tpl -> Int = self * 3\n  end\nend\n",
    );
    w.write(
        "lib/src/by_name.qz",
        "using Own\npublic def bare(n: Int) -> Int = n.tpl\n",
    );
    w.write(
        "lib/src/by_cog.qz",
        "using cog::Own\npublic def cogs(n: Int) -> Int = n.tpl\n",
    );
    w.write(
        "lib/src/by_top.qz",
        "using ::D::Ints\npublic def top(n: Int) -> Int = n.dbl\n",
    );
    w.commit("lib", Some("v0.1.0"));
    let own = w.quarz("lib", &["check"]);
    assert!(own.ok, "{}", own.stderr);
    let lib = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
    let other = format!(
        "{lib}D = {{ git = \"{}\", tag = \"v0.1.0\" }}\n",
        w.url("other")
    );
    let calls = "p Lib.key(1), Lib.bare(1), Lib.cogs(1), Lib.top(1)\n";
    for (deps, main, want) in [
        (&lib, calls.to_string(), "2\n3\n3\n2\n"),
        // (The application's `D` and `Own` are others.)
        (&other, format!("using D::Ints\n{calls}p 1.dbl\n"), "2\n3\n3\n2\n100\n"),
        (
            &lib,
            format!("module Own\n  extension Int\n    def tpl -> Int = self * 7\n  end\nend\nusing Own\n{calls}p 1.tpl\n"),
            "2\n3\n3\n2\n7\n",
        ),
    ] {
        w.app(deps, &main);
        assert_eq!(w.ok("app", &["run"]), want);
        // (The second check reads the library's results from the cache.)
        assert_eq!(w.ok("app", &["run"]), want);
        assert!(w.quarz("app", &["build", "-o", "app.bin"]).ok);
        let out = std::process::Command::new(w.path("app/app.bin")).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&out.stdout), want);
    }
    // A name only the application has.
    w.write(
        "lib/src/by_cog.qz",
        "using Theirs\npublic def cogs(n: Int) -> Int = n.tpl\n",
    );
    w.commit("lib", Some("v0.2.0"));
    w.app(
        &lib.replace("v0.1.0", "v0.2.0"),
        "module Theirs\n  extension Int\n    def tpl -> Int = self * 7\n  end\nend\np Lib.cogs(1)\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("by_cog.qz:1:1: error: unknown constant `Theirs`"),
        "{err}"
    );
    // The library's own key in the application: no name in the library, in
    // a file's `using` as in the rest of the file.
    w.write(
        "lib/src/by_cog.qz",
        "using Lib::Own\npublic def cogs(n: Int) -> Int = n.tpl\n",
    );
    w.commit("lib", Some("v0.3.0"));
    w.app(&lib.replace("v0.1.0", "v0.3.0"), "p Lib.cogs(1)\n");
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("by_cog.qz:1:1: error: unknown constant `Lib`"),
        "{err}"
    );
}

/// A standard module's top-level `extension Kernel` (`Decimal(...)`,
/// `URI(...)`) gives its functions in a cog whose files name the module's
/// constants or require it, the library's as the application's, as the
/// prelude's are everywhere (docs/01 §7, #936); an application that
/// declares the name itself loads no module, and has no such function.
/// Interpreted and compiled.
#[test]
fn a_standard_modules_kernel_functions_are_active_where_it_is_named() {
    let w = World::new();
    w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
    w.write(
        "lib/src/money.qz",
        "module Money\n  def self.total(texts: Array[String]) -> String\n    texts.reduce(Decimal(0)) { |s, t| s + Decimal(t) }.to_s\n  end\nend\n",
    );
    w.write("lib/src/net.qz", "require \"uri\"\nmodule Net\n  def self.host(u: String) -> String = URI(u).host || \"\"\nend\n");
    w.commit("lib", Some("v0.1.0"));
    let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
    w.app(
        &dep,
        "puts Lib::Money.total([\"1.5\", \"2.25\"]), Lib::Net.host(\"http://example.com/\"), Decimal(\"0.10\")\n",
    );
    let want = "3.75\nexample.com\n0.10\n";
    assert_eq!(w.ok("app", &["run"]), want);
    let exe = w.path("app/app-bin");
    w.ok("app", &["build", "-o", exe.to_str().unwrap()]);
    let run = Command::new(&exe).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run.stdout), want);
    // The application's own `Decimal`: `decimal` is not loaded, and its
    // function is not there.
    w.app(
        "",
        "class Decimal\n  def initialize; end\nend\np Decimal(\"1\")\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(err.contains("undefined method `Decimal` for main"), "{err}");
    // The application's own `extension Kernel` with the signature `uri`'s
    // function has: two extensions' functions of one signature, ambiguous
    // at a bare call and at `::URI`, the module named (only a program's
    // function hides the module's); of another signature, an overload.
    w.app(
        "",
        "extension Kernel\n  def self.URI(text: String) -> URI = URI.parse(\"http://mine/\")\nend\np URI(\"http://example.com/\").host\np ::URI(\"http://example.com/\").host\n",
    );
    let err = w.fails("app", &["check"]);
    assert_eq!(
        err.matches("the call of `URI` is ambiguous: the standard module `uri`'s `extension Kernel` and this program's top-level extension of `Kernel`, both active here, each define it with the same parameters")
            .count(),
        2,
        "{err}"
    );
    w.app(
        "",
        "extension Kernel\n  def self.URI(n: Int) -> String = \"mine #{n}\"\nend\np URI(\"http://example.com/\").host\np URI(3)\np ::URI(4)\n",
    );
    assert_eq!(
        w.ok("app", &["run"]),
        "\"example.com\"\n\"mine 3\"\n\"mine 4\"\n"
    );
}

#[test]
fn versions_follow_minimal_version_selection() {
    let w = World::new();
    let untagged = w.libraries();
    let httpx = format!(
        "Httpx = {{ git = \"{}\", tag = \"v1.4.0\" }}\n",
        w.url("httpx")
    );
    let main = "puts Httpx.get(\"u\").body\n";
    // The highest version asked for.
    w.app(
        &format!(
            "{httpx}Tomlz = {{ git = \"{}\", tag = \"v0.8.3\" }}\n",
            w.url("tomlz")
        ),
        main,
    );
    w.ok("app", &["check"]);
    assert_eq!(w.locked_version("app", "tomlz"), "0.8.3");
    // Dropping the requirement lowers it again.
    w.app(&httpx, main);
    assert!(w
        .fails("app", &["check", "--locked"])
        .contains("Cog.lock is out of date"));
    w.ok("app", &["check"]);
    assert_eq!(w.locked_version("app", "tomlz"), "0.8.1");
    // 0.8 and 0.9 are not compatible.
    w.app(
        &format!(
            "{httpx}Tomlz = {{ git = \"{}\", tag = \"v0.9.0\" }}\n",
            w.url("tomlz")
        ),
        main,
    );
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("httpx 1.4.0 needs") && err.contains("not compatible"),
        "{err}"
    );
    // An untagged commit gets a pseudo-version after the nearest tag.
    w.app(
        &format!(
            "Tomlz = {{ git = \"{}\", rev = \"{untagged}\" }}\n",
            w.url("tomlz")
        ),
        "puts Tomlz::LEVEL\n",
    );
    assert_eq!(w.ok("app", &["run"]), "9\n");
    let v = w.locked_version("app", "tomlz");
    assert!(
        v.starts_with("0.9.1-0.") && v.ends_with(&untagged[..12]),
        "{v}"
    );
    // A `rev` in the application's manifest is also a ceiling.
    let v081 = w.git("tomlz", &["rev-parse", "v0.8.1"]);
    let v083 = w.git("tomlz", &["rev-parse", "v0.8.3"]);
    let _ = v083;
    w.write(
        "mid/Cog.toml",
        &format!("[cog]\nname = \"mid\"\n\n[dependencies]\nTomlz = {{ git = \"{}\", tag = \"v0.8.3\" }}\n", w.url("tomlz")),
    );
    w.write("mid/src/m.qz", "X = 1\n");
    w.commit("mid", Some("v0.1.0"));
    w.app(
        &format!(
            "Tomlz = {{ git = \"{}\", rev = \"{v081}\" }}\nMid = {{ git = \"{}\", tag = \"v0.1.0\" }}\n",
            w.url("tomlz"),
            w.url("mid")
        ),
        "puts Mid::X\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("pins") && err.contains("0.8.1") && err.contains("0.8.3"),
        "{err}"
    );
}

#[test]
fn the_lock_is_verified_reused_and_vendored() {
    let w = World::new();
    w.libraries();
    w.app(
        &format!(
            "Httpx = {{ git = \"{}\", tag = \"v1.4.0\" }}\n",
            w.url("httpx")
        ),
        "puts Httpx.get(\"u\").body\n",
    );
    assert_eq!(w.ok("app", &["run"]), "Value(body)\n");
    // With the lock and the cache, nothing needs git.
    assert_eq!(w.ok("app", &["run", "--offline"]), "Value(body)\n");
    assert!(w
        .ok("app", &["cog", "verify"])
        .contains("every cog matches"));
    // A cached tree that changed is refused.
    let cached = std::fs::read_dir(w.path("cache/src"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .find(|p| {
            p.file_name()
                .unwrap()
                .to_string_lossy()
                .starts_with("httpx-")
        })
        .unwrap();
    let file = cached.join("src/client.qz");
    make_writable(&cached);
    let original = std::fs::read_to_string(&file).unwrap();
    std::fs::write(&file, format!("{original}# changed\n")).unwrap();
    assert!(w.fails("app", &["run"]).contains("do not match Cog.lock"));
    assert!(!w.quarz("app", &["cog", "verify"]).ok);
    std::fs::write(&file, original).unwrap();
    // vendor/ serves the cogs without the cache.
    assert!(w.ok("app", &["cog", "vendor"]).contains("copied 2 cog(s)"));
    make_writable(&w.path("cache"));
    std::fs::remove_dir_all(w.path("cache")).unwrap();
    assert_eq!(w.ok("app", &["run", "--offline"]), "Value(body)\n");
    // A lock that the manifest has outgrown, with --offline, cannot be
    // resolved again.
    std::fs::remove_dir_all(w.path("app/vendor")).unwrap();
    w.app(
        &format!("Httpx = {{ git = \"{}\", tag = \"v1.4.0\" }}\nTomlz = {{ git = \"{}\", tag = \"v0.9.0\" }}\n", w.url("httpx"), w.url("tomlz")),
        "puts 1\n",
    );
    let err = w.fails("app", &["check", "--offline"]);
    assert!(err.contains("--offline"), "{err}");
}

/// docs/10 §2: `Cog.local.toml` holds a `[patch]` table of this machine's,
/// merged over `Cog.toml`'s at the root of the movement (the application,
/// or a library under `quarz test`), not locked, marked by `cog tree`.
#[test]
fn cog_local_toml_patches_at_the_root() {
    let w = World::new();
    w.libraries();
    let dep = format!(
        "Tomlz = {{ git = \"{}\", tag = \"v0.8.1\" }}\n",
        w.url("tomlz")
    );
    w.app(&dep, "puts Tomlz.parse(\" x \")\n");
    assert_eq!(w.ok("app", &["run"]), "Value(x)\n");
    // A local copy, patched by the local file alone.
    std::fs::create_dir_all(w.path("tomlz-dev/src")).unwrap();
    w.write(
        "tomlz-dev/Cog.toml",
        "[cog]\nname = \"tomlz\"\nversion = \"0.8.1\"\n",
    );
    w.write(
        "tomlz-dev/src/value.qz",
        "public def parse(text: String) -> String = \"local #{text.strip}\"\n",
    );
    let lock = std::fs::read_to_string(w.path("app/Cog.lock")).unwrap();
    w.write(
        "app/Cog.local.toml",
        "[patch]\nTomlz = { path = \"../tomlz-dev\" }\n",
    );
    assert_eq!(w.ok("app", &["run"]), "local x\n");
    // The lock is resolved without it: unchanged, and `--locked` holds.
    let read_lock = || std::fs::read_to_string(w.path("app/Cog.lock")).unwrap();
    assert_eq!(read_lock(), lock);
    assert_eq!(w.ok("app", &["run", "--locked"]), "local x\n");
    let tree = w.ok("app", &["cog", "tree"]);
    assert!(
        tree.contains("tomlz 0.8.1 (patched: ") && tree.contains(", Cog.local.toml; locked 0.8.1)"),
        "{tree}"
    );
    // A local copy that needs what the lock does not have: resolved for
    // the build, not written; refused with `--locked`.
    w.write(
        "extra/Cog.toml",
        "[cog]\nname = \"extra\"\nversion = \"1.0.0\"\n",
    );
    w.write("extra/src/e.qz", "E = 1\n");
    w.commit("extra", Some("v1.0.0"));
    w.write(
        "tomlz-dev/Cog.toml",
        &format!(
            "[cog]\nname = \"tomlz\"\nversion = \"0.8.1\"\n\n[dependencies]\nExtra = {{ git = \"{}\", tag = \"v1.0.0\" }}\n",
            w.url("extra")
        ),
    );
    assert_eq!(w.ok("app", &["run"]), "local x\n");
    assert_eq!(read_lock(), lock);
    let err = w.fails("app", &["run", "--locked"]);
    assert!(
        err.contains("a cog Cog.local.toml patches needs what Cog.lock does not have")
            && err.contains("(--locked)"),
        "{err}"
    );
    w.write(
        "tomlz-dev/Cog.toml",
        "[cog]\nname = \"tomlz\"\nversion = \"0.8.1\"\n",
    );
    // Over `Cog.toml`'s own entry for the same key.
    std::fs::create_dir_all(w.path("tomlz-other/src")).unwrap();
    w.write(
        "tomlz-other/Cog.toml",
        "[cog]\nname = \"tomlz\"\nversion = \"0.8.1\"\n",
    );
    w.write(
        "tomlz-other/src/value.qz",
        "public def parse(text: String) -> String = \"other\"\n",
    );
    w.app(
        &format!("{dep}\n[patch]\nTomlz = {{ path = \"../tomlz-other\" }}\n"),
        "puts Tomlz.parse(\" x \")\n",
    );
    assert_eq!(w.ok("app", &["run"]), "local x\n");
    std::fs::remove_file(w.path("app/Cog.local.toml")).unwrap();
    assert_eq!(w.ok("app", &["run"]), "other\n");
    let tree = w.ok("app", &["cog", "tree"]);
    assert!(!tree.contains("Cog.local.toml"), "{tree}");
    // A table other than `[patch]`, and a key that is no dependency.
    w.write(
        "app/Cog.local.toml",
        "[dependencies]\nX = { git = \"x\" }\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("Cog.local.toml holds a [patch] table only"),
        "{err}"
    );
    w.write(
        "app/Cog.local.toml",
        "[patch]\nNope = { path = \"../tomlz-dev\" }\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("[patch] `Nope` is not a dependency of this cog"),
        "{err}"
    );
    std::fs::remove_file(w.path("app/Cog.local.toml")).unwrap();
    // A library under `quarz test`: its own local file applies.
    w.write(
        "lib/Cog.toml",
        &format!("[cog]\nname = \"lib\"\nversion = \"0.1.0\"\n\n[dependencies]\n{dep}"),
    );
    w.write(
        "lib/src/lib.qz",
        "public def shown -> String = Tomlz.parse(\" y \").to_s\n",
    );
    w.write(
        "lib/test/lib_test.qz",
        "require \"test\"\nclass LibTest < Test::Case\n  def test_shown -> Void = assert_equal(\"local y\", Lib.shown)\nend\n",
    );
    w.write(
        "lib/Cog.local.toml",
        "[patch]\nTomlz = { path = \"../tomlz-dev\" }\n",
    );
    let out = w.ok("lib", &["test"]);
    assert!(out.contains("1 tests, 1 assertions, 0 failures"), "{out}");
}

/// A local copy that asks for a later version of a locked cog than the
/// lock holds builds with that version (resolved for the build alone),
/// and `--locked` refuses it.
#[test]
fn a_local_copy_asking_for_more_than_the_lock() {
    let w = World::new();
    w.write(
        "extra/Cog.toml",
        "[cog]\nname = \"extra\"\nversion = \"1.0.0\"\n",
    );
    w.write("extra/src/e.qz", "public def ver -> String = \"e1.0\"\n");
    w.commit("extra", Some("v1.0.0"));
    w.write(
        "extra/Cog.toml",
        "[cog]\nname = \"extra\"\nversion = \"1.1.0\"\n",
    );
    w.write("extra/src/e.qz", "public def ver -> String = \"e1.1\"\n");
    w.commit("extra", Some("v1.1.0"));
    let needs = |tag: &str| {
        format!(
            "[cog]\nname = \"base\"\nversion = \"0.1.0\"\n\n[dependencies]\nExtra = {{ git = \"{}\", tag = \"{tag}\" }}\n",
            w.url("extra")
        )
    };
    w.write("base/Cog.toml", &needs("v1.0.0"));
    w.write(
        "base/src/b.qz",
        "public def show -> String = \"git #{Extra.ver}\"\n",
    );
    w.commit("base", Some("v0.1.0"));
    w.write("base-dev/Cog.toml", &needs("v1.1.0"));
    w.write(
        "base-dev/src/b.qz",
        "public def show -> String = \"local #{Extra.ver}\"\n",
    );
    w.app(
        &format!(
            "Base = {{ git = \"{}\", tag = \"v0.1.0\" }}\n",
            w.url("base")
        ),
        "puts Base.show\n",
    );
    assert_eq!(w.ok("app", &["run"]), "git e1.0\n");
    let lock = std::fs::read_to_string(w.path("app/Cog.lock")).unwrap();
    w.write(
        "app/Cog.local.toml",
        "[patch]\nBase = { path = \"../base-dev\" }\n",
    );
    assert_eq!(w.ok("app", &["run"]), "local e1.1\n");
    assert_eq!(
        std::fs::read_to_string(w.path("app/Cog.lock")).unwrap(),
        lock
    );
    let err = w.fails("app", &["run", "--locked"]);
    assert!(
        err.contains("base asks for") && err.contains("at tag v1.1.0, the lock holds 1.0.0"),
        "{err}"
    );
}

/// docs/10 §6: inside a cog, `::Key` (and `cog::Key`) is its own
/// manifest's key, never the application's: a library reaches a key that
/// a nested declaration hides, `::` a standard class its own declaration
/// hides, and an application and a dependency with the same key for
/// different cogs each reach their own.
#[test]
fn a_cogs_absolute_names_are_its_own() {
    let w = World::new();
    for (repo, module) in [("inner", "Inner"), ("other", "Other")] {
        w.write(
            &format!("{repo}/Cog.toml"),
            &format!("[cog]\nname = \"{repo}\"\nversion = \"1.0.0\"\nmodule = \"{module}\"\n"),
        );
        w.write(
            &format!("{repo}/src/who.qz"),
            &format!("public def who -> String = \"{repo}\"\n"),
        );
        w.commit(repo, Some("v1.0.0"));
    }
    w.write(
        "lib/Cog.toml",
        &format!(
            "[cog]\nname = \"lib\"\nversion = \"1.0.0\"\n\n[dependencies]\nX = {{ git = \"{}\", tag = \"v1.0.0\" }}\n",
            w.url("inner")
        ),
    );
    // `Wrap::X` hides the key `X` inside `Wrap`.
    w.write(
        "lib/src/wrap.qz",
        "class Duration\nend\nmodule Wrap\n  class X\n  end\n  def self.a -> String = ::X.who\n  def self.b -> String = cog::X.who\n  def self.c -> String = X.name\n  def self.e -> String = ::Duration.name + \" \" + cog::Duration.name\nend\npublic def d -> String = ::X.who\n",
    );
    w.commit("lib", Some("v1.0.0"));
    let lib = format!("Lib = {{ git = \"{}\", tag = \"v1.0.0\" }}\n", w.url("lib"));
    // An application that does not list the key.
    // (`::Duration` is the standard class the cog's own hides.)
    w.app(
        &lib,
        "puts Lib::Wrap.a, Lib::Wrap.b, Lib::Wrap.c, Lib.d, Lib::Wrap.e\n",
    );
    assert_eq!(
        w.ok("app", &["run"]),
        "inner\ninner\nLib::Wrap::X\ninner\nDuration Lib::Duration\n"
    );
    // One whose key `X` is another cog: each `::X` is its own.
    w.app(
        &format!(
            "{lib}X = {{ git = \"{}\", tag = \"v1.0.0\" }}\n",
            w.url("other")
        ),
        "puts Lib::Wrap.a, Lib.d, ::X.who, X.who\n",
    );
    assert_eq!(w.ok("app", &["run"]), "inner\ninner\nother\nother\n");
}

/// `quarz cog init` keeps `Cog.local.toml` out of version control, once.
#[test]
fn cog_init_ignores_the_local_file() {
    let w = World::new();
    std::fs::create_dir_all(w.path("a")).unwrap();
    w.ok("a", &["cog", "init"]);
    assert_eq!(
        std::fs::read_to_string(w.path("a/.gitignore")).unwrap(),
        "/Cog.local.toml\n"
    );
    std::fs::create_dir_all(w.path("b")).unwrap();
    w.write("b/.gitignore", "/target");
    w.ok("b", &["cog", "init"]);
    assert_eq!(
        std::fs::read_to_string(w.path("b/.gitignore")).unwrap(),
        "/target\n/Cog.local.toml\n"
    );
    std::fs::create_dir_all(w.path("c")).unwrap();
    w.write("c/.gitignore", "Cog.local.toml\n");
    w.ok("c", &["cog", "init"]);
    assert_eq!(
        std::fs::read_to_string(w.path("c/.gitignore")).unwrap(),
        "Cog.local.toml\n"
    );
}

#[test]
fn cog_add_writes_a_tag_or_a_rev() {
    let w = World::new();
    w.libraries();
    std::fs::create_dir_all(w.path("app")).unwrap();
    assert!(w.ok("app", &["cog", "init"]).contains("`app`"));
    assert_eq!(w.ok("app", &["run"]), "Hello from app!\n");
    // A tag, under another key than the module the cog declares.
    let out = w.ok(
        "app",
        &[
            "cog",
            "add",
            &w.url("httpx"),
            "--tag",
            "v1.4.0",
            "--as",
            "Http",
        ],
    );
    assert!(
        out.contains("added `Http`") && out.contains("tag = \"v1.4.0\""),
        "{out}"
    );
    w.write("app/src/main.qz", "puts Http.get(\"u\")\n");
    assert_eq!(w.ok("app", &["run"]), "httpx 1.4.0 u\n");
    // tomlz's default branch is an untagged 0.9 commit: written as a rev,
    // but httpx needs 0.8, so the addition is refused and undone.
    let before = std::fs::read_to_string(w.path("app/Cog.toml")).unwrap();
    assert!(w
        .fails("app", &["cog", "add", &w.url("tomlz")])
        .contains("not compatible"));
    assert_eq!(
        std::fs::read_to_string(w.path("app/Cog.toml")).unwrap(),
        before
    );
    // A tagged head is written as its tag.
    w.write("plain/Cog.toml", "[cog]\nname = \"plain\"\n");
    w.write("plain/src/p.qz", "P = 1\n");
    w.commit("plain", Some("v2.1.0"));
    let out = w.ok("app", &["cog", "add", &w.url("plain")]);
    assert!(
        out.contains("added `Plain`") && out.contains("tag = \"v2.1.0\""),
        "{out}"
    );
    // An untagged head as its commit.
    w.write("plain/src/q.qz", "Q = 2\n");
    let head = w.commit("plain", None);
    let out = w.ok("app", &["cog", "add", &w.url("plain"), "--as", "Plain2"]);
    assert!(out.contains(&format!("rev = \"{head}\"")), "{out}");
}

/// A cog at `version` of repository `repo` (module `module`) whose
/// manifest lists `deps` (key, repo, tag), committed and tagged.
fn publish(w: &World, repo: &str, version: &str, deps: &[(&str, &str, &str)]) {
    let mut manifest =
        format!("[cog]\nname = \"{repo}\"\nversion = \"{version}\"\n\n[dependencies]\n");
    for (key, dep, tag) in deps {
        manifest.push_str(&format!(
            "{key} = {{ git = \"{}\", tag = \"{tag}\" }}\n",
            w.url(dep)
        ));
    }
    w.write(&format!("{repo}/Cog.toml"), &manifest);
    w.write(&format!("{repo}/src/v.qz"), &format!("V = \"{version}\"\n"));
    w.commit(repo, Some(&format!("v{version}")));
}

#[test]
fn a_lock_just_resolved_is_used_as_it_is() {
    // The resolution visits A 1.0.0 (asking for C 1.5.0) before B lifts A
    // to 1.1.0 (asking for C 1.2.0): C stays at 1.5.0, and the next run
    // must take the lock as it is.
    let w = World::new();
    publish(&w, "c", "1.2.0", &[]);
    publish(&w, "c", "1.5.0", &[]);
    publish(&w, "a", "1.0.0", &[("C", "c", "v1.5.0")]);
    publish(&w, "a", "1.1.0", &[("C", "c", "v1.2.0")]);
    publish(&w, "b", "1.0.0", &[("A", "a", "v1.1.0")]);
    w.app(
        &format!(
            "A = {{ git = \"{}\", tag = \"v1.0.0\" }}\nB = {{ git = \"{}\", tag = \"v1.0.0\" }}\n",
            w.url("a"),
            w.url("b")
        ),
        "puts A::V\n",
    );
    assert_eq!(w.ok("app", &["run"]), "1.1.0\n");
    assert_eq!(w.locked_version("app", "c"), "1.5.0");
    assert_eq!(w.ok("app", &["run", "--locked", "--offline"]), "1.1.0\n");
}

#[cfg(unix)]
#[test]
fn symbolic_links_are_refused_in_cogs_and_not_followed_in_the_application() {
    use std::os::unix::fs::PermissionsExt;
    let w = World::new();
    w.write("secret.txt", "secret\n");
    let secret = w.path("secret.txt");
    w.write("s/Cog.toml", "[cog]\nname = \"s\"\n");
    w.write("s/src/a.qz", "A = 1\n");
    std::os::unix::fs::symlink(&secret, w.path("s/src/leak.txt")).unwrap();
    w.commit("s", Some("v0.1.0"));
    w.app(
        &format!("S = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("s")),
        "puts S::A\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(err.contains("symbolic link"), "{err}");
    // The link's target was neither changed nor copied, and nothing is
    // left in the cache.
    let mode = std::fs::metadata(&secret).unwrap().permissions().mode();
    assert_eq!(mode & 0o200, 0o200, "the secret was made read-only");
    let left: Vec<_> = std::fs::read_dir(w.path("cache/src"))
        .map(|d| d.flatten().map(|e| e.file_name()).collect())
        .unwrap_or_default();
    assert!(left.is_empty(), "{left:?}");
    // In the application's own src/, a link back up is not walked.
    w.app("", "puts 1\n");
    std::os::unix::fs::symlink("..", w.path("app/src/up")).unwrap();
    assert_eq!(w.ok("app", &["run"]), "1\n");
}

#[test]
fn a_failed_vendor_keeps_the_old_vendor() {
    let w = World::new();
    w.libraries();
    w.app(
        &format!(
            "Httpx = {{ git = \"{}\", tag = \"v1.4.0\" }}\n",
            w.url("httpx")
        ),
        "puts Httpx.get(\"u\").body\n",
    );
    w.ok("app", &["cog", "vendor"]);
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = std::fs::metadata(w.path("app/vendor/httpx/src/client.qz"))
            .unwrap()
            .permissions()
            .mode();
        assert_eq!(
            mode & 0o777,
            0o644,
            "vendored files are the owner's to change, no one else's"
        );
    }
    make_writable(&w.path("cache"));
    std::fs::remove_dir_all(w.path("cache")).unwrap();
    assert_eq!(w.ok("app", &["run", "--offline"]), "Value(body)\n");
    // With nothing in the cache, vendoring again cannot work offline; the
    // vendor/ that worked must still be there.
    assert!(w
        .fails("app", &["cog", "vendor", "--offline"])
        .contains("--offline"));
    assert_eq!(w.ok("app", &["run", "--offline"]), "Value(body)\n");
}

#[test]
fn concurrent_fetches_share_the_cache() {
    let w = World::new();
    w.libraries();
    w.app(
        &format!(
            "Httpx = {{ git = \"{}\", tag = \"v1.4.0\" }}\n",
            w.url("httpx")
        ),
        "puts Httpx.get(\"u\").body\n",
    );
    w.ok("app", &["run"]);
    // An empty cache: every process mirrors, fetches and installs.
    make_writable(&w.path("cache"));
    std::fs::remove_dir_all(w.path("cache")).unwrap();
    let w = std::sync::Arc::new(w);
    let runs: Vec<_> = (0..48)
        .map(|_| {
            let w = w.clone();
            std::thread::spawn(move || w.quarz("app", &["cog", "fetch", "--locked"]))
        })
        .collect();
    for r in runs {
        let out = r.join().unwrap();
        assert!(out.ok, "{}", out.stderr);
    }
    let names: Vec<String> = std::fs::read_dir(w.path("cache/src"))
        .unwrap()
        .flatten()
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .collect();
    assert_eq!(names.len(), 2, "{names:?}");
    assert!(names.iter().all(|n| !n.starts_with('.')), "{names:?}");
}

#[test]
fn a_pseudo_version_follows_the_highest_version_tag_among_its_ancestors() {
    // `v1.5` is not a version tag; the base is v1.4.0, not 0.0.0.
    let w = World::new();
    publish(&w, "p", "1.4.0", &[]);
    w.write("p/src/w.qz", "W = 1\n");
    w.commit("p", Some("v1.5"));
    w.write("p/src/x.qz", "X = 2\n");
    let head = w.commit("p", None);
    w.app(
        &format!("P = {{ git = \"{}\", rev = \"{head}\" }}\n", w.url("p")),
        "puts P::X\n",
    );
    assert_eq!(w.ok("app", &["run"]), "2\n");
    let v = w.locked_version("app", "p");
    assert!(v.starts_with("1.4.1-0."), "{v}");
    // A release branch merged back: the higher tag on the merged side is
    // an ancestor too.
    w.git("p", &["checkout", "-q", "-b", "release", "v1.4.0"]);
    w.write("p/src/r.qz", "R = 3\n");
    w.commit("p", Some("v2.0.0"));
    w.git("p", &["checkout", "-q", "main"]);
    w.git(
        "p",
        &[
            "-c",
            "user.name=t",
            "-c",
            "user.email=t@example.com",
            "merge",
            "-q",
            "--no-edit",
            "release",
        ],
    );
    let merged = w.git("p", &["rev-parse", "HEAD"]);
    w.app(
        &format!("P = {{ git = \"{}\", rev = \"{merged}\" }}\n", w.url("p")),
        "puts P::R\n",
    );
    assert_eq!(w.ok("app", &["run"]), "3\n");
    let v = w.locked_version("app", "p");
    assert!(v.starts_with("2.0.1-0."), "{v}");
}

#[test]
fn a_cog_from_elsewhere_may_not_name_a_local_repository() {
    // `https://example.invalid/` is this test's directory to git, so that
    // `r` is a cog from elsewhere; it names `t` by a file:// URL.
    let w = World::new();
    publish(&w, "t", "1.0.0", &[]);
    publish(&w, "r", "1.0.0", &[("T", "t", "v1.0.0")]);
    w.app(
        "R = { git = \"https://example.invalid/r\", tag = \"v1.0.0\" }\n",
        "puts R::V\n",
    );
    let base = format!("{}/", w.url(""));
    let base = base.replace("//", "/").replacen("file:/", "file:///", 1);
    let env = [
        ("GIT_CONFIG_COUNT", "1"),
        ("GIT_CONFIG_KEY_0", &*format!("url.{base}.insteadOf")),
        ("GIT_CONFIG_VALUE_0", "https://example.invalid/"),
    ];
    let out = w.quarz_env("app", &["check"], &env);
    assert!(
        !out.ok && out.stderr.contains("a repository on this machine"),
        "{}",
        out.stderr
    );
    // The application itself may.
    w.app(
        &format!("T = {{ git = \"{}\", tag = \"v1.0.0\" }}\n", w.url("t")),
        "puts T::V\n",
    );
    assert_eq!(w.ok("app", &["run"]), "1.0.0\n");
}

#[test]
fn annotated_tags_give_versions_too() {
    // ls-remote shows an annotated tag's object and its peeled commit;
    // the version comes from the commit on both sides.
    let w = World::new();
    w.write("q/Cog.toml", "[cog]\nname = \"q\"\nversion = \"1.2.0\"\n");
    w.write("q/src/v.qz", "V = 1\n");
    w.commit("q", None);
    w.git(
        "q",
        &[
            "-c",
            "user.name=t",
            "-c",
            "user.email=t@example.com",
            "tag",
            "-a",
            "-m",
            "release",
            "v1.2.0",
        ],
    );
    let tagged = w.git("q", &["rev-parse", "HEAD"]);
    w.write("q/src/w.qz", "W = 2\n");
    let later = w.commit("q", None);
    // By tag, by the tagged commit (its exact version), by a later commit
    // (a pseudo-version after the annotated tag).
    w.app(
        &format!("Q = {{ git = \"{}\", tag = \"v1.2.0\" }}\n", w.url("q")),
        "puts Q::V\n",
    );
    assert_eq!(w.ok("app", &["run"]), "1\n");
    assert_eq!(w.locked_version("app", "q"), "1.2.0");
    w.app(
        &format!("Q = {{ git = \"{}\", rev = \"{tagged}\" }}\n", w.url("q")),
        "puts Q::V\n",
    );
    w.ok("app", &["check"]);
    assert_eq!(w.locked_version("app", "q"), "1.2.0");
    w.app(
        &format!("Q = {{ git = \"{}\", rev = \"{later}\" }}\n", w.url("q")),
        "puts Q::W\n",
    );
    assert_eq!(w.ok("app", &["run"]), "2\n");
    let v = w.locked_version("app", "q");
    assert!(v.starts_with("1.2.1-0."), "{v}");
}

/// The path a new user takes first (tmp/instructions-cog-e2e.md): an
/// application depending on a library cog by its https URL (here a
/// repository of this test's, through git's `insteadOf`), with a
/// `static def` macro, its tests and a second library that needs a newer
/// version; then the errors a user meets.
#[test]
fn a_new_users_walk() {
    let w = World::new();
    // (`w.url("")` ends with the directory's `/`.)
    let key = format!("url.{}.insteadOf", w.url(""));
    assert!(!key.contains("//."), "{key}");
    // (No global or system git configuration: an `insteadOf` there could
    // take over the redirection.)
    let env = [
        ("GIT_CONFIG_GLOBAL", "/dev/null"),
        ("GIT_CONFIG_NOSYSTEM", "1"),
        ("GIT_CONFIG_COUNT", "1"),
        ("GIT_CONFIG_KEY_0", key.as_str()),
        ("GIT_CONFIG_VALUE_0", "https://github.com/quarz-lang/"),
    ];
    let run = |cwd: &str, args: &[&str]| w.quarz_env(cwd, args, &env);
    // greet v1.0.0, then v1.1.0 with `bye`.
    let greeter = |bye: &str| {
        format!("class Greeter\n  @name: String\n  def initialize(@name: String); end\n  def hello -> String = \"Hello, #{{@name}}!\"\n{bye}\n  static def self.greets(name: Symbol) -> Void\n    def_method(\"greet_#{{name}}\".to_sym) do -> String\n      Greeter.new(name.to_s).hello\n    end\n  end\nend\n")
    };
    w.write(
        "greet/Cog.toml",
        "[cog]\nname = \"greet\"\nversion = \"1.0.0\"\nmodule = \"Greet\"\n",
    );
    w.write("greet/src/greeter.qz", &greeter(""));
    w.write(
        "greet/test/greeter_test.qz",
        "require \"test\"\nclass GreeterTest < Test::Case\n  def test_hello -> Void = assert_equal(\"Hello, Ann!\", Greet::Greeter.new(\"Ann\").hello)\nend\n",
    );
    w.commit("greet", Some("v1.0.0"));
    w.write(
        "greet/Cog.toml",
        "[cog]\nname = \"greet\"\nversion = \"1.1.0\"\nmodule = \"Greet\"\n",
    );
    w.write(
        "greet/src/greeter.qz",
        &greeter("  def bye -> String = \"Goodbye, #{@name}.\""),
    );
    let v110 = w.commit("greet", Some("v1.1.0"));
    let out = run("greet", &["test"]);
    assert!(
        out.ok && out.stdout.contains("1 tests, 1 assertions, 0 failures"),
        "{}{}",
        out.stdout,
        out.stderr
    );
    // The application: check, run, build, test, the lock.
    let greet = "Greet = { git = \"https://github.com/quarz-lang/greet\", tag = \"v1.0.0\" }\n";
    w.app(
        greet,
        "class Team < Greet::Greeter\n  def initialize; super(\"team\"); end\n  greets :world\nend\nputs Greet::Greeter.new(\"Quarz\").hello\nputs Team.new.greet_world\n",
    );
    w.write(
        "app/test/team_test.qz",
        "require \"test\"\nclass TeamTest < Test::Case\n  def test_world -> Void = assert_equal(\"Hello, world!\", Team.new.greet_world)\nend\n",
    );
    let out = run("app", &["check"]);
    assert!(out.ok, "{}", out.stderr);
    let expected = "Hello, Quarz!\nHello, world!\n";
    assert_eq!(run("app", &["run"]).stdout, expected);
    let out = run("app", &["build", "-o", "hello"]);
    assert!(out.ok, "{}", out.stderr);
    let exe = Command::new(w.path("app/hello")).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&exe.stdout), expected);
    let out = run("app", &["test"]);
    assert!(
        out.stdout.contains("1 tests, 1 assertions, 0 failures"),
        "{}{}",
        out.stdout,
        out.stderr
    );
    let lock = std::fs::read_to_string(w.path("app/Cog.lock")).unwrap();
    assert!(
        lock.contains("source = \"git+https://github.com/quarz-lang/greet\""),
        "{lock}"
    );
    assert_eq!(w.locked_version("app", "greet"), "1.0.0");
    // A second run fetches nothing: it works with the repository gone.
    std::fs::rename(w.path("greet"), w.path("greet.away")).unwrap();
    let out = run("app", &["run"]);
    assert_eq!(out.stdout, expected, "{}", out.stderr);
    assert!(!out.stderr.contains("fetching"), "{}", out.stderr);
    std::fs::rename(w.path("greet.away"), w.path("greet")).unwrap();
    // greet-more needs greet v1.1.0: the version chosen (minimal version
    // selection), under the application's key, which may be another.
    w.write(
        "greet-more/Cog.toml",
        "[cog]\nname = \"greet-more\"\nversion = \"1.0.0\"\nmodule = \"GreetMore\"\n\n[dependencies]\nGreet = { git = \"https://github.com/quarz-lang/greet\", tag = \"v1.1.0\" }\n",
    );
    w.write(
        "greet-more/src/farewell.qz",
        "public def farewell(name: String) -> String = Greet::Greeter.new(name).bye + \" (#{cog.name} #{cog.version})\"\n",
    );
    w.commit("greet-more", Some("v1.0.0"));
    let more =
        "GreetMore = { git = \"https://github.com/quarz-lang/greet-more\", tag = \"v1.0.0\" }\n";
    w.app(
        &format!("{}{more}", greet.replace("Greet = ", "Hi = ")),
        "puts Hi::Greeter.new(\"Quarz\").bye\nputs GreetMore.farewell(\"Quarz\")\n",
    );
    let out = run("app", &["run"]);
    assert_eq!(
        out.stdout, "Goodbye, Quarz.\nGoodbye, Quarz. (greet-more 1.0.0)\n",
        "{}",
        out.stderr
    );
    assert_eq!(w.locked_version("app", "greet"), "1.1.0");
    // A `rev` in the application's manifest pins: greet-more's need is
    // then an error naming both.
    let v100 = w.git("greet", &["rev-parse", "v1.0.0"]);
    assert_ne!(v100, v110);
    w.app(
        &format!(
            "Greet = {{ git = \"https://github.com/quarz-lang/greet\", rev = \"{v100}\" }}\n{more}"
        ),
        "puts GreetMore.farewell(\"Quarz\")\n",
    );
    let err = run("app", &["check"]).stderr;
    assert!(
        err.contains("the application pins https://github.com/quarz-lang/greet to 1.0.0 with `rev`, but greet-more 1.0.0 needs 1.1.0"),
        "{err}"
    );
    // A test's own dependency is a `[dev-dependencies]` entry.
    w.write(
        "app/Cog.toml",
        &format!("[cog]\nname = \"app\"\nversion = \"0.1.0\"\n\n[dependencies]\n{greet}\n[dev-dependencies]\n{more}"),
    );
    w.write(
        "app/src/main.qz",
        "puts Greet::Greeter.new(\"Quarz\").hello\n",
    );
    w.write(
        "app/test/team_test.qz",
        "require \"test\"\nclass FarewellTest < Test::Case\n  def test_farewell -> Void = assert_equal(\"Goodbye, Ann. (greet-more 1.0.0)\", GreetMore.farewell(\"Ann\"))\nend\n",
    );
    let out = run("app", &["test"]);
    assert!(
        out.stdout.contains("1 tests, 1 assertions, 0 failures"),
        "{}{}",
        out.stdout,
        out.stderr
    );
    assert_eq!(run("app", &["run"]).stdout, "Hello, Quarz!\n");
    std::fs::remove_file(w.path("app/test/team_test.qz")).unwrap();
    // Errors a user meets: a missing tag, a mistyped URL; and a fetched
    // cog's own `[patch]`, which is not read (a warning).
    w.app(&greet.replace("v1.0.0", "v9.9.9"), "puts 1\n");
    let err = run("app", &["check"]).stderr;
    assert!(
        err.contains(
            "https://github.com/quarz-lang/greet has no tag `v9.9.9` (required by the application)"
        ),
        "{err}"
    );
    w.app(&greet.replace("/greet\"", "/gret\""), "puts 1\n");
    let err = run("app", &["check"]).stderr;
    assert!(
        err.contains("listing https://github.com/quarz-lang/gret")
            && err.contains("(required by the application)"),
        "{err}"
    );
    w.write(
        "pathy/Cog.toml",
        "[cog]\nname = \"pathy\"\nversion = \"1.0.0\"\n\n[dependencies]\nGreet = { git = \"https://github.com/quarz-lang/greet\", tag = \"v1.0.0\" }\n\n[patch]\nGreet = { path = \"../greet\" }\n",
    );
    w.write("pathy/src/z.qz", "Z = 1\n");
    w.commit("pathy", Some("v1.0.0"));
    w.app(greet, "puts 1\n");
    assert!(run("app", &["check"]).ok);
    let out = run(
        "app",
        &[
            "cog",
            "add",
            "https://github.com/quarz-lang/pathy",
            "--tag",
            "v1.0.0",
        ],
    );
    assert!(
        out.ok
            && out.stderr.contains(
                "quarz: warning: pathy 1.0.0: its [patch] is not read; only the application's applies"
            ),
        "{}",
        out.stderr
    );
    w.write("app/src/main.qz", "puts Pathy::Z\n");
    let out = run("app", &["run"]);
    assert_eq!(out.stdout, "1\n", "{}", out.stderr);
    // (Once, when it is resolved: not again from the lock.)
    assert!(!out.stderr.contains("[patch]"), "{}", out.stderr);
    // The application may patch with a path.
    w.app(
        &format!("{greet}\n[patch]\nGreet = {{ path = \"../greet\" }}\n"),
        "puts Greet::Greeter.new(\"dev\").bye\n",
    );
    let out = run("app", &["run"]);
    assert_eq!(out.stdout, "Goodbye, dev.\n", "{}", out.stderr);
}

#[test]
fn cogs_depend_on_each_other_in_no_cycle() {
    // docs/10 §4: with a cycle, each cog's `static` statements could run
    // the other's `static def`s, neither cog complete before the other.
    let w = World::new();
    publish(&w, "c1", "1.0.0", &[("C2", "c2", "v1.0.0")]);
    publish(&w, "c2", "1.0.0", &[("C1", "c1", "v1.0.0")]);
    w.app(
        &format!("C1 = {{ git = \"{}\", tag = \"v1.0.0\" }}\n", w.url("c1")),
        "puts C1::V\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("the cogs depend on each other in a cycle: c1 -> c2 -> c1")
            || err.contains("the cogs depend on each other in a cycle: c2 -> c1 -> c2"),
        "{err}"
    );
    assert!(!w.path("app/Cog.lock").exists());
    // Also when the cycle spells a repository otherwise (a trailing `/`),
    // and through a patched cog.
    w.write(
        "c2/Cog.toml",
        &format!(
            "[cog]\nname = \"c2\"\nversion = \"1.1.0\"\n\n[dependencies]\nC1 = {{ git = \"{}/\", tag = \"v1.0.0\" }}\n",
            w.url("c1")
        ),
    );
    w.commit("c2", Some("v1.1.0"));
    w.write(
        "c1/Cog.toml",
        &format!(
            "[cog]\nname = \"c1\"\nversion = \"1.1.0\"\n\n[dependencies]\nC2 = {{ git = \"{}\", tag = \"v1.1.0\" }}\n",
            w.url("c2")
        ),
    );
    w.commit("c1", Some("v1.1.0"));
    w.app(
        &format!("C1 = {{ git = \"{}\", tag = \"v1.1.0\" }}\n", w.url("c1")),
        "puts C1::V\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(err.contains("in a cycle: c"), "{err}");
    w.write(
        "app/Cog.toml",
        &format!(
            "[cog]\nname = \"app\"\nversion = \"0.1.0\"\n\n[dependencies]\nC1 = {{ git = \"{}\", tag = \"v1.0.0\" }}\n\n[patch]\nC1 = {{ path = \"../c1\" }}\n",
            w.url("c1")
        ),
    );
    let err = w.fails("app", &["check"]);
    assert!(err.contains("in a cycle: c"), "{err}");
}

#[test]
fn a_copy_of_the_application_is_no_dependency() {
    // docs/10 §4: `c1` names the application's own repository (an older
    // tag of it): a copy of the application would be loaded as a cog.
    let w = World::new();
    w.app("", "puts 1\n");
    w.commit("app", Some("v0.1.0"));
    publish(&w, "c1", "1.0.0", &[("App", "app", "v0.1.0")]);
    w.app(
        &format!("C1 = {{ git = \"{}\", tag = \"v1.0.0\" }}\n", w.url("c1")),
        "puts C1::V\n",
    );
    // Without a remote: the same name and module.
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("declares the application's name `app` and module `App`"),
        "{err}"
    );
    // With the application's remote: named as a copy of it.
    w.git("app", &["remote", "add", "origin", &w.url("app")]);
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("at 0.1.0 comes from the application's own repository (its origin)"),
        "{err}"
    );
    // Another cog that only shares the module stays allowed (§2, §6).
    w.write(
        "other/Cog.toml",
        "[cog]\nname = \"other\"\nversion = \"1.0.0\"\nmodule = \"App\"\n",
    );
    w.write("other/src/v.qz", "V = 2\n");
    w.commit("other", Some("v1.0.0"));
    w.app(
        &format!(
            "Other = {{ git = \"{}\", tag = \"v1.0.0\" }}\n",
            w.url("other")
        ),
        "puts Other::V\n",
    );
    assert_eq!(w.ok("app", &["run"]), "2\n");
}

#[test]
fn a_dependencys_functions_at_compile_time() {
    // docs/14 §8: a dependency cog's `public static def` function is a
    // `static(...)` call (`static(Key.f(1))`), and a block in
    // `static(...)` may call the functions of the cogs the file depends
    // on, and its own.
    let w = World::new();
    w.write(
        "lib/Cog.toml",
        "[cog]\nname = \"lib\"\nversion = \"1.0.0\"\nmodule = \"Lib\"\n",
    );
    w.write(
        "lib/src/a.qz",
        "public static def triple(n: Int) -> Int = helper(n) * 3\npublic def plus(n: Int) -> Int = n + 10\ndef helper(n: Int) -> Int = n\nclass Runs\n  static def self.run(&: () -> Int) -> Int = yield\nend\n",
    );
    w.commit("lib", Some("v1.0.0"));
    let dep = format!("L = {{ git = \"{}\", tag = \"v1.0.0\" }}\n", w.url("lib"));
    w.app(
        &dep,
        "p static(L.triple(2)), static(L::Runs.run { L.plus(1) + L.triple(1) })\n",
    );
    let expected = "6\n14\n";
    assert_eq!(w.ok("app", &["run"]), expected);
    w.ok("app", &["build", "-o", "app.bin"]);
    let exe = Command::new(w.path("app/app.bin")).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&exe.stdout), expected);
    // The application's own functions too (#2275), and inside a library
    // cog of several files its own, by every form (#2272), a function
    // of another file of the cog included.
    w.write(
        "lib/src/b.qz",
        "B = static([1].map { |i| cog.plus(i) + plus(i) + cog.:plus.call(i) })\nC = static(late(2))\npublic def consts -> Array[Int] = B + [C]\n",
    );
    w.write(
        "lib/src/c.qz",
        "def late(n: Int) -> Int = plus(n) * FACTOR\nFACTOR = 2\n",
    );
    w.commit("lib", Some("v1.1.0"));
    let dep = format!("L = {{ git = \"{}\", tag = \"v1.1.0\" }}\n", w.url("lib"));
    w.app(
        &dep,
        "def mine -> Int = 1\nstatic def own(n: Int) -> Int = n\np static(L::Runs.run { mine })\np static(own(1))\np L.consts\n",
    );
    let expected = "1\n1\n[33, 24]\n";
    assert_eq!(w.ok("app", &["run"]), expected);
    w.ok("app", &["build", "-o", "app.bin"]);
    let exe = Command::new(w.path("app/app.bin")).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&exe.stdout), expected);
}

#[test]
fn a_cog_roots_include_cannot_replace_a_cog_method() {
    // #725 (decided 2026-11-15, A): a library cog's top-level `include M`
    // gives its root `M`'s class side; one named like a method of `Cog`
    // would replace `Cog`'s through the key and any `Cog` value (#726 ran
    // them, compiled as on the VM), so the include is refused, whatever
    // the method's signature or visibility, once per such name.
    let w = World::new();
    w.write(
        "lib/Cog.toml",
        "[cog]\nname = \"lib\"\nversion = \"1.0.0\"\nmodule = \"Lib\"\n",
    );
    w.write("lib/src/a.qz", "public def hello -> String = \"hi\"\n");
    for (method, owner) in [
        ("def self.name -> String = \"v\"", "Cog#name"),
        ("def self.version -> String = \"v\"", "Cog#version"),
        ("def self.module_name -> String = \"v\"", "Cog#module_name"),
        ("def self.version -> Int = 3", "Cog#version"),
        ("private def self.name -> String = \"v\"", "Cog#name"),
        ("def self.inspect -> String = \"v\"", "Object#inspect"),
    ] {
        let name = owner.split('#').nth(1).unwrap();
        w.write(
            "lib/src/b.qz",
            &format!("module Ver\n  {method}\n  def self.extra -> Int = 4\nend\ninclude Ver\n"),
        );
        let err = w.fails("lib", &["test"]);
        let want = format!(
            "b.qz:5:9: error: a cog's root cannot include `Lib::Ver`: its class method `{name}` would take the place of `{owner}` (`Lib.{name}` is the `Cog`'s)"
        );
        assert!(err.contains(&want), "{method}: {err}");
        assert_eq!(err.matches("cannot include").count(), 1, "{err}");
    }
    // Through a module `M` includes, in another file than the include;
    // one error per name.
    w.write(
        "lib/src/b.qz",
        "module Inner\n  override def self.name -> String = \"i\"\n  def self.version -> String = \"i\"\nend\nmodule Ver\n  include Inner\n  override def self.name -> String = \"v\"\nend\n",
    );
    w.write("lib/src/c.qz", "\ninclude Ver\n");
    let err = w.fails("lib", &["test"]);
    assert!(
        err.contains("c.qz:2:9: error: a cog's root cannot include `Lib::Ver`: its class method `name` would take the place of `Cog#name` (`Lib.name` is the `Cog`'s)"),
        "{err}"
    );
    assert!(
        err.contains("c.qz:2:9: error: a cog's root cannot include `Lib::Ver`: the class method `version` of `Lib::Inner`, which it includes, would take the place of `Cog#version` (`Lib.version` is the `Cog`'s)"),
        "{err}"
    );
    assert_eq!(err.matches("cannot include").count(), 2, "{err}");
    // A class including such a module, in the cog, is not its root.
    w.write(
        "lib/src/b.qz",
        "module Ver\n  override def self.name -> String = \"ver-name\"\nend\nclass A\n  include Ver\nend\npublic def an -> String = A.name\n",
    );
    std::fs::remove_file(w.path("lib/src/c.qz")).unwrap();
    w.commit("lib", Some("v1.0.0"));
    let dep = format!("L = {{ git = \"{}\", tag = \"v1.0.0\" }}\n", w.url("lib"));
    w.app(
        &dep,
        "def n(c: Cog) -> String = c.name\nputs L.an, n(L), L.name\n",
    );
    assert_eq!(w.ok("app", &["run"]), "ver-name\nlib\nlib\n");
}

#[test]
fn a_cogs_public_functions() {
    // docs/10 §6: `public def f` is called `Key.f` from the cogs that
    // depend on the cog (and `cog.f` inside it); a `def` is private to it.
    let w = World::new();
    w.write(
        "lib/Cog.toml",
        "[cog]\nname = \"lib\"\nversion = \"1.0.0\"\nmodule = \"Lib\"\n",
    );
    w.write(
        "lib/src/a.qz",
        "# Shouts `s`.\npublic def shout(s: String) -> String = helper(s) + \"!\"\npublic def shout(n: Int) -> String = \"#{n}!\"\npublic def tag -> String = \"tag #{TAG}\"\ndef helper(s: String) -> String = s.upcase\nTAG = \"lib\"\nclass Box\n  def go -> String = cog.shout(\"box\") + \" \" + shout(\"in\")\nend\n",
    );
    w.commit("lib", Some("v1.0.0"));
    let dep = format!("L = {{ git = \"{}\", tag = \"v1.0.0\" }}\n", w.url("lib"));
    w.app(
        &dep,
        "p L.shout(\"hi\"), L.shout(3), L.tag, L::Box.new.go\n",
    );
    let expected = "\"HI!\"\n\"3!\"\n\"tag lib\"\n\"BOX! IN!\"\n";
    assert_eq!(w.ok("app", &["run"]), expected);
    let out = w.ok("app", &["build", "-o", "app.bin"]);
    let _ = out;
    let exe = Command::new(w.path("app/app.bin")).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&exe.stdout), expected);
    // A private function, and none of the name.
    w.app(&dep, "p L.helper(\"x\")\n");
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("`helper` is private to cog `Lib`; declare it `public def helper`"),
        "{err}"
    );
    w.app(&dep, "p L.nope\n");
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("no function `nope` in cog `Lib` (its public functions: shout, tag)"),
        "{err}"
    );
    // `quarz doc` lists them under the module, private ones left out.
    let doc = w.ok("lib", &["doc"]);
    assert!(
        doc.contains("Lib.shout") && doc.contains("Lib.tag") && !doc.contains("helper"),
        "{doc}"
    );
    let doc = w.ok("lib", &["doc", "Lib.shout"]);
    assert!(
        doc.contains("(function)") && doc.contains("Shouts s."),
        "{doc}"
    );
    // Called by name only: `&.` or a value of the module's type is no
    // function call (the call would not evaluate it).
    w.app(&dep, "p L&.shout(\"x\")\n");
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("undefined method `shout` for Type[Lib]"),
        "{err}"
    );
    w.app(&dep, "p (puts(\"side\"); L).shout(\"y\")\n");
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("undefined method `shout` for Type[Lib]"),
        "{err}"
    );
    // `quarz doc --check` resolves a link to one.
    w.write(
        "lib/src/c.qz",
        "# See [Lib.shout].\npublic def linked -> Int = 1\n",
    );
    let out = w.quarz("lib", &["doc", "--check"]);
    assert!(!out.stderr.contains("names nothing"), "{}", out.stderr);
    // `def self.f` in a cog's file, a visibility line, and `protected def`,
    // are errors.
    // `--tree` shows `L.shout(...)` as the function call it is.
    w.app(&dep, "p L.shout(\"t\")\n");
    let tree = w.ok("app", &["check", "--tree"]);
    assert!(
        tree.contains("\"function\":true") || tree.contains("\"function\": true"),
        "{tree}"
    );
    // A public function cannot take a name of the module's own methods.
    w.write("lib/src/e.qz", "public def inspect -> String = \"x\"\n");
    let err = w.fails("lib", &["test"]);
    assert!(
        err.contains("a public function cannot be named like a method of `Cog`: `Lib.inspect` is `Object#inspect`"),
        "{err}"
    );
    w.write("lib/src/e.qz", "public def version -> String = \"x\"\n");
    let err = w.fails("lib", &["test"]);
    assert!(
        err.contains("a public function cannot be named like a method of `Cog`: `Lib.version` is `Cog#version`"),
        "{err}"
    );
    std::fs::remove_file(w.path("lib/src/e.qz")).unwrap();
    w.write("lib/src/d.qz", "def v -> Int = 1\npublic :v\n");
    let err = w.fails("lib", &["test"]);
    assert!(
        err.contains("a cog's file has no visibility lines"),
        "{err}"
    );
    std::fs::remove_file(w.path("lib/src/d.qz")).unwrap();
    w.write(
        "lib/src/b.qz",
        "def self.old -> Int = 1\nprotected def p -> Int = 2\n",
    );
    let err = w.fails("lib", &["test"]);
    assert!(err.contains("a cog's file declares no `def self.old`: a function other cogs call is written `public def old`"), "{err}");
    assert!(err.contains("`protected` does not apply to `p`"), "{err}");
}

#[test]
fn a_cogs_public_functions_by_reference() {
    // #1980: `Key.:f` and `cog.:f` are procedures of the function the
    // call `Key.f` names, and `Kernel.:name` of the built-in, also where
    // the cog has a `def` of the name; the cog form's two errors are the
    // call's.
    let w = World::new();
    w.write(
        "lib/Cog.toml",
        "[cog]\nname = \"lib\"\nversion = \"1.0.0\"\nmodule = \"Lib\"\n",
    );
    w.write(
        "lib/src/a.qz",
        "public def greet(name: String) -> String = \"hello, #{name}\"\npublic def greet(n: Int) -> String = \"hello #{n}\"\npublic def each_greet(&b: (String) -> Void)\n  b.call(greet(\"blk\"))\nend\ndef helper(s: String) -> String = s\nclass Greeter\n  def by_ref -> Array[String]\n    f = cog.:greet\n    g = .:greet\n    [f.call(\"ref\"), g.call(\"bare\")]\n  end\nend\n",
    );
    w.commit("lib", Some("v1.0.0"));
    let dep = format!("L = {{ git = \"{}\", tag = \"v1.0.0\" }}\n", w.url("lib"));
    w.app(
        &dep,
        "def puts(s: Symbol)\n  Kernel.puts(\"mine #{s}\")\nend\nf = L.:greet\nmine = .:puts\nbuilt_in = Kernel.:puts\nmine.call(:a)\nbuilt_in.call\nto_i = Kernel.:Integer\nKernel.puts [\"1\", \"20\"].map(&Kernel.:Integer).sum + to_i.call(\"300\")\nKernel.puts f.call(\"app\")\nKernel.puts [\"x\", \"y\"].map(&L.:greet).join(\" / \")\nKernel.puts L::Greeter.new.by_ref.join(\" / \")\nL2 = L\nh = L2.:greet\nKernel.puts h.call(\"alias\")\nKernel.puts f == L.:greet\n",
    );
    // (`mine` is the application's `puts`; `built_in` the built-in, whose
    // rest parameter a reference leaves empty: an empty line. The first
    // `greet` is the one a reference names. Two references are two
    // procedures.)
    let expected = "mine a\n\n321\nhello, app\nhello, x / hello, y\nhello, ref / hello, bare\nhello, alias\nfalse\n";
    assert_eq!(w.ok("app", &["run"]), expected);
    w.ok("app", &["build", "-o", "app.bin"]);
    let exe = Command::new(w.path("app/app.bin")).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&exe.stdout), expected);
    for (source, text) in [
        (
            "f = L.:helper\n",
            "`helper` is private to cog `Lib`; declare it `public def helper`",
        ),
        (
            "f = L.:nope\n",
            "no function `nope` in cog `Lib` (its public functions: each_greet, greet)",
        ),
        (
            "f = L.:each_greet\n",
            "requires a block, which a reference cannot give it (in `.:each_greet`)",
        ),
        (
            "L2 = L\nf = L2.:helper\n",
            "`helper` is private to cog `Lib`; declare it `public def helper`",
        ),
        (
            "f = Kernel.:nope\n",
            "undefined method `nope` for Type[Kernel]",
        ),
        (
            "f = Kernel.:loop\n",
            "requires a block, which a reference cannot give it (in `.:loop`)",
        ),
    ] {
        w.app(&dep, source);
        let err = w.fails("app", &["check"]);
        assert!(err.contains(text), "{source}: {err}");
    }
}

/// A cog root's top-level `include` gives its class object the module's
/// class methods other than `Cog`'s names (#725): `Lib.extra` runs the
/// module's, while the key, a `Cog` and a `Type` still answer the
/// manifest's name, interpreted and compiled.
#[test]
fn a_cog_roots_include_gives_it_class_methods() {
    let w = World::new();
    w.write(
        "lib/Cog.toml",
        "[cog]\nname = \"lib\"\nversion = \"1.0.0\"\n",
    );
    w.write(
        "lib/src/lib.qz",
        "module Ver\n  def self.extra -> Int = 4\nend\ninclude Ver\n",
    );
    w.commit("lib", Some("v1.0.0"));
    let dep = format!("Lib = {{ git = \"{}\", tag = \"v1.0.0\" }}\n", w.url("lib"));
    w.app(
        &dep,
        "puts Lib.extra\nputs Lib.name\nx: Cog = Lib\nputs x.name\nputs x.version\nputs x.module_name\nt: Type[Object] = Lib\nputs t.name\n",
    );
    let expected = "4\nlib\nlib\n1.0.0\nLib\nlib\n";
    assert_eq!(w.ok("app", &["run"]), expected);
    w.ok("app", &["build", "-o", "app.bin"]);
    let exe = Command::new(w.path("app/app.bin")).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&exe.stdout), expected);
    // A dependent's own extension of the root may define `name` (the
    // maintainer's decision (a) on #725): `Lib.name` is the extension's
    // where it is active, lexically, while a `Cog`-typed call still
    // answers the manifest's.
    w.app(
        &dep,
        "extension Lib\n  def self.name -> String = \"x\"\nend\ndef n(c: Cog) -> String = c.name\nputs Lib.name\nputs n(Lib)\n",
    );
    let expected = "x\nlib\n";
    assert_eq!(w.ok("app", &["run"]), expected);
    w.ok("app", &["build", "-o", "app.bin"]);
    let exe = Command::new(w.path("app/app.bin")).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&exe.stdout), expected);
    // Nor can a dependent's extension of the root include a module with
    // such a class method: an extension of a module includes nothing
    // (rule B), so no class method reaches a root's class side that way
    // and none takes a `Cog` method's place (#730), whatever its type.
    for version in ["Int = 3", "String = \"v\""] {
        w.app(
            &dep,
            &format!("module Ver\n  def self.version -> {version}\nend\nextension Lib\n  include Ver\nend\nx: Cog = Lib\nputs x.version\n"),
        );
        let err = w.fails("app", &["run"]);
        assert!(
            err.contains("error: an extension of the module `Lib` cannot include `Ver`"),
            "{version}: {err}"
        );
        assert!(!err.contains("Cog#version"), "{version}: {err}");
    }
}

/// A library cog's file is both its own top level and the root module's
/// body: its includes, `extend`s and fields are the root's, and each
/// diagnostic about them is reported once (#729).
#[test]
fn a_cog_files_mixins_are_reported_once() {
    let w = World::new();
    w.write(
        "lib/Cog.toml",
        "[cog]\nname = \"lib\"\nversion = \"1.0.0\"\nmodule = \"Lib\"\n",
    );
    for (source, message) in [
        (
            "module Ver\n  def self.extra -> Int = 4\nend\nextend Ver\n",
            "a.qz:4:1: error: `extend` is not supported",
        ),
        ("include Nope\n", "a.qz:1:9: error: unknown constant `Nope`"),
        (
            "class C\nend\ninclude C\n",
            "a.qz:3:9: error: only modules can be included",
        ),
        (
            "include Kernel\n",
            "a.qz:1:9: error: `Kernel` holds functions, not methods",
        ),
        (
            "include Comparable\n",
            "a.qz:1:9: error: `Comparable` takes 1 type argument(s), 0 given",
        ),
        (
            "@x: Int = 1\n",
            "a.qz:1:1: error: fields can only be declared in classes",
        ),
        (
            "module G[T]\n  static def self.mk -> Int = 1\nend\nclass D\nend\ninclude G[D]\n",
            "a.qz:6:9: error: `Lib::G` has `static def self.` macros typed by its first type parameter, which run on the class including it: include it in that class",
        ),
    ] {
        w.write("lib/src/a.qz", source);
        let err = w.fails("lib", &["test"]);
        assert_eq!(err.matches(message).count(), 1, "{source}: {err}");
        assert_eq!(err.matches(": error: ").count(), 1, "{source}: {err}");
    }
    // A warning, and what the include gives the root: constants, inside
    // the cog and through it, its class methods and its instance side.
    w.write(
        "lib/src/a.qz",
        "module Ns\n  class Inner\n  end\nend\ninclude Ns\nmodule M\n  K = 10\n  class In\n    override def to_s -> String = \"in\"\n  end\n  def hi -> String = \"hi from M\"\n  def self.extra -> Int = 4\nend\ninclude M\npublic def via_k -> Int = K\npublic def via_in -> String = In.new.to_s\npublic def via_cog -> Int = cog.extra\nclass Box\n  def k -> Int = K\nend\npublic def box_k -> Int = Box.new.k\n",
    );
    w.commit("lib", Some("v1.0.0"));
    let dep = format!("L = {{ git = \"{}\", tag = \"v1.0.0\" }}\n", w.url("lib"));
    w.app(
        &dep,
        "class A\n  include L\nend\nputs L.via_k, L.via_in, L.via_cog, L.box_k, L.extra, L::K, L::In.new.to_s, A.new.hi\n",
    );
    let out = w.quarz("app", &["run"]);
    assert_eq!(out.stdout, "10\nin\n4\n10\n4\n10\nin\nhi from M\n");
    let warning = "a.qz:5:9: warning: `Lib::Ns` has no methods, so including it adds nothing";
    assert_eq!(out.stderr.matches(warning).count(), 1, "{}", out.stderr);
}

#[test]
fn a_cog_is_a_dependency_or_a_dev_dependency() {
    let w = World::new();
    publish(&w, "t", "1.0.0", &[]);
    w.app(
        &format!("T = {{ git = \"{}\", tag = \"v1.0.0\" }}\n", w.url("t")),
        "puts T::V\n",
    );
    let err = w.fails("app", &["cog", "add", &w.url("t"), "--dev"]);
    assert!(err.contains("is already in [dependencies] as `T`: a cog is a dependency or a dev-dependency, not both"), "{err}");
    // A patch's path shows without `..`.
    w.write("app/Cog.toml", &format!("[cog]\nname = \"app\"\nversion = \"0.1.0\"\n\n[dependencies]\nT = {{ git = \"{}\", tag = \"v1.0.0\" }}\n\n[patch]\nT = {{ path = \"../t\" }}\n", w.url("t")));
    let tree = w.ok("app", &["cog", "tree"]);
    assert!(!tree.contains(".."), "{tree}");
}

#[test]
fn a_cogs_root_module_is_a_cog() {
    // docs/10 §6: a dependency's key (and `cog` inside it) is a `Cog`,
    // which tells the manifest's name and version and the module's name.
    let w = World::new();
    w.write(
        "lib/Cog.toml",
        "[cog]\nname = \"greet-more\"\nversion = \"1.1.0\"\nmodule = \"GreetMore\"\n",
    );
    w.write(
        "lib/src/a.qz",
        "public def info -> String = \"#{cog.name} #{cog.version} #{cog.module_name}\"\npublic def me -> Cog = cog\n",
    );
    w.commit("lib", Some("v1.1.0"));
    w.app(
        &format!("GM = {{ git = \"{}\", tag = \"v1.1.0\" }}\n", w.url("lib")),
        "p GM.info, GM.name, GM.version, GM.module_name\nx: Cog = GM\np x.name, x, GM.me.version\np cog.name, cog.module_name\n",
    );
    let expected = "\"greet-more 1.1.0 GreetMore\"\n\"greet-more\"\n\"1.1.0\"\n\"GreetMore\"\n\"greet-more\"\nGreetMore\n\"1.1.0\"\n\"app\"\n\"App\"\n";
    assert_eq!(w.ok("app", &["run"]), expected);
    let out = w.ok("app", &["build", "-o", "app.bin"]);
    let _ = out;
    let exe = Command::new(w.path("app/app.bin")).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&exe.stdout), expected);
    // A `Cog` at run time too: through `Type`, in a type test, in a
    // `case` over a union.
    w.app(
        &format!("GM = {{ git = \"{}\", tag = \"v1.1.0\" }}\n", w.url("lib")),
        "def f(t: Type) -> String = t.name\np f(GM), f(Int), GM.is_a?(Cog), Int.is_a?(Cog), GM.class\ndef pick(n: Int) -> Cog | Int = n > 0 ? GM : n\nu = pick(1)\nr = case u\n    in Int then \"int\"\n    in Cog then \"cog \" + u.name\n    end\np r\n",
    );
    let expected = "\"greet-more\"\n\"Int\"\ntrue\nfalse\nCog\n\"cog greet-more\"\n";
    assert_eq!(w.ok("app", &["run"]), expected);
    w.ok("app", &["build", "-o", "app.bin"]);
    let exe = Command::new(w.path("app/app.bin")).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&exe.stdout), expected);
    // `in Cog` over a `Type[Object]` or a `Type`: it matches the root, so
    // no "never matches" warning (#735).
    w.app(
        &format!("GM = {{ git = \"{}\", tag = \"v1.1.0\" }}\n", w.url("lib")),
        "def pick(t: Type[Object]) -> String = case t\n  in Cog then \"cog \" + t.name + \" \" + t.version\n  else \"not a cog\"\nend\ndef plain(t: Type) -> String = case t\n  in Cog then \"cog \" + t.module_name\n  else \"other\"\nend\nputs pick(GM), pick(Int), plain(GM), plain(Int)\n",
    );
    let out = w.quarz("app", &["run"]);
    assert!(out.ok, "{}", out.stderr);
    assert!(!out.stderr.contains("warning"), "{}", out.stderr);
    let expected = "cog greet-more 1.1.0\nnot a cog\ncog GreetMore\nother\n";
    assert_eq!(out.stdout, expected);
    w.ok("app", &["build", "-o", "app.bin"]);
    let exe = Command::new(w.path("app/app.bin")).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&exe.stdout), expected);
    // `is_a?(Cog)` narrows to a `Cog`, not to `Nothing`: an `Int` cannot
    // be given the root (#746; it ran into "undefined method `+` for
    // Cog").
    w.app(
        &format!("GM = {{ git = \"{}\", tag = \"v1.1.0\" }}\n", w.url("lib")),
        "def f(t: Type[Object]) -> Int\n  if t.is_a?(Cog)\n    n: Int = t\n    n + 1\n  else\n    0\n  end\nend\nputs f(Int)\nputs f(GM)\n",
    );
    let err = w.fails("app", &["run"]);
    assert!(
        err.contains("main.qz:3:14: error: cannot assign Cog to `n` of type Int"),
        "{err}"
    );
    // A `Cog` is a `Type[Object]` (#744): returned, passed, assigned and
    // in an array as one, its methods those of the root (the manifest's
    // name); `Type[T]` from it infers `T = Object`; and of overloads
    // taking a `Type[Object]` and an `Object`, it takes the first, the
    // more specific.
    w.app(
        &format!("GM = {{ git = \"{}\", tag = \"v1.1.0\" }}\n", w.url("lib")),
        "def up(c: Cog) -> Type[Object] = c\ndef any(c: Cog) -> Type = c\ndef nm(t: Type[Object]) -> String = t.name\ndef gen[T](t: Type[T]) -> String = t.name\ndef pick(t: Type[Object]) -> String = \"type \" + t.name\ndef pick(o: Object) -> String = \"object\"\nc: Cog = GM\nputs up(c).name, any(c).name, nm(c), gen(c), pick(c)\nts: Array[Type[Object]] = [c, Int]\nputs ts.map { |t| t.name }.join(\",\")\n",
    );
    let expected =
        "greet-more\ngreet-more\ngreet-more\ngreet-more\ntype greet-more\ngreet-more,Int\n";
    assert_eq!(w.ok("app", &["run"]), expected);
    w.ok("app", &["build", "-o", "app.bin"]);
    let exe = Command::new(w.path("app/app.bin")).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&exe.stdout), expected);
    // A script's `cog` is its file's; an application's test files read
    // the application's.
    w.write(
        "s/my-tool_x.qz",
        "p cog.name, cog.version, cog.module_name\n",
    );
    assert_eq!(
        w.ok("s", &["run", "my-tool_x.qz"]),
        "\"my-tool_x\"\n\"0.0.0\"\n\"MyToolX\"\n"
    );
    w.app("", "puts 1\n");
    w.write(
        "app/test/meta_test.qz",
        "require \"test\"\nclass MetaTest < Test::Case\n  def test_meta -> Void = assert_equal(\"app 0.1.0 App\", \"#{cog.name} #{cog.version} #{cog.module_name}\")\nend\n",
    );
    let out = w.ok("app", &["test"]);
    assert!(out.contains("1 tests, 1 assertions, 0 failures"), "{out}");
    std::fs::remove_file(w.path("app/test/meta_test.qz")).unwrap();
    w.app("", "x = Cog.new\nclass MyCog < Cog\nend\n");
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("Cog") && err.contains("cannot inherit from `Cog`"),
        "{err}"
    );
}

#[test]
fn a_tag_and_a_manifest_that_disagree_warn() {
    // The tag decides a cog's version; a manifest writing another one is
    // said so (its author may not know), but nothing fails.
    let w = World::new();
    w.write("t/Cog.toml", "[cog]\nname = \"t\"\nversion = \"1.0.0\"\n");
    w.write("t/src/v.qz", "V = 1\n");
    let tagged = w.commit("t", Some("v1.0.1"));
    let warning =
        "warning: t's Cog.toml says version = \"1.0.0\", but its tag v1.0.1 makes it 1.0.1";
    // By the tag, and by `rev` on the tagged commit.
    for dep in [
        format!("T = {{ git = \"{}\", tag = \"v1.0.1\" }}\n", w.url("t")),
        format!("T = {{ git = \"{}\", rev = \"{tagged}\" }}\n", w.url("t")),
    ] {
        w.app(&dep, "puts T::V\n");
        let _ = std::fs::remove_file(w.path("app/Cog.lock"));
        let out = w.quarz("app", &["run"]);
        assert!(out.ok && out.stderr.contains(warning), "{}", out.stderr);
    }
    // A tag with build metadata decides as well; a tag without `v` is
    // no version tag, and agrees with nothing.
    w.git("t", &["tag", "v1.0.1+b1", &tagged]);
    w.git("t", &["tag", "1.0.0", &tagged]);
    w.app(
        &format!("T = {{ git = \"{}\", tag = \"v1.0.1+b1\" }}\n", w.url("t")),
        "puts T::V\n",
    );
    let _ = std::fs::remove_file(w.path("app/Cog.lock"));
    let out = w.quarz("app", &["run"]);
    assert!(
        out.ok
            && out
                .stderr
                .contains("warning: t's Cog.toml says version = \"1.0.0\", but its tag v1.0.1"),
        "{}",
        out.stderr
    );
    // Another version tag on the commit that agrees silences it.
    w.git("t", &["tag", "v1.0.0", &tagged]);
    w.app(
        &format!("T = {{ git = \"{}\", rev = \"{tagged}\" }}\n", w.url("t")),
        "puts T::V\n",
    );
    let _ = std::fs::remove_file(w.path("app/Cog.lock"));
    let out = w.quarz("app", &["run"]);
    assert!(out.ok && !out.stderr.contains("warning"), "{}", out.stderr);
    // A tag that agrees, a manifest with no `version`, and a commit no
    // tag names, say nothing.
    w.write("t/Cog.toml", "[cog]\nname = \"t\"\nversion = \"1.0.2\"\n");
    w.commit("t", Some("v1.0.2"));
    w.write("t/Cog.toml", "[cog]\nname = \"t\"\n");
    w.commit("t", Some("v1.0.3"));
    w.write("t/Cog.toml", "[cog]\nname = \"t\"\nversion = \"9.0.0\"\n");
    w.write("t/src/w.qz", "W = 2\n");
    let later = w.commit("t", None);
    for dep in [
        format!("T = {{ git = \"{}\", tag = \"v1.0.2\" }}\n", w.url("t")),
        format!("T = {{ git = \"{}\", tag = \"v1.0.3\" }}\n", w.url("t")),
        format!("T = {{ git = \"{}\", rev = \"{later}\" }}\n", w.url("t")),
    ] {
        w.app(&dep, "puts T::V\n");
        let _ = std::fs::remove_file(w.path("app/Cog.lock"));
        let out = w.quarz("app", &["run"]);
        assert!(
            out.ok && !out.stderr.contains("warning"),
            "{dep}: {}",
            out.stderr
        );
    }
}

#[test]
fn the_author_sees_a_tag_that_disagrees_with_the_manifest() {
    // `quarz test` (and `check`) in a cog whose checked-out commit has a
    // version tag that is not its manifest's `version`: a warning for its
    // author, before anyone depends on the tag.
    let w = World::new();
    w.write("t/Cog.toml", "[cog]\nname = \"t\"\nversion = \"1.0.0\"\n");
    w.write("t/src/v.qz", "V = 1\n");
    w.write(
        "t/test/v_test.qz",
        "require \"test\"\nclass VTest < Test::Case\n  def test_v -> Void = assert_equal(1, T::V)\nend\n",
    );
    let warning = "warning: HEAD is tagged v1.0.1 but its Cog.toml says version = \"1.0.0\"";
    // Not tagged yet: nothing.
    w.commit("t", None);
    let out = w.quarz("t", &["test"]);
    assert!(out.ok && !out.stderr.contains("warning"), "{}", out.stderr);
    w.git("t", &["tag", "v1.0.1"]);
    let out = w.quarz("t", &["test"]);
    assert!(out.ok && out.stderr.contains(warning), "{}", out.stderr);
    // The manifest compared is the one committed there, which is what
    // those who depend on the tag get: an edit not committed changes
    // nothing either way.
    w.write("t/Cog.toml", "[cog]\nname = \"t\"\nversion = \"1.0.1\"\n");
    let out = w.quarz("t", &["test"]);
    assert!(out.stderr.contains(warning), "{}", out.stderr);
    w.write("t/Cog.toml", "[cog]\nname = \"t\"\nversion = \"1.0.0\"\n");
    // Another version tag on the commit that agrees, or no `version`
    // written: nothing.
    w.git("t", &["tag", "v1.0.0"]);
    let out = w.quarz("t", &["test"]);
    assert!(!out.stderr.contains("warning"), "{}", out.stderr);
    w.git("t", &["tag", "-d", "v1.0.0"]);
    w.write("t/Cog.toml", "[cog]\nname = \"t\"\n");
    let out = w.quarz("t", &["test"]);
    assert!(!out.stderr.contains("warning"), "{}", out.stderr);
    // A cog not committed in the (tagged) repository it lies in: nothing.
    w.write(
        "t/inner/Cog.toml",
        "[cog]\nname = \"inner\"\nversion = \"0.1.0\"\n",
    );
    w.write("t/inner/src/main.qz", "puts 1\n");
    let out = w.quarz("t/inner", &["check"]);
    assert!(out.ok && !out.stderr.contains("warning"), "{}", out.stderr);
    // An application's `quarz check` says it too.
    w.write("a/Cog.toml", "[cog]\nname = \"a\"\nversion = \"0.1.0\"\n");
    w.write("a/src/main.qz", "puts 1\n");
    w.commit("a", Some("v0.2.0"));
    let out = w.quarz("a", &["check"]);
    assert!(
        out.ok
            && out.stderr.contains(
                "warning: HEAD is tagged v0.2.0 but its Cog.toml says version = \"0.1.0\""
            ),
        "{}",
        out.stderr
    );
}

/// `quarz doc --html` links a dependency's names to its `documentation`
/// (#448), the standard library's to api.quarz.dev or `--std-url`, and
/// the documented cog's locations to its `repository` at `--source-rev`
/// (#449).
#[test]
fn doc_links_other_cogs_the_std_and_the_source() {
    let w = World::new();
    w.write(
        "dep/Cog.toml",
        "[cog]\nname = \"dep\"\nversion = \"1.0.0\"\ndocumentation = \"https://dep.example/api/\"\nrepository = \"https://github.com/o/dep\"\n",
    );
    w.write(
        "dep/src/thing.qz",
        "# A thing.\nclass Thing\n  # Goes.\n  def go -> String = \"go\"\nend\n\n# A base.\nclass Base\nend\n\n# Colors.\nenum Color\n  variant Red\nend\n\n# :nodoc:\nclass Hidden\nend\n\n# A point.\ndata Point = (x: Int)\n",
    );
    w.commit("dep", Some("v1.0.0"));
    w.write(
        "lib/Cog.toml",
        &format!(
            "[cog]\nname = \"mylib\"\nversion = \"0.1.0\"\nrepository = \"https://github.com/me/mylib\"\n\n[dependencies]\nDep = {{ git = \"{}\", tag = \"v1.0.0\" }}\n",
            w.url("dep")
        ),
    );
    w.write(
        "lib/src/user.qz",
        "# Uses [Dep::Thing#go] and [String]; [Dep::Color::Red], `Dep::Hidden`, [Dep::Point.new].\nclass User < Dep::Base\n  # Makes one.\n  def make(name: String) -> Dep::Thing = Dep::Thing.new\nend\n",
    );
    w.ok(
        "lib",
        &["doc", "--html", "-o", "site", "--source-rev", "abc123"],
    );
    let page = std::fs::read_to_string(w.path("lib/site/Mylib--User.html")).unwrap();
    for href in [
        "https://dep.example/api/Dep--Thing.html",
        "https://dep.example/api/Dep--Thing.html#method-go",
        "https://dep.example/api/Dep--Base.html",
        "https://api.quarz.dev/String.html",
        "https://github.com/me/mylib/blob/abc123/src/user.qz#L2",
        "https://github.com/me/mylib/blob/abc123/src/user.qz#L4",
        // A variant on its enum's page; a data type's `new` (no member
        // of its page) on the type's page.
        "https://dep.example/api/Dep--Color.html#variant-Red",
        "https://dep.example/api/Dep--Point.html",
    ] {
        assert!(
            page.contains(&format!("href=\"{href}\"")),
            "no {href} in\n{page}"
        );
    }
    // A `:nodoc:` class has no page there.
    assert!(!page.contains("Dep--Hidden"), "{page}");
    w.ok(
        "lib",
        &[
            "doc",
            "--html",
            "-o",
            "site2",
            "--std-url",
            "http://localhost:8000/",
        ],
    );
    let page = std::fs::read_to_string(w.path("lib/site2/Mylib--User.html")).unwrap();
    assert!(
        page.contains("href=\"http://localhost:8000/String.html\""),
        "{page}"
    );
    // Without a repository, origin, nor a documentation: plain text.
    w.write(
        "lib/Cog.toml",
        &format!(
            "[cog]\nname = \"mylib\"\nversion = \"0.1.0\"\n\n[dependencies]\nDep = {{ git = \"{}\", tag = \"v1.0.0\" }}\n",
            w.url("dep")
        ),
    );
    w.ok("lib", &["doc", "--html", "-o", "site3"]);
    let page = std::fs::read_to_string(w.path("lib/site3/Mylib--User.html")).unwrap();
    assert!(!page.contains("github.com"), "{page}");
}

#[test]
fn a_type_value_reaches_a_conformance_from_another_cogs_extension() {
    // #504: a library's extension makes its class conform to its module,
    // class methods included (the extension is active in the library's
    // files only); the application gets the class as a `Type[Parsable]`
    // value and calls the module's class methods through it: the abstract
    // one runs the extension's implementation, the default the module's,
    // interpreted and compiled (dispatch at run time is global).
    let w = World::new();
    w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
    w.write(
        "lib/src/parsable.qz",
        "module Parsable\n  abstract def self.parse(s: String) -> Self\n  def self.describe -> String = \"parsable #{name}\"\n  def parsed? -> Bool = true\nend\n",
    );
    w.write(
        "lib/src/num.qz",
        "class Num\n  @v: Int\n  def initialize(@v: Int); end\n  override def to_s -> String = \"Num(#{@v})\"\nend\n",
    );
    w.write(
        "lib/src/ext.qz",
        "extension Num\n  include Parsable\n  def self.parse(s: String) -> Self = new(s.to_i)\nend\n",
    );
    w.write(
        "lib/src/registry.qz",
        "module Registry\n  def self.parser -> Type[Parsable] = Num\n  def self.via(t: Type[Num], s: String) -> String\n    u: Type[Parsable] = t\n    u.parse(s).to_s\n  end\nend\n",
    );
    w.commit("lib", Some("v0.1.0"));
    let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
    w.app(
        &dep,
        "t = Lib::Registry.parser\nputs t.parse(\"5\"), t.describe\nclass Sub < Lib::Num\n  def self.parse(s: String) -> Self = new(99)\nend\nputs Lib::Registry.via(Sub, \"6\"), Sub.parse(\"6\")\n",
    );
    // (A subclass in the application: the library's witness runs for it
    // through `Type[Parsable]`, its own `parse` on itself, #504.)
    let expected = "Num(5)\nparsable Lib::Num\nNum(6)\nNum(99)\n";
    assert_eq!(w.ok("app", &["run"]), expected);
    w.ok("app", &["build", "-o", "app.bin"]);
    let run = std::process::Command::new(w.path("app/app.bin"))
        .output()
        .unwrap();
    assert_eq!(String::from_utf8_lossy(&run.stdout), expected);
}

#[test]
fn an_extension_cannot_include_what_a_library_superclass_includes() {
    // #504: `Base` in a library includes `M` itself; an application's
    // extension of a subclass cannot include it again.
    let w = World::new();
    w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
    w.write(
        "lib/src/base.qz",
        "module M\n  def self.describe -> String = \"M\"\nend\nclass Base\n  include M\nend\n",
    );
    w.commit("lib", Some("v0.1.0"));
    let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
    w.app(
        &dep,
        "class A < Lib::Base\nend\nextension A\n  include Lib::M\nend\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("`A` already includes `Lib::M` (through `Lib::Base`'s `include`): an extension cannot include it again"),
        "{err}"
    );
}

#[test]
fn a_shareable_extension_across_cogs_holds_the_class_and_its_subclasses_1833() {
    // #1833: an extension that includes a module promising `Shareable`
    // holds its target to it wherever the target and its subclasses are
    // declared, as the promise is global at run time (the other columns:
    // quarz-types `a_shareable_extension_holds_its_target_and_subclasses_1833`).
    // An application's extension of a library's generic class.
    let w = World::new();
    w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
    w.write(
        "lib/src/lib.qz",
        "class Box[T]\n  @v: T\n  def initialize(@v: T); end\nend\nclass Counter\n  var @n: Int = 0\n  def initialize; end\nend\npublic def box(c: Counter) -> Box[Counter] = Box.new(c)\n",
    );
    w.commit("lib", Some("v0.1.0"));
    let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
    w.app(
        &dep,
        "module M\n  include Shareable\nend\nextension Lib::Box[T]\n  include M\nend\nx: M = Lib.box(Lib::Counter.new)\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("`Lib::Box` cannot include `M`, which is Shareable: its parameter `T` may be a non-Shareable type (its field `@v` holds one): bound it `T <: Shareable`"),
        "{err}"
    );
    // A library's extension, and an application's subclass with a `var`
    // field, which the library would share as an `M`.
    let w = World::new();
    w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
    w.write(
        "lib/src/lib.qz",
        "module M\n  include Shareable\n  def tag -> String = \"m\"\nend\nclass Base\n  def initialize; end\nend\nextension Base\n  include M\nend\npublic def share(b: Base) -> String = shared(b)\ndef shared(x: M) -> String = Task.spawn { x.tag }.await\n",
    );
    w.commit("lib", Some("v0.1.0"));
    let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
    w.app(
        &dep,
        "class Counter\n  var @n: Int = 0\n  def initialize; end\nend\nclass Sub < Lib::Base\n  var @c: Counter = Counter.new\n  def initialize; end\nend\nputs Lib.share(Sub.new)\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("`Lib::Base` (through its subclass `Sub`) cannot include `Lib::M`, which is Shareable: its field `@c` is `var`"),
        "{err}"
    );
}

#[test]
fn a_conditional_extension_holds_the_classes_it_reaches_across_cogs_1838() {
    // #1838 (a): the run-time table is global, so a conditional
    // extension's include is held to a class it reaches below its target
    // wherever the class is declared (the other columns: diagnostics
    // `a_conditional_extension_holds_the_classes_it_reaches_1838`). The
    // error is at the application's class, which the application can
    // change, noting the library's extension; cold and warm alike.
    let lib = "module N\n  def hi -> String = \"N#hi\"\nend\nmodule M\n  include N\n  abstract def k -> Int\n  override def hi -> String = \"M#hi #{k + 1}\"\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\npublic def hi(x: N) -> String = x.hi\n";
    let ext = "extension AG[T <: Int]\n  include M\n  def k -> Int = mv\nend\n";
    let sub = "class AT[T] < Lib::AG[T]\n  include Lib::N\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nputs Lib.hi(AT.new(\"s\"))\n";
    let want = "error: `AT` already conforms to `Lib::N` through its own `include`: `extension Lib::AG` in `Lib` cannot bring it (`Lib::M` brings it), as it reaches `AT` below its target";
    // The target and the extension in the library.
    let w = World::new();
    w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
    w.write("lib/src/lib.qz", &format!("{lib}{ext}"));
    w.commit("lib", Some("v0.1.0"));
    let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
    w.app(&dep, sub);
    for _ in 0..2 {
        let out = w.quarz("app", &["check"]);
        assert!(!out.ok, "library: {}", out.stdout);
        let err = out.stderr;
        assert!(err.contains(want), "{err}");
        assert_eq!(err.matches("error:").count(), 1, "{err}");
    }
    // The target in one library, the extension in another, the subclass
    // in the application: accepted, as a scoped extension is.
    let w = World::new();
    w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
    w.write("lib/src/lib.qz", lib);
    w.commit("lib", Some("v0.1.0"));
    let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
    w.write(
        "ext/Cog.toml",
        &format!("[cog]\nname = \"ext\"\nversion = \"0.1.0\"\n\n[dependencies]\n{dep}"),
    );
    w.write(
        "ext/src/ext.qz",
        "extension Lib::AG[T <: Int]\n  include Lib::M\n  def k -> Int = mv\nend\npublic def m(x: Lib::AG[Int]) -> Lib::M = x\n",
    );
    w.commit("ext", Some("v0.1.0"));
    let deps = format!(
        "{dep}Ext = {{ git = \"{}\", tag = \"v0.1.0\" }}\n",
        w.url("ext")
    );
    w.app(
        &deps,
        &format!("{sub}puts Lib.hi(AT.new(1))\nputs Lib.hi(Ext.m(AT.new(2)))\n"),
    );
    // (Accepted: an extension of another cog's class is not one of the
    // target's top-level extensions, `World::walked_extensions`; its
    // modules are appended after the class's own, as a scoped one's, so
    // `AT`'s own `N#hi` runs for every `AT`, inside the bounds too.)
    for _ in 0..2 {
        assert_eq!(w.ok("app", &["run"]), "N#hi\nN#hi\nN#hi\n");
    }
    // The error is at the application's declaration, whichever side it
    // is, the library's a note (#1838's plan 10.4): the application's
    // conditional extension of a library's target with a library's
    // subclass, and the application's unconditional extension of a
    // library's subclass that the library's conditional extension reaches.
    let lib_sub = "class AT[T] < AG[T]\n  include N\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\n";
    let app_ext = "extension Lib::AG[T <: Int]\n  include Lib::M\n  def k -> Int = mv\nend\nputs Lib.hi(Lib::AT.new(\"s\"))\n";
    let lib_ext_sub = "extension AG[T <: Int]\n  include M\n  def k -> Int = mv\nend\nclass AT[T] < AG[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\n";
    let app_plain =
        "extension Lib::AT[T]\n  include Lib::N\nend\nputs Lib.hi(Lib::AT.new(\"s\"))\n";
    for (label, lib_rest, app, want) in [
        (
            "the application's conditional extension",
            lib_sub,
            app_ext,
            "app/src/main.qz:2:11: error: `Lib::AT` already conforms to `Lib::N` through its own `include`: a top-level `extension Lib::AG` cannot bring it",
        ),
        (
            "the application's unconditional extension",
            lib_ext_sub,
            app_plain,
            "app/src/main.qz:2:11: error: `Lib::AT` already conforms to `Lib::N` through a top-level `extension Lib::AT`: `extension Lib::AG` in `Lib` cannot bring it",
        ),
    ] {
        let w = World::new();
        w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
        w.write("lib/src/lib.qz", &format!("{lib}{lib_rest}"));
        w.commit("lib", Some("v0.1.0"));
        let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
        w.app(&dep, app);
        for _ in 0..2 {
            let out = w.quarz("app", &["check"]);
            assert!(!out.ok, "{label}: {}", out.stdout);
            assert!(out.stderr.contains(want), "{label}: {}", out.stderr);
            assert_eq!(out.stderr.matches(": error: ").count(), 1, "{label}: {}", out.stderr);
        }
    }
    // Above the target (#1865): the library's conditional extension, the
    // application's unconditional extension of the target's superclass.
    let w = World::new();
    w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
    w.write(
        "lib/src/lib.qz",
        "module N\n  def hi -> String = \"N#hi\"\nend\nmodule M\n  include N\n  abstract def k -> Int\n  override def hi -> String = \"M#hi #{k + 1}\"\nend\nclass A0\nend\nclass AG[T] < A0\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\nextension AG[T <: Int]\n  include M\n  def k -> Int = mv\nend\npublic def hi(x: N) -> String = x.hi\n",
    );
    w.commit("lib", Some("v0.1.0"));
    let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
    w.app(
        &dep,
        "extension Lib::A0\n  include Lib::N\nend\nputs Lib.hi(Lib::AG.new(\"s\"))\n",
    );
    for _ in 0..2 {
        let out = w.quarz("app", &["check"]);
        assert!(!out.ok, "above the target: {}", out.stdout);
        assert!(
            out.stderr.contains("app/src/main.qz:2:11: error: `Lib::AG` already conforms to `Lib::N` through a top-level `extension Lib::A0`: a conditional extension cannot include it again"),
            "above the target: {}",
            out.stderr
        );
        assert_eq!(out.stderr.matches(": error: ").count(), 1, "{}", out.stderr);
    }
    // Two files of the application, the subclass's sorting first.
    let w = World::new();
    w.app("", "module N\n  def hi -> String = \"N#hi\"\nend\nmodule M\n  include N\n  abstract def k -> Int\n  override def hi -> String = \"M#hi #{k + 1}\"\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\n");
    w.write("app/src/a_sub.qz", "class AT[T] < AG[T]\n  include N\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\n");
    w.write("app/src/b_ext.qz", ext);
    for _ in 0..2 {
        let out = w.quarz("app", &["check"]);
        assert!(!out.ok, "two files: {}", out.stdout);
        let err = out.stderr;
        assert!(
            err.contains(
                "b_ext.qz:2:11: error: `AT` already conforms to `N` through its own `include`"
            ),
            "{err}"
        );
        assert_eq!(err.matches("error:").count(), 1, "{err}");
    }
}

/// An `include` in a bounded extension is refused in a library cog's
/// file and in an application's extension of a library's class (#1899),
/// with the tests' switch set to 0 for the run, as an installed `quarz`
/// has it.
#[test]
fn a_bounded_extensions_include_is_refused_in_cogs_1899() {
    let off = [("QUARZ_UNSUPPORTED_BOUNDED_INCLUDE", "0")];
    let want = "an `include` in an extension whose type parameters have bounds is not supported yet (#1899)";
    // In the library.
    let w = World::new();
    w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
    w.write(
        "lib/src/lib.qz",
        "module M\n  def hi -> String = \"hi\"\nend\nclass G[T]\nend\nextension G[T <: Int]\n  include M\nend\n",
    );
    let out = w.quarz_env("lib", &["check"], &off);
    assert!(!out.ok, "{}", out.stdout);
    assert!(
        out.stderr
            .contains("lib.qz:7:11: error: `extension Lib::G[T <: Int]` cannot include `Lib::M`"),
        "{}",
        out.stderr
    );
    assert!(out.stderr.contains(want), "{}", out.stderr);
    // In the application, of the library's class.
    let w = World::new();
    w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
    w.write(
        "lib/src/lib.qz",
        "module M\n  def hi -> String = \"hi\"\nend\nclass G[T]\n  def initialize; end\nend\n",
    );
    w.commit("lib", Some("v0.1.0"));
    let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
    w.app(
        &dep,
        "extension Lib::G[T <: Int]\n  include Lib::M\nend\nputs Lib::G[Int].new.hi\n",
    );
    for _ in 0..2 {
        let out = w.quarz_env("app", &["run"], &off);
        assert!(!out.ok, "{}", out.stdout);
        assert!(
            out.stderr
                .contains("`extension Lib::G[T <: Int]` cannot include `Lib::M`"),
            "{}",
            out.stderr
        );
        assert_eq!(out.stderr.matches("error:").count(), 1, "{}", out.stderr);
    }
    // The same run with the switch on (as for every other test) is
    // accepted: the cache keeps the two apart.
    assert_eq!(w.ok("app", &["run"]), "hi\n");
}

#[test]
fn an_applications_extension_is_held_to_a_librarys_abstract_requirement_1890() {
    // #1890: an abstract class's requirement is implemented by what
    // dispatch's walk runs, and the walk is global, so an application's
    // conditional extension of a library's `AG` is held to it at the
    // library's class (where the error belongs is #1883). Cold, warm,
    // uncached and compiled alike; the library checks clean alone.
    // - x1, `AG` above the abstract `AF`: the extension's `M` sits at
    //   `AG`, after `AF` in `C`'s row, and `C`'s own `include M` adds
    //   nothing to it: #1888's text, as on main.
    // - #1890's shape, `AG[T <: Int]` below `AF`: the row is
    //   `C < AG < M < AF`, but `C`'s own include makes no pair over
    //   `AF#k` (what `AG` brings is the superclass's, the extension's
    //   bound following from `AG`'s own), and a conditional extension's
    //   include pairs nothing (#1897): refused, naming the extension. One file
    //   gives the same (diagnostics
    //   `a_requirement_is_implemented_by_what_dispatch_runs_1890`).
    // - The same with `AG[T]` unbounded: the extension is conditional
    //   for `AG`, `C`'s own include pairs `M#k` over `AF#k`, and `M#k`
    //   runs: accepted, as in one file.
    let app = "extension Lib::AG[T <: Int]\n  include Lib::M\nend\nputs Lib.viaaf(Lib::C.new)\n";
    let below = |bound: &str| {
        format!("module M\n  def k -> Object = \"M#k\"\nend\nabstract class AF\n  def initialize; end\n  abstract def k -> Object\nend\nabstract class AG[T{bound}] < AF\nend\nclass C < AG[Int]\n  include M\n  def initialize; end\nend\npublic def viaaf(x: AF) -> String = \"#{{x.k}}\"\n")
    };
    for (lib, want) in [
        (
            "module M\n  def k -> Object = \"M#k\"\nend\nabstract class AG[T]\nend\nabstract class AF < AG[Int]\n  def initialize; end\n  abstract def k -> Object\nend\nclass C < AF\n  include M\n  def initialize; end\nend\npublic def viaaf(x: AF) -> String = \"#{x.k}\"\n".to_string(),
            Some("`Lib::C` must implement `k` (abstract in `Lib::AF`): the module `Lib::M`'s `k`, which comes after it, is hidden by the abstract declaration; define it in `Lib::C` or in a module it includes"),
        ),
        (
            below(" <: Int"),
            Some("`Lib::C` must implement `k` (abstract in `Lib::AF`): `Lib::M#k` does not take its place, since `Lib::C` is a `Lib::M` through a top-level `extension Lib::AG`, whose `include` takes no part in dynamic dispatch; define `k` in `Lib::C`"),
        ),
        (below(""), None),
    ] {
        let w = World::new();
        w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
        w.write("lib/src/lib.qz", &lib);
        w.commit("lib", Some("v0.1.0"));
        // (The library alone is sound: `M#k` implements `k`.)
        assert!(w.quarz("lib", &["check"]).ok);
        let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
        w.app(&dep, app);
        let exe = w.path("app/app-bin");
        let exe = exe.to_str().unwrap();
        // (Cold, warm, uncached, compiled.)
        for (args, env) in [
            (&["run"][..], &[][..]),
            (&["run"][..], &[][..]),
            (&["run"][..], &[("QUARZ_NO_CACHE", "1")][..]),
            (&["build", "-o", exe][..], &[][..]),
        ] {
            let out = w.quarz_env("app", args, env);
            match want {
                Some(want) => {
                    assert!(!out.ok, "{lib}: {}", out.stdout);
                    assert!(out.stderr.contains(want), "{lib}\n{}", out.stderr);
                    assert_eq!(out.stderr.matches("error:").count(), 1, "{}", out.stderr);
                }
                None if args[0] == "run" => {
                    assert!(out.ok, "{}", out.stderr);
                    assert_eq!(out.stdout, "M#k\n");
                }
                None => {
                    assert!(out.ok, "{}", out.stderr);
                    let ran = Command::new(exe).env("QUARZ_THREADS", "1").output().unwrap();
                    assert_eq!(String::from_utf8_lossy(&ran.stdout), "M#k\n");
                }
            }
        }
    }
}

#[test]
fn an_appended_conditional_extension_holds_the_classes_it_reaches_across_cogs_1864() {
    // #1864 (decided 2026-12-15, option 1): a library's extension of
    // another cog's class is appended, as a scoped one is (the other
    // columns: diagnostics
    // `an_appended_conditional_extension_holds_the_classes_it_reaches_1864`),
    // and held below its target to an appended unconditional extension's
    // conformance: in the same library (the error at the conditional
    // extension, the other a note) and in a third cog (the note there).
    // Both fault on main, on the VM and compiled. Cold and warm alike.
    let lib = "module N\n  def hi -> String = \"N#hi\"\nend\nmodule M\n  include N\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\npublic def hi(x: N) -> String = x.hi\npublic def mhi(x: M) -> String = x.hi\nclass AT[T] < AG[T]\n  @x: T\n  def initialize(@x: T); end\n  def mv -> T = @x\nend\n";
    let want = "error: `Lib::AT` already conforms to `Lib::N` through `extension Lib::AT` in ";
    let tail = ": `extension Lib::AG` in `Ext` cannot bring it (`Lib::M` brings it), as it reaches `Lib::AT` below its target";
    for (label, ext, third, owner, note) in [
        (
            "the same library",
            "extension Lib::AG[T <: Int]\n  include Lib::M\n  def hi -> String = \"ext#hi #{mv + 1}\"\nend\nextension Lib::AT[T]\n  include Lib::N\nend\n",
            None,
            "`Ext`",
            "ext.qz:5:1: note: the other extension is here",
        ),
        (
            "a third cog",
            "extension Lib::AG[T <: Int]\n  include Lib::M\n  def hi -> String = \"ext#hi #{mv + 1}\"\nend\n",
            Some("extension Lib::AT[T]\n  include Lib::N\nend\n"),
            "`Third`",
            "third.qz:1:1: note: the other extension is here",
        ),
    ] {
        let w = World::new();
        w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
        w.write("lib/src/lib.qz", lib);
        w.commit("lib", Some("v0.1.0"));
        let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
        let mut deps = dep.clone();
        let mut app = String::from("using Ext\n");
        for (name, src) in [("ext", Some(ext)), ("third", third)] {
            let Some(src) = src else { continue };
            w.write(
                &format!("{name}/Cog.toml"),
                &format!("[cog]\nname = \"{name}\"\nversion = \"0.1.0\"\n\n[dependencies]\n{dep}"),
            );
            w.write(&format!("{name}/src/{name}.qz"), src);
            w.commit(name, Some("v0.1.0"));
            let cap = if name == "ext" { "Ext" } else { "Third" };
            deps.push_str(&format!("{cap} = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url(name)));
            if name == "third" {
                app.push_str("using Third\n");
            }
        }
        app.push_str("puts Lib.hi(Lib::AT.new(1))\nputs Lib.hi(Lib::AT.new(\"s\"))\n");
        w.app(&deps, &app);
        for _ in 0..2 {
            let out = w.quarz("app", &["check"]);
            assert!(!out.ok, "{label}: {}", out.stdout);
            let err = out.stderr;
            assert!(err.contains(&format!("ext.qz:2:11: {want}{owner}{tail}")), "{label}: {err}");
            assert!(err.contains(note), "{label}: {err}");
            assert_eq!(err.matches(": error: ").count(), 1, "{label}: {err}");
        }
    }
}

#[test]
fn a_library_conditional_extensions_method_is_a_candidate_only_where_it_applies_1870() {
    // #1870 (decided 2026-12-15): a library's conditional extension's own
    // method dispatches only for the classes it applies to (the other
    // columns: conditional_extension_candidates_1870.qz, and tests/repl.rs
    // `a_later_input_keeps_a_conditional_extensions_method_to_its_classes_1870`).
    // `AS < AG[String]` given `N` in the application, in a third cog, or
    // the application's own such class: `N`'s method through `N`; `AI <
    // AG[Int]` the extension's. Each faults on main, on the VM and
    // compiled. Cold and warm alike.
    let lib = "module N\n  def hi -> String = \"N#hi\"\nend\nmodule M\n  include N\nend\nabstract class AG[T]\n  abstract def mv -> T\nend\nclass AS < AG[String]\n  def mv -> String = \"s\"\nend\nclass AI < AG[Int]\n  def mv -> Int = 1\nend\nextension AG[T <: Int]\n  include M\n  def hi -> String = \"ext#hi #{mv + 1}\"\nend\npublic def hi(x: N) -> String = x.hi\npublic def ai_hi -> String = hi(AI.new)\n";
    let scoped = "module Su\n  extension Lib::AS\n    include Lib::N\n  end\nend\nusing Su\n";
    let calls = "puts Lib.hi(Lib::AS.new), Lib.ai_hi\n";
    let own = "class AS2 < Lib::AG[String]\n  def mv -> String = \"s\"\nend\nmodule Su\n  extension AS2\n    include Lib::N\n  end\nend\nusing Su\nputs Lib.hi(AS2.new), Lib.ai_hi\n";
    for (label, third, app) in [
        ("the application", None, format!("{scoped}{calls}")),
        (
            "a third cog",
            Some("extension Lib::AS\n  include Lib::N\nend\n"),
            format!("using Third\n{calls}"),
        ),
        ("the application's class", None, own.to_string()),
    ] {
        let w = World::new();
        w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
        w.write("lib/src/lib.qz", lib);
        w.commit("lib", Some("v0.1.0"));
        let dep = format!("Lib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
        let mut deps = dep.clone();
        if let Some(src) = third {
            w.write(
                "third/Cog.toml",
                &format!("[cog]\nname = \"third\"\nversion = \"0.1.0\"\n\n[dependencies]\n{dep}"),
            );
            w.write("third/src/third.qz", src);
            w.commit("third", Some("v0.1.0"));
            deps.push_str(&format!(
                "Third = {{ git = \"{}\", tag = \"v0.1.0\" }}\n",
                w.url("third")
            ));
        }
        w.app(&deps, &app);
        let expected = "N#hi\next#hi 2\n";
        for _ in 0..2 {
            assert_eq!(w.ok("app", &["run"]), expected, "{label}");
        }
        w.ok("app", &["build", "-o", "app.bin"]);
        let run = std::process::Command::new(w.path("app/app.bin"))
            .output()
            .unwrap();
        assert_eq!(String::from_utf8_lossy(&run.stdout), expected, "{label}");
    }
}

#[test]
fn witness_matrix_across_cogs() {
    // The cross-cog column of the #504 witness matrix (the other columns:
    // the `witness_matrix_*.qz` fixtures): a library's extensions make its
    // classes conform to `M`, one per witness source; the application's
    // subclasses of them reach the same witnesses through the library's
    // `Type[M]` (the extensions are not active in the application), run
    // and built. (The `sup` source, `XSup < B` with `B.d` and `extension
    // XSup; include M`, was removed: a module's method over a superclass's
    // with a body is refused at the include, #1533; the cell moved to
    // quarz-types' check.rs.)
    let w = World::new();
    w.write("lib/Cog.toml", "[cog]\nname = \"lib\"\n");
    w.write(
        "lib/src/m.qz",
        "module M\n  def self.d -> String = \"M\"\nend\nmodule N\n  include M\n  override def self.d -> String = \"N\"\nend\n",
    );
    w.write(
        "lib/src/x.qz",
        "class XExt\n  def initialize; end\nend\nextension XExt\n  include M\n  def self.d -> String = \"ext\"\nend\nclass XOwn\n  def initialize; end\n  def self.d -> String = \"own\"\nend\nextension XOwn\n  include M\nend\nclass XN\n  def initialize; end\nend\nextension XN\n  include N\nend\nclass XDef\n  def initialize; end\nend\nextension XDef\n  include M\nend\n",
    );
    w.write(
        "lib/src/reg.qz",
        "module Reg\n  def self.ext(t: Type[XExt]) -> String\n    u: Type[M] = t\n    u.d\n  end\n  def self.own(t: Type[XOwn]) -> String\n    u: Type[M] = t\n    u.d\n  end\n  def self.n(t: Type[XN]) -> String\n    u: Type[M] = t\n    u.d\n  end\n  def self.default(t: Type[XDef]) -> String\n    u: Type[M] = t\n    u.d\n  end\nend\n",
    );
    w.commit("lib", Some("v0.1.0"));
    let dep = format!("L = {{ git = \"{}\", tag = \"v0.1.0\" }}\n", w.url("lib"));
    w.app(
        &dep,
        "class SExt < L::XExt\nend\nclass SOwn < L::XOwn\nend\nclass SN < L::XN\nend\nclass SDef < L::XDef\nend\nputs L::Reg.ext(L::XExt), L::Reg.ext(SExt)\nputs L::Reg.own(L::XOwn), L::Reg.own(SOwn)\nputs L::Reg.n(L::XN), L::Reg.n(SN)\nputs L::Reg.default(L::XDef), L::Reg.default(SDef)\n",
    );
    let expected = "ext\next\nown\nown\nN\nN\nM\nM\n";
    assert_eq!(w.ok("app", &["run"]), expected);
    w.ok("app", &["build", "-o", "app.bin"]);
    let run = std::process::Command::new(w.path("app/app.bin"))
        .output()
        .unwrap();
    assert_eq!(String::from_utf8_lossy(&run.stdout), expected);
}

/// #537: a library's extension of its module making it conform to a
/// generic module. Since rule B (an extension of a module cannot include)
/// the library itself is refused at that include, so the cross-cog
/// conflict #537 reported at the application's class cannot arise.
#[test]
fn a_cross_cog_conformance_conflict_is_reported_in_the_application() {
    let w = World::new();
    w.write(
        "midlib/Cog.toml",
        "[cog]\nname = \"midlib\"\nversion = \"0.1.0\"\n",
    );
    w.write(
        "midlib/src/mid.qz",
        "module P[T]\n  def it -> Int = 1\nend\nmodule Mid\nend\nextension Mid\n  include P[String]\nend\n",
    );
    let err = w.fails("midlib", &["check"]);
    assert!(
        err.contains("mid.qz")
            && err.contains("an extension of the module `Midlib::Mid` cannot include `Midlib::P`"),
        "{err}"
    );
}

/// #537, the other direction: an application's own extension of a
/// library's module conflicting with a library class is reported at the
/// application's extension, never inside the library's (cached) source.
#[test]
fn an_applications_extension_conflict_stays_in_the_application() {
    let w = World::new();
    w.write(
        "midlib/Cog.toml",
        "[cog]\nname = \"midlib\"\nversion = \"0.1.0\"\n",
    );
    w.write(
        "midlib/src/mid.qz",
        "module P[T]\n  def it -> Int = 1\nend\nmodule Mid\nend\nclass K\n  include Mid\n  include P[Int]\nend\n",
    );
    w.commit("midlib", Some("v0.1.0"));
    w.app(
        &format!(
            "Midlib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n",
            w.url("midlib")
        ),
        "extension Midlib::Mid\n  include Midlib::P[String]\nend\nputs 1\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(err.contains("main.qz:1:"), "{err}");
    assert!(!err.contains("mid.qz"), "{err}");
}

/// #515 (A): a library's run-time test made unanswerable by an
/// application's declaration is reported at that declaration, naming the
/// test, never inside the library: an extension with bounds bringing the
/// tested module.
#[test]
fn a_librarys_runtime_test_broken_by_the_application_is_reported_there() {
    let w = World::new();
    w.write(
        "marklib/Cog.toml",
        "[cog]\nname = \"marklib\"\nversion = \"0.1.0\"\n",
    );
    w.write(
        "marklib/src/mark.qz",
        "module Marker\n  def m -> Int = 1\nend\npublic def marked(x: Object) -> Bool = x.is_a?(Marker)\n",
    );
    w.commit("marklib", Some("v0.1.0"));
    // On its own, the library checks.
    w.ok("marklib", &["check"]);
    let dep = format!(
        "Marklib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n",
        w.url("marklib")
    );
    w.app(
        &dep,
        "class AppBox[T]\n  def initialize; end\nend\nextension AppBox[T <: Int]\n  include Marklib::Marker\nend\nputs 1\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("main.qz:1:")
            && err.contains("class `AppBox` makes a run-time test of the function `marked` of the cog `marklib` unanswerable"),
        "{err}"
    );
    assert!(!err.contains("mark.qz"), "{err}");
    // (Dropped since rule B: a class getting the tested module through the
    // library's own extension with bounds of a module, `extension Seq[T <:
    // Int]; include Num`; an extension of a module cannot include.)
}

/// An application's extension making a library's class conform, whose
/// only candidate does not take the requirement's place (#641: `Base#get
/// -> String` of `B < Base[String]` for `M#get -> Int`), is refused in the
/// application, never in the library (which checks without error): by R0
/// at the extension since #656's decision (a), before the safety net (#536)
/// would see the row. (`A < Base[Int]` conforms.) No program found reaches
/// the net's row error across cogs since: #642's shape over a library's
/// modules is refused by the include-pair override check (placed in the
/// library's file, #683).
#[test]
fn a_refused_row_of_an_applications_extension_is_reported_there() {
    let w = World::new();
    w.write(
        "baselib/Cog.toml",
        "[cog]\nname = \"baselib\"\nversion = \"0.1.0\"\n",
    );
    w.write(
        "baselib/src/base.qz",
        "module M\n  abstract def get -> Int\nend\nclass Base[T]\n  @v: T\n  def initialize(@v: T); end\n  def get -> T = @v\nend\n",
    );
    w.commit("baselib", Some("v0.1.0"));
    w.ok("baselib", &["check"]);
    w.app(
        &format!(
            "Baselib = {{ git = \"{}\", tag = \"v0.1.0\" }}\n",
            w.url("baselib")
        ),
        "class A < Baselib::Base[Int]\n  def initialize; super(1); end\nend\nextension A\n  include Baselib::M\nend\nclass B < Baselib::Base[String]\n  def initialize; super(\"s\"); end\nend\nextension B\n  include Baselib::M\nend\nputs 1\n",
    );
    let err = w.fails("app", &["check"]);
    assert!(
        err.contains("main.qz:10:11: error: this extension includes `Baselib::M` but nothing here implements `get`"),
        "{err}"
    );
    // (Reported at the application; the library's declaration is named
    // by a note only, #1354.)
    assert!(
        !err.lines()
            .any(|l| l.contains("base.qz:") && l.contains(": error:")),
        "{err}"
    );
}
