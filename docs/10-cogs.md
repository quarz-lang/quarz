# Cogs: Packages

A Quarz package is a **cog**: a git repository with a `Cog.toml` at its root, fetched as source and compiled with the program that uses it. The program being built, with every cog it brings in, is a **movement**. There is no registry and nothing is distributed as a binary: a cog is named by the URL of its repository, and the lock file pins it to one commit. A cog is used without `require`: naming it in the manifest makes its module visible.

This is the design, and it is implemented (crates `quarz-cog` for manifests, locks, resolution and fetching; `quarz-types` for loading and checking a movement) except where a paragraph says *not yet*. Scripts keep `require_relative` ([01-syntax.md](01-syntax.md) §2).

## 1. Vocabulary and Shape

```
httpx/                      a cog
├── Cog.toml                its manifest
├── Cog.lock                its lock file (committed by an application, optional for a library)
├── Cog.local.toml          this machine's [patch] (optional, never committed, §2)
├── src/                    every .qz file under here is part of the cog
│   ├── client.qz
│   ├── response.qz
│   └── errors.qz
└── test/
```

- A cog is identified by its git URL (`https://github.com/foo/httpx`, `ssh://git@host/path`); a `subdir` picks a cog inside a larger repository (a monorepo).
- A cog is the whole of `src/`, as a Go package is the whole of its directory: every `.qz` file under it is loaded, and the files refer to one another by name, with no `require_relative` between them. How the files are named and nested is the author's business.
- Versions are git tags named `vMAJOR.MINOR.PATCH` (semantic versioning). A commit that no tag names gets a *pseudo-version* (§4).
- An application is a cog too (the root of its movement), with its statements in `src/main.qz` (§6). A single file run with `quarz run file.qz` and no `Cog.toml` is a *script*: it has no dependencies, and `require_relative` loads its neighbors.

## 2. The Manifest: `Cog.toml`

The manifest is named after what it describes, one cog, as Crystal's `shard.yml` is; `cog.name` and `cog.version` (§6) read from it.

```toml
[cog]
name    = "webkit"
version = "0.3.1"
module  = "Webkit"      # the module the cog's declarations live in; default: `name` in CamelCase
quarz   = "0.1"         # the language version it is written for
documentation = "https://webkit.api.quarz.dev"   # where its API is published (§8)
repository    = "https://github.com/foo/webkit"  # its source, for the API's links to it (§8)

[dependencies]
# key = the module the cog is seen as; `git` is required, with at most one of tag/rev/branch
Httpx  = { git = "https://github.com/foo/httpx", tag = "v1.4.0" }
Tomlz  = { git = "https://github.com/bar/tomlz", rev = "3f2a9c1e0b4d7c6e8a1f2b3c4d5e6f7a8b9c0d1e" }
Utils  = { git = "https://github.com/baz/mono",  tag = "v2.0.0", subdir = "libs/utils" }
AUtil  = { git = "https://github.com/a/util",    tag = "v2.0.0" }    # both declare `module = "Util"`:
BUtil  = { git = "https://github.com/b/util",    tag = "v1.1.0" }    # the keys tell them apart (§6)
DevLib = { git = "ssh://git@internal/devlib",    branch = "main" }   # development only

[dev-dependencies]          # for `quarz test` and the cog's own development, not for its users
Spec = { git = "https://github.com/quarz-lang/spec", tag = "v0.2.0" }

[patch]                     # local replacements while developing several cogs together; never locked
Httpx = { path = "../httpx" }
```

- The key of a dependency is the constant under which this cog sees it: a module name, so it is capitalized. When it equals the module the dependency declares (`[cog] module`), nothing more is said; when it differs, it is an alias of that module (§6). A key that is the name of a built-in or standard library module (`JSON`, `Socket`, `Array`) is an error.
- `tag`, `rev` and `branch` say where to look; the commit actually used is recorded in the lock file (§3). A `branch` moves with every `quarz cog update`, so it is for development; `quarz cog add` writes a `tag` or `rev`, never a `branch`.
- Dependency keys are local to the cog that declares them: another cog may see the same repository under another name.
- A cog fetched from elsewhere may not name a repository on this machine in its dependencies (a `file://` URL): only the application, a patched cog and a cog that is itself local may. Only the application's `[patch]` applies (as in Cargo): another cog's is not read, and a fetched cog's gets a warning when it is resolved (`rotor 0.1.0: its [patch] is not read; only the application's applies (SOURCE)`), its author's setting for working on it.
- **`Cog.local.toml`**, beside `Cog.toml`, holds a `[patch]` table and nothing else (another table is an error naming the file): this machine's replacements, kept out of version control (`quarz cog init` lists it in `.gitignore`), so that a cog developed against a local copy of a dependency commits no path. Its entries are merged over `Cog.toml`'s `[patch]`, the local file's entry taking a key both name, and apply where a `[patch]` does: at the root of the movement (the application, or the cog itself under `quarz test`). A cog that depends on another under development writes `[patch] PG = { path = "../pg" }` there. The lock is resolved, checked and written as if the file were not there (as Go's `go.work` leaves `go.mod` alone): the build uses the local directories, `Cog.lock` keeps the git sources' commits, and `quarz cog vendor` copies those; switching a local patch on or off changes no committed file. A local copy that needs what the lock does not hold (a cog it lacks, a later version, another commit) is resolved afresh for the build, without writing the lock (each build, then: the lock's warnings are not repeated, and `quarz cog outdated` knows only the lock's cogs), and refused with `--locked` (or `--offline`), which names the file; `quarz cog tree` shows a locally patched cog's directory and the version the lock holds for its source.
- `quarz` is the minimum language version the cog needs (as `go 1.21` in a `go.mod` and `minimum_zig_version` in Zig); a program refuses to build with an older `quarz`.
- `documentation` and `repository`, optional, are http(s) URLs: where the cog's API is published (`quarz doc --html`) and its repository's web page; §8 says what reads them.
- `[native] crate = "native"` says the cog implements some of its methods in Rust, in the cargo package in that directory of the cog (§11).
- A cog with `extern "C"` declarations will need to name the C libraries to link; `[cog] link = ["ssl"]` is reserved for that and not designed further here.

## 3. The Lock File: `Cog.lock`

`Cog.lock` is generated, and an application commits it; a library may commit it for its own development, but its users ignore it (as Cargo and Bundler do).

```toml
version = 1
inputs  = "h1:p0Xv…"   # the resolution's inputs (§4)

[[cog]]
name    = "httpx"                                    # the cog's own `[cog] name`
module  = "Httpx"
source  = "git+https://github.com/foo/httpx"
version = "1.4.0"
rev     = "9b1c4e2f0a7d3b6c8e5f1a2b3c4d5e6f7a8b9c0d"
hash    = "h1:Zk3q…"
dependencies = ["git+https://github.com/bar/tomlz"]

[[cog]]
name    = "tomlz"
module  = "Tomlz"
source  = "git+https://github.com/bar/tomlz"
version = "0.8.1-0.20261023141500.3f2a9c1e0b4d"       # a pseudo-version: no tag names the commit
rev     = "3f2a9c1e0b4d7c6e8a1f2b3c4d5e6f7a8b9c0d1e"
hash    = "h1:Q8ua…"
dependencies = []
native  = true                                       # it brings native code (§11)
```

- A cog is identified by its `source` (the URL, with the `subdir` when there is one); the keys the manifests use for it are not recorded, since each manifest has its own. Two spellings of one source are one cog: a `subdir` of `a`, `a/` or `./a`, and URLs that differ only in the case of the scheme and host or in a trailing `/` or `.git`.
- `inputs` is a digest of the dependency tables of the manifests that can change: the application's and the patched cogs' (every other manifest is pinned by its commit). The lock is the resolution of those inputs: while the digest matches, it is used as it is; when the manifests list other dependencies, it is resolved again.
- `rev` is the key for fetching, `hash` the key for verification: a hash of the cog's files at that commit (`Cog.toml`, everything under `src/`, and its native package when it declares one, §11): one line per file in path order, its SHA-256 in hex, two spaces and its path, and the base64 of the SHA-256 of those lines (as Go's module hashes). The two are kept apart because a git commit id is a SHA-1 of the repository's history, not of the files Quarz compiles: after fetching, a tree whose hash differs from the lock (a rewritten history, a force-pushed tag, a tampered mirror) is refused. The `h1:` prefix names the algorithm so it can change.
- `native = true` marks a cog that brings native code (§11), so that an update adding one shows in the lock's diff. It is written only then, and derived from the cog's manifest, which `hash` pins: a lock that disagrees with the manifest is refused ("run `quarz cog update`"). A quarz that predates native cogs refuses such a lock ("unknown field `native`").
- The lock lists only what the resolution chose: one entry per cog, whatever the manifests asked for. `[patch]` entries are not recorded. `Cog.local.toml` takes no part in the lock at all (§2): `inputs` and the entries are what `Cog.toml` alone resolves to.

## 4. Version Resolution

Resolution follows Go's *minimal version selection*: every manifest in the graph names, for each dependency, the lowest version it accepts (the one its `tag` or `rev` denotes), and the version chosen for a cog is the highest of the lowest versions asked for. There is no search and no solver, the result is a function of the manifests alone, and the lock file records it rather than steering it.

- **One version per cog.** A cog's declarations live in one module (§6) and a class is one class, so the same cog cannot appear twice in a movement. When the chosen version does not share its major with every requirement (its minor, while the major is `0`), the resolution fails and names the two requirements; the application pins one side with `rev` or replaces it with `[patch]`.
- **No cycles.** A cog's dependencies cannot lead back to it: a cycle is a resolution error naming its cogs (as in Go and Cargo), since a `static def` runs only from a cog that depends on its own (§6), which both would. Nor can a dependency, a `[patch]`ed one included, be a copy of the application: one with the application's `[cog] name` that comes from the application's own repository (its `origin` remote, at the application's directory in it), or that declares its module too, is an error (another cog that only shares a module is told apart by its key, §6).
- **The tag decides a version.** A fetched cog's version is its tag's (`v1.4.0` is 1.4.0, which `cog.version` and its key's `version` give; a commit no tag names has a pseudo-version, below); a manifest that writes another `version` gets a warning when it is resolved, naming both, for its author to correct (not when another version tag on the commit agrees with it). The author sees it first: `quarz check` and `quarz test` in a cog whose checked-out commit carries version tags, none of them the `version` its manifest committed there writes (what those who depend on the tag get; an edit not yet committed does not count), warn so (`HEAD is tagged v1.0.1 but its Cog.toml says version = "1.0.0"`); a manifest without `version`, and a cog not committed in the repository it lies in, are left alone. The cogs of one repository (`subdir`) share its tags, and so their versions: their manifests should write the tag's version, or no `version`. The application's version, and a `[patch]`ed cog's, are their manifests'.
- **A `rev` in the application's own manifest pins.** Elsewhere a `rev` is a lower bound like any other, but in the movement's manifest it is also the ceiling: a dependency that asks for a newer version is an error, not a silent upgrade.
- **Pseudo-versions.** A commit that no tag names is ordered as `1.4.1-0.20261023141500.3f2a9c1e0b4d`: the patch after the highest version tag among its ancestors (`0.0.0` when there is none; a tag that is not a semantic version does not count, nor one that the repository's own listing does not show on the same commit), a `0` so that it sorts below any real pre-release of that patch, the commit's time in UTC, and twelve hex digits of its id. Semantic versioning's precedence rules then order it between the tag and the next release, as Go's pseudo-versions do.
- `quarz cog update [Key]` re-resolves and rewrites the lock. Otherwise a locked version moves only when the dependencies a manifest lists change (the application's or a patched cog's): the lock is then resolved again as a whole, and a `branch` dependency elsewhere may move with it. `quarz run`, `quarz build` and `quarz check` use the lock when it is present and was resolved from the current manifests, resolve and write it when it is absent or was not, and fail with `--locked` when it would have to change (as a lock written before `inputs` existed does once).

## 5. Fetching, Cache and Vendoring

- The cache is `$QUARZ_CACHE`, else `$XDG_CACHE_HOME/quarz`, else `~/.cache/quarz`. Repositories are mirrored under `~/.cache/quarz/git/<host>/<name>-<digest of the URL>.git` (a bare clone, one per URL: the host is read from the URL's authority only), and only the commit the lock names is fetched (`git fetch --depth 1 origin <rev>`), so a large history costs nothing. Resolving a branch or a `rev` that no tag names fetches the commit's history and tags once, to find the tags for its pseudo-version; the mirror's tags are made the remote's, deleted ones included. Creating a mirror and fetching into it hold a lock file, so several `quarz` processes can share the cache. Git's automatic maintenance is off for the mirrors (`maintenance.auto=false`, `gc.auto=0`): a fetch would otherwise end by starting a background `git maintenance` on the mirror, outside the lock, which may rewrite its files while another fetch reads them (#1183). So nothing repacks or prunes a mirror: it gains a pack per fetch, and removing the cache's `git/` directory is the way to shrink it (a developer's mirrors of five cogs, after weeks of updates, held 15 MB in at most 13 packs).
- The cog's `Cog.toml`, `src/` and native package (§11) are checked out, read-only, into `~/.cache/quarz/src/<name>-<first 12 hex digits of rev>/` (with a digest of the `subdir` after it for a cog in a subdirectory) and verified against the lock's `hash` before anything is compiled. A tree holding a symbolic link (its target would be outside what the hash covers), anything but files and directories, or a file name that is not UTF-8 or holds a control character, is refused. Each process writes into a directory of its own and renames it into place. The directory never changes once written. A cog's files are checked like the application's, and their check results are kept between runs by the same cache ([05-execution.md](05-execution.md) §2): a pinned commit's files do not change, so they are checked again only when the program's interfaces, its constants' types or the order of its files change, or quarz is another build. Loading a whole cog rather than the files a program names costs checking it on the first run, not on every run; `quarz build` drops what the program does not reach.
- `quarz cog vendor` copies every locked cog into `vendor/<name>/` next to the manifest (into a new directory that replaces `vendor/` only once it is complete); when that directory exists, nothing is fetched. `--offline` resolves from the cache and `vendor/` only.
- Private repositories use git's own authentication (SSH keys, credential helpers); Quarz adds no credential handling of its own.

## 6. Namespaces: a Cog Is a Module

The declarations of a cog never reach the top level. Its files are the body of one module, the one `[cog] module` names (by default the cog's name in CamelCase), as if each file were written inside `module Httpx … end`:

```crystal
# httpx/src/client.qz          → everything here is inside `Httpx`
class Client
  def get(url: String) -> Response … end     # `Response` is in response.qz: no require
end

public def get(url: String) -> Response      # a public function: other cogs call `Httpx.get`
  Client.new.get(url)
end

def helper(…) … end                          # a function private to the cog: its other files (and its tests) call it
```

The user of the cog names it in `[dependencies]` and sees it under the key:

```crystal
# src/main.qz of the application; `Httpx = { git = … }` in its Cog.toml
res = Httpx.get("https://example.com")
client = Httpx::Client.new
```

- **No `require`.** Declarations are hoisted across every loaded file, so `require` only ever chose which files are loaded and in which order their statements run; the manifest answers the first, and §6's rule on statements the second. `require "json"` is accepted, so Ruby code moves over unchanged: the standard library's modules (`JSON`, `Socket`, …) are visible without it. It does one thing: a module required, or named, has its top-level extensions active in the cog's files (`Decimal(text)`, 01-syntax.md §7). `require_relative` remains for scripts, which have no manifest.
- **A cog has no statements.** Its files hold declarations and constants only; a statement at the top level of a cog file is an error. Loading a cog therefore has no effect, and there is no order of loading to define. The application's statements are in `src/main.qz`, the one file of a movement that may have them, and they run after every constant is initialized.
- **Constants are initialized in dependency order.** Each constant is initialized at its first use, so the constants an initializer reads come first and a constant used by its own initializer raises `RuntimeError` ([01-syntax.md](01-syntax.md) §8); no load order is needed for that either.
- **A cog's API is its classes, modules and public functions.** A top-level `def` is a function of the cog ([01-syntax.md](01-syntax.md) §1), private to it by default; `public def f` is also called `Httpx.f(args)` by the cogs that depend on it (under their key for it) and `cog.f(args)` inside it: a static call, as `Kernel.puts`, without a `self` (a function has none, [01-syntax.md](01-syntax.md) §2). Its overloads are the cog's public functions of the name; a private one is not called that way ("`f` is private to cog `Httpx`; declare it `public def f`"). `Httpx.:f` and `cog.:f` are the function as a value ([01-syntax.md](01-syntax.md) §2): the first of those overloads that requires no block, as any reference, with the same errors. The root module has no class methods of its own: `def self.f` in a cog's file is an error that says to write `public def f`, and a public function cannot be named like a method of `Cog` (`name`, `version`, `module_name`, `inspect`, `to_s`, `==`, ...). It has the class methods of the modules it includes (a top-level `include M` gives `Httpx.extra` for `M`'s `def self.extra`), none of them named like a `Cog` method: an include whose module, or a module it includes, has such a class method, public or private, is an error. So `Httpx.name` is `Cog#name`, except where a dependent's own `extension` of the root, lexically scoped as any extension, defines the name (a `Cog`-typed call still answers the manifest's). It is called by name (a constant path or `cog`, not `&.` nor a value of the module's type), and `quarz check --tree` shows such a call as a function call, without the module as a receiver. `quarz doc` lists the public functions on the root module's page, before its classes.
- **The root module is an ordinary module** and follows the ordinary rules: it cannot be reopened (no `module Httpx` anywhere, inside or outside the cog, since classes and modules are never reopened), including or extending it warns as including any namespace module does ([01-syntax.md](01-syntax.md) §6), and `extension`s a cog defines take effect in another cog only where a file says `using Httpx::StringExt`. (A `using` in a file of the cog itself names what the rest of the file may: its own modules, `using StringExt` or `using cog::StringExt`, and its manifest's keys, never `Httpx` or another name of the application.) A cog cannot monkey-patch its users.
- **The key is the name, and an alias when it differs.** The key under which a manifest lists a cog is bound, in that cog's scope, to the dependency's root module, as a constant `AUtil = Util` would be. When two dependencies declare the same `module`, their keys tell them apart; a key equal to the declared module is the common case and says nothing. The dependency's own code is unaffected: what it compiles to does not depend on what its users call it. (Swift PM's `moduleAliases`, .NET's `extern alias` and Cabal's `mixins` solve the same collision the same way.)
- **The dependencies of a cog are resolved by its own manifest.** When `httpx`'s code says `Tomlz::Parser`, the name is `httpx`'s key for that dependency, whatever the application calls it. A class is the same class under every name, so a `Tomlz::Value` built by `httpx` and one built by the application have one type. So is `::Tomlz` in `httpx`'s files (and `cog::Tomlz`): an absolute name in a library cog is the top level as the cog sees it: its own manifest's key, else the top level without the application's names (the prelude and the standard library), never the application's key; it reaches a key or a standard class that a declaration of the cog hides (`Adapters::PG` inside `Adapters` in a cog depending on `PG`), while the cog's own declarations are `cog::X`. In the application's files it is the top level, as ever.
- The application is the root cog of its movement, and its declarations are not wrapped: `src/main.qz` and its neighbors are at the top level, as a script is today.

### The `cog` keyword

Inside a cog its own declarations are visible by their bare names, so the root is rarely named. For the cases where it must be, `cog` is a keyword that denotes the current cog's root module (Rust's `crate`):

```crystal
cog::Response        # the root's `Response`, when a nested scope shadows the name
cog.get(url)         # the cog's public function, from inside a class (or `get(url)`)
cog.name             # "httpx", from the manifest
cog.version          # "1.4.0", from its tag (its manifest, for the application): no second copy in the source
cog.module_name      # "Httpx", the root module's name
```

A library cog's root module as a value, `cog` inside it and its key (`Httpx`) in the cogs that depend on it, is a `Cog`: a `Type` (its `inspect` and `to_s` are the module's name, as for any module) whose `name` is the manifest's `[cog] name` (`Httpx.name == "httpx"`), `version` its version (§4: its tag's) and `module_name` the root module's name; `x: Cog = Httpx` checks, and a `Cog` is never made with `new`. In the application and in a script, `cog` is the top level, not a value; `cog.name` is then the name in the application's manifest (in its test files too), or the file's name without its extension for a script (and the files it requires), `cog.version` is its version or `"0.0.0"`, and `cog.module_name` the module its manifest names, or the CamelCase of its name (`App` for `app`). `cog` is a keyword rather than a predefined constant so that no cog can shadow it, and it is not spelled `::` because Ruby's `::Foo` (the top level) is still needed to reach a standard class that the cog's own declarations hide.

### Compile-time code

A class body's `static` statement ([14-metaprogramming.md](14-metaprogramming.md)) runs, while the program is checked, a `static def` class method of a cog the file's cog **depends on** (directly or through its dependencies), of the standard library, or, in a script, of a file it `require`s: never one of the same cog. The dependency's code therefore runs inside `quarz check` as well as `run` and `build`, under the compile-time rules: it cannot reach the natives that touch the outside world (IO, processes, tasks, time, randomness), and a statement is cut off after ten seconds. These rules make a compilation reproducible; they are not a sandbox, and compiling a cog that is not trusted is not a supported use ([14-metaprogramming.md](14-metaprogramming.md) §3): a dependency is trusted as code that runs on the machine is.

## 7. Commands

| Command | Behavior |
|---|---|
| `quarz cog init` | Write a `Cog.toml` for the current directory, and list `Cog.local.toml` in its `.gitignore` |
| `quarz cog add <git-url> [--tag v1.4.0 \| --rev <hash>] [--as Key] [--subdir dir] [--dev]` | Add a dependency and resolve; the key is the module the cog declares unless `--as` says otherwise, and a `--tag` or the default branch's head is recorded as a `tag` or `rev`; a cog already in the other table (`[dependencies]` for `--dev`, `[dev-dependencies]` without it) is refused, naming the table |
| `quarz cog update [Key]` | Re-resolve (one cog or all) and rewrite the lock |
| `quarz cog fetch` | Fetch and verify everything the lock names, compiling nothing |
| `quarz cog vendor` | Copy the locked cogs into `vendor/` |
| `quarz cog tree` | Print the resolved dependency graph (a patched cog with its directory, and `Cog.local.toml` when that file patches it) |
| `quarz cog outdated` | Show, for each cog, the newest tag beyond the locked version |
| `quarz cog verify` | Check the cache and `vendor/` against the lock's hashes |
| `quarz run`/`build`/`check`/`ir` [`--locked`] [`--offline`] [TARGET] | TARGET is the application's directory, its `src/main.qz`, or nothing for the application around the current directory (`quarz run -- ARGS`); a `.qz` file elsewhere is a script. Use the lock, or resolve and write it; `--locked` fails instead of writing, `--offline` fetches nothing. `quarz build` writes the executable next to the manifest, named after the cog, unless `-o` says otherwise. In a library (a cog without `src/main.qz`), `quarz check` checks its files as its users load them, its root module wrapping them (saying on standard error that it checked a library), and the others refuse it: there is nothing to run |

## 8. Publishing the API

A cog publishes its API as the site `quarz doc --html` makes ([13-doc-comments.md](13-doc-comments.md) §6), and its manifest says where (`documentation`), so that the pages of the cogs that depend on it link to it: a class or method of its named in their signatures and text (`Rotor::Changeset` on bezel's pages) goes to its page and member there, `quarz doc` laying every site out the same way (only to a page and member that site has: anything `:nodoc:` stays text, as do a constant, a public function and an extension's method for now). The standard library's names link to [api.quarz.dev](https://api.quarz.dev/) (`--std-url URL` for another, a local build's). A dependency without `documentation` keeps its names as text.

Each declaration's location links to its line on GitHub at the commit the pages are made from (`https://github.com/OWNER/REPO/blob/COMMIT/src/x.qz#L12`): the documented cog's from `repository` (else its checkout's `origin`) at `git rev-parse HEAD` (`--source-rev` in CI, which has `GITHUB_SHA`); the standard library's site's from quarz-lang/quarz at `--source-rev` (docs.yml gives `GITHUB_SHA`) or else the commit the `quarz` binary was built from (`quarz --version` shows it). (A dependency's file would link to its `repository` at the commit `Cog.lock` holds, but the pages show only the documented files' locations.) Only GitHub's URLs are made; without one, a location stays text.

The quarz-lang cogs publish theirs as the standard library does, with GitHub Pages, at `<cog>.api.quarz.dev`. quarz's `.github/workflows/docs.yml` is the shape to copy:

```yaml
on:
  push:
    branches: [main]
permissions:
  contents: read
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v7
      # quarz: built from source or installed (the version Cog.toml's `quarz` asks for)
      - run: quarz doc --check
      - run: quarz doc --html -o site --source-rev "$GITHUB_SHA"
      - uses: actions/configure-pages@v6
      - uses: actions/upload-pages-artifact@v5
        with:
          path: site
  deploy:
    needs: build
    runs-on: ubuntu-latest
    permissions:
      pages: write
      id-token: write
    environment:
      name: github-pages
      url: ${{ steps.deployment.outputs.page_url }}
    steps:
      - id: deployment
        uses: actions/deploy-pages@v5
```

The repository's Pages source is "GitHub Actions", and its custom domain (`pg.api.quarz.dev`) is set in the repository's Pages settings: a site published by Actions needs no `CNAME` file. DNS has a record for the name, a wildcard `*.api.quarz.dev` pointing at `quarz-lang.github.io` serving them all.

## 9. Design Notes

- **Git, not a registry.** A registry needs a server, an account system and a policy for names; a URL needs none of these and leaves the publisher in control of their repository. Discovery (a searchable index of known cogs) can be added later without changing how a cog is named or fetched, as Go's `pkg.go.dev` was.
- **Source, not binaries.** A cog is compiled on the user's machine with the user's `quarz`; the fetched tree is verified by content, and the cache keyed by content keeps the cost to the first build. Separate compilation ([05-execution.md](05-execution.md) §2) is what makes this cheap.
- **A commit, not a version, is what the lock pins.** Tags move; a commit does not. The version is derived from the tag for ordering, and the content hash is checked for safety.
- **Minimal version selection over a solver.** Cargo's and Bundler's resolvers can pick any version that satisfies the constraints, so the result depends on the resolver and the lock file is the only record of it. With MVS the manifests determine the result, the lock is a cache of it, and a dependency upgrade never lowers a version. The price is that a cog cannot say "below 2.0" except by the major-version rule; Go pays the same price.
- **A directory, not a list of files, and no `require`** (Go). The manifest already names every cog a program may use, and hoisting already makes every loaded declaration visible, so a `require` would repeat the manifest; dropping it also removes the only way a library could run code when loaded. File names stay free: unlike Rails' Zeitwerk, nothing maps a constant to a path, in line with matz's view that namespaces and file names are better kept apart (「モジュールによる名前空間とライブラリのファイル名は分離してた方が自由度が高い」, [ruby-list:7885]).
- **The key is the alias.** Once `require` is gone the dependency's key has no other job, so it is the name the cog is seen under, and renaming is editing the key: no separate `namespace` field, and no rewrap of the cog's source under another module, which would make its type-check results depend on every user's choice of name and break cross-cog references.
- **Declarations are wrapped from the start.** Ruby's `Namespace` (Feature #19744) has to load libraries written for the top level into a namespace after the fact, which matz called hard ("もともとトップレベルに読み込まれるべく作られたモジュールをトップレベル以外に読み込んで来るのは無理がある", [ruby-dev:725]). A Quarz cog is written inside its module from its first line, so there is nothing to retrofit.
- **Rejected: URLs in `require`** (Deno). Two files could then name two versions of one library, which a movement with one global class table cannot hold; and a URL in every file is not Ruby.
- **Rejected: coexisting versions of one cog** (Cargo, Java shading). Technically open, since every cog has its own root, but two `Tomlz::Value` types in one program would confuse more than they help. If needed later it can be allowed per dependency without changing the manifest's shape.

## 10. Open Questions

- The name a class prints: the diagnostic at a use site can show the name visible there (`AUtil::Table`), while `Type#name` at run time gives the declared one (`Util::Table`); Ruby's `Namespace` has the same question open (Bug #21316).
- Whether `branch` should be allowed at all outside `[patch]`.
- Whether `test/` should take part in the hash (it does not: only what is compiled does).
- Whether an application's files other than `src/main.qz` may hold statements (a `require_relative`d helper that prints at load would stop working).
- What `[cog] link` looks like once FFI exists.
- Repositories that use SHA-256 object ids (64 hexadecimal digits) are not supported yet: commit ids are SHA-1's 40 digits, and a longer one is refused as not a commit id (*not yet*).

## 11. Native Code

A cog can implement some of its methods in Rust (#677). Quarz declares them, without a body:

```quarz
# zlib/src/zlib.qz
class Codec
  native def self.deflate(data: Bytes, *, level: Int = 6) -> Bytes
  native def self.inflate(data: Bytes) -> Bytes
end
```

A cargo package, named in the manifest, implements them against the C ABI of [15-native.md](15-native.md), through the wrapper crate `quarz-ext`:

```toml
# zlib/Cog.toml
[native]
crate = "native"            # a directory inside the cog
```

- **The package.**
  - Its `Cargo.toml` is a workspace of its own: an empty `[workspace]` table. Otherwise cargo would look for one above it.
  - `[lib] crate-type` includes `"cdylib"` and `"staticlib"`.
  - Its `Cargo.lock` is committed: it is built with `--locked`.
  - It holds no `rust-toolchain` or `rust-toolchain.toml`: the toolchain is quarz's.
  - Its directory is outside `src/`.
  - It depends on `quarz-ext` by git, on the quarz repository: `quarz-ext = { git = "https://github.com/quarz-lang/quarz", tag = "v0.1.0" }`, or a `rev` until a release tag exists (`quarz-ext` is not on crates.io). Its `Cargo.lock` pins that commit, which the cog's own lock hash covers, so a fetched cog's build is kept by its key. The ABI's version (`quarz-ext`'s major and minor), not the commit pinned, decides whether the cog runs on a given quarz: one whose ABI is the same major with a minor at least the cog's.
- **What `native def` may declare** (docs/15): positional and keyword-only parameters with literal defaults, and a block. It is never overloaded, and never run at compile time. Elsewhere than in such a cog, `native def` is an error.
- **When it is built.** `quarz run`, `quarz test` and `quarz build` build every native cog of the movement first, with `cargo build --release --locked --lib`; `quarz check` builds nothing. `quarz run` and `quarz test` load the package's dynamic library; `quarz build` links its static library into the executable, after quarz's runtime, and the executable registers and checks the cog's natives when it starts (a missing one is an error then, as for `quarz run`). Before linking, `quarz build` compares the symbols the cogs' archives and quarz's runtime define: a symbol two of them define with different code is refused, naming the cogs (or the cog and the runtime) and the symbol, since the linker would take one of the two silently. Identical copies (the standard library, a crate two cogs share at one version, built alike) are one. A cog whose crates set a `#[global_allocator]` is refused: the runtime has its own. A build says so on stderr: `quarz: building the native code of cog zlib (app → zlib) with cargo`. cargo's own output is shown only when it fails.
- **The toolchain.** The package is built by the rustc that built `quarz`, for every command. quarz uses the first of these whose rustc has that commit:
  1. the `cargo` found (`$CARGO`, else on `PATH`), given as its `RUSTC` the rustc compared (`$RUSTC`, else `rustc`), unless it does not run (rustup's, where a `rust-toolchain` file names a toolchain that is missing);
  2. rustup's toolchain of that release, cargo and rustc both, whatever `$RUSTC` or `PATH` name.

  Otherwise it stops with an error that names the cog, the dependency path that brought it, and what to install ("run `rustup toolchain install 1.100.0`"). Neither looking for the toolchain nor the build has rustup install anything, not even what a `rust-toolchain` file of the application names (`RUSTUP_AUTO_INSTALL=0`, which a rustup older than the variable ignores).
- **The environment.**
  - Flags that would reach rustc are cleared, and a configuration file's `rustflags` are overridden.
  - A configuration's `target-dir` and `build-dir` are overridden: each cog is built in directories of its own. (Not the `build-dir` when the cache directory's path holds a `{` or `}`, which cargo would read as a template: such a setting is then shared by every cog's build, and an older version's can be used; `QUARZ_NO_CACHE=1` rebuilds, in the system's temporary directory.)
  - A configuration's `build.target` may name the host: the library is taken from where cargo says it put it. One that names only other targets is an error, since quarz loads and links the host's.
  - A compiler wrapper in the variables (`RUSTC_WRAPPER` and the like) is cleared, and one in a configuration (`build.rustc-wrapper`, `build.rustc-workspace-wrapper`) is kept: a compiler cache, such as sccache, serves these builds too. It must run the rustc it is given: the key covers the setting, not what the wrapper does.
  - The panic strategy is `unwind`, so that a panic becomes `NativePanic`.
  - A profile or a target setting of the user's (`CARGO_PROFILE_*`, `CARGO_BUILD_*`, `CARGO_TARGET_*`, cargo's configuration files) is kept, and is part of the key below (but for the files a configuration file names by `include` or `paths`).
- **Where builds are kept:** `native/` in the cache directory of [05-execution.md](05-execution.md) §2 (`QUARZ_CACHE_DIR`), with the rules of `quarz build`'s object cache (checked by a sum, swept by age and size): the dynamic libraries in `lib/`, the static ones in `archive/`. A library is loaded or linked only from there, never from a target directory. A build kept by its key is a pair: a command finds the file it uses (the dynamic library to run, the static one to build), else builds both again.
  - **A cog the lock pins** (fetched, or in `vendor/`) is keyed by the lock's hash of its tree, the rustc, the ABI's major version and that environment. Once built, it needs no cargo: offline, or on a machine without Rust.
  - **Such a cog whose build depends on files that key does not cover** is not kept by it: one whose package has a path dependency (which no hash covers), and every one under a cargo configuration file that has an `include` or `paths`, or cannot be read. It is built by cargo on every run, in a target directory of its key's own. cargo rebuilds for what it tracks of the files not covered (a source, a profile, a linker), but not for an `[env]` value of an included file that a build script reads without `cargo:rerun-if-env-changed`: after changing one, `QUARZ_NO_CACHE=1` rebuilds.
  - **Any other cog** (the application's own package, a `[patch]`) is built by cargo on every run, which skips what it finds unchanged.
  - `QUARZ_NO_CACHE=1` builds every time.
  - An edit of a crate in a local directory that a configuration's `[source]` puts in the place of a registry is not looked for, as cargo does not look for one: `QUARZ_NO_CACHE=1` rebuilds.
  - The key does not cover what a build script reads on its own (`CC`, `CFLAGS`, `PKG_CONFIG_PATH`, files outside the package): after changing those, `QUARZ_NO_CACHE=1` rebuilds.
- **Offline** (`--offline`): cargo runs offline too. A build then needs its crates in cargo's own cache. `quarz cog vendor` copies the package, not its crates.io dependencies (#1205).
- **Trust.** A native cog runs code outside the checker's guarantees, and its build scripts run at build time. There is no opt-in list. Instead, the lock's `native = true` shows a dependency that brings native code, and every error about the build names the dependency path that brought the cog.
