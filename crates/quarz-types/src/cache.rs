//! The check results of each file, kept between runs (docs/05 §2): a
//! file whose source is unchanged, in a program whose files' interfaces
//! are unchanged, is declared again (cheap) but its bodies are not
//! checked again: what checking them recorded is read back, renumbered
//! (`reloc`) for this program.

use std::hash::{Hash, Hasher};
use std::path::PathBuf;

use quarz_syntax::Diagnostic;
use rustc_hash::FxHashMap as HashMap;

use crate::check::{Output, SelfNew};
use crate::reloc::{IdMap, Remap, Table};
use crate::types::*;
use crate::unit::{owned, unit_output, Owner, Owners};
use crate::world::*;

/// What checking a file's bodies recorded.
#[derive(serde::Serialize, serde::Deserialize)]
pub struct Checks {
    pub file: u32,
    /// The keys of the files its numbers refer to, its own first, and
    /// their file numbers where it was checked.
    pub keys: Vec<String>,
    pub key_files: Vec<u32>,
    pub owners: Owners,
    pub output: Output,
    /// Of its own methods and constants, in order: frame sizes and types.
    pub frames: Vec<u32>,
    pub const_types: Vec<Option<Type>>,
    pub narrowed: Vec<(TypeParamId, TypeParamId, Type)>,
    pub self_news: Vec<SelfNew>,
    pub frame_size: u32,
    pub warnings: Vec<Diagnostic>,
    /// The constants' types of the whole program when it was checked
    /// (`const_types`): they are inferred, so not in the interfaces the
    /// key holds, and a file that uses another's constant is checked
    /// again when that changed.
    pub consts_seen: u64,
}

/// The constants' types of every file, inferred from their initializers.
pub fn const_types(world: &World, key: &dyn Fn(u32) -> String) -> u64 {
    let mut all: Vec<(String, String, Option<String>)> = world
        .consts
        .iter()
        .filter(|c| c.file != 0)
        .map(|c| {
            (
                key(c.file),
                c.name.clone(),
                c.ty.as_ref().map(|t| world.type_name(t)),
            )
        })
        .collect();
    // (Type numbers differ between programs: compared by name.)
    all.sort();
    hash(&all)
}

/// `t` without positions, for comparing declarations.
fn unplaced(t: &mut quarz_syntax::ast::TypeExpr) {
    use quarz_syntax::ast::TypeExprKind as K;
    t.span = Default::default();
    match &mut t.kind {
        K::Named { args, .. } | K::Union(args) | K::Tuple(args) => {
            args.iter_mut().for_each(unplaced)
        }
        K::Nilable(x) => unplaced(x),
        K::Proc {
            recv,
            params,
            ret,
            keywords,
            ..
        } => {
            if let Some(r) = recv {
                unplaced(r);
            }
            params.iter_mut().for_each(unplaced);
            for k in keywords {
                k.span = Default::default();
                unplaced(&mut k.ty);
            }
            unplaced(ret);
        }
        K::SelfType | K::Nothing | K::Void => {}
    }
}

/// The directory of the cache: `$QUARZ_CACHE_DIR`, or `quarz` in
/// `$XDG_CACHE_HOME` or `~/.cache`; none when `QUARZ_NO_CACHE` is set.
pub fn dir() -> Option<PathBuf> {
    if std::env::var_os("QUARZ_NO_CACHE").is_some_and(|v| v != "0") {
        return None;
    }
    if let Some(d) = std::env::var_os("QUARZ_CACHE_DIR") {
        return (!d.is_empty()).then(|| PathBuf::from(d));
    }
    let base = std::env::var_os("XDG_CACHE_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".cache")))?;
    Some(base.join("quarz"))
}

static BUILD: std::sync::OnceLock<String> = std::sync::OnceLock::new();

/// The compiler's build, part of every key (what an older build wrote is
/// not read). Without it, nothing is cached.
pub fn set_build(id: &str) {
    let _ = BUILD.set(id.to_string());
}

pub fn build() -> Option<&'static str> {
    BUILD.get().map(String::as_str)
}

pub fn hash<T: serde::Serialize>(x: &T) -> u64 {
    let bytes = bincode::serde::encode_to_vec(x, bincode::config::standard()).unwrap_or_default();
    let mut h = rustc_hash::FxHasher::default();
    bytes.hash(&mut h);
    h.finish()
}

/// The interface of file `file`: its entities' declarations, without
/// bodies, defaults' and constants' values, or positions. What another
/// file's check may depend on.
pub fn interface(world: &World, file: u32) -> u64 {
    let dummy = || {
        std::rc::Rc::new(quarz_syntax::ast::Expr {
            id: 0,
            span: Default::default(),
            kind: quarz_syntax::ast::ExprKind::Nil,
        })
    };
    let own = owned(world);
    let mut h = rustc_hash::FxHasher::default();
    let get = |m: &HashMap<u32, Vec<u32>>| m.get(&file).cloned().unwrap_or_default();
    for c in get(&own.classes) {
        let mut c = world.class(c).clone();
        c.span = Default::default();
        c.shareable = None;
        c.observable = None;
        // (A `using`'s position matters to its own file only, whose key
        // has its source: `Checker::usings_at`.)
        for u in &mut c.usings {
            u.0 = 0;
        }
        for f in &mut c.fields {
            f.span = Default::default();
            f.default = f.default.as_ref().map(|_| dummy());
        }
        hash(&c).hash(&mut h);
    }
    for m in get(&own.methods) {
        let mut m = world.method(m).clone();
        m.span = Default::default();
        m.body = None;
        m.checked = false;
        m.frame_size = 0;
        // A generated method's function number depends on what was
        // lowered before it, not on the interface; positions are not
        // part of it either.
        if let Some(g) = &mut m.generated {
            g.func = 0;
            for d in &mut g.decode {
                d.0 = 0;
            }
            g.by.1 = Default::default();
            g.block = Default::default();
        }
        for p in &mut m.params {
            p.span = Default::default();
            p.default = p.default.as_ref().map(|_| dummy());
        }
        hash(&m).hash(&mut h);
    }
    for c in get(&own.consts) {
        let mut c = world.consts[c as usize].clone();
        c.span = Default::default();
        c.value = None;
        c.checking = false;
        hash(&c).hash(&mut h);
    }
    for a in get(&own.aliases) {
        let mut a = world.aliases[a as usize].clone();
        unplaced(&mut a.expr);
        let params: Vec<String> = a.type_params.iter().map(|p| p.name.clone()).collect();
        hash(&(a.name, a.owner, params, a.expr)).hash(&mut h);
    }
    for e in get(&own.extensions) {
        let mut e = world.extensions[e as usize].clone();
        e.span = Default::default();
        hash(&e).hash(&mut h);
    }
    h.finish()
}

/// The movement's cogs as declared: names, root modules, the
/// dependencies in their scopes (the application's are top-level names)
/// and whether each brings native code (`CogInfo::native`, #677).
pub fn cogs(world: &World) -> u64 {
    let all: Vec<_> = world
        .cogs
        .iter()
        .map(|c| {
            let mut imports: Vec<_> = c.imports.iter().collect();
            imports.sort();
            let root = c.root.map(|r| (r, world.class(r).name.as_str()));
            (c.name.as_str(), root, imports, c.native)
        })
        .collect();
    let roots: Vec<ClassId> = world.cogs.iter().filter_map(|c| c.root).collect();
    let mut app: Vec<(&String, ClassId)> = world
        .top
        .iter()
        .filter_map(|(k, m)| match m {
            Member::Class(c) if roots.contains(c) => Some((k, *c)),
            _ => None,
        })
        .collect();
    app.sort();
    hash(&(all, app))
}

/// Take out what checking file `file`'s bodies recorded.
#[allow(clippy::too_many_arguments)]
pub fn extract(
    world: &World,
    out: &Output,
    self_news: &[SelfNew],
    file: u32,
    base: u32,
    warnings: Vec<Diagnostic>,
    consts_seen: u64,
    key: &dyn Fn(u32) -> String,
) -> Checks {
    let (keys, key_files, owners) = crate::unit::owners(world, file, key);
    let own = owned(world);
    let get = |m: &HashMap<u32, Vec<u32>>| m.get(&file).cloned().unwrap_or_default();
    let output = unit_output(world, out, base, file);
    let mut narrowed = Vec::new();
    crate::unit::collect_narrowed(world, &output, &mut narrowed);
    Checks {
        file,
        keys,
        key_files,
        owners,
        frames: get(&own.methods)
            .iter()
            .map(|m| world.method(*m).frame_size)
            .collect(),
        const_types: get(&own.consts)
            .iter()
            .map(|c| world.consts[*c as usize].ty.clone())
            .collect(),
        narrowed,
        self_news: self_news
            .iter()
            .filter(|s| world.method(s.2).file == file)
            .cloned()
            .collect(),
        frame_size: out
            .unit_frame_sizes
            .get(file as usize)
            .copied()
            .unwrap_or(0),
        output,
        warnings,
        consts_seen,
    }
}

/// Read `checks` back for file `file` of this program (declared again
/// from its unchanged source), whose files' numbers by key `files` says.
/// `None` when something it refers to is not there.
pub fn apply(
    world: &mut World,
    out: &mut Output,
    self_news: &mut Vec<SelfNew>,
    mut checks: Checks,
    file: u32,
    files: &dyn Fn(&str) -> Option<u32>,
) -> Option<Vec<Diagnostic>> {
    let own = owned(world);
    let fs: Vec<u32> = checks
        .keys
        .iter()
        .map(|k| files(k))
        .collect::<Option<_>>()?;
    if fs.first() != Some(&file) || checks.key_files.len() != fs.len() {
        return None;
    }
    let table = |owners: &[Owner], list: &HashMap<u32, Vec<u32>>| -> Option<Table> {
        let mut map = Vec::with_capacity(owners.len());
        for (n, o) in owners.iter().enumerate() {
            map.push(match o {
                Owner::Prelude => n as u32,
                Owner::Unit(k, i) => *list.get(fs.get(*k as usize)?)?.get(*i as usize)?,
            });
        }
        Some(Table { base: 0, map })
    };
    let mut params: HashMap<u32, u32> = HashMap::default();
    for (p, o) in &checks.owners.type_params {
        let new = match o {
            Owner::Prelude => *p,
            Owner::Unit(k, i) => *own
                .type_params
                .get(fs.get(*k as usize)?)?
                .get(*i as usize)?,
        };
        params.insert(*p, new);
    }
    let mut file_map: Vec<u32> =
        (0..=checks.key_files.iter().copied().max().unwrap_or(0)).collect();
    for (k, f) in checks.key_files.iter().enumerate() {
        file_map[*f as usize] = fs[k];
    }
    let mut map = IdMap {
        classes: table(&checks.owners.classes, &own.classes)?,
        methods: table(&checks.owners.methods, &own.methods)?,
        consts: table(&checks.owners.consts, &own.consts)?,
        type_params: crate::unit::param_table(&params),
        files: Table {
            base: 0,
            map: file_map,
        },
    };
    for (p, base, mut bound) in std::mem::take(&mut checks.narrowed) {
        let base = params.get(&base).copied().unwrap_or(base);
        map.type_params = crate::unit::param_table(&params);
        bound.remap(&map);
        if let Type::Param(id) = world.narrowed_param(base, &bound) {
            params.insert(p, id);
        }
    }
    map.type_params = crate::unit::param_table(&params);
    let methods = own.methods.get(&file).cloned().unwrap_or_default();
    if methods.len() != checks.frames.len() {
        return None;
    }
    for (m, f) in methods.iter().zip(&checks.frames) {
        let info = world.method_mut(*m);
        info.frame_size = *f;
        info.checked = true;
    }
    let consts = own.consts.get(&file).cloned().unwrap_or_default();
    if consts.len() != checks.const_types.len() {
        return None;
    }
    for (c, t) in consts.iter().zip(std::mem::take(&mut checks.const_types)) {
        let mut t = t;
        t.remap(&map);
        world.consts[*c as usize].ty = t;
    }
    let mut o = std::mem::take(&mut checks.output);
    o.remap(&map);
    crate::unit::merge_output(out, o);
    if out.unit_frame_sizes.len() <= file as usize {
        out.unit_frame_sizes.resize(file as usize + 1, 0);
    }
    out.unit_frame_sizes[file as usize] = checks.frame_size;
    for (c, i, x, s, f) in std::mem::take(&mut checks.self_news) {
        self_news.push((
            map.classes.get(c),
            i.map(|i| map.methods.get(i)),
            map.methods.get(x),
            s,
            map.files.get(f),
        ));
    }
    Some(checks.warnings)
}

fn checksum(bytes: &[u8]) -> u64 {
    let mut h = rustc_hash::FxHasher::default();
    bytes.hash(&mut h);
    h.finish()
}

/// Where the checks with this key are kept.
fn path(key: u64) -> Option<PathBuf> {
    Some(dir()?.join("checks").join(format!("{key:016x}.bin")))
}

/// The key of a file's checks: the build, the file's syntax, every
/// file's interface in this program, and whether #1899's unsupported form
/// is accepted (`bounded_include_allowed`), so that checks made with it
/// on are never read back with it off.
pub fn key(program: &quarz_syntax::ast::Program, interfaces: u64) -> Option<u64> {
    let build = build()?;
    Some(hash(&(
        build,
        program,
        interfaces,
        crate::bounded_include_allowed(),
    )))
}

/// How many files' checks `load` found (hits) and did not (misses) in
/// this process, with the cache on: `quarz build`'s timings say whether
/// the cache answered (#785).
static HITS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static MISSES: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// `load`'s hits and misses so far (`HITS`, `MISSES`).
pub fn stats() -> (u64, u64) {
    use std::sync::atomic::Ordering::Relaxed;
    (HITS.load(Relaxed), MISSES.load(Relaxed))
}

/// Read the checks kept under `key`. (Its syntax, in the key, holds the
/// file's node ids and spans: checks read back are for the same range.)
pub fn load(key: u64) -> Option<Checks> {
    use std::sync::atomic::Ordering::Relaxed;
    let p = path(key)?;
    let found = load_from(&p);
    if found.is_some() { &HITS } else { &MISSES }.fetch_add(1, Relaxed);
    found
}

/// `load` from the cache file `p`.
fn load_from(p: &std::path::Path) -> Option<Checks> {
    let bytes = std::fs::read(p).ok()?;
    let (sum, body): (u64, Vec<u8>) =
        bincode::serde::decode_from_slice(&bytes, bincode::config::standard())
            .ok()?
            .0;
    // (A damaged file is a miss.)
    if checksum(&body) != sum {
        return None;
    }
    let checks = bincode::serde::decode_from_slice(&body, bincode::config::standard())
        .ok()
        .map(|(c, _)| c)?;
    // (Its time says when it was last used: `sweep`.)
    if let Ok(f) = std::fs::File::options().append(true).open(p) {
        let _ = f.set_modified(std::time::SystemTime::now());
    }
    Some(checks)
}

/// Entries unused for this long are removed.
const UNUSED: std::time::Duration = std::time::Duration::from_secs(30 * 24 * 60 * 60);

/// Remove the entries unused for `UNUSED` (and files left half written),
/// at most once a day: the time of the file `swept` says when it last ran.
fn sweep(dir: &std::path::Path) {
    let now = std::time::SystemTime::now();
    let age = |m: &std::fs::Metadata| {
        m.modified()
            .ok()
            .and_then(|t| now.duration_since(t).ok())
            .unwrap_or_default()
    };
    let mark = dir.join("swept");
    match std::fs::metadata(&mark) {
        Ok(m) if age(&m) < std::time::Duration::from_secs(24 * 60 * 60) => return,
        Ok(_) => {}
        // (A new directory: nothing to remove yet.)
        Err(_) => {
            let _ = std::fs::write(&mark, "");
            return;
        }
    }
    let _ = std::fs::write(&mark, "");
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for e in entries.flatten() {
        let p = e.path();
        let ours = p
            .extension()
            .is_some_and(|x| x == "bin" || x.to_str().is_some_and(|x| x.starts_with("tmp")));
        if ours && e.metadata().is_ok_and(|m| age(&m) > UNUSED) {
            let _ = std::fs::remove_file(p);
        }
    }
}

/// Keep `checks` under `key`.
pub fn store(key: u64, checks: &Checks) {
    let Some(p) = path(key) else { return };
    let Ok(body) = bincode::serde::encode_to_vec(checks, bincode::config::standard()) else {
        return;
    };
    let Ok(bytes) =
        bincode::serde::encode_to_vec((checksum(&body), body), bincode::config::standard())
    else {
        return;
    };
    if let Some(d) = p.parent() {
        let _ = std::fs::create_dir_all(d);
        sweep(d);
    }
    write_aside(&p, &bytes);
}

/// Write `bytes` to `p` aside and rename it there, so that a reader never
/// sees half of it; false (and nothing left aside) when either fails.
fn write_aside(p: &std::path::Path, bytes: &[u8]) -> bool {
    let tmp = aside(p);
    if std::fs::write(&tmp, bytes).is_err() || std::fs::rename(&tmp, p).is_err() {
        let _ = std::fs::remove_file(&tmp);
        return false;
    }
    true
}

/// The file `p` is written to before it is renamed to `p`: a name of its
/// own for each write, so that two writers (two processes, or two threads
/// of one) never write the same file (#1805). Its extension starts with
/// `tmp`, as `sweep` expects. (`quarz_aot::objcache` has the same helper.)
fn aside(p: &std::path::Path) -> PathBuf {
    static N: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    p.with_extension(format!("tmp{}-{n}", std::process::id()))
}

// ----- standard-library sets made at first use (#1097) -----------------------

/// An entry's first word, and its layout's version: a file of another
/// kind, or one a hand copied from another layout, is a miss.
const SET_MAGIC: u32 = 0x5153_4554; // "QSET"
const SET_VERSION: u32 = 1;

/// Where this build keeps the sets: `sets/<build id>/`, so that a store
/// finds the entries its own build made for another executable without
/// reading them.
fn sets_dir() -> Option<PathBuf> {
    Some(dir()?.join("sets").join(build()?))
}

/// The file name of the set `set` (its modules, comma-separated) made by
/// the executable `stamp`: the set's hash, then the stamp's.
fn set_file(set: &str, stamp: &str) -> String {
    format!("{:016x}-{:016x}.bin", hash(&("std-set", set)), hash(&stamp))
}

/// The header an entry starts with: the build, the set and the
/// executable it was made by, the body's checksum.
#[derive(serde::Serialize, serde::Deserialize)]
struct SetHeader {
    magic: u32,
    version: u32,
    build: String,
    set: String,
    stamp: String,
    checksum: u64,
}

/// The body kept for the set `set` by this build and executable
/// (`stamp`), or `None`: no entry, or one that is not this build's, set's
/// and executable's, or damaged (a truncated or changed body fails its
/// checksum). The checksum guards against accidents, not tampering: the
/// cache directory is trusted as the sources are (docs/05 §2). (An entry
/// another process removes meanwhile is read whole or not at all: the
/// file is read at once.)
pub fn load_set(set: &str, stamp: &str) -> Option<Vec<u8>> {
    let p = sets_dir()?.join(set_file(set, stamp));
    let bytes = std::fs::read(&p).ok()?;
    let ((header, body), _): ((SetHeader, Vec<u8>), usize) =
        bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).ok()?;
    let ours = header.magic == SET_MAGIC
        && header.version == SET_VERSION
        && Some(header.build.as_str()) == build()
        && header.set == set
        && header.stamp == stamp
        && checksum(&body) == header.checksum;
    if !ours {
        return None;
    }
    // (Its time says when it was last used: `sweep`.)
    if let Ok(f) = std::fs::File::options().append(true).open(&p) {
        let _ = f.set_modified(std::time::SystemTime::now());
    }
    Some(body)
}

/// Remove another build's directory of sets that the sweep has emptied
/// (#1166): one left with only its `swept` mark. Another process of that
/// build storing into it meanwhile may find it gone: its store fails, and
/// it uses the set it made without keeping it.
fn remove_if_swept_empty(dir: &std::path::Path) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let names: Vec<std::ffi::OsString> = entries.flatten().map(|e| e.file_name()).collect();
    if names.len() == 1 && names[0] == "swept" {
        let _ = std::fs::remove_file(dir.join("swept"));
        let _ = std::fs::remove_dir(dir);
    }
}

/// Keep `body` as the state of the set `set` made by this build and the
/// executable `stamp`: written aside and renamed into place, so that a
/// reader sees the old entry, the new one or none. Two processes making
/// the set at once both write; the last rename wins, and both bodies are
/// the same (making a set is a function of the build and the sources).
/// Then the entries this build made for the set under another stamp (an
/// executable linked again since) are removed: no process of this
/// executable reads them, and a process of the other still reading one
/// has it whole or makes the set. Every build's directory is swept
/// (`sweep`: entries unused for 30 days), another installed version's
/// too. Whether it was kept: not when the cache is off or its directory
/// cannot be written.
pub fn store_set(set: &str, stamp: &str, body: &[u8]) -> bool {
    let Some(dir) = sets_dir() else {
        return false;
    };
    let header = SetHeader {
        magic: SET_MAGIC,
        version: SET_VERSION,
        build: build().unwrap_or_default().to_string(),
        set: set.to_string(),
        stamp: stamp.to_string(),
        checksum: checksum(body),
    };
    let Ok(bytes) = bincode::serde::encode_to_vec((header, body), bincode::config::standard())
    else {
        return false;
    };
    if std::fs::create_dir_all(&dir).is_err() {
        return false;
    }
    if let Some(sets) = dir.parent() {
        if let Ok(builds) = std::fs::read_dir(sets) {
            for b in builds.flatten() {
                let path = b.path();
                if path.is_dir() {
                    sweep(&path);
                    if path != dir {
                        remove_if_swept_empty(&path);
                    }
                }
            }
        }
    }
    let name = set_file(set, stamp);
    let p = dir.join(&name);
    if !write_aside(&p, &bytes) {
        return false;
    }
    // The set's entries under other stamps.
    let prefix = &name[..name.find('-').unwrap_or(0) + 1];
    if let Ok(entries) = std::fs::read_dir(&dir) {
        for e in entries.flatten() {
            let n = e.file_name();
            let n = n.to_string_lossy();
            if n.starts_with(prefix) && n.ends_with(".bin") && *n != name {
                let _ = std::fs::remove_file(e.path());
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use quarz_syntax::{Diagnostic, Span};

    /// A diagnostic, with notes and without, reads back as written, and so
    /// does what the cache encodes after it (#1354: bincode is not
    /// self-describing, so every field is written).
    #[test]
    fn a_diagnostic_reads_back_as_written() {
        let config = bincode::config::standard();
        let plain = Diagnostic::warning("unreachable code", Span::new(3, 8));
        let noted = Diagnostic::error("`D` is already defined", Span::new(0, 7)).with_note(
            "the first definition is here",
            2,
            Span::new(6, 13),
        );
        for d in [plain, noted] {
            let bytes = bincode::serde::encode_to_vec((&d, 7u32), config).unwrap();
            let ((back, after), _): ((Diagnostic, u32), usize) =
                bincode::serde::decode_from_slice(&bytes, config).unwrap();
            assert_eq!(back, d);
            assert_eq!(after, 7);
        }
    }

    /// Each write aside has a name of its own, from one thread or two
    /// (#1805: both were `<entry>.tmp{pid}`), which `sweep` still takes
    /// for a file left aside.
    #[test]
    fn each_write_aside_has_a_name_of_its_own() {
        let p = std::path::PathBuf::from("/nonexistent/0123456789abcdef.bin");
        let q = p.clone();
        let other = std::thread::spawn(move || super::aside(&q)).join().unwrap();
        let names = [super::aside(&p), super::aside(&p), other];
        for (i, a) in names.iter().enumerate() {
            assert!(
                a.extension().unwrap().to_string_lossy().starts_with("tmp"),
                "{a:?}"
            );
            for b in &names[i + 1..] {
                assert_ne!(a, b);
            }
        }
    }

    /// Two threads writing one entry, while another reads it: a read
    /// gives one of the two whole, and no file is left aside (#1805: the
    /// file aside was named after the process alone, so two threads of
    /// one wrote the same).
    #[test]
    fn two_writers_of_one_entry_tear_nothing() {
        let d = std::env::temp_dir().join(format!("quarz-cache-writers-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        let p = d.join("entry.bin");
        let bodies = [vec![b'A'; 200_000], vec![b'B'; 300_000]];
        let done = std::sync::atomic::AtomicBool::new(false);
        // (All three start together, so the reader reads while they write.)
        let start = std::sync::Barrier::new(3);
        std::thread::scope(|s| {
            let reader = s.spawn(|| {
                start.wait();
                while !done.load(std::sync::atomic::Ordering::Relaxed) {
                    if let Ok(b) = std::fs::read(&p) {
                        assert!(bodies.contains(&b), "a torn entry of {} bytes", b.len());
                    }
                }
            });
            let writers: Vec<_> = bodies
                .iter()
                .map(|b| {
                    let (p, start) = (&p, &start);
                    s.spawn(move || {
                        start.wait();
                        for _ in 0..100 {
                            assert!(super::write_aside(p, b));
                        }
                    })
                })
                .collect();
            // (The reader stops whatever the writers did: a writer's panic
            // is reported after it, not left to spin.)
            let written: Vec<_> = writers.into_iter().map(|w| w.join()).collect();
            done.store(true, std::sync::atomic::Ordering::Relaxed);
            let read = reader.join();
            for r in written.into_iter().chain([read]) {
                if let Err(e) = r {
                    std::panic::resume_unwind(e);
                }
            }
        });
        let names: Vec<_> = std::fs::read_dir(&d)
            .unwrap()
            .flatten()
            .map(|e| e.file_name())
            .collect();
        assert_eq!(names, ["entry.bin"]);
        let _ = std::fs::remove_dir_all(&d);
    }
}
