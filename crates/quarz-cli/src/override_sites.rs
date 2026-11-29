//! A migration aid for #552 (`override` becomes required on a method that
//! replaces a method with a body): with `QUARZ_LIST_OVERRIDES=<file>`,
//! every command that checks a program appends to `<file>` one line per
//! method that replaces a body without saying `override`, for
//! `tools/add-override.py` to insert the word. Not a language feature: it
//! goes when the word is required, the error then listing the sites.

use quarz_syntax::SourceFile;
use quarz_types::World;
use std::io::Write;

/// A doc example checked as a unit of its own (`quarz test`): its file
/// id, the file its comment is in, and each of its lines' line there
/// (0 for a line the unit adds), the first one's for those.
pub struct Example {
    pub file_id: u32,
    pub file: String,
    pub lines: Vec<usize>,
    pub first: usize,
}

/// Append the sites to the file `QUARZ_LIST_OVERRIDES` names, if it is
/// set. One tab-separated line each: the source's name, the line and
/// column of its `def` (of the block given to `def_method` for a method
/// it generates), `def` or `def_method`, the method, and the
/// methods with a body it replaces (`World::replaced_bodies`).
///
/// `sources[i]` is the file of id `i`, as both callers build it: the
/// prelude (0), the checked files in order, then (`quarz test`) the doc
/// examples and the runner, whose ids follow (`first_extra`). A method
/// of a file past the end is skipped.
pub fn list(world: &World, sources: &[SourceFile], examples: &[Example]) {
    let Some(out) = std::env::var_os("QUARZ_LIST_OVERRIDES") else {
        return;
    };
    let mut lines = Vec::new();
    for m in &world.methods {
        // (An accessor that replaces a body is an error, not a site.)
        if m.is_override
            || m.synth != quarz_types::Synth::None
            || world.class(m.owner).kind == quarz_types::ClassKind::Main
        {
            continue;
        }
        let replaced = world.replaced_bodies(m.id);
        if replaced.is_empty() {
            continue;
        }
        // A generated method at its `def_method` call (where its block is
        // written, in the library), else at its `static` statement.
        let (file, at, kind) = match &m.generated {
            Some(g) => match g.written_at {
                Some((_, file, at)) => (file, at, "def_method"),
                None => (g.by.0, g.by.1.start, "def_method"),
            },
            None => (m.file, m.span.start, "def"),
        };
        let Some(source) = sources.get(file as usize) else {
            continue;
        };
        let lc = source.line_col(at);
        // A doc example's site: the line of the comment it is on, the
        // `def` found there by the script (`doc_def`, no column).
        if let Some(ex) = examples.iter().find(|e| e.file_id == file) {
            let line = ex
                .lines
                .get(lc.line - 1)
                .copied()
                .filter(|&l| l != 0)
                .unwrap_or(ex.first);
            let replaced: Vec<String> = replaced
                .iter()
                .map(|&id| {
                    let mi = world.method(id);
                    let side = if mi.singleton { "." } else { "#" };
                    format!("{}{side}{}", world.class(mi.owner).name, mi.name)
                })
                .collect();
            let mi = world.method(m.id);
            let side = if mi.singleton { "." } else { "#" };
            lines.push(format!(
                "{}\t{line}\t0\tdoc_def\t{}{side}{}\t{}\n",
                ex.file,
                world.class(mi.owner).name,
                mi.name,
                replaced.join(",")
            ));
            continue;
        }
        let named = |id| {
            let mi = world.method(id);
            let side = if mi.singleton { "." } else { "#" };
            format!("{}{side}{}", world.class(mi.owner).name, mi.name)
        };
        let replaced: Vec<String> = replaced.into_iter().map(named).collect();
        lines.push(format!(
            "{}\t{}\t{}\t{kind}\t{}\t{}\n",
            source.name,
            lc.line,
            lc.col,
            named(m.id),
            replaced.join(",")
        ));
    }
    if lines.is_empty() {
        return;
    }
    let written = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(&out)
        .and_then(|mut f| f.write_all(lines.concat().as_bytes()));
    if let Err(e) = written {
        eprintln!("quarz: QUARZ_LIST_OVERRIDES: {e}");
    }
}
