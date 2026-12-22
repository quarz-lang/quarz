//! The interactive session: parsing, checking, lowering and running one
//! input at a time while declarations, variables and tasks persist.

use std::io::Write;
use std::path::Path;
use std::rc::Rc;

use quarz_ir::Unit;
use quarz_lower::{Lowerer, UnitInput};
use quarz_syntax::ast::ExprKind;
use quarz_syntax::{parse_repl, Diagnostic, Note, SourceFile, Span};
use quarz_types::{CheckedUnit, FileDiagnostic, Session, PRELUDE_SOURCE};

use crate::static_run::Runner;
use quarz_vm::value::Frame;
use quarz_vm::{Interp, SharedState};

pub struct Repl {
    session: Session,
    lowerer: Lowerer,
    state: SharedState,
    prelude_file: SourceFile,
    buffer: String,
    /// Every unit lowered so far (required files first, the REPL unit
    /// last), re-registered with each interpreter.
    units: Vec<Unit>,
    /// Source files by index: the prelude, the current input, required
    /// files.
    files: Vec<SourceFile>,
    /// The interpreter of the last input, which `finish` ends the session
    /// with.
    last: Option<Rc<Interp>>,
    /// The sources of the files a failed input loaded, gone from the
    /// session with it, for its diagnostics.
    failed_sources: Vec<(u32, SourceFile)>,
    /// The text of every input parsed so far, each with its base: all are
    /// file 1 (`<repl>`), told apart by their spans' offsets, so a
    /// diagnostic or note about an earlier input's declaration is shown
    /// with that input's text (#1905).
    inputs: Vec<SourceFile>,
}

/// What happened to one line of input.
pub enum Outcome {
    /// The input is not complete yet; more lines are needed.
    Incomplete,
    /// Rendered diagnostics; the input was discarded.
    Errors(Vec<String>),
    /// The input ran; the rendered value of its last statement, if any.
    Value(Option<String>),
    /// `exit` was called.
    Exit(i32),
}

/// Whether the parse errors mean the input is not finished yet.
fn incomplete(diagnostics: &[Diagnostic]) -> bool {
    diagnostics
        .iter()
        .filter(|d| d.is_error())
        .all(|d| d.message.contains("end of file") || d.message.contains("unterminated"))
}

/// How an input stands (see `unfinished`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unfinished {
    /// Complete (or wrong in a way more lines would not fix).
    No,
    /// An open block or bracket: more code follows.
    Code,
    /// An open string: what follows is part of it.
    String,
}

/// Whether `text` (read with the REPL's local variables `locals`, which
/// decide how some lines parse) still lacks its end, and what is open.
/// The line editor then keeps reading lines into it, so that a whole
/// definition is one entry to edit and recall.
pub fn unfinished(text: &str, locals: &[String]) -> Unfinished {
    if text.trim().is_empty() {
        return Unfinished::No;
    }
    let parsed = parse_repl(text, 0, 0, locals);
    if !parsed.diagnostics.iter().any(|d| d.is_error()) || !incomplete(&parsed.diagnostics) {
        return Unfinished::No;
    }
    let open_string = parsed
        .diagnostics
        .iter()
        .any(|d| d.is_error() && d.message.contains("unterminated"));
    if open_string {
        Unfinished::String
    } else {
        Unfinished::Code
    }
}

/// Whether `text` still lacks its end (see `unfinished`).
pub fn needs_more(text: &str, locals: &[String]) -> bool {
    unfinished(text, locals) != Unfinished::No
}

impl Repl {
    pub fn new(out: Box<dyn Write + Send>) -> Result<Repl, Vec<String>> {
        let prelude_file = SourceFile::new("<prelude>", PRELUDE_SOURCE);
        let prelude = quarz_types::parse_prelude();
        let session = Session::new(&prelude.program).map_err(|diags| {
            diags
                .iter()
                .map(|(_, d)| d.render(&prelude_file))
                .collect::<Vec<_>>()
        })?;
        let mut state = SharedState::new(out);
        state.register_output();
        state.repl_frame = Some(Frame::new(16, None));
        let files = vec![prelude_file.clone(), SourceFile::new("<repl>", "")];
        Ok(Repl {
            session,
            lowerer: Lowerer::new(),
            state,
            prelude_file,
            buffer: String::new(),
            units: Vec::new(),
            files,
            last: None,
            failed_sources: Vec::new(),
            inputs: Vec::new(),
        })
    }

    /// End the session with `code` (Ctrl-D: 0, or an `exit`'s): the
    /// `at_exit` blocks registered run, as at the end of a program. The
    /// exit code.
    pub fn finish(&mut self, code: i32) -> i32 {
        match self.last.take() {
            Some(interp) => interp.finish(code),
            None => code,
        }
    }

    /// Whether a multi-line input is being accumulated.
    pub fn continuing(&self) -> bool {
        !self.buffer.is_empty()
    }

    /// The local variables of the session so far (see `needs_more`).
    pub fn locals(&self) -> Vec<String> {
        self.session.locals()
    }

    /// What completion offers, as of now (see `complete`).
    pub fn completions(&self) -> crate::complete::Completions {
        crate::complete::Completions::new(
            self.session.world(),
            self.session.main_class(),
            &self.session.local_types(),
        )
    }

    /// Drop the lines of an incomplete input.
    pub fn discard(&mut self) {
        self.buffer.clear();
    }

    /// Feed one line (with or without its newline).
    pub fn feed_line(&mut self, line: &str) -> Outcome {
        self.buffer.push_str(line);
        if !line.ends_with('\n') {
            self.buffer.push('\n');
        }
        if self.buffer.trim().is_empty() {
            self.buffer.clear();
            return Outcome::Value(None);
        }
        let base = self.session.next_base();
        let file = SourceFile::with_base("<repl>", self.buffer.clone(), base);
        self.files[1] = file.clone();
        let parsed = parse_repl(&file.text, base, base, &self.session.locals());
        if parsed.diagnostics.iter().any(|d| d.is_error()) {
            if incomplete(&parsed.diagnostics) {
                return Outcome::Incomplete;
            }
            self.buffer.clear();
            return Outcome::Errors(parsed.diagnostics.iter().map(|d| d.render(&file)).collect());
        }
        self.buffer.clear();
        self.inputs.push(file.clone());
        // The input keeps its base: what it requires is parsed after it.
        self.session.reserve_input();
        // The input's own declarations (its requires' too) from here on,
        // for the safety net's errors (`net_in`).
        let first = (
            self.session.world().classes.len(),
            self.session.world().extensions.len(),
        );
        // The standard library modules the input names without requiring
        // them, then what it requires, running each library's top level
        // the first time it is loaded.
        let implicit = quarz_types::load::implicit_std(std::iter::once(file.text.as_str()), &|m| {
            self.session.std_loaded(m)
        });
        for module in implicit {
            let loaded = self.guarded(
                |session, runner| -> Result<Vec<CheckedUnit>, Vec<FileDiagnostic>> {
                    let units = session.require(
                        module,
                        false,
                        Path::new("."),
                        1,
                        quarz_syntax::Span::empty(0),
                        Some(&mut *runner),
                    )?;
                    compile_time_only_in(session, runner, &units)?;
                    net_in(session, first)?;
                    Ok(units)
                },
            );
            match loaded {
                Ok(units) => {
                    // What its runs lowered before its `static(...)` values
                    // were known, lowered again with them (docs/14 §8).
                    self.lowerer.relower_static_fallbacks();
                    for unit in units {
                        if let Some(outcome) = self.run_unit(unit) {
                            return outcome;
                        }
                    }
                }
                Err(diags) => return Outcome::Errors(self.render(&diags, &file)),
            }
        }
        for expr in &parsed.program.body {
            if let ExprKind::Require { path, relative } = &expr.kind {
                let loaded = self.guarded(
                    |session, runner| -> Result<Vec<CheckedUnit>, Vec<FileDiagnostic>> {
                        let units = session.require(
                            path,
                            *relative,
                            Path::new("."),
                            1,
                            expr.span,
                            Some(&mut *runner),
                        )?;
                        compile_time_only_in(session, runner, &units)?;
                        net_in(session, first)?;
                        Ok(units)
                    },
                );
                match loaded {
                    Ok(units) => {
                        // What its runs lowered before its `static(...)` values
                        // were known, lowered again with them (docs/14 §8).
                        self.lowerer.relower_static_fallbacks();
                        for unit in units {
                            if let Some(outcome) = self.run_unit(unit) {
                                return outcome;
                            }
                        }
                    }
                    Err(diags) => return Outcome::Errors(self.render(&diags, &file)),
                }
            }
        }
        // The input's class bodies' `static` statements run in the
        // session (docs/14 §2); a call of a compile-time-only `static def`
        // in it (or in what it required) is an error, as in a program.
        // (Its variables are dropped if it raises, #1599.)
        let slots_before = self.session.repl_slots();
        let fed = self.guarded(|session, runner| {
            let body = session.feed(&parsed.program, base, Some(&mut *runner))?;
            let files = runner.files().to_vec();
            let errors = crate::static_run::compile_time_only_calls_in(
                session.world(),
                session.output(),
                &files,
                runner,
                &|f, span| f == 1 && span.start >= base,
            );
            if !errors.is_empty() {
                return Err(errors);
            }
            net_in(session, first)?;
            Ok(body)
        });
        let body = match fed {
            Ok(body) => body,
            Err(diags) => return Outcome::Errors(self.render(&diags, &file)),
        };
        self.lowerer.relower_static_fallbacks();
        // Declarations, `require`s and `using`s have no value to show.
        if body
            .iter()
            .all(|e| matches!(e.kind, ExprKind::Require { .. } | ExprKind::Using(_)))
        {
            return Outcome::Value(None);
        }
        let input = UnitInput {
            file: 1,
            name: "<repl>".to_string(),
            main_class: self.session.main_class(),
            body: &body,
            repl: true,
        };
        let (interp, fid) = self.load(input);
        let outcome = match interp.run_repl_shown(1, fid) {
            Ok(Some(shown)) => Outcome::Value(Some(shown)),
            // It raised (reported): it declares nothing (docs/05 §7, #1599).
            Ok(None) => {
                self.session.input_raised(slots_before);
                Outcome::Value(None)
            }
            Err(code) => Outcome::Exit(code),
        };
        self.state = interp.shared_state();
        self.last = Some(interp);
        outcome
    }

    /// `with_runner`, and if `f` fails, the session as it was before it
    /// (docs/05 §7: a failed input is discarded): the checker's state, and
    /// what the lowering and the interpreter keep by the ids of the
    /// classes, methods and constants it declared, which the next input
    /// reuses.
    fn guarded<T>(
        &mut self,
        f: impl FnOnce(&mut Session, &mut Runner) -> Result<T, Vec<FileDiagnostic>>,
    ) -> Result<T, Vec<FileDiagnostic>> {
        let checkpoint = self.session.checkpoint();
        let (classes, methods, consts) =
            (checkpoint.classes, checkpoint.methods, checkpoint.consts);
        let funcs = self.lowerer.next_func_id();
        let result = self.with_runner(f);
        if let Err(diags) = &result {
            // (Its notes' files too: an earlier pass's class rechecked
            // may be in a file this input required, rolled back with it.)
            let mut files: Vec<u32> = Vec::new();
            for (i, d) in diags {
                for f in std::iter::once(*i).chain(d.notes.iter().map(|n| n.file)) {
                    if !files.contains(&f) {
                        files.push(f);
                    }
                }
            }
            self.failed_sources = (files.into_iter())
                .filter_map(|i| Some((i, self.session.source(i)?.clone())))
                .collect();
            self.session.rollback(checkpoint);
            self.lowerer.forget(methods, consts, classes, funcs);
            self.state.forget(consts, classes);
            quarz_vm::deinit::forget_classes_from(classes);
        }
        result
    }

    /// `f` with a compile-time runner (docs/14 §2) that continues the
    /// session's lowerer and runs on its state, so that what a `static`
    /// statement lowers and generates is the session's.
    fn with_runner<R>(&mut self, f: impl FnOnce(&mut Session, &mut Runner) -> R) -> R {
        let lowerer = std::mem::take(&mut self.lowerer);
        let consts = self.session.world().consts.len();
        let mut runner =
            Runner::continuing(lowerer, self.state.clone(), self.files.clone(), consts);
        let result = f(&mut self.session, &mut runner);
        let (lowerer, state) = runner.into_parts();
        self.lowerer = lowerer;
        if let Some(state) = state {
            self.state = state;
        }
        result
    }

    /// Lower a unit body (with everything else new in the world) and
    /// create an interpreter over the shared state that has it loaded.
    fn load(&mut self, input: UnitInput) -> (Rc<Interp>, quarz_ir::FuncId) {
        let mut delta = self.lowerer.lower(
            self.session.world(),
            self.session.output(),
            &[input],
            self.files.clone(),
        );
        // Every function so far, for a compile-time run to continue from
        // (`Runner::continuing`) and generated methods to copy blocks of.
        self.lowerer.done.extend(delta.functions.iter().cloned());
        // The REPL runs no QIR pass on the whole program (`inline` copies
        // callees and `regshare`, `handler_clear` read the observable
        // classes, which a later input changes): what lowering must leave.
        quarz_lower::verify::check_from(
            &delta.functions,
            delta.base,
            &delta.world,
            quarz_lower::verify::Stage::Lowered,
        );
        // (The one step an input's functions get, each on its own: where
        // values move, so that a value is released where its variable is,
        // #1995. `lowerer.done` keeps them as lowered.)
        quarz_lower::mark_moves(&mut delta.functions, &delta.world);
        let unit = delta.units.into_iter().next().expect("one unit lowered");
        let fid = unit.body;
        // The REPL unit (file 1) is replaced each time; required files
        // stay.
        self.units.retain(|u| u.file != unit.file);
        self.units.push(unit);
        let interp = Interp::with_state(
            delta.world,
            delta.base,
            delta.functions,
            self.units.clone(),
            Vec::new(),
            self.state.clone(),
        );
        (interp, fid)
    }

    /// Run the top level of a unit loaded by `require`.
    fn run_unit(&mut self, unit: CheckedUnit) -> Option<Outcome> {
        if self.files.len() <= unit.file as usize {
            self.files
                .resize(unit.file as usize + 1, SourceFile::new("", ""));
        }
        self.files[unit.file as usize] = self
            .session
            .source(unit.file)
            .cloned()
            .unwrap_or_else(|| SourceFile::new(unit.name.clone(), ""));
        let input = UnitInput {
            file: unit.file,
            name: unit.name.clone(),
            main_class: unit.main_class,
            body: &unit.body,
            repl: false,
        };
        let (interp, fid) = self.load(input);
        let result = interp.run_repl(unit.file, fid);
        self.state = interp.shared_state();
        self.last = Some(interp);
        match result {
            Err(code) => Some(Outcome::Exit(code)),
            Ok(_) => None,
        }
    }

    fn render(&self, diags: &[FileDiagnostic], input: &SourceFile) -> Vec<String> {
        // (A note's place in file 1 outside this input is in an earlier
        // one: its own text, as `EARLIER - k` for `inputs[k]`, #1905.)
        const EARLIER: u32 = u32::MAX;
        let within = |f: &SourceFile, span: Span| {
            span.start >= f.base && span.start <= f.base + f.text.len() as u32
        };
        let place = |index: u32, span: Span| -> u32 {
            if index != 1 || within(input, span) {
                return index;
            }
            match self.inputs.iter().rposition(|f| within(f, span)) {
                Some(k) => EARLIER - k as u32,
                None => index,
            }
        };
        let file_at = |index: u32| match index {
            0 => Some(&self.prelude_file),
            1 => Some(input),
            other if other > EARLIER - self.inputs.len() as u32 => {
                self.inputs.get((EARLIER - other) as usize)
            }
            other => self.session.source(other).or_else(|| {
                self.failed_sources
                    .iter()
                    .find(|(i, _)| *i == other)
                    .map(|(_, f)| f)
            }),
        };
        diags
            .iter()
            .map(|(index, d)| {
                let mut d = d.clone();
                for n in &mut d.notes {
                    n.file = place(n.file, n.span);
                }
                // (The diagnostic itself stays on the input it refuses: one
                // about an earlier input's declaration is shown at this
                // input's start, #552's test. Its own place, in an earlier
                // input, is a note there, with that input's text: the
                // `include` an extension of a class declared elsewhere is
                // judged at, #1914.)
                let at = place(*index, d.span);
                if at != *index {
                    d.notes.insert(
                        0,
                        Note {
                            message: "here, in an earlier input".to_string(),
                            file: at,
                            span: d.span,
                        },
                    );
                }
                d.render_with(file_at(*index).unwrap_or(input), &file_at)
            })
            .collect()
    }
}

/// The calls of compile-time-only `static def`s in files just required
/// (docs/14 §1), reported before their top levels run, as a program's
/// are before it runs.
/// The safety net over the session's rows after an input's check
/// (`quarz_lower::net_errors`): a refused row refuses the input, reported
/// at its own declarations (those from `first`, its classes and
/// extensions) where they make the row. The rows of earlier inputs passed
/// when they were fed, so a refused row is this input's doing.
fn net_in(session: &Session, first: (usize, usize)) -> Result<(), Vec<FileDiagnostic>> {
    use quarz_types::witness_net::Decl;
    let own = |d: Decl| match d {
        Decl::Class(c) => c as usize >= first.0,
        Decl::Extension(e) => e as usize >= first.1,
    };
    let errors = quarz_lower::net_errors(session.world(), session.output(), &own);
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

fn compile_time_only_in(
    session: &Session,
    runner: &mut Runner,
    units: &[CheckedUnit],
) -> Result<(), Vec<FileDiagnostic>> {
    if units.is_empty() {
        return Ok(());
    }
    let files = runner.files().to_vec();
    let errors = crate::static_run::compile_time_only_calls_in(
        session.world(),
        session.output(),
        &files,
        runner,
        &|f, _| units.iter().any(|u| u.file == f),
    );
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}
