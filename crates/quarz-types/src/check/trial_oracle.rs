//! The trials' oracle (`QUARZ_VERIFY_TRIALS`, off by default): a digest
//! of what a check may write, taken where a trial starts and compared
//! after its undo. "The check never ran" is then a fact about every
//! field compared, not about the ones an undo was written for (#2005,
//! #2017, #2055).
//!
//! The digest: one number per field of the checker, and per field of its
//! `Output`, `Env` and inference table, with the cells of the `World` a
//! check writes for the checks around it. A map or a set counts whatever
//! its order; a sequence counts in order. Two states with one digest are
//! taken as equal (a collision of 64-bit hashes).
//!
//! Not compared: a trial in which a lazily checked body was checked for
//! the first time (its records are kept on purpose in every table,
//! #1430, and the trial's leftovers cannot be told from them; where one
//! start serves several comparisons, the candidates of one call or its
//! passes, the later ones are not compared either); what such
//! a body leaves in the `World` (a
//! constant's type, a method marked checked: kept whatever asked for
//! them), `World::dispatch_asked` (a log for the lowering's oracle), and
//! the trials that have no hook yet: a `coerce` or `symbol_callable`
//! between a bare `infer.save` and `restore`, the inherited
//! constructors' check, and the last candidate of a call that none fits
//! (#1999, step 2, gives them the one mechanism the hooks then sit in).

use std::fmt::Debug;
use std::hash::{Hash, Hasher};

use rustc_hash::FxHasher;

use super::*;

/// The fields' numbers, by name.
pub(super) type Digest = Vec<(String, u64)>;

fn ordered<T: Debug>(v: &T) -> u64 {
    let mut h = FxHasher::default();
    format!("{v:?}").hash(&mut h);
    h.finish()
}

fn unordered<I: Iterator>(it: I) -> u64
where
    I::Item: Debug,
{
    let mut sum = 0u64;
    let mut n = 0u64;
    for e in it {
        sum = sum.wrapping_add(ordered(&e) | 1);
        n += 1;
    }
    sum ^ n.rotate_left(32)
}

impl Checker {
    pub(super) fn oracle_digest(&self) -> Digest {
        // (Every field named: a new one does not compile until it is
        // placed here.)
        let Checker {
            local_usings,
            forward_vars,
            op_values,
            kept_elements,
            logical_seen,
            reused_files,
            self_class_receivers,
            field_get_self,
            quoted_seen,
            static_expr_call,
            block_callee,
            quoted_conflicts,
            safe_nav_never,
            static_done,
            repl_unit,
            recording_span,
            symbol_on_class_object,
            symbol_untestable,
            world,
            diagnostics,
            ambiguous,
            table_journal,
            kept_ambiguous,
            lazy_literals,
            lazy_literals_order,
            lazy_symbols,
            symbol_spans,
            interp_members,
            not_members,
            table_members,
            bang_meanings,
            body_diagnostics,
            rescued,
            init_block_errors,
            out,
            infer,
            env,
            touched,
            lifted_seen,
            type_args_trials,
            frame_vars,
            breaking_blocks,
            temp_stmts,
            elem_reads,
            not_plain_reads,
            repl_env,
            in_progress,
            consts_with_errors,
            defaults_with_errors,
            in_outer_self,
            outer_level,
            super_selves,
            outer_recheck,
            self_uses,
            union_block_calls,
            defaults_checked,
            default_uses,
            init_checked,
            int_literals,
            coerce_depth,
            coerce_open,
            checking_bound,
            bare_refused_call,
            last_winner,
            extension_ambiguities,
            own_pair_refusals,
            self_news,
            generated_news,
            repl_ctor_marks,
            static_ctor_marks,
            static_ctor_inits,
            refused_ctors,
            runtime_tests,
            repl_test_marks,
            range_bounds,
            repl_bound_mark,
            constructing_self,
            abstract_receivers,
            abstract_type_args,
            stmt_unused,
            drain_receivers,
            drain_roots,
            drain_locals,
            next_body_void,
            block_readings,
            union_readings,
        } = self;
        let mut d: Digest = vec![
            ("local_usings".into(), ordered(local_usings)),
            ("forward_vars".into(), ordered(forward_vars)),
            ("op_values".into(), ordered(op_values)),
            ("kept_elements".into(), unordered(kept_elements.iter())),
            ("logical_seen".into(), unordered(logical_seen.iter())),
            ("reused_files".into(), unordered(reused_files.iter())),
            (
                "self_class_receivers".into(),
                unordered(self_class_receivers.iter()),
            ),
            ("field_get_self".into(), ordered(field_get_self)),
            ("quoted_seen".into(), unordered(quoted_seen.iter())),
            ("static_expr_call".into(), ordered(static_expr_call)),
            ("block_callee".into(), ordered(block_callee)),
            (
                "quoted_conflicts".into(),
                unordered(quoted_conflicts.iter()),
            ),
            ("safe_nav_never".into(), unordered(safe_nav_never.iter())),
            ("static_done".into(), ordered(static_done)),
            ("repl_unit".into(), ordered(repl_unit)),
            ("recording_span".into(), ordered(recording_span)),
            (
                "symbol_on_class_object".into(),
                unordered(symbol_on_class_object.iter()),
            ),
            (
                "symbol_untestable".into(),
                unordered(symbol_untestable.iter()),
            ),
            ("diagnostics".into(), ordered(diagnostics)),
            ("ambiguous".into(), ordered(ambiguous)),
            ("table_journal".into(), ordered(table_journal)),
            ("kept_ambiguous".into(), ordered(kept_ambiguous)),
            ("lazy_literals".into(), unordered(lazy_literals.iter())),
            ("lazy_literals_order".into(), ordered(lazy_literals_order)),
            ("lazy_symbols".into(), unordered(lazy_symbols.iter())),
            ("symbol_spans".into(), unordered(symbol_spans.iter())),
            ("interp_members".into(), unordered(interp_members.iter())),
            ("not_members".into(), unordered(not_members.iter())),
            ("table_members".into(), unordered(table_members.iter())),
            ("bang_meanings".into(), unordered(bang_meanings.iter())),
            ("body_diagnostics".into(), ordered(body_diagnostics)),
            ("rescued".into(), ordered(rescued)),
            ("init_block_errors".into(), ordered(init_block_errors)),
            ("block_readings".into(), ordered(block_readings)),
            ("union_readings".into(), ordered(union_readings)),
        ];
        ser::fields("out", out, &mut d);
        ser::fields("infer", infer, &mut d);
        ser::fields("env", env, &mut d);
        // (A frame's list of the slots whose narrowing was set is a
        // superset kept for speed, in the order they were set: a trial that
        // narrows a variable and is undone leaves the slot listed. What is
        // compared is the list `Vars::snapshot` would leave.)
        let mut frames = env.frames.clone();
        for f in &mut frames {
            let list = &mut f.vars.list;
            f.vars.narrowed.retain(|&s| list[s].narrowed.is_some());
            f.vars.narrowed.sort_unstable();
            for v in list.iter_mut() {
                v.listed = false;
            }
            for &s in &f.vars.narrowed {
                list[s].listed = true;
            }
        }
        if let Some(e) = d.iter_mut().find(|e| e.0 == "env.frames") {
            e.1 = ser::hash(&frames);
        }
        // (The literal marks are a list as long as the last variable
        // marked: `restore` leaves it longer, all unset, which reads the
        // same.)
        let marked = infer.literal.iter().rposition(|l| *l).map_or(0, |i| i + 1);
        if let Some(e) = d.iter_mut().find(|e| e.0 == "infer.literal") {
            e.1 = ser::hash(&infer.literal[..marked]);
        }
        // (Fields `Serialize` skips, which a trial writes.)
        d.push(("env.init".into(), ordered(&env.init)));
        d.push(("infer.refused".into(), ordered(&infer.refused)));
        d.push((
            "world.undecided_bound".into(),
            ordered(&world.undecided_bound),
        ));
        d.push((
            "world.undecided_passes".into(),
            ordered(&world.undecided_passes),
        ));
        d.push(("world.self_bound".into(), ordered(&world.self_bound)));
        d.push(("touched".into(), ordered(touched)));
        d.push(("lifted_seen".into(), unordered(lifted_seen.iter())));
        d.push(("type_args_trials".into(), ordered(type_args_trials)));
        d.push(("frame_vars".into(), ordered(frame_vars)));
        d.push(("breaking_blocks".into(), unordered(breaking_blocks.iter())));
        d.push(("temp_stmts".into(), ordered(temp_stmts)));
        d.push(("elem_reads".into(), ordered(elem_reads)));
        d.push(("not_plain_reads".into(), unordered(not_plain_reads.iter())));
        d.push(("repl_env".into(), ser::hash(repl_env)));
        d.push(("in_progress".into(), ordered(in_progress)));
        d.push(("consts_with_errors".into(), ordered(consts_with_errors)));
        d.push(("defaults_with_errors".into(), ordered(defaults_with_errors)));
        d.push(("in_outer_self".into(), ordered(in_outer_self)));
        d.push(("outer_level".into(), ordered(outer_level)));
        d.push(("super_selves".into(), unordered(super_selves.iter())));
        d.push(("outer_recheck".into(), ordered(outer_recheck)));
        d.push(("self_uses".into(), ordered(self_uses)));
        d.push(("union_block_calls".into(), ordered(union_block_calls)));
        d.push((
            "defaults_checked".into(),
            unordered(defaults_checked.iter()),
        ));
        d.push(("default_uses".into(), unordered(default_uses.iter())));
        d.push(("init_checked".into(), unordered(init_checked.iter())));
        d.push(("int_literals".into(), unordered(int_literals.iter())));
        d.push(("coerce_depth".into(), ordered(coerce_depth)));
        d.push(("coerce_open".into(), ordered(coerce_open)));
        d.push(("checking_bound".into(), ordered(checking_bound)));
        d.push(("bare_refused_call".into(), ordered(bare_refused_call)));
        d.push(("last_winner".into(), ordered(last_winner)));
        d.push((
            "extension_ambiguities".into(),
            ordered(extension_ambiguities),
        ));
        d.push(("own_pair_refusals".into(), ordered(own_pair_refusals)));
        d.push(("self_news".into(), ordered(self_news)));
        d.push(("generated_news".into(), ordered(generated_news)));
        d.push(("repl_ctor_marks".into(), ordered(repl_ctor_marks)));
        d.push(("static_ctor_marks".into(), ordered(static_ctor_marks)));
        d.push(("static_ctor_inits".into(), ordered(static_ctor_inits)));
        d.push(("refused_ctors".into(), ordered(refused_ctors)));
        d.push(("runtime_tests".into(), ordered(runtime_tests)));
        d.push(("repl_test_marks".into(), ordered(repl_test_marks)));
        d.push(("range_bounds".into(), ordered(range_bounds)));
        d.push(("repl_bound_mark".into(), ordered(repl_bound_mark)));
        d.push(("constructing_self".into(), ordered(constructing_self)));
        d.push(("abstract_receivers".into(), ordered(abstract_receivers)));
        d.push(("abstract_type_args".into(), ordered(abstract_type_args)));
        d.push(("stmt_unused".into(), ordered(stmt_unused)));
        d.push(("drain_receivers".into(), unordered(drain_receivers.iter())));
        d.push(("drain_roots".into(), unordered(drain_roots.iter())));
        d.push(("drain_locals".into(), unordered(drain_locals.iter())));
        d.push(("next_body_void".into(), ordered(next_body_void)));
        d.push((
            "world.undecided_refusals".into(),
            ordered(&world.undecided_refusals),
        ));
        d.push((
            "world.undecided_bound_refusals".into(),
            ordered(&world.undecided_bound_refusals),
        ));
        d.push((
            "world.undecided_bound_seen".into(),
            ordered(&world.undecided_bound_seen),
        ));
        d
    }
}

/// Where a trial started (`Checker::oracle_mark`): nothing when the oracle
/// is off. With the digest, the inference table's length and how many
/// lazily checked bodies had been kept.
pub(super) struct OracleMark(Option<Digest>, usize, u64);

thread_local! {
    /// How many lazily checked bodies were kept (`Checker::keep_lazy_body`).
    static LAZY_KEPT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// A lazily checked body was kept (said by `Checker::keep_lazy_body`).
pub(super) fn lazy_body_kept() {
    if mode() != 0 {
        LAZY_KEPT.with(|n| n.set(n.get() + 1));
    }
}

impl OracleMark {
    /// Of no trial yet.
    pub(super) fn none() -> OracleMark {
        OracleMark(None, 0, 0)
    }
}

/// Whether the oracle runs: `QUARZ_VERIFY_TRIALS`, `1` to panic at the
/// first difference, `list` to print each to stderr and go on.
fn mode() -> u8 {
    static MODE: std::sync::OnceLock<u8> = std::sync::OnceLock::new();
    *MODE.get_or_init(|| match std::env::var("QUARZ_VERIFY_TRIALS").as_deref() {
        Ok("1") => 1,
        Ok("list") => 2,
        _ => 0,
    })
}

impl Checker {
    /// The state a trial starts from.
    pub(super) fn oracle_mark(&self) -> OracleMark {
        OracleMark(
            (mode() != 0).then(|| self.oracle_digest()),
            self.infer.bindings.len(),
            LAZY_KEPT.with(|n| n.get()),
        )
    }

    /// Where `resolve_pretyped` ends, having chosen: the refusals its
    /// candidates counted (exempt at `Site::Candidate` and the others as
    /// the signal it reads) are as they were where it began. The text of
    /// the bound, which it cleared there, may be left for the calls
    /// around it: a leak (#2165), said in a listing until it is fixed.
    pub(super) fn oracle_counts_back(&self, refusals: u64, bound_refusals: u64) {
        if mode() == 0 {
            return;
        }
        const SITE: &str = "resolve_pretyped, its end";
        let leak = self.world.undecided_bound_seen.borrow().is_some();
        if mode() == 2 && leak {
            eprintln!("trial oracle: {SITE}: known leak #2165: world.undecided_bound_seen");
        }
        let mut diff = Vec::new();
        if self.world.undecided_refusals.get() != refusals {
            diff.push("world.undecided_refusals");
        }
        if self.world.undecided_bound_refusals.get() != bound_refusals {
            diff.push("world.undecided_bound_refusals");
        }
        if diff.is_empty() {
            if mode() == 2 && !leak {
                eprintln!("trial oracle: {SITE}: clean");
            }
            return;
        }
        let what = format!("trial oracle: {SITE}: left changed: {}", diff.join(", "));
        if mode() == 2 {
            eprintln!("{what}");
        } else {
            panic!("{what}");
        }
    }

    /// After the undo of the trial `mark` started, at `site`: every field
    /// is as it was, but for those `EXEMPT` lists for the site.
    pub(super) fn oracle_undone(&self, mark: &OracleMark, site: Site) {
        let Some(before) = &mark.0 else { return };
        if LAZY_KEPT.with(|n| n.get()) != mark.2 {
            // (A lazily checked body, a constant's initializer or a
            // method's, was checked for the first time inside the trial:
            // what it recorded is kept on purpose whatever asked for it
            // (`keep_lazy_body`, #1430), in every table a body writes. The
            // trial's own leftovers cannot be told from it: not compared.)
            if mode() == 2 {
                eprintln!(
                    "trial oracle: {}: not compared (a lazily checked body was kept)",
                    site.name()
                );
            }
            return;
        }
        let mut after = self.oracle_digest();
        if site == Site::UnionPass {
            // (The pass given up made inference variables of its own, which
            // stay in the table and which nothing names any more: the table
            // is compared up to its length where the passes began. Their
            // literal marks stay counted, which `no_literals` reads: the
            // count is compared as it is.)
            let mut t = self.infer.clone();
            t.bindings.truncate(mark.1);
            t.class_only.truncate(mark.1);
            t.origin.truncate(mark.1);
            t.valued_by.truncate(mark.1);
            t.literal.truncate(mark.1);
            let marked = t.literal.iter().rposition(|l| *l).map_or(0, |i| i + 1);
            t.literal.truncate(marked);
            let mut cut = Digest::new();
            ser::fields("infer", &t, &mut cut);
            for (name, n) in cut {
                if let Some(e) = after.iter_mut().find(|e| e.0 == name) {
                    e.1 = n;
                }
            }
        }
        let mut diff = differing(before, &after);
        let mut leaks = false;
        if mode() == 2 {
            // (A known leak is still said in a listing: an exemption
            // that no longer shows has outlived its fix.)
            for f in &diff {
                if let Some(n) = known_leak(site, f) {
                    leaks = true;
                    eprintln!("trial oracle: {}: known leak #{n}: {f}", site.name());
                }
            }
        }
        diff.retain(|f| !exempt(site, f));
        let site = site.name();
        if diff.is_empty() {
            if mode() == 2 && !leaks {
                eprintln!("trial oracle: {site}: clean");
            }
            return;
        }
        let what = format!("trial oracle: {site}: left changed: {}", diff.join(", "));
        if mode() == 2 {
            eprintln!("{what}");
        } else {
            panic!("{what}");
        }
    }
}

/// Where the oracle compares.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Site {
    CoercesUndone,
    CheckFor,
    ProbeCall,
    Trial,
    /// `check_call_on`, where the members of a union receiver are checked
    /// again from the start (the integer literals they convert differently
    /// kept `Int`).
    UnionPass,
    FirstPass,
    SecondPass,
    Candidate,
    KeptFit,
    WidenFromArgs,
    CheckSuper,
    ForwardingResolves,
}

impl Site {
    fn name(self) -> &'static str {
        match self {
            Site::CoercesUndone => "coerces_undone",
            Site::CheckFor => "check_for",
            Site::ProbeCall => "probe_call",
            Site::Trial => "trial",
            Site::UnionPass => "check_call_on, a union receiver's pass",
            Site::FirstPass => "resolve_pretyped, first pass",
            Site::SecondPass => "resolve_pretyped, second pass",
            Site::Candidate => "resolve_pretyped_once, a candidate",
            Site::KeptFit => "resolve_pretyped_once, the kept fit",
            Site::WidenFromArgs => "widen_from_args",
            Site::CheckSuper => "check_super",
            Site::ForwardingResolves => "forwarding_resolves",
        }
    }
}

/// Why a field may differ after an undo.
#[derive(Clone, Copy)]
enum Why {
    /// A record by node or span that the check kept of the same code
    /// writes again: what a trial leaves is written over. Most are not
    /// undone (some writers go through the tables' journal, which
    /// `discard_tables` undoes; not every site calls it); the evidence is
    /// that taking the leftovers out changes no output of the tracked
    /// programs and the cogs (#1999), which does not show that none can
    /// (#2132 is one that did).
    Rewritten,
    /// The same, for a set or a record that is only ever added to: a
    /// check that does not come to the node again leaves the entry, so
    /// these are the first to lose the exemption (#1999, step 2).
    RewrittenSet,
    /// On purpose at these sites.
    Meant(&'static [Site]),
    /// A leak, with its issue: the exemption goes with the fix. At the
    /// site that leaks and at those around it that do not put the field
    /// back themselves (a trial around the one that leaks is left changed
    /// too).
    Leak(u32, &'static [Site]),
}

/// The sites where the check of the same code runs again after the undo.
const RECHECKED: &[Site] = &[
    Site::CheckFor,
    Site::UnionPass,
    Site::FirstPass,
    Site::SecondPass,
    Site::Candidate,
    Site::KeptFit,
    Site::WidenFromArgs,
    Site::CheckSuper,
    Site::ForwardingResolves,
];

/// Every site.
const EVERY: &[Site] = &[
    Site::CoercesUndone,
    Site::CheckFor,
    Site::ProbeCall,
    Site::Trial,
    Site::UnionPass,
    Site::FirstPass,
    Site::SecondPass,
    Site::Candidate,
    Site::KeptFit,
    Site::WidenFromArgs,
    Site::CheckSuper,
    Site::ForwardingResolves,
];

/// Where the two counters of refusals may be left (#2146): at the sites
/// that do not put them back, `probe_call` and `check_for`, and at the
/// ones around those that do not either (`trial` and `coerces_undone`
/// do).
const COUNTS_LEFT: &[Site] = &[
    Site::ProbeCall,
    Site::CheckFor,
    Site::UnionPass,
    Site::WidenFromArgs,
    Site::CheckSuper,
    Site::ForwardingResolves,
];

/// Where the text of an undecided bound may be left (#2165, and #2146's
/// sites). Not at `coerces_undone`, which puts it back, nor at
/// `resolve_pretyped`'s passes, which take it before each comparison (at
/// a candidate and the kept fit it is the signal, `Meant`).
const TEXT_LEFT: &[Site] = &[
    Site::CheckFor,
    Site::ProbeCall,
    Site::Trial,
    Site::UnionPass,
    Site::WidenFromArgs,
    Site::CheckSuper,
    Site::ForwardingResolves,
];

/// The sites that check an expression (`trial` and `coerces_undone` only
/// coerce, which reaches no writer of a `self` slot).
const CHECKS: &[Site] = &[
    Site::CheckFor,
    Site::ProbeCall,
    Site::UnionPass,
    Site::FirstPass,
    Site::SecondPass,
    Site::Candidate,
    Site::KeptFit,
    Site::WidenFromArgs,
    Site::CheckSuper,
    Site::ForwardingResolves,
];

/// Every field an undo may leave changed, with the reason: the one list
/// (a trial in which a lazily checked body was kept is not compared at
/// all, `oracle_undone`).
/// A field not here is as it was after every undo.
const EXEMPT: &[(&str, Why, &str)] = &[
    // What `record` and the checks of an expression write for its node.
    (
        "out.node_types",
        Why::Rewritten,
        "`record`, at each check of the node",
    ),
    (
        "out.calls",
        Why::Rewritten,
        "the call's check, where it resolves",
    ),
    (
        "out.call_type_args",
        Why::Rewritten,
        "the generic call's check",
    ),
    (
        "out.type_args",
        Why::Rewritten,
        "the `static def` call's check",
    ),
    (
        "out.frame_sizes",
        Why::Rewritten,
        "the block's or lambda's check, where its frame ends",
    ),
    ("out.const_targets", Why::Rewritten, "the constant's check"),
    (
        "out.block_pass",
        Why::Rewritten,
        "the check of a call's `&` argument",
    ),
    (
        "out.block_results",
        Why::Rewritten,
        "the block literal's check",
    ),
    ("out.ivar_fields", Why::Rewritten, "the check of `@x`"),
    (
        "out.var_refs",
        Why::Rewritten,
        "the variable's check, by span",
    ),
    (
        "out.pattern_classes",
        Why::Rewritten,
        "the pattern's check, by span",
    ),
    (
        "out.rescue_classes",
        Why::Rewritten,
        "the `rescue` clause's check, by span",
    ),
    (
        "out.init_blocks",
        Why::Rewritten,
        "the check of `def_initialize`'s block",
    ),
    (
        "out.run_time_tests",
        Why::Rewritten,
        "the check of `as`, `as?` or `is_a?`",
    ),
    (
        "out.self_new",
        Why::RewrittenSet,
        "the check of `new` on the receiver in a class method",
    ),
    (
        "breaking_blocks",
        Why::Rewritten,
        "the check of a block with a `break`",
    ),
    ("super_selves", Why::Rewritten, "`check_super`"),
    (
        "lifted_seen",
        Why::Rewritten,
        "the check of a `def_method` block",
    ),
    (
        "symbol_spans",
        Why::Rewritten,
        "the check of a symbol literal converted to a variant",
    ),
    (
        "kept_elements",
        Why::Rewritten,
        "the typing of a call's literal arguments, before its candidates",
    ),
    (
        "drain_roots",
        Why::Rewritten,
        "the check of a local's builder as a receiver (#1576)",
    ),
    ("drain_locals", Why::Rewritten, "the same, per local"),
    // Only ever added to. (`out.proc_uses`, `out.discarded` and
    // `out.usable_after` were here: their writers go through the tables'
    // journal since #2147 and #2148, and they are compared.)
    (
        "out.quoted_lits",
        Why::RewrittenSet,
        "the check of a constant read in a quoted block",
    ),
    (
        "self_class_receivers",
        Why::RewrittenSet,
        "the check of `self.class`",
    ),
    (
        "drain_receivers",
        Why::RewrittenSet,
        "the check of a call's receiver (#1576)",
    ),
    (
        "symbol_on_class_object",
        Why::RewrittenSet,
        "the check of `&:name` on a class object",
    ),
    // Logs.
    (
        "touched",
        Why::Rewritten,
        "the nodes `record` wrote, a log cut with the diagnostics",
    ),
    (
        "type_args_trials",
        Why::Rewritten,
        "the type arguments of each candidate tried, a log",
    ),
    // Cursors and results.
    (
        "recording_span",
        Why::Meant(RECHECKED),
        "set by `check_expr` right before `record`, which alone reads it",
    ),
    (
        "last_winner",
        Why::Meant(&[
            Site::Candidate,
            Site::KeptFit,
            Site::CheckFor,
            Site::UnionPass,
            Site::SecondPass,
        ]),
        "`resolve_pretyped_once`'s result, read by the expression's id and reset by each pass",
    ),
    // What an enclosing check reads.
    (
        "world.undecided_refusals",
        Why::Meant(&[
            Site::Candidate,
            Site::KeptFit,
            Site::FirstPass,
            Site::SecondPass,
        ]),
        "what `resolve_pretyped` counts to decide on its passes, set back at its end (the kept fit \
         is a candidate's check, undone like the others)",
    ),
    (
        "world.undecided_bound_refusals",
        Why::Meant(&[
            Site::Candidate,
            Site::KeptFit,
            Site::FirstPass,
            Site::SecondPass,
        ]),
        "the same count, of bounds",
    ),
    (
        "world.undecided_bound_seen",
        Why::Meant(&[Site::Candidate, Site::KeptFit]),
        "the same signal's text, which `resolve_pretyped` takes",
    ),
    (
        "own_pair_refusals",
        Why::Meant(&[
            Site::FirstPass,
            Site::SecondPass,
            Site::ProbeCall,
            Site::CheckSuper,
        ]),
        "counted for good: only its rise across one check is read",
    ),
    (
        "int_literals",
        Why::Meant(&[Site::UnionPass]),
        "the literals the next pass keeps `Int`: the passes' own state",
    ),
    // Leaks.
    (
        "out.self_slots",
        Why::Leak(2132, CHECKS),
        "a discarded candidate's block leaves its `self` slot",
    ),
    (
        "world.undecided_refusals",
        Why::Leak(2146, COUNTS_LEFT),
        "`probe_call` does not put the counts back",
    ),
    (
        "world.undecided_bound_refusals",
        Why::Leak(2146, COUNTS_LEFT),
        "the same",
    ),
    (
        "world.undecided_bound_seen",
        Why::Leak(2165, TEXT_LEFT),
        "`resolve_pretyped` may end with the text set (`probe_call` and `check_for` leave it too, #2146)",
    ),
    (
        "infer.bindings",
        Why::Leak(2166, &[Site::UnionPass]),
        "a union receiver's pass given up does not restore the table",
    ),
    (
        "infer.literal",
        Why::Leak(2166, &[Site::UnionPass]),
        "the same: the literal marks the pass cleared stay cleared",
    ),
    (
        "infer.literals",
        Why::Leak(2166, &[Site::UnionPass]),
        "the count of those marks",
    ),
    (
        "world.undecided_bound",
        Why::Meant(EVERY),
        "the last bound a check could not decide: `coerce_noting` clears it before the coerce \
         whose failure `bound_note` explains with it",
    ),
    (
        "infer.refused",
        Why::Meant(EVERY),
        "the last binding refused, cleared and read the same way",
    ),
    (
        "world.undecided_passes",
        Why::Meant(&[Site::FirstPass]),
        "`resolve_pretyped`'s own switch, set for the pass that follows",
    ),
    // What a union receiver's members add for every path, kept by
    // `restore_member` since every member may run.
    (
        "env.reassigned",
        Why::Meant(&[Site::UnionPass]),
        "the closure facts of every member's check",
    ),
    ("env.late_assigned", Why::Meant(&[Site::UnionPass]), "the same"),
    ("env.never_narrow", Why::Meant(&[Site::UnionPass]), "the same"),
    (
        "env.loop_exits",
        Why::Meant(&[Site::UnionPass]),
        "a loop's exits, of every member's check",
    ),
    (
        "env.ensure_assigns",
        Why::Meant(&[Site::UnionPass]),
        "the ensure records, the same",
    ),
    (
        "env.task_procs",
        Why::Meant(&[Site::UnionPass]),
        "the task records, the same",
    ),
    (
        "env.leave_log",
        Why::Meant(&[Site::UnionPass]),
        "the leaves a member's check logged",
    ),
    (
        "env.init",
        Why::Meant(&[Site::UnionPass]),
        "the definite-assignment records of a member's check (#1560)",
    ),
];

/// The issue of the leak `field` is exempt for at `site`, if it is.
fn known_leak(site: Site, field: &str) -> Option<u32> {
    EXEMPT.iter().find_map(|(f, why, _)| match why {
        Why::Leak(n, sites) if *f == field && sites.contains(&site) && !meant(site, field) => {
            Some(*n)
        }
        _ => None,
    })
}

/// Whether `field` differs on purpose at `site`.
fn meant(site: Site, field: &str) -> bool {
    EXEMPT
        .iter()
        .any(|(f, why, _)| *f == field && matches!(why, Why::Meant(sites) if sites.contains(&site)))
}

/// Whether `field` may differ at `site` (`EXEMPT`).
fn exempt(site: Site, field: &str) -> bool {
    EXEMPT.iter().any(|(f, why, _)| {
        *f == field
            && match why {
                Why::Rewritten | Why::RewrittenSet => RECHECKED.contains(&site),
                Why::Meant(sites) | Why::Leak(_, sites) => sites.contains(&site),
            }
    })
}

/// The names of the fields whose numbers differ.
pub(super) fn differing(a: &Digest, b: &Digest) -> Vec<String> {
    assert_eq!(a.len(), b.len());
    (a.iter().zip(b))
        .filter(|(x, y)| x != y)
        .map(|(x, _)| x.0.clone())
        .collect()
}

/// A hash through `Serialize`, for the types that have it: maps and sets
/// whatever their order, at every depth.
mod ser {
    use std::hash::{Hash, Hasher};

    use rustc_hash::FxHasher;
    use serde::ser::{self, Serialize};

    #[derive(Debug)]
    pub(super) struct Never(String);
    impl std::fmt::Display for Never {
        fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            f.write_str(&self.0)
        }
    }
    impl std::error::Error for Never {}
    impl ser::Error for Never {
        fn custom<T: std::fmt::Display>(m: T) -> Self {
            Never(m.to_string())
        }
    }

    fn leaf<T: Hash>(tag: u8, v: T) -> u64 {
        let mut h = FxHasher::default();
        tag.hash(&mut h);
        v.hash(&mut h);
        h.finish()
    }

    pub(super) fn hash<T: Serialize + ?Sized>(v: &T) -> u64 {
        v.serialize(H)
            .expect("the digest's serializer refuses nothing")
    }

    /// One number per field of struct `v`, named `prefix.field`.
    pub(super) fn fields<T: Serialize>(prefix: &str, v: &T, out: &mut super::Digest) {
        v.serialize(Top { prefix, out }).expect("a struct");
    }

    struct Top<'a> {
        prefix: &'a str,
        out: &'a mut super::Digest,
    }

    impl ser::SerializeStruct for Top<'_> {
        type Ok = ();
        type Error = Never;
        fn serialize_field<T: Serialize + ?Sized>(
            &mut self,
            key: &'static str,
            v: &T,
        ) -> Result<(), Never> {
            self.out.push((format!("{}.{key}", self.prefix), hash(v)));
            Ok(())
        }
        fn end(self) -> Result<(), Never> {
            Ok(())
        }
    }

    macro_rules! not_a_struct {
        ($($f:ident($($a:ty),*) -> $r:ty;)*) => {
            $(fn $f(self $(, _: $a)*) -> Result<$r, Never> {
                Err(Never("not a struct".into()))
            })*
        };
    }

    impl<'a> ser::Serializer for Top<'a> {
        type Ok = ();
        type Error = Never;
        type SerializeSeq = ser::Impossible<(), Never>;
        type SerializeTuple = ser::Impossible<(), Never>;
        type SerializeTupleStruct = ser::Impossible<(), Never>;
        type SerializeTupleVariant = ser::Impossible<(), Never>;
        type SerializeMap = ser::Impossible<(), Never>;
        type SerializeStruct = Top<'a>;
        type SerializeStructVariant = ser::Impossible<(), Never>;
        not_a_struct! {
            serialize_bool(bool) -> (); serialize_i8(i8) -> (); serialize_i16(i16) -> ();
            serialize_i32(i32) -> (); serialize_i64(i64) -> (); serialize_u8(u8) -> ();
            serialize_u16(u16) -> (); serialize_u32(u32) -> (); serialize_u64(u64) -> ();
            serialize_f32(f32) -> (); serialize_f64(f64) -> (); serialize_char(char) -> ();
            serialize_str(&str) -> (); serialize_bytes(&[u8]) -> (); serialize_none() -> ();
            serialize_unit() -> (); serialize_unit_struct(&'static str) -> ();
            serialize_unit_variant(&'static str, u32, &'static str) -> ();
            serialize_seq(Option<usize>) -> Self::SerializeSeq;
            serialize_tuple(usize) -> Self::SerializeTuple;
            serialize_tuple_struct(&'static str, usize) -> Self::SerializeTupleStruct;
            serialize_tuple_variant(&'static str, u32, &'static str, usize) -> Self::SerializeTupleVariant;
            serialize_map(Option<usize>) -> Self::SerializeMap;
            serialize_struct_variant(&'static str, u32, &'static str, usize) -> Self::SerializeStructVariant;
        }
        fn serialize_some<T: Serialize + ?Sized>(self, _: &T) -> Result<(), Never> {
            Err(Never("not a struct".into()))
        }
        fn serialize_newtype_struct<T: Serialize + ?Sized>(
            self,
            _: &'static str,
            _: &T,
        ) -> Result<(), Never> {
            Err(Never("not a struct".into()))
        }
        fn serialize_newtype_variant<T: Serialize + ?Sized>(
            self,
            _: &'static str,
            _: u32,
            _: &'static str,
            _: &T,
        ) -> Result<(), Never> {
            Err(Never("not a struct".into()))
        }
        fn serialize_struct(self, _: &'static str, _: usize) -> Result<Top<'a>, Never> {
            Ok(self)
        }
    }

    struct H;

    /// The parts of a value: in order (a sequence, a struct, a tuple) or
    /// not (a map, a set).
    struct Parts {
        acc: u64,
        n: u64,
        in_order: bool,
        key: u64,
    }

    impl Parts {
        fn new(tag: u64, in_order: bool) -> Parts {
            Parts {
                acc: tag,
                n: 0,
                in_order,
                key: 0,
            }
        }
        fn add(&mut self, part: u64) {
            self.n += 1;
            if self.in_order {
                self.acc = leaf(1, (self.acc, part));
            } else {
                self.acc = self.acc.wrapping_add(leaf(2, part) | 1);
            }
        }
        fn done(self) -> u64 {
            leaf(3, (self.acc, self.n))
        }
    }

    macro_rules! parts {
        ($tr:ident, $f:ident) => {
            impl ser::$tr for Parts {
                type Ok = u64;
                type Error = Never;
                fn $f<T: Serialize + ?Sized>(&mut self, v: &T) -> Result<(), Never> {
                    self.add(hash(v));
                    Ok(())
                }
                fn end(self) -> Result<u64, Never> {
                    Ok(self.done())
                }
            }
        };
    }
    parts!(SerializeSeq, serialize_element);
    parts!(SerializeTuple, serialize_element);
    parts!(SerializeTupleStruct, serialize_field);
    parts!(SerializeTupleVariant, serialize_field);

    impl ser::SerializeMap for Parts {
        type Ok = u64;
        type Error = Never;
        fn serialize_key<T: Serialize + ?Sized>(&mut self, k: &T) -> Result<(), Never> {
            self.key = hash(k);
            Ok(())
        }
        fn serialize_value<T: Serialize + ?Sized>(&mut self, v: &T) -> Result<(), Never> {
            let entry = leaf(4, (self.key, hash(v)));
            self.add(entry);
            Ok(())
        }
        fn end(self) -> Result<u64, Never> {
            Ok(self.done())
        }
    }

    macro_rules! named_parts {
        ($tr:ident) => {
            impl ser::$tr for Parts {
                type Ok = u64;
                type Error = Never;
                fn serialize_field<T: Serialize + ?Sized>(
                    &mut self,
                    _: &'static str,
                    v: &T,
                ) -> Result<(), Never> {
                    self.add(hash(v));
                    Ok(())
                }
                fn end(self) -> Result<u64, Never> {
                    Ok(self.done())
                }
            }
        };
    }
    named_parts!(SerializeStruct);
    named_parts!(SerializeStructVariant);

    macro_rules! leaves {
        ($($f:ident($t:ty) = $tag:expr;)*) => {
            $(fn $f(self, v: $t) -> Result<u64, Never> {
                Ok(leaf($tag, v))
            })*
        };
    }

    impl ser::Serializer for H {
        type Ok = u64;
        type Error = Never;
        type SerializeSeq = Parts;
        type SerializeTuple = Parts;
        type SerializeTupleStruct = Parts;
        type SerializeTupleVariant = Parts;
        type SerializeMap = Parts;
        type SerializeStruct = Parts;
        type SerializeStructVariant = Parts;
        leaves! {
            serialize_bool(bool) = 10; serialize_i8(i8) = 11; serialize_i16(i16) = 12;
            serialize_i32(i32) = 13; serialize_i64(i64) = 14; serialize_u8(u8) = 15;
            serialize_u16(u16) = 16; serialize_u32(u32) = 17; serialize_u64(u64) = 18;
            serialize_char(char) = 19; serialize_str(&str) = 20; serialize_bytes(&[u8]) = 21;
        }
        fn serialize_f32(self, v: f32) -> Result<u64, Never> {
            Ok(leaf(22, v.to_bits()))
        }
        fn serialize_f64(self, v: f64) -> Result<u64, Never> {
            Ok(leaf(23, v.to_bits()))
        }
        fn serialize_none(self) -> Result<u64, Never> {
            Ok(leaf(24, 0u8))
        }
        fn serialize_some<T: Serialize + ?Sized>(self, v: &T) -> Result<u64, Never> {
            Ok(leaf(25, hash(v)))
        }
        fn serialize_unit(self) -> Result<u64, Never> {
            Ok(leaf(26, 0u8))
        }
        fn serialize_unit_struct(self, _: &'static str) -> Result<u64, Never> {
            Ok(leaf(27, 0u8))
        }
        fn serialize_unit_variant(
            self,
            _: &'static str,
            i: u32,
            _: &'static str,
        ) -> Result<u64, Never> {
            Ok(leaf(28, i))
        }
        fn serialize_newtype_struct<T: Serialize + ?Sized>(
            self,
            _: &'static str,
            v: &T,
        ) -> Result<u64, Never> {
            Ok(leaf(29, hash(v)))
        }
        fn serialize_newtype_variant<T: Serialize + ?Sized>(
            self,
            _: &'static str,
            i: u32,
            _: &'static str,
            v: &T,
        ) -> Result<u64, Never> {
            Ok(leaf(30, (i, hash(v))))
        }
        fn serialize_seq(self, _: Option<usize>) -> Result<Parts, Never> {
            Ok(Parts::new(31, true))
        }
        fn serialize_tuple(self, _: usize) -> Result<Parts, Never> {
            Ok(Parts::new(32, true))
        }
        fn serialize_tuple_struct(self, _: &'static str, _: usize) -> Result<Parts, Never> {
            Ok(Parts::new(33, true))
        }
        fn serialize_tuple_variant(
            self,
            _: &'static str,
            i: u32,
            _: &'static str,
            _: usize,
        ) -> Result<Parts, Never> {
            Ok(Parts::new(leaf(34, i), true))
        }
        fn serialize_map(self, _: Option<usize>) -> Result<Parts, Never> {
            Ok(Parts::new(35, false))
        }
        fn serialize_struct(self, _: &'static str, _: usize) -> Result<Parts, Never> {
            Ok(Parts::new(36, true))
        }
        fn serialize_struct_variant(
            self,
            _: &'static str,
            i: u32,
            _: &'static str,
            _: usize,
        ) -> Result<Parts, Never> {
            Ok(Parts::new(leaf(37, i), true))
        }
        // (A set is given as a sequence: told apart by the collection's
        // type, since its order is the table's.)
        fn collect_seq<I>(self, iter: I) -> Result<u64, Never>
        where
            I: IntoIterator,
            I::Item: Serialize,
        {
            let name = std::any::type_name::<I>();
            let name = name.trim_start_matches('&');
            let set = name.starts_with("std::collections::hash::set::HashSet")
                || name.starts_with("hashbrown::set::HashSet");
            let mut parts = Parts::new(38, !set);
            for e in iter {
                parts.add(hash(&e));
            }
            Ok(parts.done())
        }
    }
}
