//! The premises `ErrorMark`'s doc states (#1435), on the stores
//! themselves: a check thrown away after the mark truncates a store only
//! past the mark; a move between stores keeps the error count; and a move
//! and a new error in one span of work are each counted once.

use super::*;
use crate::declare::Declarer;

fn checker() -> Checker {
    let prelude = quarz_syntax::parse(crate::PRELUDE_SOURCE);
    let mut declarer = Declarer::new();
    declarer.collect_unit(&prelude.program, 0);
    declarer.resolve_headers();
    Checker::new(declarer.world, vec![None])
}

fn error(text: &str) -> Report {
    Report::plain(0, Diagnostic::error(text, Span::new(0, 0)))
}

fn texts(c: &Checker, mark: &ErrorMark) -> Vec<String> {
    c.new_errors(mark)
        .into_iter()
        .map(|(_, d)| d.message)
        .collect()
}

#[test]
fn a_check_thrown_away_after_the_mark_leaves_no_error() {
    let mut c = checker();
    c.diagnostics.push(error("before"));
    let mark = c.error_mark();
    // A trial opened after the mark, its error thrown away with it.
    let n = c.diagnostics.len();
    c.diagnostics.push(error("in the trial"));
    c.truncate_diagnostics(n);
    assert!(!c.erred_since(&mark));
    assert!(texts(&c, &mark).is_empty());
    // An `ambiguous` refusal of a trial thrown away (`discard_tables`).
    let tables = c.table_mark();
    c.refuse_table(1, "refused in the trial".to_string(), Span::new(0, 0));
    c.discard_tables(tables);
    assert!(!c.erred_since(&mark));
}

#[test]
fn a_move_between_stores_keeps_the_count() {
    let mut c = checker();
    let mark = c.error_mark();
    // A lazily checked body's error, rescued when the check that reached
    // it is thrown away: from `diagnostics` to `rescued`.
    let n = c.diagnostics.len();
    let body = c.lazy_body_mark();
    c.diagnostics.push(error("lazy body"));
    c.refuse_table(2, "lazy refusal".to_string(), Span::new(0, 0));
    c.keep_lazy_body(body);
    let after_body = c.error_mark();
    c.truncate_diagnostics(n);
    // (Its `ambiguous` refusal went to `kept_ambiguous` with the body.)
    assert_eq!(c.error_mark().errors(), after_body.errors());
    assert!(c.erred_since(&mark));
    assert_eq!(texts(&c, &mark), ["lazy body", "lazy refusal"]);
}

#[test]
fn a_move_and_a_new_error_are_each_counted_once() {
    let mut c = checker();
    c.diagnostics.push(error("before"));
    let mark = c.error_mark();
    let n = c.diagnostics.len();
    let body = c.lazy_body_mark();
    c.diagnostics.push(error("lazy body"));
    c.keep_lazy_body(body);
    c.diagnostics.push(error("in the trial"));
    c.truncate_diagnostics(n);
    c.diagnostics.push(error("new"));
    assert_eq!(c.error_mark().errors(), mark.errors() + 2);
    assert_eq!(texts(&c, &mark), ["new", "lazy body"]);
}

/// The typed read names the store each error sits in now, with its
/// file, and a scan of `diagnostics` past the mark sees only the first
/// store's: the plan note's table for a lazily checked body (#2227).
#[test]
fn each_error_is_read_with_its_store() {
    let stores = |c: &Checker, mark: &ErrorMark| -> Vec<(Store, u32, String)> {
        c.errors_since(mark)
            .map(|r| (r.store, r.file, r.error.message.clone()))
            .collect()
    };
    let scan = |c: &Checker, mark: &ErrorMark| -> Vec<String> {
        (c.diagnostics[mark.lens[0]..].iter())
            .filter(|r| r.d.is_error())
            .map(|r| r.d.message.clone())
            .collect()
    };
    let text = |s: &str| s.to_string();
    let at = Span::new(0, 0);
    let mut c = checker();
    c.write_report(0, Diagnostic::error("before", at), Shown::Now);
    // The outer trial's mark.
    let mark = c.error_mark();
    // An inner trial, in which a lazily checked body is first checked:
    // its error shown at once is in `diagnostics`, its deferred refusal
    // in `kept_ambiguous` as soon as the body is checked.
    let inner = (c.diagnostics.len(), c.table_mark());
    let body = c.lazy_body_mark();
    c.write_report(3, Diagnostic::error("lazy body", at), Shown::Now);
    c.write_report(
        4,
        Diagnostic::error("lazy refusal", at),
        Shown::AtEnd(AmbiguousKey::Node(2)),
    );
    c.keep_lazy_body(body);
    // A warning is not an error.
    c.warning("a warning", at);
    assert_eq!(
        stores(&c, &mark),
        [
            (Store::Diagnostics, 3, text("lazy body")),
            (Store::KeptAmbiguous, 4, text("lazy refusal")),
        ]
    );
    assert_eq!(scan(&c, &mark), ["lazy body"]);
    // The inner trial is thrown away: the body's error is in `rescued`,
    // which the scan does not see and the mark does.
    c.truncate_diagnostics(inner.0);
    c.discard_tables(inner.1);
    // (`error` and `refuse_table` report in the file being checked.)
    let own = c.env.file;
    c.error("in the outer trial", at);
    c.refuse_table(3, text("refused at the end"), at);
    let found = stores(&c, &mark);
    assert_eq!(
        found,
        [
            (Store::Diagnostics, own, text("in the outer trial")),
            (Store::Rescued, 3, text("lazy body")),
            (Store::KeptAmbiguous, 4, text("lazy refusal")),
            (Store::Ambiguous, own, text("refused at the end")),
        ]
    );
    assert_eq!(scan(&c, &mark), ["in the outer trial"]);
    let deferred: Vec<bool> = found.iter().map(|(s, _, _)| s.deferred()).collect();
    assert_eq!(deferred, [false, false, true, true]);
    let read: Vec<(u32, String)> = (c.new_errors(&mark).into_iter())
        .map(|(f, d)| (f, d.message))
        .collect();
    let expected: Vec<(u32, String)> = found.into_iter().map(|(_, f, m)| (f, m)).collect();
    assert_eq!(read, expected);
    assert!(c.erred_since(&mark));
}

/// Whether an error rules a candidate out is written with it and read
/// with it (#2227 step 3): one shown at once does, but for those written
/// while the checker spares the candidates (a `def_initialize` block's
/// definite assignment, #1519); a deferred or a rescued one does not.
#[test]
fn an_error_says_whether_it_fails_a_candidate() {
    let fails = |c: &Checker, mark: &ErrorMark| -> Vec<(Store, String, bool)> {
        c.errors_since(mark)
            .map(|r| (r.store, r.error.message.clone(), r.fails_candidate))
            .collect()
    };
    let text = |s: &str| s.to_string();
    let at = Span::new(0, 0);
    let mut c = checker();
    c.error("before", at);
    let mark = c.error_mark();
    let body = c.lazy_body_mark();
    c.error("lazy body", at);
    c.keep_lazy_body(body);
    c.error("fails", at);
    c.sparing_candidates = true;
    c.warning("a spared warning", at);
    c.error("spared", at);
    c.sparing_candidates = false;
    c.error("fails too", at);
    c.refuse_table(1, text("deferred"), at);
    assert_eq!(
        fails(&c, &mark),
        [
            (Store::Diagnostics, text("lazy body"), true),
            (Store::Diagnostics, text("fails"), true),
            (Store::Diagnostics, text("spared"), false),
            (Store::Diagnostics, text("fails too"), true),
            (Store::Ambiguous, text("deferred"), false),
        ]
    );
    // A check thrown away takes the spared error with it (an error
    // written where it was fails), and rescues the lazily checked
    // body's error, which then fails none.
    c.truncate_diagnostics(mark.lens[0]);
    for later in ["first", "second", "third", "fourth"] {
        c.error(later, at);
    }
    assert_eq!(
        fails(&c, &mark),
        [
            (Store::Diagnostics, text("first"), true),
            (Store::Diagnostics, text("second"), true),
            (Store::Diagnostics, text("third"), true),
            (Store::Diagnostics, text("fourth"), true),
            (Store::Rescued, text("lazy body"), false),
            (Store::Ambiguous, text("deferred"), false),
        ]
    );
    // The fact is the report's own, not its place's (#2240). A report
    // removed before a spared error leaves it spared (as
    // `keep_unreachable_of_every` removes a warning)...
    let mark = c.error_mark();
    c.warning("removed", at);
    c.sparing_candidates = true;
    c.error("spared", at);
    c.sparing_candidates = false;
    c.error("fails", at);
    c.diagnostics.remove(mark.lens[0]);
    assert_eq!(
        fails(&c, &mark),
        [
            (Store::Diagnostics, text("spared"), false),
            (Store::Diagnostics, text("fails"), true),
        ]
    );
    // ... and once the reports are taken (the end of a session's
    // input), an error written where a spared one was fails.
    let taken = c.take_diagnostics();
    assert!(taken.iter().any(|(_, d)| d.message == "spared"));
    let mark = c.error_mark();
    assert_eq!(mark.lens[0], 0);
    for later in [
        "first", "second", "third", "fourth", "fifth", "sixth", "seventh",
    ] {
        c.error(later, at);
    }
    assert!(c.errors_since(&mark).all(|r| r.fails_candidate));
}
