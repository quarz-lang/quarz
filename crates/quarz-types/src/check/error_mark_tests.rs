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

fn error(text: &str) -> (u32, Diagnostic) {
    (0, Diagnostic::error(text, Span::new(0, 0)))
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
    assert!(!c.errors_since(&mark));
    assert!(texts(&c, &mark).is_empty());
    // An `ambiguous` refusal of a trial thrown away (`discard_tables`).
    let tables = c.table_mark();
    c.refuse_table(1, "refused in the trial".to_string(), Span::new(0, 0));
    c.discard_tables(tables);
    assert!(!c.errors_since(&mark));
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
    assert!(c.errors_since(&mark));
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
