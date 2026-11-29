//! The prelude's own `override` words, which a check takes on trust so
//! that checking the prelude stays cheap (`Declarer::check_override_words`,
//! #552), validated once: a test binary of its own, since the switch is
//! process-wide. The std modules' are validated by quarz-cli's
//! `diagnostics.rs` (`the_standard_librarys_override_words_are_valid`).
//! Step 2 adds "no word missing" to both.

use quarz_syntax::{parse, parse_with_bases};
use quarz_types::load::unit_base;
use quarz_types::{check, PRELUDE_SOURCE};

#[test]
fn the_preludes_override_words_are_valid() {
    quarz_types::declare::CHECK_STD_WORDS.store(true, std::sync::atomic::Ordering::Relaxed);
    let prelude = parse(PRELUDE_SOURCE);
    let base = unit_base(0);
    let program = parse_with_bases("p 1\n", base, base);
    let (_, diags) = check(&prelude.program, &program.program);
    let prelude_errors: Vec<String> = diags
        .iter()
        .filter(|(file, d)| *file == 0 && d.is_error())
        .map(|(_, d)| d.message.clone())
        .collect();
    assert!(prelude_errors.is_empty(), "{prelude_errors:#?}");
}
