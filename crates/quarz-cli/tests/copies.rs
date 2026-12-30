//! Collections updated in place stay in place: the programs in `copies/`
//! are run with `QUARZ_COUNT_COPIES`, on the VM and compiled, and the
//! number of updates that had to copy a shared
//! collection is checked. A regression here (a reference left behind in
//! a register, an argument copied instead of moved) makes a loop of
//! updates quadratic while its output stays the same, so the other
//! tests cannot see it.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn program(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/copies")
        .join(name)
}

/// The count `QUARZ_COUNT_COPIES` reported on standard error (the line
/// ending in `suffix`).
fn counted(out: &Output, what: &str, suffix: &str) -> u64 {
    assert!(
        out.status.success(),
        "{what} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let err = String::from_utf8_lossy(&out.stderr);
    err.lines()
        .find_map(|l| {
            l.strip_prefix("quarz: ")?
                .strip_suffix(suffix)?
                .parse()
                .ok()
        })
        .unwrap_or_else(|| panic!("{what}: no count in {err:?}"))
}

const COPIES: &str = " copies of shared collections";
const MOVED: &str = " values moved across Task.blocking";

fn on_vm(path: &Path, suffix: &str) -> u64 {
    let out = Command::new(env!("CARGO_BIN_EXE_quarz"))
        .arg("run")
        .arg(path)
        .env("QUARZ_COUNT_COPIES", "1")
        .output()
        .expect("run quarz");
    counted(&out, &format!("quarz run {}", path.display()), suffix)
}

fn compiled(path: &Path, suffix: &str) -> u64 {
    // One directory per program: the tests run in parallel.
    let dir = std::env::temp_dir().join(format!(
        "quarz-copies-test-{}-{}",
        std::process::id(),
        path.file_stem().unwrap().to_string_lossy()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let exe = dir.join(path.file_stem().unwrap());
    let built = Command::new(env!("CARGO_BIN_EXE_quarz"))
        .arg("build")
        .arg(path)
        .arg("-o")
        .arg(&exe)
        .output()
        .expect("run quarz build");
    assert!(
        built.status.success(),
        "quarz build {}: {}",
        path.display(),
        String::from_utf8_lossy(&built.stderr)
    );
    let out = Command::new(&exe)
        .env("QUARZ_COUNT_COPIES", "1")
        .output()
        .expect("run the executable");
    let _ = std::fs::remove_dir_all(&dir);
    counted(&out, &format!("{} (compiled)", path.display()), suffix)
}

fn check(name: &str, want: u64) {
    let path = program(name);
    assert_eq!(on_vm(&path, COPIES), want, "{name} on the VM");
    assert_eq!(compiled(&path, COPIES), want, "{name} compiled");
}

#[test]
fn updates_of_unshared_collections_copy_nothing() {
    check("in_place.qz", 0);
}

/// #2254: an update chained on another update's result
/// (`x = x.delete(k).put(k, v)`) is in place at every link: the first
/// link's result moves out of its receiver's register, which is dead,
/// instead of staying there beside the copy the second link updates.
/// (Before, 2, 1 and 0 copies a round for the first three forms, by
/// which registers the loop's other values shared.)
#[test]
fn chained_updates_copy_nothing() {
    check("chained_updates.qz", 0);
}

/// #2255: `Array#+` and `Array#concat` own a receiver read for the last
/// time (`quarz_ir::live::IN_PLACE_NATIVES`): `xs += [x]` in a loop, a
/// chain of `+` over temporaries and `concat` on a temporary copy
/// nothing (before, one copy for each `+=` and for each link, the
/// first too when its receiver is a temporary). The fixture's control,
/// whose left operand is read after the `+`, copies once a round: its
/// 2000 copies are the whole count.
#[test]
fn concatenation_of_a_dying_array_copies_nothing() {
    check("concat_in_place.qz", 2000);
}

/// #1180: a keyword argument the caller does not read again moves into
/// the call, as a positional one does: through a direct call, a call by
/// name and `with` on a data type with its own `initialize` (#1181), on
/// the VM and through the runtime's call in compiled code.
#[test]
fn keyword_arguments_move_into_the_call() {
    check("keyword_args.qz", 0);
}

/// #1180: past the 16th keyword the interpreter's call copies the
/// argument (`kw_moved` has 16 bits), once per call; a compiled direct
/// call lays every keyword out itself and moves it.
#[test]
fn keyword_arguments_past_the_16th_copy_on_the_vm() {
    let path = program("keyword_args_past_16.qz");
    assert_eq!(on_vm(&path, COPIES), 100, "on the VM");
    assert_eq!(compiled(&path, COPIES), 0, "compiled");
}

/// #2052: a temporary appended to an array builder by its by-reference
/// twin leaves its register, so the builder's element is not shared and
/// its next update is in place. Compiled code leaves it there, as it does
/// after any native call in a program without a `deinitialize`: one copy
/// a round but the first (#2053).
#[test]
fn a_value_appended_to_a_builder_is_not_shared_on_the_vm() {
    let path = program("builder_append.qz");
    assert_eq!(on_vm(&path, COPIES), 0, "on the VM");
    assert_eq!(compiled(&path, COPIES), 99, "compiled");
}

/// The count itself: each update of a collection still referred to
/// elsewhere copies it once.
#[test]
fn updates_of_shared_collections_copy_once_each() {
    check("shared.qz", 3);
}

/// #927: a field or a captured local is updated in place only by a
/// native that runs no code of the program; a plain local always is.
#[test]
fn fields_updated_by_natives_running_no_program_code_copy_nothing() {
    check("owned_in_place.qz", 0);
}

/// #927: the forms whose native may run code of the program (an
/// element's, a key's or the argument's own `==` or `hash`, a `data`
/// type's own, an instance of a class in a `data` value) copy once each,
/// the place keeping its value meanwhile.
#[test]
fn fields_updated_by_natives_running_program_code_copy_once_each() {
    check("owned_copies.qz", 8);
}

/// #987: a native calling its block through a kept activation, which
/// borrows the arguments, copies no more than the general path did: an
/// element the collection still holds copies once when the block updates
/// it, a fresh value made per call (a line, a match) none, and
/// `Hash#each`'s `[k, v]` once when a `|pair|` block updates it.
/// #1858: a block given to an overloaded call, whose rejected candidate
/// typed it first with other types, moves its local at its last read on
/// every call: the rejected typing's variables leave no release behind.
#[test]
fn a_block_typed_by_a_rejected_overload_first_copies_nothing() {
    check("rejected_overload_block.qz", 0);
    // And the QIR of the call and its block is the program's without the
    // rejected overload (but for the ids the extra method shifts).
    let src = std::fs::read_to_string(program("rejected_overload_block.qz")).unwrap();
    let without: String = src
        .lines()
        .filter(|l| !l.contains("def k(n: Int, x: Array[Obs]"))
        .map(|l| format!("{l}\n"))
        .collect();
    assert_ne!(src, without);
    let dir = std::env::temp_dir().join(format!("quarz-1858-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let bodies = |name: &str, text: &str| -> String {
        let path = dir.join(name);
        std::fs::write(&path, text).unwrap();
        let out = Command::new(env!("CARGO_BIN_EXE_quarz"))
            .args(["ir", path.to_str().unwrap()])
            .env("QUARZ_NO_CACHE", "1")
            .output()
            .expect("quarz ir");
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let dump = String::from_utf8(out.stdout).unwrap();
        let mut kept = String::new();
        let mut on = false;
        for l in dump.lines() {
            if l.starts_with("fn ") {
                on = l.contains("\"H#run\"") || l.contains("\"block in H#run\"");
            }
            if on {
                // (Ids: `fn N`, `Method(N)`, `func: N`, `method: N`.)
                let mut norm = l.to_string();
                for mark in ["fn ", "Method(", "func: ", "method: "] {
                    let mut out = String::new();
                    let mut rest = norm.as_str();
                    while let Some(at) = rest.find(mark) {
                        let after = &rest[at + mark.len()..];
                        let n = after.len()
                            - after.trim_start_matches(|c: char| c.is_ascii_digit()).len();
                        out.push_str(&rest[..at + mark.len()]);
                        if n > 0 {
                            out.push('#');
                        }
                        rest = &after[n..];
                    }
                    out.push_str(rest);
                    norm = out;
                }
                kept.push_str(&norm);
                kept.push('\n');
            }
        }
        assert!(kept.contains("block in H#run"), "{dump}");
        kept
    };
    let with = bodies("with.qz", &src);
    let alone = bodies("without.qz", &without);
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(with, alone);
}

#[test]
fn a_kept_block_caller_copies_no_more_than_before() {
    check("kept_block_args.qz", 1100);
}

/// #1123: `HTTP.parse_query` and `URI.decode_www_form` gather the values
/// of one name without copying those before (main: 796 on the VM, one
/// per value but each name's first).
#[test]
fn query_values_of_one_name_copy_nothing() {
    check("query_values.qz", 0);
}

/// #1138: a `CommandLine` list option given many times gathers its values
/// without copying those before.
#[test]
fn list_option_values_copy_nothing() {
    check("list_option_values.qz", 0);
}

/// #993: `Hash#each` and `Hash::Builder#each` hand a destructuring block the
/// key and the value apart: a value the hash holds still copies once when
/// the block updates it, and a `|pair|` block's fresh pair once, as on
/// main.
#[test]
fn hash_each_destructuring_copies_as_before() {
    check("hash_each_pairs.qz", 500);
}

/// #988: a native called with its arguments borrowed copies no more
/// than with an argument list, for the natives that keep the list itself
/// and those that keep an argument.
#[test]
fn a_native_with_borrowed_arguments_copies_no_more_than_before() {
    check("borrowed_args.qz", 201);
}

/// #1978: a receiver whose release nothing observes is not held by its
/// in-place `instance_exec`, whose block updates it in place.
#[test]
fn an_unobserved_receiver_of_an_in_place_exec_is_not_held() {
    check("exec_receiver.qz", 0);
}

/// #1223: an array updated in place through a helper that yields, inlined
/// with its literal block, copies nothing, interpreted and compiled (main:
/// 0 on both, the block a call).
#[test]
fn an_update_through_an_inlined_yield_copies_nothing() {
    check("yield_helper.qz", 0);
}

/// #939: a construction compiled inline copies what the runtime's did: an
/// argument kept in a field once when the caller's variable is updated
/// after, and a fresh last value of `initialize` none.
#[test]
fn an_inline_construction_copies_no_more_than_before() {
    check("construct_inline.qz", 200);
}

/// #1000: an inline construction's collection defaults, run by a direct
/// call of their functions, are a new value per object, as the runtime's
/// loop made them: updating one in place copies nothing (main: 0 on
/// both).
#[test]
fn inline_field_defaults_are_each_objects_own() {
    check("field_defaults.qz", 0);
}

/// #704: a `data` value's collection field updated with the old value
/// given up each time is taken from its only holder, not copied (main:
/// 399 on both).
#[test]
fn a_data_values_field_is_taken_from_its_only_holder() {
    check("field_take.qz", 0);
}

/// #938: a call left to its defaults, inlined, copies no more than the
/// call did (main: 0 on both): a fresh collection default updated in
/// place by the body.
#[test]
fn an_inlined_default_copies_no_more_than_the_call() {
    check("inline_defaults.qz", 0);
}

/// #941: a direct call binding keywords in compiled code copies no more
/// than the runtime's binding (main before #1180: 400 on the VM): an
/// argument kept by keyword in a field copies once when the caller's
/// variable is updated after (200), and one passed by keyword and not
/// read again moves into the call, compiled (#941) and on the VM (#1180).
#[test]
fn keyword_calls_copy_no_more_than_before() {
    check("keyword_calls.qz", 200);
}

#[test]
fn an_early_exit_from_any_or_all_leaves_no_reference_behind() {
    check("early_exit.qz", 0);
}

#[test]
fn a_break_out_of_a_loop_leaves_no_reference_behind() {
    check("break_exit.qz", 0);
}

#[test]
fn a_quoted_block_leaves_no_reference_behind() {
    // The `Quoted` given for a block (docs/14 §6), with its captures and
    // its closure's copies, is released after its call.
    check("quoted.qz", 0);
}

#[test]
fn a_collection_owned_by_a_task_is_updated_in_place() {
    // docs/04 §4's count table: updated through a channel by the task
    // that owns it, never shared.
    check("task_owned.qz", 0);
}

#[test]
fn a_field_read_through_a_handle_copies_nothing() {
    // docs/14 §5: `ref.get(self)` is the field read `@items` is.
    check("handles.qz", 0);
}

#[test]
fn task_blocking_moves_the_captures_its_caller_reads_no_more() {
    // #478: of the fixture's captures, those read again, shared with
    // another closure, read by a handler or by the next turn of a loop
    // are copied; the five others (one per call that is their last use)
    // move, on the VM and compiled.
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/blocking_captures.qz");
    assert_eq!(on_vm(&path, MOVED), 5, "on the VM");
    assert_eq!(compiled(&path, MOVED), 5, "compiled");
}

#[test]
fn task_blocking_hands_unique_boxed_values_over_whole() {
    // #479: of the fixture's results, the rows, a fresh row beside a kept
    // one, the hash, the string among symbols and the two circles move;
    // the rest is copied, on the VM and compiled.
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/blocking_boxed.qz");
    assert_eq!(on_vm(&path, MOVED), 6, "on the VM");
    assert_eq!(compiled(&path, MOVED), 6, "compiled");
}
