//! Tasks on several worker threads: the programs in `threads/` run with
//! `QUARZ_THREADS=4`, interpreted and compiled, each a few times (what
//! goes wrong between threads may not go wrong every time), and print
//! the same whatever the scheduling: their `.out`.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const RUNS: usize = 3;

fn program(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/threads")
        .join(name)
}

fn on_vm(path: &Path, workers: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_quarz"))
        .arg("run")
        .arg(path)
        .env("QUARZ_THREADS", workers)
        .output()
        .expect("run quarz")
}

/// Compile `path` into a directory of its own (the tests run in
/// parallel) and return the executable.
fn compile(path: &Path) -> (PathBuf, PathBuf) {
    let dir = std::env::temp_dir().join(format!(
        "quarz-threads-test-{}-{}",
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
    (dir, exe)
}

/// Run `name` on the VM and compiled, `RUNS` times each, and check each
/// run with `check`.
fn check_runs(name: &str, check: impl Fn(&Output, &str)) {
    check_runs_with(name, "4", check)
}

/// `check_runs` with `workers` worker threads.
fn check_runs_with(name: &str, workers: &str, check: impl Fn(&Output, &str)) {
    let path = program(name);
    for i in 0..RUNS {
        check(
            &on_vm(&path, workers),
            &format!("{name} on the VM with {workers}, run {i}"),
        );
    }
    let (dir, exe) = compile(&path);
    for i in 0..RUNS {
        let out = Command::new(&exe)
            .env("QUARZ_THREADS", workers)
            .output()
            .expect("run the executable");
        check(&out, &format!("{name} compiled with {workers}, run {i}"));
    }
    let _ = std::fs::remove_dir_all(&dir);
}

fn prints_its_out(name: &str) {
    prints_its_out_with(name, "4")
}

fn prints_its_out_with(name: &str, workers: &str) {
    let want = std::fs::read_to_string(program(name).with_extension("out")).unwrap();
    check_runs_with(name, workers, |out, what| {
        assert!(
            out.status.success(),
            "{what} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout), want, "{what}");
    });
}

#[test]
fn work_spreads_over_workers() {
    prints_its_out("parallel.qz");
}

#[test]
fn channels_and_select_between_workers() {
    prints_its_out("channels.qz");
}

/// `Task::Local` (#1213): spawned tasks on four workers start with their
/// spawner's bindings, whatever worker runs them (`fixtures/task_local.qz`).
#[test]
fn task_locals_follow_spawns_across_workers() {
    prints_its_out("task_local.qz");
}

/// Constants read by tasks on four workers at once, compiled code copying
/// their published values (#1214), and one first read by several tasks
/// while its initializer runs: initialized once.
#[test]
fn constants_read_by_tasks_across_workers() {
    prints_its_out("constants.qz");
}

#[test]
fn scopes_cancellation_and_exceptions_between_workers() {
    prints_its_out("scopes.qz");
}

/// A child failing on one worker cancels its scope's block on another
/// (#1744; a copy of `fixtures/builtins/scope_body_cancel.qz`).
#[test]
fn a_failing_child_cancels_its_scopes_block_across_workers() {
    prints_its_out("scope_body_cancel.qz");
}

/// #1949: while a `deinitialize` waits, the other tasks of its worker
/// finalize what they release; with one worker, where every task shares
/// the queue, and with four.
#[test]
fn a_waiting_deinitialize_does_not_hold_other_tasks_finalizations() {
    prints_its_out_with("deinit_waits_1949.qz", "1");
    prints_its_out_with("deinit_waits_1949.qz", "4");
}

/// #1948: a task nobody holds releases its value, and every task its
/// bindings, inside itself, so their `deinitialize`s run with it on any
/// number of workers; a held task keeps its value, and an exception
/// stays stored.
#[test]
fn a_discarded_tasks_value_and_bindings_are_released_in_it() {
    prints_its_out_with("discarded_task_1948.qz", "1");
    prints_its_out_with("discarded_task_1948.qz", "4");
}

#[test]
fn a_task_suspended_in_a_native_with_borrowed_arguments() {
    prints_its_out("borrowed_args.qz");
}

/// #939: classes constructed inline in compiled code, in tasks on several
/// workers.
#[test]
fn constructions_inline_in_tasks() {
    prints_its_out("construct_inline.qz");
}

#[test]
fn a_kept_block_caller_across_suspensions_between_workers() {
    prints_its_out("kept_blocks.qz");
}

#[test]
fn a_toplevel_defs_self_is_one_object_on_every_worker() {
    prints_its_out("toplevel_self.qz");
}

#[test]
fn atoms_and_constants_from_every_worker() {
    prints_its_out("atoms.qz");
}

#[test]
fn shareable_procedures_called_from_every_worker() {
    prints_its_out("shareable_procs.qz");
}

#[test]
fn timeout_blocks_run_on_their_callers_worker() {
    prints_its_out("timeout_capture.qz");
}

#[test]
fn constants_initialized_once_across_workers() {
    prints_its_out("consts.qz");
}

#[test]
fn word_fields_kept_aside_across_workers() {
    prints_its_out("word_fields.qz");
}

#[test]
fn http_server_across_workers() {
    prints_its_out("http.qz");
}

#[test]
fn http_server_shut_down_before_its_accept_loop_starts() {
    prints_its_out("http_early_shutdown.qz");
}

#[test]
fn readers_sharing_a_socket_wake_each_other() {
    prints_its_out("shared_readers.qz");
}

#[test]
fn values_crossing_channels_and_selects_are_released_at_their_last_use() {
    prints_its_out("deinit_crossing.qz");
}

#[test]
fn a_discarded_candidates_use_of_self_does_not_cross_to_a_task() {
    prints_its_out("proc_use_discarded_2147.qz");
}

#[test]
fn a_tasks_block_is_released_at_its_end_on_every_worker() {
    prints_its_out("task_block_release.qz");
}

#[test]
fn a_tasks_result_is_released_where_its_last_reference_goes() {
    prints_its_out("task_result_release.qz");
}

#[test]
fn exit_in_a_task_on_another_worker() {
    check_runs("exit.qz", |out, what| {
        assert_eq!(out.status.code(), Some(7), "{what}");
        assert!(out.stdout.is_empty(), "{what}");
    });
}

#[test]
fn deadlock_across_workers() {
    check_runs("deadlock.qz", |out, what| {
        assert_eq!(out.status.code(), Some(1), "{what}");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(err.contains("DeadlockError"), "{what}: {err}");
        // Both tasks are named, whichever worker each waits on.
        assert_eq!(err.matches("task (").count(), 2, "{what}: {err}");
    });
}

#[test]
fn at_exit_blocks_share_shareable_values() {
    prints_its_out("at_exit_shareable.qz");
}

#[test]
fn children_spawned_and_waited_for_on_every_worker() {
    prints_its_out("processes.qz");
}
