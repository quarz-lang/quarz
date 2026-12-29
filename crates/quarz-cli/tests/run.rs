//! What a program does as a process: its exit status, its output when it
//! ends with an error or a deadlock, its arguments and standard output.
//! The language itself is tested in Quarz, `std/test` (tests/std.rs).

mod common;
use common::{expect, run};

#[test]
fn an_unhandled_exception_ends_the_program_with_1() {
    let (code, out) = run("puts \"before\"\nraise \"unhandled\"\nputs \"after\"", &[]);
    assert_eq!(code, 1);
    assert_eq!(out, "before\n");
}

#[test]
fn exit_gives_the_status() {
    let (code, _) = run("exit(3)", &[]);
    assert_eq!(code, 3);
}

/// `exit` raises `SystemExit`, as Ruby's: every `ensure` it leaves runs
/// (also in a `begin` with a `rescue` clause, which does not catch it),
/// then the `at_exit` blocks, and the status is the one given.
#[test]
fn exit_runs_ensure_clauses_and_at_exit_blocks() {
    let (code, out) = run(
        "at_exit { puts \"at_exit\" }\n\
         begin\n  begin\n    exit 3\n  rescue => e\n    puts \"rescued\"\n  ensure\n    puts \"inner\"\n  end\n\
         ensure\n  puts \"outer\"\nend\nputs \"after\"",
        &[],
    );
    assert_eq!((code, out.as_str()), (3, "inner\nouter\nat_exit\n"));
}

#[test]
fn rescuing_system_exit_goes_on() {
    let (code, out) = run(
        "begin\n  exit 4\nrescue SystemExit => e\n  p e.status, e.success?\nend\n\
         begin\n  abort \"bye\"\nrescue SystemExit => e\n  p e.status, e.message\nend\nputs \"on\"",
        &[],
    );
    assert_eq!((code, out.as_str()), (0, "4\nfalse\n1\n\"bye\"\non\n"));
}

/// In a process of its own: `exit!` ends the one it runs in.
#[test]
fn exit_bang_skips_ensure_and_at_exit() {
    let dir = std::env::temp_dir().join(format!("quarz-run-exit-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("exit.qz");
    std::fs::write(
        &path,
        "at_exit { puts \"at_exit\" }\nbegin\n  puts \"before\"\n  exit!(5)\nensure\n  puts \"ensure\"\nend\n",
    )
    .unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .arg("run")
        .arg(&path)
        .output()
        .expect("quarz");
    std::fs::remove_dir_all(&dir).ok();
    assert_eq!(out.status.code(), Some(5));
    assert_eq!(String::from_utf8_lossy(&out.stdout), "before\n");
}

/// In another task, `SystemExit` goes where the task's exceptions go: to
/// `await`, the scope's owner, `Task.timeout`'s caller, `Task.blocking`'s.
#[test]
fn exit_in_an_awaited_task_is_raised_in_the_caller() {
    for body in [
        "Task.spawn { exit 3 }.await",
        "Task.scope { |s| s.spawn { exit 3 } }",
        "Task.timeout(10.seconds) { exit 3 }",
        "Task.blocking { exit 3 }",
    ] {
        let (code, out) = run(
            &format!(
                "begin\n  {body}\nrescue SystemExit => e\n  puts \"rescued #{{e.status}}\"\nensure\n  puts \"ensure\"\nend\nputs \"after\""
            ),
            &[],
        );
        assert_eq!(
            (code, out.as_str()),
            (0, "rescued 3\nensure\nafter\n"),
            "{body}"
        );
    }
}

/// One nobody waits for is raised in the root task (the main one, or the
/// block of `Task.blocking`), as Ruby raises a thread's in the main thread.
#[test]
fn exit_in_a_task_nobody_awaits_or_a_blocking_block() {
    let (code, out) = run(
        "begin\n  Task.spawn { exit 6 }\n  Task.sleep(50.ms)\n  puts \"main still running\"\nensure\n  puts \"main ensure\"\nend",
        &[],
    );
    assert_eq!((code, out.as_str()), (6, "main ensure\n"));
    let (code, out) = run(
        "begin\n  begin\n    Task.blocking { exit 7 }\n  rescue ArgumentError\n    puts \"no\"\n  ensure\n    puts \"ensure\"\n  end\n\
         rescue SystemExit => e\n  puts \"rescued #{e.status}\"\nend",
        &[],
    );
    assert_eq!((code, out.as_str()), (0, "ensure\nrescued 7\n"));
}

/// The exit of a task nobody awaits is not lost while `Task.timeout`
/// waits for its cancelled block; `await` raises it again, as Ruby's
/// `Thread#join` does.
#[test]
fn an_exit_request_is_kept() {
    let (code, out) = run(
        "Task.spawn { Task.sleep(30.ms); exit 4 }\nbegin\n  Task.timeout(10.ms) do\n    begin\n      Task.sleep(1.second)\n\
         ensure\n      Task.uncancellable { Task.sleep(50.ms) }\n    end\n  end\nrescue Task::Timeout\n  puts \"timed out\"\nend\nputs \"after\"",
        &[],
    );
    assert_eq!((code, out.as_str()), (4, ""));
    let (code, out) = run(
        "t = Task.spawn { exit 3 }\nbegin\n  Task.sleep(10.ms)\nrescue SystemExit => e\n  puts \"sleep raised #{e.status}\"\nend\n\
         begin\n  p t.await\nrescue SystemExit\n  puts \"await raised\"\nend\nputs \"after\"",
        &[],
    );
    assert_eq!(
        (code, out.as_str()),
        (0, "sleep raised 3\nawait raised\nafter\n")
    );
    // `Task.timeout`'s block exiting in its `ensure`: the exit wins.
    let (code, out) = run(
        "begin\n  Task.timeout(10.ms) do\n    begin\n      Task.sleep(1.second)\n    ensure\n      exit 4\n    end\n  end\n\
         rescue Task::Timeout\n  puts \"timed out\"\nend",
        &[],
    );
    assert_eq!((code, out.as_str()), (4, ""));
}

/// A scope child's `exit` ends the program even while the scope's owner
/// is blocked in its own block (an HTTP server waiting for `shutdown`).
#[test]
fn exit_in_a_scope_child_reaches_a_blocked_owner() {
    let (code, out) = run(
        "begin\n  Task.scope do |s|\n    s.spawn { exit 5 }\n    Channel[Int].new.receive\n  end\nensure\n  puts \"main ensure\"\nend",
        &[],
    );
    assert_eq!((code, out.as_str()), (5, "main ensure\n"));
}

/// `Task.timeout`'s block is the caller's code: a scope in it takes its
/// children's exits as one in the caller would.
#[test]
fn exit_in_a_scope_in_a_timeout_block() {
    let (code, out) = run(
        "begin\n  Task.timeout(10.seconds) do\n    begin\n      Task.scope { |s| s.spawn { exit 1 } }\n    rescue SystemExit\n\
         puts \"rescued in block\"\n    end\n    nil\n  end\n  puts \"after\"\nrescue SystemExit\n  puts \"rescued outside\"\nend",
        &[],
    );
    assert_eq!((code, out.as_str()), (0, "rescued in block\nafter\n"));
    // An exit the block took, then the timeout raised in its `ensure`: as in
    // Ruby, the exception raised in an `ensure` replaces the one passing.
    let (code, out) = run(
        "Task.spawn { Task.sleep(30.ms); exit 3 }\nbegin\n  Task.timeout(60.ms) do\n    begin\n      Task.sleep(1.second)\n\
         ensure\n      Task.sleep(100.ms)\n    end\n  end\nrescue Task::Timeout\n  puts \"timeout\"\nend\nputs \"after\"",
        &[],
    );
    assert_eq!((code, out.as_str()), (0, "timeout\nafter\n"));
}

/// A failing scope child is not mistaken for its owner's cancellation.
#[test]
fn a_scope_child_failure_survives_the_owner_being_cancelled() {
    let (code, out) = run(
        "outer = Task.spawn do\n  begin\n    r = Task.scope do |s|\n      s.spawn { raise \"boom\" }\n      Task.uncancellable do\n        Task.yield\n        Task.yield\n      end\n      :value\n    end\n\
         puts \"scope returned #{r}\"\n  rescue Exception => e\n    puts \"scope raised #{e.message}\"\n  end\n  nil\nend\n\
         Task.yield\nouter.cancel\nouter.await",
        &[],
    );
    // The yields uncancellable: the block returns, and the scope then
    // awaits the failed child while its owner is cancelled.
    assert_eq!((code, out.as_str()), (0, "scope raised boom\n"));
}

/// An exit reaches a main task that computes, at its `Task.yield`.
#[test]
fn exit_reaches_a_computing_loop_that_yields() {
    let (code, out) = run(
        "Task.spawn { Task.sleep(10.ms); exit 6 }\nbegin\n  x = 0\n  loop do\n    x += 1\n    Task.yield\n  end\nensure\n  puts \"main ensure\"\nend",
        &[],
    );
    assert_eq!((code, out.as_str()), (6, "main ensure\n"));
}

/// From another task, `exit` ends the whole program, as in Ruby.
#[test]
fn exit_in_a_task_ends_the_program() {
    let (code, out) = run(
        "t = Task.spawn do\n  begin\n    exit 6\n  ensure\n    puts \"task ensure\"\n  end\nend\nt.await\nputs \"not reached\"",
        &[],
    );
    assert_eq!((code, out.as_str()), (6, "task ensure\n"));
}

#[test]
fn a_deadlock_ends_the_program_with_1() {
    let (code, out) = run("ch = Channel[Int].new\nputs \"waiting\"\nch.receive", &[]);
    assert_eq!(code, 1);
    assert_eq!(out, "waiting\n");
}

/// Run `src` with `quarz run` and `env`, in a directory of the test's
/// own (which `setup` may fill first): (status, stdout, stderr). A run
/// past 20 seconds is killed and reported as status -2: a hang fails the
/// test rather than holding up the run.
fn run_with_env_in(
    name: &str,
    src: &str,
    env: &[(&str, &str)],
    setup: impl FnOnce(&std::path::Path),
) -> (i32, String, String) {
    use std::io::Read;
    let dir = std::env::temp_dir().join(format!("quarz-run-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    setup(&dir);
    let file = dir.join("main.qz");
    std::fs::write(&file, src).unwrap();
    let mut child = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .arg("run")
        .arg(&file)
        .current_dir(&dir)
        .envs(env.iter().copied())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let started = std::time::Instant::now();
    let code = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status.code().unwrap_or(-1);
        }
        if started.elapsed() > std::time::Duration::from_secs(20) {
            let _ = child.kill();
            let _ = child.wait();
            break -2;
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    };
    let (mut out, mut err) = (String::new(), String::new());
    child
        .stdout
        .take()
        .unwrap()
        .read_to_string(&mut out)
        .unwrap();
    child
        .stderr
        .take()
        .unwrap()
        .read_to_string(&mut err)
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    (code, out, err)
}

fn run_with_env(name: &str, src: &str, env: &[(&str, &str)]) -> (i32, String, String) {
    run_with_env_in(name, src, env, |_| {})
}

/// #1333's count (`QUARZ_BY_NAME`, `quarz_ir::by_name`): with
/// `report:<path>`, a lowering appends what it saw and each call it makes
/// by name, with its category, and the program runs as without it; with
/// `strict`, such a call is an error and nothing runs; without the
/// variable nothing is written. A dead call (`x && x.abs` with `x`
/// narrowed to `Nil`), its `&:name` and its block are dead contexts.
/// #1333's conflict (a): checks that found overloads of one native call
/// that native: no call by name is left (`strict` accepts it), an
/// extension of the owner defining the name too, which no check chose
/// (#1450: the native is called, never by name).
#[test]
fn overloads_of_one_native_are_called_as_that_native() {
    let pk = "def pk(i: Int) -> Array[Int] | Array[Float] = i > 0 ? [3, 2] : [1.5]\n";
    let body = "pk(1).each { |x| z = 7; p(z + x); y = 2.5; y += x; p y }\npk(0).each { |x| z = 7; p(z + x); y = 2.5; y += x; p y }\n";
    let (code, out, err) = run_with_env(
        "one-native-strict",
        &format!("{pk}{body}"),
        &[
            ("QUARZ_BY_NAME", "strict"),
            ("QUARZ_NO_CACHE", "1"),
            ("QUARZ_VERIFY", "1"),
        ],
    );
    assert_eq!(
        (code, out.as_str()),
        (0, "10\n5.5\n9\n4.5\n8.5\n4.0\n"),
        "{err}"
    );
    let (code, out, err) = run_with_env(
        "one-native-extended",
        &format!("extension Int\n  def +(o: String) -> String = \"s\"\nend\n{pk}{body}"),
        &[
            ("QUARZ_BY_NAME", "strict"),
            ("QUARZ_NO_CACHE", "1"),
            ("QUARZ_VERIFY", "1"),
        ],
    );
    assert_eq!(
        (code, out.as_str()),
        (0, "10\n5.5\n9\n4.5\n8.5\n4.0\n"),
        "{err}"
    );
}

#[test]
fn the_calls_made_by_name_are_counted_on_request() {
    let src = "x: Int? = nil\ny: Array[Int]? = nil\nif x.nil? && y.nil?\n  p(x && x.abs)\n  p(y && y.map(&:abs))\n  p(y && y.map { |e| e + 1 })\nend\nputs \"ran\"\n";
    let report = std::env::temp_dir().join(format!("quarz-by-name-{}.jsonl", std::process::id()));
    let _ = std::fs::remove_file(&report);
    let spec = format!("report:{}", report.display());
    let (code, out, err) = run_with_env(
        "by-name-report",
        src,
        &[("QUARZ_BY_NAME", &spec), ("QUARZ_NO_CACHE", "1")],
    );
    assert_eq!((code, out.as_str()), (0, "nil\nnil\nnil\nran\n"), "{err}");
    let lines = std::fs::read_to_string(&report).unwrap_or_default();
    let _ = std::fs::remove_file(&report);
    assert!(
        lines.lines().any(
            |l| l.starts_with(r#"{"kind":"lowered","files":"1","main":""#)
                && l.ends_with(r#"main.qz"}"#)
        ),
        "{lines}"
    );
    for name in ["abs", "map", "+"] {
        assert!(
            lines.lines().any(|l| l.contains(r#""kind":"site""#)
                && l.contains(&format!(r#""name":"{name}""#))
                && l.contains(r#""why":"dead-context""#)),
            "{name}: {lines}"
        );
    }
    assert!(!lines.contains(r#""why":"unresolved""#), "{lines}");
    // `strict`: each site an error at its line, and nothing runs.
    let (code, out, err) = run_with_env(
        "by-name-strict",
        src,
        &[("QUARZ_BY_NAME", "strict"), ("QUARZ_NO_CACHE", "1")],
    );
    assert_eq!((code, out.as_str()), (1, ""), "{err}");
    assert!(
        err.contains(
            "main.qz:4:10: error: the call of `abs` would be made by name (#1333): dead-context"
        ),
        "{err}"
    );
    // A value that says no mode is an error at start-up, not "off".
    let (code, _, err) = run_with_env("by-name-bogus", src, &[("QUARZ_BY_NAME", "bogus")]);
    assert_eq!(code, 2, "{err}");
    assert!(err.contains("QUARZ_BY_NAME"), "{err}");
    // Without the variable: nothing written, the same run.
    let (code, out, _) = run_with_env("by-name-off", src, &[("QUARZ_NO_CACHE", "1")]);
    assert_eq!((code, out.as_str()), (0, "nil\nnil\nnil\nran\n"));
    assert!(!report.exists());
}

/// Six lookups at once, each made to take 400 ms (a debug build's
/// `QUARZ_TEST_SLOW_LOOKUP`): with two lookup threads they run two at a
/// time, so they take three rounds; with six, one (#1128).
#[cfg(debug_assertions)]
#[test]
fn name_resolution_takes_at_most_its_threads() {
    let src = "require \"socket\"\nt0 = Time.monotonic\n\
               ts = (1..6).map { |_| Task.spawn { Socket.getaddrinfo(\"localhost\", 80).size } }\n\
               ts.each { |t| t.await }\nputs (Time.monotonic - t0).to_ms\n";
    let ms = |threads: &str| -> u64 {
        let (code, out, err) = run_with_env(
            &format!("lookup-slots-{threads}"),
            src,
            &[
                ("QUARZ_LOOKUP_THREADS", threads),
                ("QUARZ_TEST_SLOW_LOOKUP", "400"),
            ],
        );
        assert_eq!(code, 0, "{err}");
        out.trim().parse().unwrap()
    };
    let two = ms("2");
    assert!(two >= 1200, "two threads, six lookups of 400 ms: {two} ms");
    let six = ms("6");
    assert!(six < 1200, "six threads, six lookups of 400 ms: {six} ms");
}

/// A lookup waiting for the only lookup thread, whose task a timeout
/// cancels, is dropped unrun: the thread then has nothing to resolve
/// for it (#1128).
#[cfg(debug_assertions)]
#[test]
fn a_cancelled_lookup_waiting_for_a_thread_is_dropped() {
    let (code, out, err) = run_with_env(
        "lookup-dropped",
        "require \"socket\"\n\
         a = Task.spawn { Socket.getaddrinfo(\"localhost\", 80).size }\n\
         Task.sleep(50.ms)\n\
         begin\n  Task.timeout(100.ms) { Socket.getaddrinfo(\"localhost\", 80).size }\n\
         rescue Task::Timeout\n  puts \"timed out\"\nend\n\
         a.await\nTask.sleep(500.ms)\nputs \"done\"\n",
        &[
            ("QUARZ_LOOKUP_THREADS", "1"),
            ("QUARZ_TEST_SLOW_LOOKUP", "600"),
        ],
    );
    assert_eq!((code, out.as_str()), (0, "timed out\ndone\n"), "{err}");
    assert_eq!(
        err.matches("quarz: dropped a cancelled helper job").count(),
        1,
        "{err}"
    );
}

/// A helper thread that cannot be started (`QUARZ_TEST_HELPER_SPAWNS`
/// lets a debug build start only so many): while the pool has another,
/// the job waits for it; with none, the task gets a `SystemCallError`,
/// where the process used to panic (#1128).
#[cfg(debug_assertions)]
#[test]
fn a_helper_thread_that_cannot_start_is_an_error_not_a_panic() {
    let (code, out, err) = run_with_env(
        "helper-spawn",
        "require \"socket\"\nFile.write(\"a.txt\", \"abc\")\n\
         ts = (1..4).map { |_| Task.spawn { File.read(\"a.txt\") } }\n\
         puts ts.map { |t| t.await }.join(\" \")\n\
         begin\n  Socket.getaddrinfo(\"localhost\", 80)\n\
         rescue SystemCallError => e\n  puts \"#{e.class}: #{e.message}\"\nend\n",
        &[("QUARZ_TEST_HELPER_SPAWNS", "1")],
    );
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "abc abc abc abc\n\
             SystemCallError: start a helper thread: Resource temporarily unavailable (os error 11)\n"
        ),
        "{err}"
    );
}

/// A job that panics on its helper thread ends the program with status
/// 101, as a panic on a worker does: left alone, the thread ended and
/// the task waiting for the job's result stayed parked for good (#1156).
/// (What the program wrote to standard output is not flushed: the
/// process ends at once, as on a worker's panic.)
#[cfg(debug_assertions)]
#[test]
fn a_helper_job_that_panics_ends_the_program() {
    let (code, out, err) = run_with_env(
        "helper-panic",
        "puts \"before\"\nFile.write(\"a.txt\", \"x\")\nputs \"after\"\n",
        &[("QUARZ_TEST_PANIC_JOB", "1")],
    );
    assert_eq!(code, 101, "{out}{err}");
    assert!(
        err.contains("a helper thread's job panicked (QUARZ_TEST_PANIC_JOB)"),
        "{err}"
    );
}

/// A job submitted while another worker's thread is still starting gets
/// a thread of its own: it is not queued behind the starting one's job.
/// Here the first job reads a FIFO and ends only when the second writes
/// it, so one thread for both never ends (#1128, review round 1). Two
/// workers, a spawn that takes 300 ms, the write 100 ms after the read.
#[cfg(debug_assertions)]
#[test]
fn a_job_submitted_while_a_helper_starts_gets_its_own() {
    let (code, out, err) = run_with_env_in(
        "helper-starting",
        "a = Task.spawn { File.read(\"fifo\") }\n\
         b = Task.spawn { Task.sleep(100.ms); File.write(\"fifo\", \"through\"); nil }\n\
         b.await\nputs a.await\n",
        &[("QUARZ_THREADS", "2"), ("QUARZ_TEST_SPAWN_DELAY", "300")],
        |dir| {
            let made = std::process::Command::new("mkfifo")
                .arg(dir.join("fifo"))
                .status();
            assert!(made.unwrap().success());
        },
    );
    assert_eq!((code, out.as_str()), (0, "through\n"), "{err}");
}

/// A job queued while the pool's only thread is still starting, whose
/// own start fails, is not left without a thread when that one fails
/// too: both tasks get the error (#1128, review round 1). Two workers, no
/// start allowed, each taking 300 ms; the second lookup 100 ms after the
/// first.
#[cfg(debug_assertions)]
#[test]
fn jobs_queued_on_a_starting_helper_fail_with_it() {
    let (code, out, err) = run_with_env(
        "helper-start-fails",
        "require \"socket\"\n\
         def look(wait: Duration) -> String\n  Task.sleep(wait)\n  Socket.getaddrinfo(\"localhost\", 80)\n  \"resolved\"\n\
         rescue SystemCallError => e\n  e.message\nend\n\
         a = Task.spawn { look(0.ms) }\nb = Task.spawn { look(100.ms) }\nputs a.await\nputs b.await\n",
        &[
            ("QUARZ_THREADS", "2"),
            ("QUARZ_TEST_SPAWN_DELAY", "300"),
            ("QUARZ_TEST_HELPER_SPAWNS", "0"),
        ],
    );
    let failed = "start a helper thread: Resource temporarily unavailable (os error 11)\n";
    assert_eq!((code, out), (0, format!("{failed}{failed}")), "{err}");
}

#[test]
fn arguments() {
    expect("puts ARGV.inspect", "[]\n");
    let (code, out) = run("puts ARGV.inspect, ARGV.size", &["x", "y"]);
    assert_eq!((code, out.as_str()), (0, "[\"x\", \"y\"]\n2\n"));
}

#[test]
fn standard_output() {
    expect(
        "STDOUT.puts \"to stdout\"\nSTDOUT.print \"a\", \"b\\n\"\nprint 1, 2\nputs\np 1, \"s\"",
        "to stdout\nab\n12\n1\n\"s\"\n",
    );
}

/// What a program printed before it waits reaches a pipe while it
/// waits, not at its end (#1726): the scheduler writes standard output
/// out when it has nothing to run, with one worker and with several.
#[test]
fn standard_output_is_written_out_when_the_program_waits() {
    use std::io::BufRead;
    for threads in ["1", "4"] {
        let dir = std::env::temp_dir().join(format!(
            "quarz-run-written-out-{threads}-{}",
            std::process::id()
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("main.qz");
        std::fs::write(&file, "puts \"before\"\nsleep 60.seconds\nputs \"after\"\n").unwrap();
        let mut child = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
            .arg("run")
            .arg(&file)
            .env("QUARZ_THREADS", threads)
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::null())
            .spawn()
            .unwrap();
        let stdout = child.stdout.take().unwrap();
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let mut line = String::new();
            let _ = std::io::BufReader::new(stdout).read_line(&mut line);
            let _ = tx.send(line);
        });
        let line = rx.recv_timeout(std::time::Duration::from_secs(30));
        let _ = child.kill();
        let _ = child.wait();
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(line.as_deref(), Ok("before\n"), "QUARZ_THREADS={threads}");
    }
}

/// The server's default report of a handler's error, on STDERR, names
/// the method and the path as sent, still encoded (a decoded `%0a` would
/// forge a line), but not the query, which may carry a token.
#[test]
fn http_errors_are_reported_without_the_query() {
    let dir = std::env::temp_dir().join(format!("quarz-run-http-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("report.qz");
    std::fs::write(
        &path,
        r#"require "http"
h = HTTP.handler { |req| raise "boom" }
s = HTTP::Server.new(h, host: "127.0.0.1", port: 0)
port = s.local_address.port
Task.scope do |scope|
  scope.spawn { s.serve }
  ["/a/b?token=secret", "/x%0d%0aforged%3Fa?b"].each do |target|
    Task.timeout(10.seconds) do
      Socket.tcp("127.0.0.1", port) do |c|
        c.write("GET #{target} HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n")
        puts c.read.lines[0].chomp
      end
    end
  end
  s.shutdown
end
"#,
    )
    .unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .arg("run")
        .arg(&path)
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "HTTP/1.1 500 Internal Server Error\n".repeat(2)
    );
    assert_eq!(
        stderr,
        "HTTP::Server (GET /a/b): RuntimeError: boom\n\
         HTTP::Server (GET /x%0d%0aforged%3Fa): RuntimeError: boom\n"
    );
}

/// `CommandLine.parse(ARGV)` ends the program on a mistake, with the
/// error, the usage and a pointer to `--help` on STDERR and the status
/// 2, and on `--help` with the help on STDOUT and the status 0.
#[test]
fn command_line_parse_exits_on_a_mistake_and_on_help() {
    let dir = std::env::temp_dir().join(format!("quarz-run-cl-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("tool.qz");
    std::fs::write(
        &path,
        r#"require "command_line"

class Tool < CommandLine
  option :jobs, Int, short: "j", default: 1, help: "workers"
end

puts "jobs=#{Tool.parse(ARGV).jobs}"
"#,
    )
    .unwrap();
    let run = |args: &[&str]| {
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
            .arg("run")
            .arg(&path)
            .args(args)
            .output()
            .unwrap();
        (
            out.status.code(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    };
    let ok = run(&["-j3"]);
    let mistake = run(&["--jobs=many"]);
    let help = run(&["--help"]);
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(ok, (Some(0), "jobs=3\n".to_string(), String::new()));
    assert_eq!(
        mistake,
        (
            Some(2),
            String::new(),
            "tool: option '--jobs': 'many' is not an integer\n\
             usage: tool [options]\n\
             Try 'tool --help' for more information.\n"
                .to_string()
        )
    );
    assert_eq!(
        help,
        (
            Some(0),
            "usage: tool [options]\n\
             \n\
             Options:\n  \
             -j, --jobs=JOBS  workers (default: 1)\n  \
             -h, --help       print this help and exit\n"
                .to_string(),
            String::new()
        )
    );
}

/// #1455's decision (n): a module type's falsy branch, which `nil` reaches
/// when a scoped extension elsewhere makes `Nil` the module, is checked
/// (the value stays an `Mo` there) and its calls are resolved, so the
/// program runs right, interpreted and compiled alike. (Before #1455 the
/// branch was taken as dead and left unchecked, and #1333 lowered its call
/// as a `Dead` call that raised an internal error when reached: this was
/// that error's test, with #1455's shape.)
#[test]
fn a_module_types_falsy_branch_runs_under_a_scoped_extension() {
    let src = "module Sc\n  module Mo\n    def tag(s: String) -> String = \"tag\" + s\n  end\n  extension Nil\n    include Mo\n  end\nend\ndef f(o: Sc::Mo) -> String\n  if o\n    o.tag(\"a\")\n  else\n    o.tag(\"b\")\n  end\nend\nx: Object = nil\nif x.is_a?(Sc::Mo)\n  puts f(x)\nend\n";
    for (status, out, err) in run_both("falsy_module_branch", src) {
        assert_eq!(status, Some(0), "{err}");
        assert_eq!(out, "tagb\n", "{err}");
    }
}

/// `src` run interpreted and compiled from a temporary directory:
/// (status, stdout, stderr) for each.
fn run_both(name: &str, src: &str) -> Vec<(Option<i32>, String, String)> {
    let dir = std::env::temp_dir().join(format!("quarz-run-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{name}.qz"));
    std::fs::write(&path, src).unwrap();
    let exe = dir.join(name);
    let built = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .arg("build")
        .arg("-o")
        .arg(&exe)
        .arg(&path)
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let ran = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .arg("run")
        .arg(&path)
        .output()
        .unwrap();
    let compiled = std::process::Command::new(&exe).output().unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    [ran, compiled]
        .into_iter()
        .map(|o| {
            (
                o.status.code(),
                String::from_utf8_lossy(&o.stdout).into_owned(),
                String::from_utf8_lossy(&o.stderr).into_owned(),
            )
        })
        .collect()
}

/// A `deinitialize` that waits when a constant is first used runs before
/// the constant's initializer starts, not at a call's end inside it,
/// where its use of the constant was "used by its own initializer"
/// (#2065, docs/03 §4), on both back ends:
/// - `stack`: a top-level value's, held back by a stack exhaustion, when
///   an `at_exit` block first uses `NAME`, before any call of the block
///   ends (a call's end would run the queue, and hide the point), with a
///   temporary alive across the point (the literal before it in the
///   array, under the tests' `QUARZ_VERIFY=moves`);
///   the `deinitialize` uses `NAME` itself, which evaluates it there,
///   and the block's use reads the value: one `initializer`;
/// - `task`: a discarded task's value held by a top-level `if` (#2222's
///   route, which failed under `quarz run` only);
/// - `other`: another task's `deinitialize` while the initializer's task
///   sleeps inside it waits for the constant, as before;
/// - `inside`: an object the initializer itself releases, whose
///   `deinitialize` uses the constant: an error still, as any use of a
///   constant by its own initializer.
///
/// (`task` and `other` print in one order because their task runs on the
/// main task's worker: the tests run with `QUARZ_THREADS=1`,
/// `.cargo/config.toml`.)
#[test]
fn a_waiting_deinitialize_runs_before_a_constants_initializer_starts() {
    let stack = "class D\n  def deinitialize\n    puts \"fin #{NAME}\"\n  end\nend\n\
def name_of -> String\n  puts \"initializer\"\n  \"n\".upcase\nend\nNAME = name_of\n\
at_exit { puts [\"a string of the heap, a temporary\", NAME].join(\": \") }\n\
t = D.new\ndef rec(n: Int) -> Int\n  rec(n + 1) + 1\nend\nrec(0)\n";
    let task = "class Loud\n  include Shareable\n  @n: Int\n  def initialize(@n: Int); end\n\
  def deinitialize\n    puts \"deinit #{@n} #{OTHER}\"\n  end\nend\n\
def other_of -> String\n  puts \"initializer\"\n  \"o\".upcase\nend\nOTHER = other_of\n\
if ARGV.size == 0\n  Task.spawn { Loud.new(40) }\nend\nTask.sleep(50.ms)\nputs \"after #{OTHER}\"\n";
    let other = "class Loud\n  include Shareable\n  def deinitialize\n    puts \"deinit #{SLOW}\"\n  end\nend\n\
def slow -> Int\n  Task.sleep(100.ms)\n  5\nend\nSLOW = slow\n\
t = Task.spawn do\n  Task.sleep(20.ms)\n  Loud.new\n  nil\nend\nputs SLOW\nt.await\n";
    let inside = "class D\n  def deinitialize\n    puts \"fin #{LATE}\"\n  end\nend\n\
def make -> Int\n  D.new\n  7\nend\nLATE = make + 1\nputs LATE\n";
    let own = "is used by its own initializer";
    // (name, the program, status, standard output, what standard error
    // holds, whether it holds the refusal of a constant's own use)
    let rows = [
        ("stack", stack, 1, "initializer\nfin N\na string of the heap, a temporary: N\n", "SystemStackError", false),
        ("task", task, 0, "initializer\ndeinit 40 O\nafter O\n", "", false),
        ("other", other, 0, "5\ndeinit 5\n", "", false),
        (
            "inside",
            inside,
            0,
            "8\n",
            "warning: deinitialize raised RuntimeError: constant `LATE` is used by its own initializer",
            true,
        ),
    ];
    for (name, src, status, out, err, refused) in rows {
        for (code, o, e) in run_both(&format!("const-first-use-{name}"), src) {
            assert_eq!(code, Some(status), "{name}: {e}");
            assert_eq!(o, out, "{name}: {e}");
            assert!(e.contains(err), "{name}: {e}");
            assert_eq!(e.contains(own), refused, "{name}: {e}");
        }
    }
}

const DEINIT_R: &str = "class R\n  @name: String\n  def initialize(@name: String); end\n  def name -> String = @name\n  def deinitialize -> Void\n    puts \"fin #{@name}\"\n  end\nend\ndef noop(&blk: () -> Void) -> Void\n  blk.call\nend\n";

/// A method left by an exception nobody catches: its local is finalized
/// as the exception leaves it, before `at_exit` and the program's end
/// (docs/03 §4, #1232).
#[test]
fn an_uncaught_exception_finalizes_the_methods_it_leaves() {
    let src = format!(
        "{DEINIT_R}at_exit {{ puts \"at_exit\" }}\ndef boom -> Int\n  a = R.new(\"boom\")\n  noop {{ }}\n  raise TypeError, \"uncaught\"\nend\nboom\n"
    );
    for (code, out, err) in run_both("uncaught", &src) {
        assert_eq!(code, Some(1));
        assert_eq!(out, "fin boom\nat_exit\n");
        assert!(err.contains("TypeError: uncaught"), "{err}");
    }
}

/// How the top level ends, and when what it holds is finalized (docs/03
/// §4, #2028). An exception nobody catches ends the top level's scope:
/// its values go before the report (all on stderr here, to see the order)
/// and before `at_exit`, as on a normal end.
///
/// So does a variable a lambda captured, which §4 ends with the top
/// level (both back ends kept it until after `at_exit`, #2035: compiled
/// code's top level ends in the same `run_top_level`).
///
/// An `exit` ends the top level the same way: the values first, then
/// `at_exit`, on both back ends (#2062; the interpreter ran `at_exit`
/// first, and so did compiled code for a variable a lambda captured).
/// `leave` is small enough to be copied into the top level,
/// where its local is one of the top level's values (#2026).
#[test]
fn the_top_level_finalizes_what_it_holds_before_an_uncaught_exception_is_reported() {
    let pre = "class R\n  @name: String\n  def initialize(@name: String); end\n  def name -> String = @name\n  def deinitialize -> Void\n    STDERR.puts \"fin #{@name}\"\n  end\nend\ndef boom(n: Int) -> Int = 10 / n\nSTDERR.puts \"start\"\nat_exit { STDERR.puts \"at_exit\" }\nt = R.new(\"top\")\n";
    // (name, the rest of the program, status, the lines of the
    // interpreter, those of compiled code when they differ)
    let rows: [(&str, &str, i32, &str, Option<&str>); 7] = [
        ("normal", "STDERR.puts \"end\"\n", 0, "start|end|fin top|at_exit", None),
        (
            "uncaught",
            "boom(0)\n",
            1,
            "start|fin top|ZeroDivisionError: divided by 0|at_exit",
            None,
        ),
        (
            "pass",
            "[1].each do |x|\n  r = R.new(\"pass\")\n  boom(0)\nend\n",
            1,
            "start|fin pass|fin top|ZeroDivisionError: divided by 0|at_exit",
            None,
        ),
        (
            "exit",
            "exit(3)\n",
            3,
            "start|fin top|at_exit",
            None,
        ),
        (
            "exitin",
            "def leave(n: Int) -> Int\n  l = R.new(\"local\")\n  exit(3) if n == 0\n  1\nend\nleave(0)\n",
            3,
            "start|fin local|fin top|at_exit",
            None,
        ),
        // (A captured variable is released with the frame, in
        // `run_top_level` on both back ends: compiled code ran `at_exit`
        // first here too.)
        (
            "exitcap",
            "c = -> { t.name }\nexit(3)\n",
            3,
            "start|fin top|at_exit",
            None,
        ),
        (
            "captured",
            "c = -> { t }\ndef deep(n: Int) -> Int\n  l = R.new(\"local\")\n  boom(n)\nend\ndeep(0)\n",
            1,
            "start|fin local|fin top|ZeroDivisionError: divided by 0|at_exit",
            None,
        ),
    ];
    for (name, rest, status, ran, compiled) in rows {
        let both = run_both(&format!("top-{name}"), &format!("{pre}{rest}"));
        for ((code, out, err), want) in both.into_iter().zip([ran, compiled.unwrap_or(ran)]) {
            assert_eq!(code, Some(status), "{name}: {err}");
            assert_eq!(out, "", "{name}");
            let mut lines: Vec<&str> = (err.lines())
                .filter(|l| !l.starts_with("    from "))
                .collect();
            // (The order among the values one flow releases is not
            // specified, #2060: `pass`, `exitin` and `captured` end two
            // scopes at once. What is: each is finalized before the
            // report and before `at_exit`.)
            for run in lines.chunk_by_mut(|a, b| a.starts_with("fin ") && b.starts_with("fin ")) {
                run.sort_unstable();
            }
            assert_eq!(lines.join("|"), want, "{name}");
        }
    }
}

/// A stack exhaustion's way out defers the queue (`Interp::defers_finalize`,
/// #1232): each frame's object is finalized once the error is rescued, at
/// a shallow depth, none at the depth the stack ran out at (where its
/// `deinitialize` would overflow again and be reported). `DONE` is
/// `MADE` + 1: the deepest frame made its object, then overflowed in
/// `MADE.update`.
#[test]
fn a_stack_exhaustion_defers_deinitialize_until_rescued() {
    let src = "MADE = Atom[Int].new(0)\nDONE = Atom[Int].new(0)\nclass W\n  def deinitialize -> Void\n    DONE.update { |c| c + 1 }\n  end\nend\ndef rec(n: Int) -> Int\n  w = W.new\n  MADE.update { |c| c + 1 }\n  rec(n + 1) + 1\nend\nbegin\n  rec(0)\nrescue SystemStackError\n  puts \"rescued\"\nend\nputs \"after\"\np DONE.get - MADE.get\n";
    for (code, out, err) in run_both("stack", src) {
        assert_eq!(code, Some(0), "{err}");
        assert_eq!(out, "rescued\nafter\n1\n");
        assert!(!err.contains("warning"), "{err}");
    }
}

/// A `deinitialize` that waits, run as a `Task.timeout` cancels its task
/// (#1232): it runs as the cancellation leaves the method, in the
/// cancelled task, so its wait raises `Task::Cancelled` at once (docs/04:
/// a wait in a cancelled task is interrupted), reported as a warning; the
/// timeout still ends promptly. (Before #1232 it ran later, in the task
/// that called `Task.timeout`, and completed.)
#[test]
fn a_waiting_deinitialize_in_a_cancelled_task_is_interrupted() {
    let src = "class W\n  @name: String\n  def initialize(@name: String); end\n  def deinitialize -> Void\n    puts \"deinit #{@name} start\"\n    Task.sleep(5.ms)\n    puts \"deinit #{@name} done\"\n  end\nend\ndef noop(&blk: () -> Void) -> Void\n  blk.call\nend\ndef hold -> Void\n  w = W.new(\"held\")\n  noop { }\n  Task.sleep(1.second)\n  puts \"not reached\"\nend\nbegin\n  Task.timeout(10.ms) { hold }\nrescue Task::Timeout\n  puts \"timed out\"\nend\nputs \"after\"\n";
    for (code, out, err) in run_both("cancel", src) {
        assert_eq!(code, Some(0), "{err}");
        assert_eq!(out, "deinit held start\ntimed out\nafter\n");
        assert!(
            err.contains("warning: deinitialize raised Task::Cancelled"),
            "{err}"
        );
    }
}

/// During a `Task.timeout` unwind a `deinitialize` meets a wait as the
/// method's own `ensure` does (docs/04, #1232): an `ensure`'s sleep is
/// interrupted, one inside `Task.uncancellable` completes, and so does a
/// `deinitialize`'s inside `Task.uncancellable`, before the timeout
/// returns.
#[test]
fn a_deinitialize_meets_a_cancellation_as_an_ensure_does() {
    let src = "class W\n  def deinitialize -> Void\n    puts \"deinit start\"\n    Task.uncancellable { Task.sleep(5.ms) }\n    puts \"deinit done\"\n  end\nend\ndef noop(&blk: () -> Void) -> Void\n  blk.call\nend\ndef ens -> Void\n  begin\n    Task.sleep(1.second)\n  ensure\n    puts \"ensure start\"\n    begin\n      Task.sleep(5.ms)\n      puts \"ensure done\"\n    rescue Task::Cancelled\n      puts \"ensure interrupted\"\n    end\n  end\nend\ndef ens_unc -> Void\n  begin\n    Task.sleep(1.second)\n  ensure\n    Task.uncancellable { Task.sleep(5.ms) }\n    puts \"uncancellable ensure done\"\n  end\nend\ndef deinit_unc -> Void\n  w = W.new\n  noop { }\n  Task.sleep(1.second)\nend\n[:ens, :ens_unc, :deinit_unc].each do |which|\n  begin\n    Task.timeout(10.ms) do\n      case which\n      when :ens then ens\n      when :ens_unc then ens_unc\n      else deinit_unc\n      end\n    end\n  rescue Task::Timeout\n    puts \"timed out #{which}\"\n  end\nend\n";
    for (code, out, err) in run_both("ensure_cancel", src) {
        assert_eq!(code, Some(0), "{err}");
        assert_eq!(
            out,
            "ensure start\nensure interrupted\ntimed out ens\nuncancellable ensure done\ntimed out ens_unc\ndeinit start\ndeinit done\ntimed out deinit_unc\n"
        );
    }
}

/// A `return` from a kept block called after its method returned has no
/// method to leave: the program ends with an error that says so.
#[test]
fn a_return_from_a_block_whose_method_returned() {
    let dir = std::env::temp_dir().join(format!("quarz-run-late-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("late.qz");
    std::fs::write(
        &path,
        r#"class K
  var @b: ((Int) -> Int)? = nil
  def keep(&b: (Int) -> Int) -> Void
    @b = b
  end
  def fire -> Int
    if (b = @b)
      b.call(1)
    else
      0
    end
  end
end
def m(k: K) -> Int
  k.keep { |x| return x + 12 }
  0
end
k = K.new
p m(k)
p k.fire
"#,
    )
    .unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .arg("run")
        .arg(&path)
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(String::from_utf8_lossy(&out.stdout), "0\n");
    assert!(
        String::from_utf8_lossy(&out.stderr).contains(
            "RuntimeError: `return` from a block whose method or lambda has already returned"
        ),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

/// A `break` from a kept block called after its call returned has no
/// call to leave, also when the block is passed on to a method that
/// yields to it: only the call the block was written at ends with its
/// `break` (#1237), so the program ends with the error, interpreted and
/// compiled.
#[test]
fn a_break_from_a_block_whose_call_returned_passed_on() {
    let dir = std::env::temp_dir().join(format!("quarz-run-late-break-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("late.qz");
    std::fs::write(
        &path,
        r#"class K
  var @b: ((Int) -> Int)? = nil
  def keep(&b: (Int) -> Int) -> Void
    @b = b
  end
  def run(&b: (Int) -> Int) -> Int
    yield 1
  end
  def fire -> Int
    if (b = @b)
      run(&b) + 100
    else
      0
    end
  end
end
def m(k: K) -> Int
  k.keep { |x| break x + 12 }
  0
end
k = K.new
p m(k)
p k.fire
"#,
    )
    .unwrap();
    let exe = dir.join("late");
    let built = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .arg("build")
        .arg("-o")
        .arg(&exe)
        .arg(&path)
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let ran = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .arg("run")
        .arg(&path)
        .output()
        .unwrap();
    let compiled = std::process::Command::new(&exe).output().unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    for out in [ran, compiled] {
        assert_eq!(out.status.code(), Some(1));
        assert_eq!(String::from_utf8_lossy(&out.stdout), "0\n");
        assert!(
            String::from_utf8_lossy(&out.stderr)
                .contains("RuntimeError: `break` from a block whose call has already returned"),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

/// The prelude's share of the runtime's tables comes from the snapshot
/// made when `quarz` was built, for a program that changes none of it
/// (#551), and is made at start-up otherwise; a debug build (this test's
/// `quarz`) compares the two every time it takes it. Seen through the
/// debug-only log `QUARZ_PRELUDE_SNAPSHOT_LOG`. "The prelude's" is by id
/// (the snapshot's first classes, methods and extensions), not by file:
/// a cog's root module has file 0, and it and what a program's
/// statements or declarations make all have ids past the prelude's. (A method generated into
/// a prelude class cannot be written: `def_method` generates into the
/// class whose `Meta::ClassDef` a statement runs on, a program's.)
#[test]
fn the_prelude_snapshot_is_taken_only_where_nothing_changes_it() {
    let dir = std::env::temp_dir().join(format!("quarz-prelude-snapshot-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let cases = [
        ("plain", "puts 1\n", &[][..], "taken, compared"),
        (
            "class",
            "module M\n  extension String\n    def shout -> String = upcase\n  end\nend\nputs 1\n",
            &[][..],
            "refused: prelude_unchanged",
        ),
        (
            "module",
            "module M\n  extension Comparable[T]\n    def same?(o: T) -> Bool = true\n  end\nend\nputs 1\n",
            &[][..],
            "refused: prelude_unchanged",
        ),
        ("off", "puts 1\n", &[("QUARZ_NO_PRELUDE_CACHE", "1")][..], "none"),
        // Programs started from a precompiled std set (#1115): the
        // prelude's ids come first there too.
        ("command_line", "require \"command_line\"\nputs 1\n", &[][..], "taken, compared"),
        ("json", "require \"json\"\nputs 1\n", &[][..], "taken, compared"),
        ("test", "require \"test\"\nputs 1\n", &[][..], "taken, compared"),
    ];
    for (name, src, env, expected) in cases {
        let file = dir.join(format!("{name}.qz"));
        let log = dir.join(format!("{name}.log"));
        std::fs::write(&file, src).unwrap();
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
            .arg("run")
            .arg(&file)
            .env("QUARZ_NO_CACHE", "1")
            .env("QUARZ_PRELUDE_SNAPSHOT_LOG", &log)
            .envs(env.iter().copied())
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{name}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout), "1\n", "{name}");
        let logged = std::fs::read_to_string(&log).unwrap_or_default();
        assert!(
            !logged.is_empty() && logged.lines().all(|l| l == expected),
            "{name}: expected every start-up to log {expected:?}, got {logged:?}"
        );
    }
    // Methods made rather than declared, a `def_method`'s and a `data`
    // type's and an `attr_reader`'s, all of the program's classes: taken.
    std::fs::write(
        dir.join("lib.qz"),
        "class Base\n  static def self.gen -> Void\n    def_method(:made) { 7 }\n  end\nend\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("made.qz"),
        "require_relative \"lib\"\ndata P = (x: Int)\nclass App < Base\n  gen\n  attr_reader :y\n  @y: Int = 1\nend\np App.new.made + P.new(1).x\n",
    )
    .unwrap();
    let log = dir.join("made.log");
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .arg("run")
        .arg(dir.join("made.qz"))
        .env("QUARZ_NO_CACHE", "1")
        .env("QUARZ_PRELUDE_SNAPSHOT_LOG", &log)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "made: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), "8\n");
    let logged = std::fs::read_to_string(&log).unwrap_or_default();
    assert!(
        !logged.is_empty() && logged.lines().all(|l| l == "taken, compared"),
        "made: {logged:?}"
    );
    // A library cog: its root module is made, not declared in a file
    // (file 0), and is no prelude class (its id is past the prelude's):
    // the snapshot is taken.
    let cog = dir.join("tiny");
    std::fs::create_dir_all(cog.join("src")).unwrap();
    std::fs::write(
        cog.join("Cog.toml"),
        "[cog]\nname = \"tiny\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    std::fs::write(
        cog.join("src/tiny.qz"),
        "class Tiny\n  def x -> Int = 1\nend\n",
    )
    .unwrap();
    let log = dir.join("cog.log");
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .arg("check")
        .current_dir(&cog)
        .env("QUARZ_NO_CACHE", "1")
        .env("QUARZ_PRELUDE_SNAPSHOT_LOG", &log)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "cog: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let logged = std::fs::read_to_string(&log).unwrap_or_default();
    assert!(
        !logged.is_empty() && logged.lines().all(|l| l == "taken, compared"),
        "cog: {logged:?}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// The run-time tables hash with keys chosen per process (#1124), so that
/// keys prepared in advance do not collide: two runs hash one string
/// apart, and alike only under one `QUARZ_HASH_SEED`. A debug build's
/// `QUARZ_TEST_TABLE_HASH` prints the hash.
#[cfg(debug_assertions)]
#[test]
fn tables_hash_with_keys_of_the_process() {
    let dir = std::env::temp_dir().join(format!("quarz-table-hash-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("main.qz");
    std::fs::write(&file, "h = {\"key\" => 1}\nputs h[\"key\"]\n").unwrap();
    let hash = |seed: Option<&str>| -> String {
        let mut cmd = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"));
        cmd.arg("run")
            .arg(&file)
            .env("QUARZ_TEST_TABLE_HASH", "key")
            .env_remove("QUARZ_HASH_SEED");
        if let Some(seed) = seed {
            cmd.env("QUARZ_HASH_SEED", seed);
        }
        let out = cmd.output().unwrap();
        assert_eq!(String::from_utf8_lossy(&out.stdout), "1\n");
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        let line = err
            .lines()
            .find(|l| l.starts_with("quarz: table hash "))
            .unwrap_or_else(|| panic!("{err}"));
        line.to_string()
    };
    let (a, b) = (hash(None), hash(None));
    assert_ne!(a, b, "two processes with random keys");
    assert_eq!(hash(Some("7")), hash(Some("7")));
    assert_ne!(hash(Some("7")), hash(Some("8")));
    let _ = std::fs::remove_dir_all(&dir);
}

/// `quarz --version` prints Cargo's version of the workspace, which a
/// release tag (`v` and the version) names too, and the commit it was
/// built from when built from a checkout (#449).
#[test]
fn version_prints_the_cargo_version() {
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
        .arg("--version")
        .output()
        .expect("quarz");
    assert!(out.status.success());
    let text = String::from_utf8_lossy(&out.stdout);
    let rest = text
        .strip_prefix(&format!("quarz {}", env!("CARGO_PKG_VERSION")))
        .unwrap_or_else(|| panic!("{text}"));
    let commit = rest.strip_prefix(" (").and_then(|r| r.strip_suffix(")\n"));
    assert!(
        rest == "\n"
            || commit.is_some_and(|c| c.len() == 12 && c.chars().all(|c| c.is_ascii_hexdigit())),
        "{text}"
    );
}

/// What runs does not depend on the checker's cache (#554): the lowering
/// takes every extension's include, not the ones active where it ran, so a
/// warm cache lowers a program as a cold one does. Each program runs with
/// the cache off, cold, then warm.
#[test]
fn an_extensions_include_dispatches_alike_with_a_warm_cache() {
    let dir = std::env::temp_dir().join(format!("quarz-warm-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let fixtures = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures");
    let programs: Vec<(String, std::path::PathBuf)> = vec![
        // (#1533: a module's method over a superclass's with a body is
        // refused at the include; the cell moved to quarz-types' check.rs.)
        // An abstract method only an extension's module implements.
        (
            "abstract".into(),
            "abstract class EB\n  def initialize; end\n  abstract def m(x: Int) -> String\nend\nmodule EM\n  def m(x: Int) -> String = \"em\"\nend\nclass EC < EB\n  def initialize; end\nend\nextension EC\n  include EM\nend\ndef e(x: EB) -> String = x.m(1)\nputs e(EC.new)\n".into(),
        ),
    ]
    .into_iter()
    .map(|(name, src): (String, String)| {
        let path = dir.join(format!("{name}.qz"));
        std::fs::write(&path, src).unwrap();
        (name, path)
    })
    .chain(
        [
            "override_matrix",
            "conditional_extension_own_override",
            "conditional_extension_include_dispatch",
            "scoped_extension_include_dispatch",
            "scoped_extension_by_name",
            "extension_witness_by_name",
            "extension_optional_hook",
            "resolution_matrix",
            "extension_include_order",
            "extension_conformance_is_a",
            "extension_witness_order",
            "module_class_side",
            "extension_witness_three",
            "superclass_scoped_extension_order",
            "superclass_scoped_extension_using",
            "scoped_extensions_not_ambiguous",
            "scoped_extensions_super_order",
            "scoped_extensions_symbol_union",
            "class_call_scoped_extension",
            "class_call_scoped_extension_file",
            "super_other_extensions",
            "scoped_extension_after_own",
            "scoped_extension_after_own_file",
            "super_past_abstract",
            // (A `Decimal`'s descriptor names `Decimal.parse`, #889.)
            "decimal_json",
        ]
        .iter()
        .map(|n| (n.to_string(), std::path::Path::new(fixtures).join(format!("{n}.qz")))),
    )
    .collect();
    let cache = dir.join("cache");
    for (name, path) in &programs {
        let run = |env: (&str, &str)| {
            let out = std::process::Command::new(env!("CARGO_BIN_EXE_quarz"))
                .arg("run")
                .arg(path)
                .env_remove("QUARZ_NO_CACHE")
                .env_remove("QUARZ_CACHE_DIR")
                .env(env.0, env.1)
                .output()
                .unwrap();
            assert!(
                out.status.success(),
                "{name}: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            String::from_utf8_lossy(&out.stdout).into_owned()
        };
        let off = run(("QUARZ_NO_CACHE", "1"));
        let cold = run(("QUARZ_CACHE_DIR", cache.to_str().unwrap()));
        let warm = run(("QUARZ_CACHE_DIR", cache.to_str().unwrap()));
        assert_eq!(off, cold, "{name}: cold");
        assert_eq!(off, warm, "{name}: warm");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// #1413's approximation, fixed by #1601: a range test tests the value's
/// class against `RtWorld::compares_with`, which cannot see a generic
/// class's type arguments, so another instantiation of the bound's class
/// would pass and the bound's `<=>` get it (`Box[Ver]#<=>` handing a `Wd`
/// to `Ver#<=>`). A range typed with such an element is refused a range
/// test at compile time.
#[test]
fn a_range_test_passes_another_instantiation_of_a_generic_class_1601() {
    let src = "class Box[T <: Comparable[T]]\n  include Comparable[Box[T]]\n  @v: T\n  def initialize(v: T)\n    @v = v\n  end\n  def v -> T = @v\n  def <=>(other: Box[T]) -> Int = @v <=> other.v\nend\n\
class Ver\n  include Comparable[Ver]\n  @n: Int\n  def initialize(n: Int)\n    @n = n\n  end\n  def n -> Int = @n\n  def <=>(other: Ver) -> Int = @n <=> other.n\nend\n\
class Wd\n  include Comparable[Wd]\n  @s: String\n  def initialize(s: String)\n    @s = s\n  end\n  def s -> String = @s\n  def <=>(other: Wd) -> Int = @s <=> other.s\nend\n\
r = Box[Ver].new(Ver.new(1))..Box[Ver].new(Ver.new(5))\n\
p r === Box[Ver].new(Ver.new(3))\n\
o: Object = Box[Wd].new(Wd.new(\"x\"))\n\
p r === o\n";
    let (code, out, err) = run_with_env("generic_range_1601", src, &[]);
    assert_ne!(code, 0, "{out}");
    assert_eq!(out, "");
    assert_eq!(
        err.matches(
            "a range of Box[Ver] cannot be tested: a value of its class need not be of type Box[Ver]"
        )
        .count(),
        2,
        "{err}"
    );
    // The same through a conditional extension's `Comparable` (its entry
    // assumes the bound): a `G[String]` would reach `G[Int]`'s `<=>`.
    let src = "class G[T]\n  @v: T\n  def initialize(@v: T)\n  end\n  def v -> T = @v\nend\n\
extension G[T <: Int]\n  include Comparable[G[T]]\n  def <=>(other: G[T]) -> Int = (@v + 0) <=> (other.v + 0)\nend\n\
r = G.new(1)..G.new(3)\np r.include?(G.new(2))\no: Object = G.new(\"x\")\np r === o\n";
    let (code, out, err) = run_with_env("conditional_range_1601", src, &[]);
    assert_ne!(code, 0, "{out}");
    assert_eq!(out, "");
    assert_eq!(
        err.matches("a range of G[Int] cannot be tested").count(),
        2,
        "{err}"
    );
}

/// #1413's route C6: `Test::Assertions#assert_includes` with a range
/// (std's `Test` needs its `static` statements, which the top-level
/// fixtures' harness does not run): a value the bounds cannot compare
/// with is not included.
#[test]
fn assert_includes_on_a_range_compares_through_the_bounds() {
    let src = "class Ver\n  include Comparable[Ver]\n  @n: Int\n  def initialize(n: Int)\n    @n = n\n  end\n  def n -> Int = @n\n  def <=>(other: Ver) -> Int = @n <=> other.n\nend\n\
class Check\n  include Test::Assertions\n  def initialize; end\n  def add_assertion; end\nend\n\
r = Ver.new(1)..Ver.new(5)\n\
Check.new.assert_includes(r, Ver.new(3))\n\
puts \"in\"\n\
o: Object = r\n\
puts(o === \"x\")\n";
    let (code, out, err) = run_with_env("assert_includes_1413", src, &[]);
    assert_eq!((code, out.as_str()), (0, "in\nfalse\n"), "{err}");
    // A range of a generic class: `assert_includes` takes the range as an
    // `Enumerable`, so it is not judged at compile time; the rows raise
    // (#1601).
    let src = "class Ver\n  include Comparable[Ver]\n  @n: Int\n  def initialize(n: Int)\n    @n = n\n  end\n  def n -> Int = @n\n  def <=>(other: Ver) -> Int = @n <=> other.n\nend\n\
class Box[T <: Comparable[T]]\n  include Comparable[Box[T]]\n  @v: T\n  def initialize(@v: T); end\n  def v -> T = @v\n  def <=>(other: Box[T]) -> Int = @v <=> other.v\nend\n\
class Check\n  include Test::Assertions\n  def initialize; end\n  def add_assertion; end\nend\n\
r = Box.new(Ver.new(1))..Box.new(Ver.new(5))\n\
Check.new.assert_includes(r, Box.new(Ver.new(3)))\n\
puts \"in\"\n";
    let (code, out, err) = run_with_env("assert_includes_1601", src, &[]);
    assert_ne!(code, 0, "{out}");
    assert_eq!(out, "");
    assert!(
        err.contains("TypeError")
            && err.contains("cannot test a Box against a range of Box here: its class does not tell whether `Box#<=>` takes it"),
        "{err}"
    );
}
