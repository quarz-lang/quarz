//! Checks of quarz-vm's task switching (`coro.rs`) and run loop
//! (`sched_checks`), the same on both back ends where they apply: natively (corosensei) with `cargo run -p quarz-wasm-harness`,
//! and on wasm32-wasip1 (Asyncify) under wasmtime through
//! `tools/wasm-run.sh`, the target's cargo runner (#1679).
//!
//! Each check prints `ok <name>` or panics; the process exits non-zero on
//! the first failure.

mod sched_checks;

// Under wasmtime there is no JSPI: the runtime must switch with Asyncify
// (a wasm build with quarz-vm-jspi in the same cargo invocation would
// unify quarz-vm's `jspi` feature in).
#[cfg(target_family = "wasm")]
const _: () = assert!(
    matches!(coro::SWITCH.as_bytes(), b"asyncify"),
    "the harness for wasm needs quarz-vm without `jspi`: build quarz-vm-jspi in a cargo invocation of its own"
);

use quarz_vm::coro::{self, Coro, Resumed, Suspender};
use std::cell::{Cell, RefCell};
use std::rc::Rc;

/// A small requested stack: the smallest area on wasm (64 KiB).
const SMALL: usize = 64 * 1024 * 64;

/// A task as the scheduler keeps one: its coroutine, and its suspender
/// once it has run (`TaskHandle::yielder`).
struct Task<R> {
    co: Coro<R>,
    suspender: Rc<Cell<*const Suspender>>,
}

/// A task running `body` on a stack of `stack_size`, entered as
/// `Scheduler::adopt`'s body does: its suspender and stack bounds become
/// the thread's.
fn spawn<R: 'static>(stack_size: usize, body: impl FnOnce() -> R + 'static) -> Task<R> {
    let suspender = Rc::new(Cell::new(std::ptr::null()));
    let kept = suspender.clone();
    let co = Coro::new(stack_size, move |s: &Suspender, ()| {
        kept.set(s as *const Suspender);
        let marker = 0u8;
        let base = std::hint::black_box(&marker) as *const u8 as usize;
        let (limit, range) = coro::bounds(base, stack_size);
        coro::enter(s, limit, range);
        body()
    });
    Task { co, suspender }
}

impl<R: 'static> Task<R> {
    fn resume(&mut self) -> Resumed<R> {
        coro::resume(&mut self.co, self.suspender.get(), 0, (0, usize::MAX))
    }

    /// Resume until the body returns; the number of suspensions.
    fn run(&mut self) -> (R, usize) {
        let mut n = 0;
        loop {
            match self.resume() {
                Resumed::Yield => n += 1,
                Resumed::Return(r) => return (r, n),
            }
        }
    }
}

/// Frames with data on the (shadow) stack, an indirect call per level,
/// and a suspension at the bottom when `suspend`.
#[inline(never)]
fn deep(task: u64, depth: u64, suspend: bool, ops: &[fn(u64, u64) -> u64; 2]) -> u64 {
    let frame: [u64; 8] = std::array::from_fn(|i| depth * 31 + i as u64 + task * 1000);
    let frame = std::hint::black_box(frame);
    if depth == 0 {
        if suspend {
            coro::suspend_raw();
        }
        return frame.iter().sum();
    }
    let below = deep(task, depth - 1, suspend, ops);
    let s: u64 = frame.iter().sum();
    ops[(task & 1) as usize](s, below)
}

const OPS: [fn(u64, u64) -> u64; 2] = [|a, b| a.wrapping_add(b), |a, b| a * b % 1_000_003];

fn task_body(t: u64, suspend: bool, log: Rc<RefCell<Vec<String>>>) -> u64 {
    let mut acc = t + 1;
    for step in 0..4 {
        // A heap value live across the suspension.
        let kept: Vec<u64> = std::iter::repeat_n(step, 3).collect();
        acc = acc.wrapping_add(deep(t, 6 + t, suspend, &OPS));
        log.borrow_mut()
            .push(format!("{t}:{step}:{acc}:{}", kept.len()));
    }
    acc
}

/// Three tasks interleave; each one's results equal a run without
/// switching.
fn switches_keep_frames() {
    let log = Rc::new(RefCell::new(Vec::new()));
    let mut tasks: Vec<Task<u64>> = (0..3)
        .map(|t| {
            let log = log.clone();
            spawn(SMALL, move || task_body(t, true, log))
        })
        .collect();
    let mut done = vec![None; tasks.len()];
    let mut switches = 0;
    while done.iter().any(|d| d.is_none()) {
        for (i, task) in tasks.iter_mut().enumerate() {
            if done[i].is_some() {
                continue;
            }
            match task.resume() {
                Resumed::Yield => switches += 1,
                Resumed::Return(r) => done[i] = Some(r),
            }
        }
    }
    let reference = Rc::new(RefCell::new(Vec::new()));
    let expected: Vec<u64> = (0..3)
        .map(|t| task_body(t, false, reference.clone()))
        .collect();
    let got: Vec<u64> = done.into_iter().map(|d| d.unwrap()).collect();
    assert_eq!(got, expected);
    assert_eq!(switches, 12);
    // Interleaved: task 1's first step before task 0's second.
    let log = log.borrow();
    assert!(log[1].starts_with("1:0:"), "{log:?}");
    let mut sorted = log.clone();
    sorted.sort();
    let mut reference = reference.borrow().clone();
    reference.sort();
    assert_eq!(sorted, reference);
}

/// A task runs another to its end, resuming it in a loop, and suspends
/// itself between the inner one's turns (strict nesting, as a
/// `Task.blocking` inside a task).
fn nested_resumes() {
    let mut outer = spawn(SMALL, || {
        let mut inner = spawn(SMALL, || {
            let mut n = 0u64;
            for i in 0..5 {
                n += deep(i, 4, true, &OPS);
            }
            n
        });
        let mut turns = 0;
        let r = loop {
            match inner.resume() {
                Resumed::Yield => {
                    turns += 1;
                    coro::suspend_raw(); // the outer task suspends too
                }
                Resumed::Return(r) => break r,
            }
        };
        (r, turns)
    });
    let ((r, turns), outer_switches) = outer.run();
    let expected: u64 = (0..5).map(|i| deep(i, 4, false, &OPS)).sum();
    assert_eq!(r, expected);
    assert_eq!(turns, 5);
    assert_eq!(outer_switches, 5);
}

/// Many tasks at once, each suspended several times.
fn many_tasks() {
    let n = 200;
    let mut tasks: Vec<Task<u64>> = (0..n)
        .map(|t| {
            spawn(SMALL, move || {
                let mut acc = 0;
                for _ in 0..3 {
                    acc += deep(t, 3, true, &OPS);
                }
                acc
            })
        })
        .collect();
    let mut total = 0;
    for task in tasks.iter_mut() {
        let (r, k) = task.run();
        assert_eq!(k, 3);
        total += r;
    }
    let expected: u64 = (0..n).map(|t| 3 * deep(t, 3, false, &OPS)).sum();
    assert_eq!(total, expected);
}

/// A suspended task can be dropped, and forgotten.
fn drop_and_forget_suspended() {
    for forget in [false, true] {
        let kept = Rc::new(());
        let k = kept.clone();
        let mut task = spawn(SMALL, move || {
            let _held = k;
            coro::suspend_raw();
            0u64
        });
        assert!(matches!(task.resume(), Resumed::Yield));
        if forget {
            task.co.forget();
        } else {
            drop(task);
        }
        // Natively a drop unwinds the task's stack (its `Rc` released);
        // on wasm the values on a dropped task's stack are leaked.
        let released = Rc::strong_count(&kept) == 1;
        let expect_released = !forget && cfg!(not(target_family = "wasm"));
        assert_eq!(released, expect_released, "forget: {forget}");
    }
}

/// Recursion inside a task reaches the stack limit (`stack_exhausted`)
/// before its stack ends.
fn stack_limit_is_reached() {
    #[inline(never)]
    fn down(n: u64) -> u64 {
        let pad = std::hint::black_box([n; 16]);
        if coro::stack_exhausted() {
            return n;
        }
        let r = down(n + 1);
        std::hint::black_box(&pad);
        r
    }
    let mut task = spawn(SMALL, || {
        assert!(!coro::stack_exhausted());
        down(0)
    });
    let (depth, _) = task.run();
    assert!(depth > 10, "depth {depth}");
}

fn main() {
    // (Extended on wasm.)
    #[cfg_attr(not(target_family = "wasm"), allow(unused_mut))]
    let mut checks: Vec<(&str, fn())> = vec![
        ("switches_keep_frames", switches_keep_frames),
        ("nested_resumes", nested_resumes),
        ("many_tasks", many_tasks),
        ("drop_and_forget_suspended", drop_and_forget_suspended),
        ("stack_limit_is_reached", stack_limit_is_reached),
        ("timers_wake_in_order", sched_checks::timers_wake_in_order),
        ("a_lone_waiter_is_idle", sched_checks::a_lone_waiter_is_idle),
    ];
    #[cfg(target_family = "wasm")]
    checks.extend([
        (
            "host_operations_complete",
            sched_checks::host_operations_complete as fn(),
        ),
        (
            "a_timer_and_a_host_operation",
            sched_checks::a_timer_and_a_host_operation,
        ),
    ]);
    for (name, check) in checks {
        check();
        println!("ok {name}");
    }
}
