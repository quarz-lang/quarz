//! Checks of the scheduler's run loop on both targets: timers, a
//! deadlock, and on wasm the loop's returns to the host (`Next::Wait`)
//! and host operations (#1679).

use quarz_vm::coro;
use quarz_vm::sched::{self, Next, Scheduler, TaskExit, TaskResult, TaskState, Workers};
use quarz_vm::value::Value;
use std::cell::RefCell;
use std::rc::Rc;
use std::time::Duration;

type Shared = Rc<RefCell<Scheduler>>;

fn scheduler() -> Shared {
    Rc::new(RefCell::new(Scheduler::new(0, Workers::new(1))))
}

/// Start a task running `body` (its result an `Int`).
fn spawn(s: &Shared, name: &str, body: impl FnOnce() -> i64 + 'static) {
    s.borrow_mut().spawn(
        Box::new(move || TaskExit::Result(TaskResult::Value(Value::Int(body())))),
        None,
        name.to_string(),
        64 * 1024 * 64,
    );
}

/// Inside a task: wait `after` (a timer wakes it).
fn sleep(s: &Shared, after: Duration) {
    {
        let mut sc = s.borrow_mut();
        let id = sc.current.expect("inside a task");
        sc.current_task().set_state(TaskState::Waiting);
        sc.add_timer(after, id);
    }
    coro::suspend_raw();
}

/// How a run of the loop ended.
#[derive(Debug, PartialEq)]
enum Ended {
    /// Nothing can run again.
    Idle,
    /// On wasm: the loop returned to the host.
    #[allow(dead_code)]
    Wait(Option<Duration>),
}

/// Run the loop until it is idle or, on wasm, returns to the host.
fn run(s: &Shared) -> Ended {
    loop {
        let next = s.borrow_mut().next_step();
        match next {
            Next::Run(task, mut co) => {
                let r = sched::resume(&task, &mut co);
                let _ = s.borrow_mut().after_resume(task, co, r);
            }
            Next::Idle => return Ended::Idle,
            #[cfg(target_family = "wasm")]
            Next::Wait(after) => return Ended::Wait(after),
            Next::Spawn(_) | Next::Stop | Next::Exit(_) => panic!("one worker, no exit"),
        }
    }
}

/// Run to the end, as a host with only timers would: on wasm, wait for
/// each deadline the loop returns, and call it again.
fn run_to_end(s: &Shared) -> Vec<Option<Duration>> {
    let mut waits = Vec::new();
    loop {
        match run(s) {
            Ended::Idle => return waits,
            Ended::Wait(after) => {
                waits.push(after);
                std::thread::sleep(after.expect("only timers here"));
            }
        }
    }
}

/// Timers wake their tasks in deadline order; on wasm the loop returns
/// to the host with each next deadline instead of sleeping.
pub fn timers_wake_in_order() {
    let s = scheduler();
    let order = Rc::new(RefCell::new(Vec::new()));
    for (i, ms) in [(0, 30u64), (1, 10), (2, 20)] {
        let (s2, order) = (s.clone(), order.clone());
        spawn(&s, &format!("t{i}"), move || {
            sleep(&s2, Duration::from_millis(ms));
            order.borrow_mut().push(i);
            i
        });
    }
    let waits = run_to_end(&s);
    assert_eq!(*order.borrow(), vec![1, 2, 0]);
    if cfg!(target_family = "wasm") {
        assert!(!waits.is_empty() && waits.len() <= 3, "{waits:?}");
        for w in &waits {
            let w = w.expect("a timer");
            assert!(w <= Duration::from_millis(30), "{w:?}");
        }
    } else {
        assert!(waits.is_empty());
    }
}

/// A task waiting with nothing to wake it: the loop is idle (the caller
/// reports the deadlock), on wasm too, rather than waiting for the host.
pub fn a_lone_waiter_is_idle() {
    let s = scheduler();
    let s2 = s.clone();
    spawn(&s, "stuck", move || {
        s2.borrow_mut().current_task().set_state(TaskState::Waiting);
        coro::suspend_raw();
        0
    });
    assert_eq!(run(&s), Ended::Idle);
}

/// On wasm: a task waits for a host operation; the loop returns to the
/// host with no deadline, and the completion wakes the task with its
/// result. A second completion, or one of an unknown number, is refused.
#[cfg(target_family = "wasm")]
pub fn host_operations_complete() {
    use quarz_vm::sched::HostResult;
    let s = scheduler();
    let op_cell = Rc::new(std::cell::Cell::new(u32::MAX));
    let got = Rc::new(RefCell::new(None));
    let (s2, op2, got2) = (s.clone(), op_cell.clone(), got.clone());
    spawn(&s, "fetch", move || {
        let op = {
            let mut sc = s2.borrow_mut();
            let id = sc.current.expect("inside a task");
            sc.current_task().set_state(TaskState::Waiting);
            sc.start_host_op(id)
        };
        op2.set(op);
        coro::suspend_raw();
        *got2.borrow_mut() = s2.borrow_mut().take_host_result(op);
        1
    });
    assert_eq!(run(&s), Ended::Wait(None));
    let op = op_cell.get();
    assert!(!s.borrow_mut().complete_host_op(
        op + 1,
        HostResult {
            status: 0,
            data: vec![]
        }
    ));
    let result = HostResult {
        status: 7,
        data: b"hi".to_vec(),
    };
    assert!(s.borrow_mut().complete_host_op(op, result.clone()));
    assert!(!s.borrow_mut().complete_host_op(op, result.clone()));
    assert_eq!(run(&s), Ended::Idle);
    assert_eq!(*got.borrow(), Some(result));
}

/// On wasm: a timer and a host operation at once. The loop returns with
/// the timer's deadline while the operation is pending, then with none.
#[cfg(target_family = "wasm")]
pub fn a_timer_and_a_host_operation() {
    use quarz_vm::sched::HostResult;
    let s = scheduler();
    let op_cell = Rc::new(std::cell::Cell::new(u32::MAX));
    let (s2, s3, op2) = (s.clone(), s.clone(), op_cell.clone());
    spawn(&s, "sleeper", move || {
        sleep(&s2, Duration::from_millis(10));
        2
    });
    spawn(&s, "waiter", move || {
        let op = {
            let mut sc = s3.borrow_mut();
            let id = sc.current.expect("inside a task");
            sc.current_task().set_state(TaskState::Waiting);
            sc.start_host_op(id)
        };
        op2.set(op);
        coro::suspend_raw();
        3
    });
    let Ended::Wait(Some(after)) = run(&s) else {
        panic!("a deadline first");
    };
    assert!(after <= Duration::from_millis(10));
    std::thread::sleep(after);
    assert_eq!(run(&s), Ended::Wait(None));
    let done = HostResult {
        status: 0,
        data: vec![],
    };
    assert!(s.borrow_mut().complete_host_op(op_cell.get(), done));
    assert_eq!(run(&s), Ended::Idle);
}
