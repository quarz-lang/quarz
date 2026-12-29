//! `deinitialize`: a method an object's class may define, run when the
//! object's last reference goes. The release can happen anywhere (inside
//! a native updating a collection, in compiled code between two loads),
//! so the object is not finalized there: it is rebuilt from its fields and
//! queued, and the queue runs at the next point where user code may run:
//! a call's end (once its activation is gone too), a `Release`, the
//! end of a statement or a pass (`ClearRegs`), or a constant's first
//! use, before its initializer starts (`Interp::const_value`, #2065), in
//! the interpreter or compiled code. The queue and the table of classes
//! are per thread: an object released on a worker is finalized on it.

use std::cell::{Cell, RefCell};
use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};

use crate::rc::Rc;
use crate::sched::TaskId;
use crate::value::Object;
use quarz_ir::ClassId;

/// Whether a program of this process defines `deinitialize` at all: in
/// the common case, releasing an object costs this one load (a
/// thread-local is dearer in a static library).
static ANY: AtomicBool = AtomicBool::new(false);

/// How many objects wait in any thread's queue for their `deinitialize`
/// (`QUEUE`s' lengths summed, #1301): compiled code's way out of a
/// function calls `qz_finalize` only when it is not 0 (`Hot`'s
/// `deinit_queued`). A thread's own queued objects are counted before
/// its own exits read it, so it never misses its own; another thread's
/// only make it call, as it did before, for `pending`'s exact answer. On
/// a line of its own: every thread that queues writes it.
#[repr(align(64))]
pub struct Queued(pub AtomicU32);
pub static QUEUED: Queued = Queued(AtomicU32::new(0));

/// A thread's queue, counted in `QUEUED`: an object entering adds one,
/// one leaving (run, or left to leak with a program's), takes one, and
/// what is left at the thread's end is taken off with it.
struct Queue(VecDeque<Rc<Object>>);

impl Queue {
    fn push(&mut self, obj: Rc<Object>) {
        self.0.push_back(obj);
        QUEUED.0.fetch_add(1, Ordering::Relaxed);
    }

    /// Everything queued, now out of the count.
    fn take(&mut self) -> VecDeque<Rc<Object>> {
        let all = std::mem::take(&mut self.0);
        uncount(all.len());
        all
    }

    /// The object queued first, now out of the count.
    fn next(&mut self) -> Option<Rc<Object>> {
        let first = self.0.pop_front()?;
        uncount(1);
        Some(first)
    }

    /// The objects `keep` answers false for, out of the count.
    fn take_unless(&mut self, keep: impl Fn(&Rc<Object>) -> bool) -> Vec<Rc<Object>> {
        let (kept, out): (Vec<_>, Vec<_>) = std::mem::take(&mut self.0).into_iter().partition(keep);
        self.0 = kept.into();
        uncount(out.len());
        out
    }
}

impl Drop for Queue {
    fn drop(&mut self) {
        uncount(self.0.len());
    }
}

fn uncount(n: usize) {
    if n != 0 {
        let before = QUEUED.0.fetch_sub(n as u32, Ordering::Relaxed);
        debug_assert!(before as usize >= n, "deinit::QUEUED below zero");
    }
}

thread_local! {
    /// Per class id: whether it (or an ancestor) defines `deinitialize`
    /// (set by this thread's interpreter; empty on other threads).
    static CLASSES: RefCell<Vec<bool>> = const { RefCell::new(Vec::new()) };
    static QUEUE: RefCell<Queue> = const { RefCell::new(Queue(VecDeque::new())) };
    static PENDING: Cell<bool> = const { Cell::new(false) };
    /// How many tasks are running the queue on this thread (`RUNNERS`'
    /// length): 0 but inside a run, so `pending` reads the list only
    /// then.
    static RUNNING: Cell<u32> = const { Cell::new(0) };
    /// The tasks that are running the queue (one that runs
    /// deinitializers does not start another run from inside one). Per
    /// task, not per thread (#1949): while a `deinitialize` waits, its
    /// task is suspended inside its run, and the other tasks of the
    /// worker go on finalizing what they release at their own points. A
    /// task stays on its worker, so it finds itself here when it resumes.
    static RUNNERS: RefCell<Vec<TaskId>> = const { RefCell::new(Vec::new()) };
    /// The program whose objects are queued (`set_classes`).
    static PROGRAM: Cell<u64> = const { Cell::new(0) };
}

/// Set this thread's table of the classes with a `deinitialize`, for a
/// new interpreter of program `program` (`Global::id`). What another
/// program left on this thread (releases after its last call boundary,
/// cyclic garbage not collected yet) is not this one's to finalize, nor
/// to judge by its classes: its garbage is collected first, under its own
/// table, and what that queues is leaked with the rest of its queue
/// (dropping one would release what it holds under this program's
/// table). The same program's (the REPL's previous input's) stay queued.
/// (A program still running on the thread when another one starts there
/// would lose its queue, and its cycles would leak, its candidates taken
/// out of the list (`cycles::forget_all`): nothing does that.)
pub fn set_classes(classes: Vec<bool>, program: u64) {
    if classes.iter().any(|c| *c) {
        ANY.store(true, Ordering::Relaxed);
    }
    let before = PROGRAM.with(|p| p.get());
    if before != program && RUNNING.with(|r| r.get()) == 0 {
        // (Nothing to look at for the thread's first program.)
        if before != 0 {
            if crate::cycles::candidates() != 0 {
                crate::cycles::collect_now();
            }
            // (What that leaves listed is live for good: the next program
            // starts the collector afresh, #502.)
            crate::cycles::forget_all();
            let stale = QUEUE.with(|q| q.borrow_mut().take());
            std::mem::forget(stale);
            PENDING.with(|p| p.set(false));
        }
        PROGRAM.with(|p| p.set(program));
    }
    CLASSES.with(|c| *c.borrow_mut() = classes);
}

/// The REPL rolled back a failed input whose classes, from `classes` on,
/// the next input's reuse (docs/05 §7): what that input made at compile
/// time and left in cycles is collected now, under its own table, and
/// what that queues for its classes is leaked, as a program's is when
/// another starts (`set_classes`), so that no later class's
/// `deinitialize` runs on one of its objects.
pub fn forget_classes_from(classes: usize) {
    if crate::cycles::candidates() != 0 {
        crate::cycles::collect_now();
    }
    let stale = QUEUE.with(|q| q.borrow_mut().take_unless(|o| (o.class as usize) < classes));
    std::mem::forget(stale);
}

/// Whether releasing an instance of `class` must run its `deinitialize`
/// (not once the thread is ending: its tables are gone).
#[inline]
pub fn has(class: ClassId) -> bool {
    ANY.load(Ordering::Relaxed)
        && CLASSES
            .try_with(|c| {
                c.try_borrow()
                    .is_ok_and(|c| c.get(class as usize).copied().unwrap_or(false))
            })
            .unwrap_or(false)
}

/// Queue an object for its `deinitialize`.
pub fn queue(obj: Rc<Object>) {
    let _ = QUEUE.try_with(|q| q.borrow_mut().push(obj));
    let _ = PENDING.try_with(|p| p.set(true));
}

/// Whether a program of this process defines `deinitialize`.
#[inline(always)]
pub fn enabled() -> bool {
    ANY.load(Ordering::Relaxed)
}

/// Whether objects wait for their `deinitialize` and the task asking
/// (`task`, asked for only while a run is in progress) is not running
/// the queue already.
#[inline(always)]
pub fn pending(task: impl FnOnce() -> TaskId) -> bool {
    ANY.load(Ordering::Relaxed)
        && PENDING.with(|p| p.get())
        && (RUNNING.with(|r| r.get()) == 0 || !runs(task()))
}

/// Whether `task` is inside a run of the queue.
#[cold]
#[inline(never)]
fn runs(task: TaskId) -> bool {
    RUNNERS.with(|r| r.borrow().contains(&task))
}

/// Run `f` on each queued object (in the order they were released,
/// including those released meanwhile), as task `task`, unless that task
/// is running the queue already. One object at a time: where `f`
/// suspends the task (a `deinitialize` that waits), what is queued
/// behind stays in the queue for the worker's other tasks to run.
pub fn run(task: TaskId, mut f: impl FnMut(Rc<Object>)) {
    if RUNNING.with(|r| r.get()) != 0 && runs(task) {
        return;
    }
    // (Left by the guard on a panic's way out too.)
    struct Runner(TaskId);
    impl Drop for Runner {
        fn drop(&mut self) {
            let _ = RUNNERS.try_with(|r| {
                let mut r = r.borrow_mut();
                if let Some(i) = r.iter().position(|t| *t == self.0) {
                    r.swap_remove(i);
                }
            });
            let _ = RUNNING.try_with(|n| n.set(n.get().saturating_sub(1)));
        }
    }
    RUNNERS.with(|r| r.borrow_mut().push(task));
    RUNNING.with(|n| n.set(n.get() + 1));
    let _runner = Runner(task);
    while let Some(obj) = QUEUE.with(|q| q.borrow_mut().next()) {
        f(obj);
    }
    // (Empty now; another task's run may have said so already.)
    PENDING.with(|p| p.set(false));
}
