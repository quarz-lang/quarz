//! Tasks, the scheduler, channels and timers.
//!
//! Every task (including the main program) runs on its own stackful
//! coroutine. A blocking operation registers the task as a waiter on the
//! resource and suspends; the scheduler resumes tasks that became ready,
//! fires timers, and reports deadlock when nothing can make progress.
//!
//! The scheduler lives in a `RefCell` inside the interpreter. Nothing may
//! hold a borrow of it across a suspension, so suspending is done by the
//! free function [`suspend_raw`] after all borrows are released, and the
//! run loop takes a coroutine out of the scheduler before resuming it.

use crate::rc::Rc;
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap, VecDeque};
#[cfg(not(any(target_os = "linux", target_family = "wasm")))]
use std::os::fd::BorrowedFd;
use std::os::fd::RawFd;
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU32, AtomicU8, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, MutexGuard};
use std::time::{Duration, Instant};

use crate::coro::{self, Coro, Resumed, Suspender};
pub use crate::coro::{stack_exhausted, stack_limit_cell, stack_range, suspend_raw};
#[cfg(any(target_os = "linux", target_family = "wasm"))]
use crate::epoll::Event as IoEvent;
#[cfg(any(target_os = "linux", target_family = "wasm"))]
pub(crate) use crate::epoll::Poller;
#[cfg(not(any(target_os = "linux", target_family = "wasm")))]
pub(crate) use polling::Poller;
#[cfg(not(any(target_os = "linux", target_family = "wasm")))]
use polling::{Event, Events};

use crate::rc::SendRc;
use crate::value::{SharedValue, Value};

/// The native stack of a task (the main program's is larger).
pub const TASK_STACK: usize = 16 * 1024 * 1024;

/// A task's number on the worker thread that runs it.
pub type TaskId = u32;

/// A task anywhere: the worker that runs it and its number there. What
/// waits for a resource (a channel, another task, a constant) records
/// this, since the task that wakes it may run on another worker.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TaskRef {
    pub worker: u32,
    pub id: TaskId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum TaskState {
    Ready,
    Running,
    Waiting,
    Done,
}

/// Whether tasks run on more than one thread: set, once and for good,
/// before the second worker starts (when no lock is held: the starting
/// thread holds none, and the new one sees the flag through its start).
static MULTI_THREADED: AtomicBool = AtomicBool::new(false);

pub fn set_multi_threaded() {
    MULTI_THREADED.store(true, Ordering::Release);
}

pub fn multi_threaded() -> bool {
    MULTI_THREADED.load(Ordering::Relaxed)
}

/// A lock for state that is held only briefly and never across a wait or
/// a system call (a channel's buffer and waiters): taking it is one
/// atomic exchange and releasing it a plain store, where a `Mutex` costs
/// two locked instructions; with one worker, which alone touches it,
/// taking it is a plain store too. A thread that finds it taken spins,
/// then yields its CPU.
pub struct SpinLock<T> {
    locked: AtomicBool,
    value: std::cell::UnsafeCell<T>,
}

// SAFETY: the lock gives one thread at a time access to the value.
unsafe impl<T: Send> Sync for SpinLock<T> {}
unsafe impl<T: Send> Send for SpinLock<T> {}

pub struct SpinGuard<'a, T> {
    lock: &'a SpinLock<T>,
}

impl<T> SpinLock<T> {
    pub const fn new(value: T) -> SpinLock<T> {
        SpinLock {
            locked: AtomicBool::new(false),
            value: std::cell::UnsafeCell::new(value),
        }
    }

    #[inline]
    pub fn lock(&self) -> SpinGuard<'_, T> {
        if !multi_threaded() {
            debug_assert!(!self.locked.load(Ordering::Relaxed), "a lock taken twice");
            self.locked.store(true, Ordering::Relaxed);
        } else if self
            .locked
            .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            self.lock_slow();
        }
        SpinGuard { lock: self }
    }

    #[cold]
    fn lock_slow(&self) {
        let mut spins = 0u32;
        loop {
            while self.locked.load(Ordering::Relaxed) {
                if spins < 100 {
                    spins += 1;
                    std::hint::spin_loop();
                } else {
                    std::thread::yield_now();
                }
            }
            if self
                .locked
                .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
                .is_ok()
            {
                return;
            }
        }
    }
}

impl<T> std::ops::Deref for SpinGuard<'_, T> {
    type Target = T;
    fn deref(&self) -> &T {
        // SAFETY: the guard holds the lock.
        unsafe { &*self.lock.value.get() }
    }
}

impl<T> std::ops::DerefMut for SpinGuard<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        // SAFETY: the guard holds the lock.
        unsafe { &mut *self.lock.value.get() }
    }
}

impl<T> Drop for SpinGuard<'_, T> {
    #[inline]
    fn drop(&mut self) {
        self.lock.locked.store(false, Ordering::Release);
    }
}

/// The runtime's locks: a panic while one is held leaves nothing half
/// done, so a poisoned lock is still used.
pub fn lock<T: ?Sized>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// The outcome of a task: its value or the exception it died with.
#[derive(Clone, Debug)]
pub enum TaskResult {
    Value(Value),
    Error(Value),
}

/// The coroutine's return: the task's result, or a request to exit the
/// program.
pub enum TaskExit {
    Result(TaskResult),
    Exit(i32),
}

/// Whether any task (of any worker) has ever been cancelled: until one
/// is, the checks of channel operations and `Task.yield` need not look
/// the current task up.
pub static ANY_CANCELLED: AtomicBool = AtomicBool::new(false);

/// How many `exit`s are delivered and not yet taken (in sinks or the
/// global request): while none is, the checks need not look the current
/// task up.
pub static PENDING_EXITS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// How many `Task.__contain` blocks are running: while none is, spawning
/// need not look for one.
pub static CONTAINERS: AtomicUsize = AtomicUsize::new(0);

/// The tasks spawned while a `Task.__contain` block runs, and those they
/// spawn: cancelled and waited for when it ends (a test's, by `quarz
/// test`).
pub struct Container {
    /// The tasks listed; `None` once closed.
    tasks: Mutex<Option<Vec<Rc<TaskHandle>>>>,
}

impl Container {
    pub fn new() -> Rc<Container> {
        Rc::new_shared(Container {
            tasks: Mutex::new(Some(Vec::new())),
        })
    }

    /// List `task` (false once closed), letting those that ended go when
    /// the list is full.
    pub fn add(&self, task: Rc<TaskHandle>) -> bool {
        let mut guard = lock(&self.tasks);
        let Some(tasks) = guard.as_mut() else {
            return false;
        };
        if tasks.len() == tasks.capacity() {
            tasks.retain(|t| !t.is_done());
        }
        tasks.push(task);
        true
    }

    /// The tasks listed that still run, taken off the list; with `close`,
    /// none is listed from then on.
    pub fn take_live(&self, close: bool) -> Vec<Rc<TaskHandle>> {
        let tasks = {
            let mut guard = lock(&self.tasks);
            if close {
                guard.take()
            } else {
                guard.as_mut().map(std::mem::take)
            }
        };
        tasks
            .unwrap_or_default()
            .into_iter()
            .filter(|t| !t.is_done())
            .collect()
    }
}

/// `TaskHandle::exit_request` (and `Global::exit_request`) when there is
/// none.
pub const NO_EXIT: i64 = i64::MIN;

/// A task, as other tasks see it (any worker may hold it: it is
/// allocated shared). Only the worker that runs the task changes its
/// state and its stack fields; the others read the state, take the
/// result, register as joiners and request cancellation.
pub struct TaskHandle {
    pub id: TaskId,
    pub worker: u32,
    state: AtomicU8,
    pub result: Mutex<Option<TaskResult>>,
    /// False from when its worker marks it done with a result until that
    /// worker has dropped its references to it: whoever reads the result
    /// meanwhile waits (nanoseconds), so that the worker's are never the
    /// last references, which would release the result there, late
    /// (#374). Shared, so that the worker can set it once its references
    /// are gone.
    released: std::sync::Arc<AtomicBool>,
    /// Tasks waiting for this one to finish.
    pub joiners: Mutex<Vec<TaskRef>>,
    cancel_requested: AtomicBool,
    /// How many of the scopes this task runs the block of have a failed
    /// child (#1744): while any has, its waits raise `Task::Cancelled` as
    /// a cancelled task's do. Not a cancellation of the task: each scope
    /// takes its count back when its block ends (`ScopeInner::end_body`).
    /// Shared with those scopes, which another worker's task may change.
    body_cancels: std::sync::Arc<std::sync::atomic::AtomicU32>,
    /// Whether a wait raised `Task::Cancelled` in it: the cancellation
    /// interrupted it (`Task.timeout` tells a block it cut short from one
    /// that ended first, whatever the block did with the exception).
    cancel_delivered: AtomicBool,
    /// How deep the task is in `Task.uncancellable` blocks.
    uncancellable: std::sync::atomic::AtomicU32,
    /// How many cog natives (#677) wait on its stack for a block they
    /// called (`native_ext::call_block`): while any does, its coroutine is
    /// never unwound (`Scheduler`'s `Drop`).
    in_native: std::sync::atomic::AtomicU32,
    /// Its `Task::Local` bindings while it is not running (#1213): moved
    /// into its worker's `Interp::bindings` when it resumes and back when
    /// it yields or ends (`Interp::resume_task`); set before it first runs
    /// by `Interp::spawn_task` only (a root, `Task.blocking`'s helper
    /// among them, starts with none).
    pub bindings: Mutex<crate::task_local::Bindings>,
    /// Whether `bindings` holds any: the switch takes the lock only then
    /// (a task that never binds pays a load and a store per switch).
    pub has_bindings: AtomicBool,
    /// Whether the `exit`s of the tasks it spawns (and theirs) go to it: a
    /// root task, the task of a `Task.timeout` block (its caller's code).
    is_sink: AtomicBool,
    /// Where this task's `exit`s go, and its children's unless it is a
    /// sink itself: its spawner's sink, set once before it runs.
    sink: Mutex<Option<Rc<TaskHandle>>>,
    /// The status of an `exit` delivered to it as a sink, which it raises
    /// where it next waits (`NO_EXIT`: none).
    pub exit_request: std::sync::atomic::AtomicI64,
    /// While this sink waits in `Task.timeout`, the block's task, which
    /// the `exit`s meant for it go to (the block is its code).
    delegate: Mutex<Option<Rc<TaskHandle>>>,
    /// The `Task.__contain` block it runs in, if any: the tasks it spawns
    /// are listed there.
    container: Mutex<Option<Rc<Container>>>,
    pub scope: Option<Rc<ScopeInner>>,
    pub name: String,
    /// The coroutine's suspender, set when the task first runs.
    yielder: AtomicPtr<Suspender>,
    /// Lowest stack address the task may use (for `SystemStackError`).
    stack_limit: AtomicUsize,
    /// Its native stack (see `coro::STACK_RANGE`).
    stack_low: AtomicUsize,
    stack_high: AtomicUsize,
}

impl std::fmt::Debug for TaskHandle {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Task#{} ({:?})", self.id, self.state())
    }
}

impl TaskHandle {
    /// A task that worker `worker` runs as number `id`, registered as a
    /// child of `scope`.
    pub fn new(
        worker: u32,
        id: TaskId,
        scope: Option<Rc<ScopeInner>>,
        name: String,
    ) -> Rc<TaskHandle> {
        Self::with_sink(worker, id, scope, name, None, false)
    }

    /// `new`, with where its `exit`s go, and whether it is a sink itself.
    pub fn with_sink(
        worker: u32,
        id: TaskId,
        scope: Option<Rc<ScopeInner>>,
        name: String,
        sink: Option<Rc<TaskHandle>>,
        is_sink: bool,
    ) -> Rc<TaskHandle> {
        let handle = Rc::new_shared(TaskHandle {
            id,
            worker,
            state: AtomicU8::new(TaskState::Ready as u8),
            result: Mutex::new(None),
            released: std::sync::Arc::new(AtomicBool::new(true)),
            joiners: Mutex::new(Vec::new()),
            cancel_requested: AtomicBool::new(false),
            body_cancels: std::sync::Arc::new(std::sync::atomic::AtomicU32::new(0)),
            cancel_delivered: AtomicBool::new(false),
            uncancellable: std::sync::atomic::AtomicU32::new(0),
            in_native: std::sync::atomic::AtomicU32::new(0),
            bindings: Mutex::new(None),
            has_bindings: AtomicBool::new(false),
            is_sink: AtomicBool::new(is_sink),
            sink: Mutex::new(sink),
            exit_request: std::sync::atomic::AtomicI64::new(NO_EXIT),
            delegate: Mutex::new(None),
            container: Mutex::new(None),
            scope: scope.clone(),
            name,
            yielder: AtomicPtr::new(std::ptr::null_mut()),
            stack_limit: AtomicUsize::new(0),
            stack_low: AtomicUsize::new(0),
            stack_high: AtomicUsize::new(usize::MAX),
        });
        if let Some(scope) = &scope {
            scope.add_child(handle.clone());
        }
        handle
    }

    /// Make it a sink for the `exit`s of the tasks it spawns.
    pub fn make_sink(&self) {
        self.is_sink.store(true, Ordering::Release);
    }

    /// Where its `exit`s go: its spawner's sink (none for a root task).
    pub fn sink(&self) -> Option<Rc<TaskHandle>> {
        lock(&self.sink).clone()
    }

    /// The sink for the tasks it spawns: itself, if it is one; none when
    /// all of its sinks finished (their exits go to the run's root).
    pub fn children_sink(task: &Rc<TaskHandle>) -> Option<Rc<TaskHandle>> {
        if task.is_sink.load(Ordering::Acquire) {
            return Some(task.clone());
        }
        task.live_sink()
    }

    /// Its nearest sink still running, if any, kept as its sink: the sinks
    /// that finished are let go (a chain of them would grow without end in
    /// a task that respawns itself from a `Task.timeout` block).
    pub fn live_sink(&self) -> Option<Rc<TaskHandle>> {
        let mut next = {
            let sink = lock(&self.sink);
            match &*sink {
                Some(s) if !s.is_done() => return Some(s.clone()),
                None => return None,
                Some(s) => s.sink(),
            }
        };
        while let Some(s) = &next {
            if !s.is_done() {
                break;
            }
            next = s.sink();
        }
        *lock(&self.sink) = next.clone();
        next
    }

    /// Deliver an `exit` to it (the first one stays). When it has finished
    /// meanwhile, the exit it holds that nobody took yet, taken back for
    /// another sink.
    pub fn deliver_exit(&self, status: i64) -> Result<(), i64> {
        // Counted first, so that a taker never brings the count below zero.
        PENDING_EXITS.fetch_add(1, Ordering::AcqRel);
        if self
            .exit_request
            .compare_exchange(NO_EXIT, status, Ordering::AcqRel, Ordering::Acquire)
            .is_err()
        {
            PENDING_EXITS.fetch_sub(1, Ordering::AcqRel);
        }
        // Under the joiners' lock, which the task is marked done under:
        // either this sees it done, or whoever sees it done sees the exit
        // stored.
        let done = {
            let _joiners = lock(&self.joiners);
            self.is_done()
        };
        if done {
            if let Some(status) = self.take_exit() {
                return Err(status);
            }
        }
        Ok(())
    }

    /// Set (or clear) the `Task.__contain` block it runs in; the one
    /// before.
    pub fn set_container(&self, c: Option<Rc<Container>>) -> Option<Rc<Container>> {
        std::mem::replace(&mut *lock(&self.container), c)
    }

    /// The `Task.__contain` block it runs in, if any.
    pub fn container(&self) -> Option<Rc<Container>> {
        lock(&self.container).clone()
    }

    /// Whether it is a sink.
    pub fn is_sink(&self) -> bool {
        self.is_sink.load(Ordering::Acquire)
    }

    /// Set (or clear) the task its `exit`s go to while it waits in
    /// `Task.timeout`; the one there before.
    pub fn set_delegate(&self, to: Option<Rc<TaskHandle>>) -> Option<Rc<TaskHandle>> {
        std::mem::replace(&mut *lock(&self.delegate), to)
    }

    /// Where an `exit` meant for this sink goes now, if not to it: down
    /// the delegates still running.
    pub fn live_delegate(&self) -> Option<Rc<TaskHandle>> {
        let mut found: Option<Rc<TaskHandle>> = None;
        loop {
            let next = match &found {
                Some(t) => lock(&t.delegate).clone(),
                None => lock(&self.delegate).clone(),
            };
            match next {
                Some(d) if !d.is_done() => found = Some(d),
                _ => return found,
            }
        }
    }

    /// The exit delivered to it, taking it.
    pub fn take_exit(&self) -> Option<i64> {
        if self.exit_request.load(Ordering::Acquire) == NO_EXIT {
            return None;
        }
        match self.exit_request.swap(NO_EXIT, Ordering::AcqRel) {
            NO_EXIT => None,
            status => {
                PENDING_EXITS.fetch_sub(1, Ordering::AcqRel);
                Some(status)
            }
        }
    }

    pub fn task_ref(&self) -> TaskRef {
        TaskRef {
            worker: self.worker,
            id: self.id,
        }
    }

    pub fn state(&self) -> TaskState {
        match self.state.load(Ordering::Acquire) {
            0 => TaskState::Ready,
            1 => TaskState::Running,
            2 => TaskState::Waiting,
            _ => TaskState::Done,
        }
    }

    /// (Its worker only. Release: what the task did, its result above
    /// all, happens before a `Done` another worker reads.)
    pub fn set_state(&self, s: TaskState) {
        self.state.store(s as u8, Ordering::Release);
        if s == TaskState::Done {
            if !self.is_sink() {
                // Its own exits are requested by now: a task that is no
                // sink lets its sink go (which may hold it, in its result).
                *lock(&self.sink) = None;
            }
            if CONTAINERS.load(Ordering::Acquire) != 0 {
                // And its container, which lists it.
                *lock(&self.container) = None;
            }
        }
    }

    pub fn is_done(&self) -> bool {
        self.state() == TaskState::Done
    }

    /// Done, and not with an exception.
    pub fn finished_with_value(&self) -> bool {
        self.is_done() && {
            self.wait_released();
            matches!(&*lock(&self.result), Some(TaskResult::Value(_)))
        }
    }

    /// Whether the task was cancelled. A state, not an event (as Trio's
    /// and Kotlin's): once cancelled, every wait raises `Task::Cancelled`,
    /// but inside `Task.uncancellable`.
    pub fn cancel_requested(&self) -> bool {
        self.cancel_requested.load(Ordering::Acquire)
    }

    pub fn set_cancel_requested(&self) {
        ANY_CANCELLED.store(true, Ordering::Release);
        self.cancel_requested.store(true, Ordering::Release);
    }

    /// Whether a cancellation is to be raised now: cancelled, and not in
    /// `Task.uncancellable`.
    /// Record that a wait raised `Task::Cancelled` in the task.
    pub fn note_cancel_delivered(&self) {
        self.cancel_delivered.store(true, Ordering::Release);
    }

    /// Whether a wait ever raised `Task::Cancelled` in the task.
    pub fn cancel_delivered(&self) -> bool {
        self.cancel_delivered.load(Ordering::Acquire)
    }

    pub fn cancel_due(&self) -> bool {
        (self.cancel_requested.load(Ordering::Acquire)
            || self.body_cancels.load(Ordering::Acquire) > 0)
            && self.uncancellable.load(Ordering::Relaxed) == 0
    }

    /// The count of its scopes' blocks cancelled by a failed child, for a
    /// scope it owns (`ScopeInner::new`).
    pub fn body_cancels(&self) -> std::sync::Arc<std::sync::atomic::AtomicU32> {
        self.body_cancels.clone()
    }

    /// A cog's native calls a block on this task (`on`), or that call
    /// returned (the task's own worker only).
    pub fn set_in_native(&self, on: bool) {
        if on {
            self.in_native.fetch_add(1, Ordering::Relaxed);
        } else {
            self.in_native.fetch_sub(1, Ordering::Relaxed);
        }
    }

    /// Enter or leave `Task.uncancellable` (the task's own worker only).
    pub fn set_uncancellable(&self, on: bool) {
        if on {
            self.uncancellable.fetch_add(1, Ordering::Relaxed);
        } else {
            self.uncancellable.fetch_sub(1, Ordering::Relaxed);
        }
    }

    pub fn result(&self) -> Option<TaskResult> {
        self.wait_released();
        lock(&self.result).clone()
    }

    /// Whether the task is done, for a caller that may then let its
    /// handle go without reading the result (`Task#done?`): it waits for
    /// the worker to have let the task go too (see `released`). Not for a
    /// caller holding a lock the worker takes as it finishes a task (a
    /// sink's, a container's): `is_done` there.
    pub fn finished(&self) -> bool {
        self.is_done() && {
            self.wait_released();
            true
        }
    }

    /// Wait until the worker that finished the task has let it go (see
    /// `released`): a few instructions on another thread.
    fn wait_released(&self) {
        while !self.released.load(Ordering::Acquire) {
            std::hint::spin_loop();
            std::thread::yield_now();
        }
    }

    fn stack_range(&self) -> (usize, usize) {
        (
            self.stack_low.load(Ordering::Relaxed),
            self.stack_high.load(Ordering::Relaxed),
        )
    }
}

/// Where a `Task.scope` is (`ScopeInner::phase`, under the children's
/// lock): running its block, running it after a child failed (the block's
/// waits raise `Task::Cancelled`, #1744), or waiting for the children.
const SCOPE_BODY: u8 = 0;
const SCOPE_BODY_FAILED: u8 = 1;
const SCOPE_WAITING: u8 = 2;

/// What made a scope fail: a child, or the task running it (its block
/// raised, or its wait for the children was interrupted).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScopeFailure {
    Child(TaskRef),
    Owner,
}

/// A `Task.scope` with its child tasks.
pub struct ScopeInner {
    pub owner: TaskRef,
    pub children: Mutex<std::collections::VecDeque<Rc<TaskHandle>>>,
    cancelled: AtomicBool,
    /// `SCOPE_BODY`, `SCOPE_BODY_FAILED` or `SCOPE_WAITING`; changed under
    /// the children's lock.
    phase: AtomicU8,
    /// The owner's `body_cancels`.
    owner_cancels: std::sync::Arc<std::sync::atomic::AtomicU32>,
    /// What failed first: its exception is the scope's (`claim_failure`).
    first_failed: Mutex<Option<ScopeFailure>>,
    /// Set (under the children's lock) when `Task.scope` has waited for
    /// the last child: one spawned into it from then on (a `Task::Scope` kept
    /// past its block) is waited for by nobody.
    ended: AtomicBool,
}

impl std::fmt::Debug for ScopeInner {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Scope(owner {:?})", self.owner)
    }
}

impl ScopeInner {
    pub fn new(
        owner: TaskRef,
        owner_cancels: std::sync::Arc<std::sync::atomic::AtomicU32>,
    ) -> Rc<ScopeInner> {
        Rc::new_shared(ScopeInner {
            owner,
            children: Mutex::new(std::collections::VecDeque::new()),
            cancelled: AtomicBool::new(false),
            phase: AtomicU8::new(SCOPE_BODY),
            owner_cancels,
            first_failed: Mutex::new(None),
            ended: AtomicBool::new(false),
        })
    }

    pub fn is_cancelled(&self) -> bool {
        self.cancelled.load(Ordering::Acquire)
    }

    /// Mark the scope cancelled; returns whether it was not yet.
    pub fn cancel(&self) -> bool {
        !self.cancelled.swap(true, Ordering::AcqRel)
    }

    /// The child `child` failed (an exception, not a cancellation it was
    /// asked for): it is the first failure if none came before, and the
    /// block, while it runs, is cancelled until it ends. Called by the
    /// child's worker before the child is seen done. Nothing once the
    /// scope has ended: a child spawned through a `Task::Scope` that
    /// outlived it is waited for by no one, and its failure is not the
    /// scope's (`ended` is set under the children's lock).
    pub fn note_failure(&self, child: TaskRef) {
        let _children = lock(&self.children);
        if self.ended.load(Ordering::Acquire) {
            return;
        }
        self.claim_failure(ScopeFailure::Child(child));
        if self.phase.load(Ordering::Acquire) == SCOPE_BODY {
            self.phase.store(SCOPE_BODY_FAILED, Ordering::Release);
            ANY_CANCELLED.store(true, Ordering::Release);
            self.owner_cancels.fetch_add(1, Ordering::AcqRel);
        }
    }

    /// The block has ended: the scope waits for its children from now on.
    /// Whether a failed child had cancelled the block (its count is taken
    /// back from the owner).
    pub fn end_body(&self) -> bool {
        let _children = lock(&self.children);
        let was = self.phase.swap(SCOPE_WAITING, Ordering::AcqRel);
        if was == SCOPE_BODY_FAILED {
            self.owner_cancels.fetch_sub(1, Ordering::AcqRel);
        }
        was == SCOPE_BODY_FAILED
    }

    /// Record `who` as the scope's failure unless one came before: the
    /// first failure in time is the one the scope raises (decided on
    /// #1744; an exit wins over it, `task_scope`). Whether it is `who`'s
    /// now. The one place that order is chosen.
    pub fn claim_failure(&self, who: ScopeFailure) -> bool {
        *lock(&self.first_failed).get_or_insert(who) == who
    }

    /// The scope's failure, if any: what claimed it first.
    pub fn failure(&self) -> Option<ScopeFailure> {
        *lock(&self.first_failed)
    }

    /// A new child. A scope that lives long (a server's, spawning a task
    /// per connection) would otherwise keep every child it ever had: the
    /// ones that finished with a value, which nothing waits for any more,
    /// are dropped as the list doubles.
    pub fn add_child(&self, child: Rc<TaskHandle>) {
        let mut children = lock(&self.children);
        if children.len() >= 32 && children.len().is_power_of_two() {
            children.retain(|c| !c.finished_with_value());
        }
        children.push_back(child);
    }

    /// The first child not yet waited for by `Task.scope`.
    pub fn first_child(&self) -> Option<Rc<TaskHandle>> {
        lock(&self.children).front().cloned()
    }

    /// `first_child`, or none and the scope ended (`is_ended`).
    pub fn first_child_or_end(&self) -> Option<Rc<TaskHandle>> {
        let children = lock(&self.children);
        let first = children.front().cloned();
        if first.is_none() {
            self.ended.store(true, Ordering::Release);
        }
        first
    }

    /// Whether `Task.scope` waits for its children no more.
    pub fn is_ended(&self) -> bool {
        self.ended.load(Ordering::Acquire)
    }

    /// Forget a child `Task.scope` has waited for.
    pub fn remove_child(&self, child: &Rc<TaskHandle>) {
        let mut children = lock(&self.children);
        if let Some(i) = children.iter().position(|c| Rc::ptr_eq(c, child)) {
            children.remove(i);
        }
    }

    pub fn children(&self) -> Vec<Rc<TaskHandle>> {
        lock(&self.children).iter().cloned().collect()
    }

    /// Ask the children still running but `except` to cancel, under the
    /// children's lock; their references, to wake. (No handle is copied:
    /// a copy released after the owner let the scope go would release
    /// what a child holds here, #374.)
    pub fn cancel_children_except(&self, except: TaskRef) -> Vec<TaskRef> {
        let children = lock(&self.children);
        let mut refs = Vec::new();
        for c in children.iter() {
            if c.task_ref() != except && !c.is_done() {
                c.set_cancel_requested();
                refs.push(c.task_ref());
            }
        }
        refs
    }
}

/// A channel. Its state is behind one lock, which no task holds while it
/// waits: a task registers as a waiter, releases the lock, and parks.
pub struct ChannelInner {
    pub capacity: usize,
    state: SpinLock<ChannelState>,
}

#[derive(Default)]
pub struct ChannelState {
    pub buffer: VecDeque<Value>,
    pub closed: bool,
    pub recv_waiters: VecDeque<TaskRef>,
    pub send_waiters: VecDeque<TaskRef>,
    /// Rendezvous bookkeeping for unbuffered channels.
    pub pushed: u64,
    pub taken: u64,
}

impl std::fmt::Debug for ChannelInner {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "Channel(cap {}, len {})",
            self.capacity,
            self.lock().buffer.len()
        )
    }
}

impl ChannelInner {
    pub fn new(capacity: usize) -> Rc<ChannelInner> {
        Rc::new_shared(ChannelInner {
            capacity,
            state: SpinLock::new(ChannelState::default()),
        })
    }

    #[inline]
    pub fn lock(&self) -> SpinGuard<'_, ChannelState> {
        self.state.lock()
    }
}

impl ChannelState {
    /// Add a value to the buffer: it now crosses to the task that takes
    /// it.
    pub fn put(&mut self, value: Value) {
        value.share();
        self.buffer.push_back(value);
        self.pushed += 1;
    }

    /// Whether a value can be pushed right now.
    pub fn can_send(&self, capacity: usize) -> bool {
        let len = self.buffer.len();
        if capacity == 0 {
            // Unbuffered: one value in flight at a time.
            len == 0
        } else {
            len < capacity
        }
    }
}

/// A `select` in progress: the registered alternatives.
#[derive(Debug, Default)]
pub struct SelectorState {
    pub receives: Vec<(Rc<ChannelInner>, Value)>,
    pub sends: Vec<(Rc<ChannelInner>, Value, Value)>,
    pub after: Option<(Duration, Value)>,
    pub default: Option<Value>,
    pub stopped: bool,
}

pub type TaskCoroutine = Coro<TaskExit>;

/// Tasks waiting for a file descriptor to become readable or writable.
#[derive(Default)]
struct IoWaiters {
    readers: Vec<TaskId>,
    writers: Vec<TaskId>,
}

/// The IO reactor: an `epoll`/`kqueue` poller that the run loop waits on
/// when nothing is runnable, plus the completions of work pushed to
/// other threads (file IO, DNS, child processes), which wake the waiting
/// task through the poller's notification.
pub struct Reactor {
    pub poller: Arc<Poller>,
    #[cfg(any(target_os = "linux", target_family = "wasm"))]
    events: Vec<IoEvent>,
    #[cfg(not(any(target_os = "linux", target_family = "wasm")))]
    events: Events,
    waiters: HashMap<RawFd, IoWaiters>,
    /// The descriptors registered with this poller, with the serial of
    /// each (`IoWatch`): a descriptor number reused after a close is
    /// registered anew (closing one removes it from every poller).
    registered: HashMap<RawFd, u64>,
    completions: Arc<Mutex<Vec<TaskId>>>,
    pending_jobs: usize,
    /// On wasm targets, the host operations in progress, by number, with
    /// the task waiting for each (#1679).
    #[cfg(target_family = "wasm")]
    host_ops: HashMap<u32, TaskId>,
    /// Their results, from completion until the task takes its own.
    #[cfg(target_family = "wasm")]
    host_results: HashMap<u32, HostResult>,
    #[cfg(target_family = "wasm")]
    next_host_op: u32,
}

/// What a host operation gave (wasm targets): a status and bytes, read by
/// the native that started it.
#[cfg(target_family = "wasm")]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostResult {
    pub status: i32,
    pub data: Vec<u8>,
}

impl Reactor {
    fn new(poller: Arc<Poller>) -> Reactor {
        Reactor {
            poller,
            #[cfg(any(target_os = "linux", target_family = "wasm"))]
            events: Vec::new(),
            #[cfg(not(any(target_os = "linux", target_family = "wasm")))]
            events: Events::new(),
            waiters: HashMap::new(),
            registered: HashMap::new(),
            completions: Arc::new(Mutex::new(Vec::new())),
            pending_jobs: 0,
            #[cfg(target_family = "wasm")]
            host_ops: HashMap::new(),
            #[cfg(target_family = "wasm")]
            host_results: HashMap::new(),
            #[cfg(target_family = "wasm")]
            next_host_op: 0,
        }
    }

    fn idle(&self) -> bool {
        #[cfg(target_family = "wasm")]
        if !self.host_ops.is_empty() {
            return false;
        }
        self.waiters.is_empty() && self.pending_jobs == 0
    }

    /// The interest to arm for a descriptor, from who is waiting on it
    /// (on Linux it is registered for both directions, edge-triggered,
    /// once: nothing to arm).
    #[cfg(any(target_os = "linux", target_family = "wasm"))]
    fn arm(&self, _fd: RawFd) {}

    /// The interest to arm for a descriptor, from who is waiting on it.
    #[cfg(not(any(target_os = "linux", target_family = "wasm")))]
    fn arm(&self, fd: RawFd) {
        let Some(w) = self.waiters.get(&fd) else {
            return;
        };
        let interest = match (!w.readers.is_empty(), !w.writers.is_empty()) {
            (true, true) => Event::all(fd as usize),
            (true, false) => Event::readable(fd as usize),
            (false, true) => Event::writable(fd as usize),
            (false, false) => Event::none(fd as usize),
        };
        // SAFETY: the descriptor is registered and open while it has
        // waiters (sockets deregister before closing).
        let source = unsafe { BorrowedFd::borrow_raw(fd) };
        let _ = self.poller.modify(source, interest);
    }
}

/// A task to start on another worker: its handle (made by the task that
/// spawned it, which returns it at once) and its block.
pub struct SpawnRequest {
    pub handle: SendRc<TaskHandle>,
    pub block: SharedValue,
}

/// What other threads leave for a worker.
#[derive(Default)]
pub struct Inbox {
    /// Its tasks to wake.
    pub wakes: Vec<TaskId>,
    pub spawns: Vec<SpawnRequest>,
}

#[derive(Default)]
struct WorkerSlot {
    inbox: Mutex<Inbox>,
    /// Whether the inbox may hold something (read without its lock at
    /// every task switch).
    mail: AtomicBool,
    /// The worker's poller, to wake it when it waits (set when it starts).
    poller: std::sync::OnceLock<Arc<Poller>>,
    /// Held while it is being started: when its poller or its thread
    /// could not be made, the time before which it is not tried again
    /// (the tasks meant for it stay where they are spawned until then).
    starting: Mutex<Option<Instant>>,
    /// The numbers of its tasks, given out by whoever spawns one there.
    next_id: AtomicU32,
    started: AtomicBool,
    /// Whether it has put its blocked tasks in `Workers::report`.
    reported: AtomicBool,
}

/// How long a worker that could not be started (`Workers::start`) is
/// left before it is tried again.
const START_RETRY: Duration = Duration::from_secs(1);

/// The worker threads of a program (`QUARZ_THREADS`, by default as many
/// as the CPUs the process may use): a slot each, the thread started when
/// a task is first placed there.
/// Worker 0 is the thread that runs the main program.
pub struct Workers {
    slots: Vec<WorkerSlot>,
    next: AtomicUsize,
    /// Which workers have nothing at all to do (for deadlock detection).
    // (One worker on wasm targets: nothing is idle-tracked there.)
    #[cfg_attr(target_family = "wasm", allow(dead_code))]
    idle: Mutex<Vec<bool>>,
    stopping: AtomicBool,
    exit_code: Mutex<Option<i32>>,
    /// Set when the main worker finds a deadlock: the others, woken, put
    /// their blocked tasks in `report`, for its message.
    report_wanted: AtomicBool,
    report: Mutex<Vec<(u32, TaskId, String)>>,
}

impl Workers {
    pub fn new(count: usize) -> Arc<Workers> {
        let count = count.max(1);
        let slots: Vec<WorkerSlot> = (0..count).map(|_| WorkerSlot::default()).collect();
        slots[0].started.store(true, Ordering::Relaxed);
        Arc::new(Workers {
            slots,
            next: AtomicUsize::new(0),
            idle: Mutex::new(vec![false; count]),
            stopping: AtomicBool::new(false),
            exit_code: Mutex::new(None),
            report_wanted: AtomicBool::new(false),
            report: Mutex::new(Vec::new()),
        })
    }

    /// `QUARZ_THREADS`, or, when it is unset (or not a positive number),
    /// the number of CPUs the process may use (its affinity mask and, on
    /// Linux, its cgroup's CPU quota), as Go's `GOMAXPROCS` defaults to.
    ///
    /// On wasm targets, one: the module has one thread (#1679).
    pub fn count_from_env() -> usize {
        if cfg!(target_family = "wasm") {
            return 1;
        }
        std::env::var("QUARZ_THREADS")
            .ok()
            .and_then(|s| s.trim().parse::<usize>().ok())
            .filter(|n| *n >= 1)
            .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |n| n.get()))
    }

    pub fn count(&self) -> usize {
        self.slots.len()
    }

    /// The worker a new task goes to: each in turn. (Tasks stay where
    /// they start.) Once the program ends, the spawning one.
    pub fn place(&self, from: u32) -> u32 {
        if self.slots.len() == 1 || self.stopping.load(Ordering::Acquire) {
            return from;
        }
        (self.next.fetch_add(1, Ordering::Relaxed) % self.slots.len()) as u32
    }

    pub fn reserve_id(&self, worker: u32) -> TaskId {
        self.slots[worker as usize]
            .next_id
            .fetch_add(1, Ordering::Relaxed)
    }

    /// Start worker `w` unless it runs already: make its poller, then its
    /// thread with `spawn`, which hands the poller to it. Whether it runs:
    /// not when either could not be made (out of descriptors or threads),
    /// the poller then closed, nor for `START_RETRY` after that.
    pub fn start(&self, w: u32, spawn: impl FnOnce(Arc<Poller>) -> std::io::Result<()>) -> bool {
        let slot = &self.slots[w as usize];
        if slot.started.load(Ordering::Acquire) {
            return true;
        }
        let mut retry_at = lock(&slot.starting);
        if slot.started.load(Ordering::Acquire) {
            return true;
        }
        let now = Instant::now();
        if retry_at.is_some_and(|t| now < t) {
            return false;
        }
        let poller = Poller::new().map(Arc::new);
        let made = poller.and_then(|p| {
            spawn(p.clone())?;
            Ok(p)
        });
        match made {
            Ok(p) => {
                // Its thread sets it too (`Scheduler::with_poller`): whoever
                // posts to it once this returns wakes it.
                let _ = slot.poller.set(p);
                slot.started.store(true, Ordering::Release);
                true
            }
            Err(_) => {
                *retry_at = Some(now + START_RETRY);
                false
            }
        }
    }

    pub fn set_poller(&self, w: u32, poller: Arc<Poller>) {
        let _ = self.slots[w as usize].poller.set(poller);
    }

    fn notify(&self, w: u32) {
        if let Some(p) = self.slots[w as usize].poller.get() {
            let _ = p.notify();
        }
    }

    fn post(&self, w: u32, f: impl FnOnce(&mut Inbox)) {
        let slot = &self.slots[w as usize];
        {
            let mut inbox = lock(&slot.inbox);
            f(&mut inbox);
            slot.mail.store(true, Ordering::Release);
        }
        self.notify(w);
    }

    pub fn post_wake(&self, r: TaskRef) {
        self.post(r.worker, |i| i.wakes.push(r.id));
    }

    pub fn post_spawn(&self, w: u32, req: SpawnRequest) {
        self.post(w, |i| i.spawns.push(req));
    }

    fn take_inbox(&self, w: u32) -> Option<Inbox> {
        let slot = &self.slots[w as usize];
        if !slot.mail.load(Ordering::Acquire) {
            return None;
        }
        let mut inbox = lock(&slot.inbox);
        slot.mail.store(false, Ordering::Relaxed);
        Some(std::mem::take(&mut *inbox))
    }

    /// Record whether worker `w` has nothing at all to do; returns whether
    /// no worker has (and nothing is on its way to one): a deadlock.
    #[cfg_attr(target_family = "wasm", allow(dead_code))]
    fn set_idle(&self, w: u32, idle: bool) -> bool {
        let mut all = lock(&self.idle);
        all[w as usize] = idle;
        idle && all.iter().enumerate().all(|(i, &is_idle)| {
            let slot = &self.slots[i];
            (is_idle || !slot.started.load(Ordering::Acquire))
                && lock(&slot.inbox).wakes.is_empty()
                && lock(&slot.inbox).spawns.is_empty()
        })
    }

    /// The blocked tasks of the other workers (the main one asks, having
    /// found a deadlock: they are all idle, and each adds its own when
    /// woken).
    fn collect_reports(&self) -> Vec<(u32, TaskId, String)> {
        let others: Vec<u32> = (1..self.slots.len() as u32)
            .filter(|&w| self.slots[w as usize].started.load(Ordering::Acquire))
            .collect();
        if others.is_empty() {
            return Vec::new();
        }
        self.report_wanted.store(true, Ordering::Release);
        for &w in &others {
            self.notify(w);
        }
        // They answer at once; a bound in case one does not.
        let deadline = Instant::now() + Duration::from_millis(500);
        while Instant::now() < deadline
            && !others
                .iter()
                .all(|&w| self.slots[w as usize].reported.load(Ordering::Acquire))
        {
            std::thread::sleep(Duration::from_millis(1));
        }
        std::mem::take(&mut *lock(&self.report))
    }

    /// Add worker `w`'s blocked tasks to the report, if the main worker
    /// wants one and it has not yet.
    #[cfg_attr(target_family = "wasm", allow(dead_code))]
    fn add_report(&self, w: u32, tasks: impl FnOnce() -> Vec<(u32, TaskId, String)>) {
        if !self.report_wanted.load(Ordering::Acquire) {
            return;
        }
        let slot = &self.slots[w as usize];
        if !slot.reported.load(Ordering::Relaxed) {
            lock(&self.report).extend(tasks());
            slot.reported.store(true, Ordering::Release);
        }
    }

    /// The program ends: the other workers stop.
    pub fn stop(&self) {
        self.stopping.store(true, Ordering::Release);
        for w in 1..self.slots.len() as u32 {
            self.notify(w);
        }
    }

    fn stopping(&self) -> bool {
        self.stopping.load(Ordering::Acquire)
    }

    /// A task on another worker called `exit`: the main worker ends the
    /// program with `code`.
    fn request_exit(&self, code: i32) {
        lock(&self.exit_code).get_or_insert(code);
        self.notify(0);
    }
}

/// What a worker does next (`Scheduler::next_step`).
pub enum Next {
    Run(Rc<TaskHandle>, TaskCoroutine),
    /// Start these tasks other workers placed here.
    Spawn(Vec<SpawnRequest>),
    /// Nothing can ever run again: every task waits, on every worker.
    Idle,
    /// The program ends (another worker than the main one).
    Stop,
    /// A task called `exit` (the main worker).
    Exit(i32),
    /// On wasm targets, where the run loop never blocks: nothing is
    /// runnable now, and something may make a task runnable later, the
    /// earliest timer after this long (measured when this is returned) or
    /// a host operation (`Scheduler::complete_host_op`) when `None`.
    #[cfg(target_family = "wasm")]
    Wait(Option<Duration>),
}

/// A worker's scheduler goes (its interpreter dropped: a REPL reset, a
/// `static` run's interpreter, a test harness's, a program's end where
/// its interpreter is dropped): its tasks never resumed go with it.
/// Dropping a suspended coroutine unwinds its stack (`coro::Coro`); a
/// task waiting inside a cog's native for a block
/// (`TaskHandle::in_native`) would unwind through the cog's `extern "C"`
/// entry, where Rust aborts. Such a task's coroutine is forgotten: its
/// stack is not unwound, and the destructors on it do not run, as at a
/// process's exit (docs/15). Every other task is dropped as before.
impl Drop for Scheduler {
    fn drop(&mut self) {
        for (id, co) in std::mem::take(&mut self.coroutines) {
            let parked_in_native = self
                .tasks
                .get(&id)
                .is_some_and(|t| t.in_native.load(Ordering::Relaxed) > 0);
            if parked_in_native {
                co.forget();
            } else {
                drop(co);
            }
        }
    }
}

pub struct Scheduler {
    /// This worker's number (its tasks' `TaskRef::worker`).
    pub worker: u32,
    pub workers: Arc<Workers>,
    /// This worker's live tasks (a finished one leaves at once) and the
    /// coroutines of those not running.
    tasks: rustc_hash::FxHashMap<TaskId, Rc<TaskHandle>>,
    coroutines: rustc_hash::FxHashMap<TaskId, TaskCoroutine>,
    ready: VecDeque<TaskId>,
    timers: BinaryHeap<Reverse<(Instant, u64, TaskId)>>,
    timer_seq: u64,
    pub current: Option<TaskId>,
    /// The timers neither fired nor cancelled, by number: a cancelled
    /// one stays in the heap until it comes up, and is then skipped.
    pending_timers: rustc_hash::FxHashSet<u64>,
    pub reactor: Reactor,
    /// Called when nothing is runnable, before the scheduler waits (for
    /// IO, a timer or another worker natively; on wasm before it returns
    /// to the host): writes out the program's standard output (#1726).
    pub before_wait: Option<Box<dyn Fn()>>,
}

impl Scheduler {
    /// The scheduler of a program's main worker: the program cannot run
    /// without its poller (the process out of descriptors before it ran
    /// anything), and ends.
    pub fn new(worker: u32, workers: Arc<Workers>) -> Scheduler {
        Scheduler::try_new(worker, workers).unwrap_or_else(|e| {
            eprintln!("quarz: cannot create the IO poller: {e}");
            std::process::exit(1);
        })
    }

    /// The scheduler of worker `worker`, or why its poller could not be
    /// made.
    pub fn try_new(worker: u32, workers: Arc<Workers>) -> std::io::Result<Scheduler> {
        Ok(Scheduler::with_poller(
            worker,
            workers,
            Arc::new(Poller::new()?),
        ))
    }

    /// The scheduler of worker `worker` waiting on `poller` (another
    /// worker's, made by the thread that started it: `Workers::start`).
    pub fn with_poller(worker: u32, workers: Arc<Workers>, poller: Arc<Poller>) -> Scheduler {
        let reactor = Reactor::new(poller);
        // From now on posting to this worker wakes it; what was posted
        // before is in its inbox, which it reads first.
        workers.set_poller(worker, reactor.poller.clone());
        Scheduler {
            worker,
            workers,
            tasks: Default::default(),
            coroutines: Default::default(),
            ready: VecDeque::new(),
            timers: BinaryHeap::new(),
            timer_seq: 0,
            current: None,
            pending_timers: Default::default(),
            reactor,
            before_wait: None,
        }
    }

    // ----- IO ---------------------------------------------------------------------

    /// Register a non-blocking descriptor with this worker's poller, if
    /// it is not yet (the first time one of its tasks waits on it: an
    /// edge-triggered registration reports a descriptor that is ready
    /// already). The owner deregisters it before closing it.
    fn ensure_registered(&mut self, fd: RawFd, serial: u64) {
        if self.reactor.registered.get(&fd) == Some(&serial) {
            return;
        }
        #[cfg(any(target_os = "linux", target_family = "wasm"))]
        let _ = self.reactor.poller.add(fd);
        // SAFETY: the caller keeps the descriptor open until `deregister`.
        #[cfg(not(any(target_os = "linux", target_family = "wasm")))]
        let _ = unsafe { self.reactor.poller.add(fd, Event::none(fd as usize)) };
        self.reactor.registered.insert(fd, serial);
    }

    /// Forget a descriptor about to be closed (on this worker; the close
    /// removes it from the other workers' pollers).
    pub fn deregister(&mut self, fd: RawFd) {
        if self.reactor.registered.remove(&fd).is_some() {
            #[cfg(any(target_os = "linux", target_family = "wasm"))]
            let _ = self.reactor.poller.delete(fd);
            // SAFETY: the descriptor is still open (deregistration
            // precedes the close).
            #[cfg(not(any(target_os = "linux", target_family = "wasm")))]
            let _ = self
                .reactor
                .poller
                .delete(unsafe { BorrowedFd::borrow_raw(fd) });
        }
        if let Some(w) = self.reactor.waiters.remove(&fd) {
            for id in w.readers.into_iter().chain(w.writers) {
                self.wake(id);
            }
        }
    }

    /// Record that `id` waits for `fd` (with `serial`, see `IoWatch`) to
    /// become readable (or writable); the caller then parks.
    pub fn wait_fd(&mut self, fd: RawFd, serial: u64, writable: bool, id: TaskId) {
        self.ensure_registered(fd, serial);
        let w = self.reactor.waiters.entry(fd).or_default();
        let list = if writable {
            &mut w.writers
        } else {
            &mut w.readers
        };
        if !list.contains(&id) {
            list.push(id);
        }
        self.reactor.arm(fd);
    }

    /// Forget `id`'s interest in `fd` (its wait ended, by an event or
    /// otherwise).
    pub fn unwait_fd(&mut self, fd: RawFd, id: TaskId) {
        let Some(w) = self.reactor.waiters.get_mut(&fd) else {
            return;
        };
        w.readers.retain(|t| *t != id);
        w.writers.retain(|t| *t != id);
        if w.readers.is_empty() && w.writers.is_empty() {
            self.reactor.waiters.remove(&fd);
            // SAFETY: the descriptor is open while it is registered.
            #[cfg(not(any(target_os = "linux", target_family = "wasm")))]
            let _ = self.reactor.poller.modify(
                unsafe { BorrowedFd::borrow_raw(fd) },
                Event::none(fd as usize),
            );
        } else {
            self.reactor.arm(fd);
        }
    }

    /// Run `job` on a helper thread of `kind`'s pool; the task `id` is
    /// woken when it finishes and takes the result from the returned
    /// receiver: `Err` when no helper could ever run it (none could be
    /// started and the pool has none). Setting the returned flag before a
    /// helper takes the job drops it unrun (the task stopped waiting:
    /// `Task::Cancelled`).
    pub fn offload<T: Send + 'static>(
        &mut self,
        id: TaskId,
        kind: JobKind,
        job: impl FnOnce() -> T + Send + 'static,
    ) -> (
        std::sync::mpsc::Receiver<std::io::Result<T>>,
        Arc<AtomicBool>,
    ) {
        let (tx, rx) = std::sync::mpsc::channel();
        let completions = self.reactor.completions.clone();
        let poller = self.reactor.poller.clone();
        let dropped = Arc::new(AtomicBool::new(false));
        let flag = dropped.clone();
        // Before the submit: a job failed at once completes there.
        self.reactor.pending_jobs += 1;
        pool_submit(
            kind,
            Box::new(move |failed: Option<std::io::Error>| {
                match failed {
                    Some(e) => {
                        let _ = tx.send(Err(e));
                    }
                    None if flag.load(Ordering::Acquire) => debug_hooks::skipped(),
                    None => {
                        debug_hooks::slow(kind);
                        debug_hooks::panic_in_job();
                        let _ = tx.send(Ok(job()));
                    }
                }
                // One completion per job, run, dropped or failed: it
                // balances `pending_jobs`.
                completions.lock().unwrap().push(id);
                let _ = poller.notify();
            }),
        );
        (rx, dropped)
    }

    /// Wait for IO events (at most `timeout`) and wake the tasks they
    /// concern. Returns whether any task was woken.
    fn poll_io(&mut self, timeout: Option<Duration>) -> bool {
        let mut woke = false;
        let mut events = std::mem::take(&mut self.reactor.events);
        #[cfg(any(target_os = "linux", target_family = "wasm"))]
        let happened: Vec<(RawFd, bool, bool, bool)> = {
            events.clear();
            let _ = self.reactor.poller.wait(&mut events, timeout);
            events
                .iter()
                .map(|e| (e.fd, e.readable, e.writable, e.failed))
                .collect()
        };
        #[cfg(not(any(target_os = "linux", target_family = "wasm")))]
        let happened: Vec<(RawFd, bool, bool, bool)> = {
            events.clear();
            let _ = self.reactor.poller.wait(&mut events, timeout);
            events
                .iter()
                .map(|ev| {
                    let failed = ev.is_err() == Some(true) || ev.is_interrupt();
                    (ev.key as RawFd, ev.readable, ev.writable, failed)
                })
                .collect()
        };
        self.reactor.events = events;
        let mut rearm = Vec::new();
        for (fd, readable, writable, failed) in happened {
            let Some(w) = self.reactor.waiters.get_mut(&fd) else {
                continue;
            };
            let mut woken = Vec::new();
            if readable || failed {
                woken.append(&mut w.readers);
            }
            if writable || failed {
                woken.append(&mut w.writers);
            }
            if w.readers.is_empty() && w.writers.is_empty() {
                self.reactor.waiters.remove(&fd);
            } else {
                rearm.push(fd);
            }
            for id in woken {
                self.wake(id);
                woke = true;
            }
        }
        for fd in rearm {
            self.reactor.arm(fd);
        }
        let done: Vec<TaskId> = std::mem::take(&mut *self.reactor.completions.lock().unwrap());
        for id in done {
            self.reactor.pending_jobs = self.reactor.pending_jobs.saturating_sub(1);
            self.wake(id);
            woke = true;
        }
        woke
    }

    /// When the earliest timer is due.
    fn next_timer(&mut self) -> Option<Instant> {
        loop {
            let Reverse((when, seq, _)) = self.timers.peek().cloned()?;
            if !self.pending_timers.contains(&seq) {
                self.timers.pop();
                continue;
            }
            return Some(when);
        }
    }

    pub fn task(&self, id: TaskId) -> &Rc<TaskHandle> {
        self.tasks.get(&id).expect("a task of this worker")
    }

    /// This worker's tasks that have not finished.
    pub fn live_tasks(&self) -> Vec<Rc<TaskHandle>> {
        self.tasks
            .values()
            .filter(|t| !t.is_done())
            .cloned()
            .collect()
    }

    /// How many tasks this worker has (whether any other than the current
    /// one may want to run).
    pub fn task_count(&self) -> usize {
        self.tasks.len()
    }

    /// The running task, without taking a reference to its handle.
    pub fn current_ref(&self) -> TaskRef {
        TaskRef {
            worker: self.worker,
            id: self.current.expect("no current task"),
        }
    }

    /// Whether nothing but this worker holds the running task's handle:
    /// the table's reference, the one the run holds (`Next::Run`'s,
    /// passed to `after_resume`) and the one its coroutine's body keeps
    /// while it runs (`adopt`'s `handle_for_body`). Then no `Task` value of it is left
    /// anywhere (a joiner holds one while it waits; a scope and a
    /// `Task.__contain` list hold their tasks'), and the only way to
    /// make one is `Task.current` in the task itself, which the caller
    /// rules out or accepts (`Interp::task_body`), so nothing will read
    /// its result. Exact on this worker; a holder on
    /// another worker that lets go just after makes it false-then-true,
    /// which errs to keeping the result.
    pub fn current_is_discarded(&self) -> bool {
        const OURS: usize = 3;
        let Some(task) = self.current.and_then(|id| self.tasks.get(&id)) else {
            return false;
        };
        debug_assert!(Rc::strong_count(task) >= OURS);
        Rc::strong_count(task) == OURS
    }

    /// The task being run, if one is (none between two tasks, and
    /// after a worker job's last).
    pub fn current_id(&self) -> Option<TaskId> {
        self.current
    }

    pub fn current_task(&self) -> Rc<TaskHandle> {
        let id = self.current.expect("no current task");
        self.task(id).clone()
    }

    /// Create a task of this worker running `body` on its own coroutine
    /// stack.
    pub fn spawn(
        &mut self,
        body: Box<dyn FnOnce() -> TaskExit>,
        scope: Option<Rc<ScopeInner>>,
        name: String,
        stack_size: usize,
    ) -> Rc<TaskHandle> {
        self.spawn_with(body, scope, name, stack_size, None, false)
    }

    /// `spawn`, with the task's sink, and whether it is one itself
    /// (`TaskHandle::with_sink`).
    pub fn spawn_with(
        &mut self,
        body: Box<dyn FnOnce() -> TaskExit>,
        scope: Option<Rc<ScopeInner>>,
        name: String,
        stack_size: usize,
        sink: Option<Rc<TaskHandle>>,
        is_sink: bool,
    ) -> Rc<TaskHandle> {
        let id = self.workers.reserve_id(self.worker);
        let handle = TaskHandle::with_sink(self.worker, id, scope, name, sink, is_sink);
        self.adopt(handle.clone(), body, stack_size);
        handle
    }

    /// Start a task made for this worker (here or by another worker).
    pub fn adopt(
        &mut self,
        handle: Rc<TaskHandle>,
        body: Box<dyn FnOnce() -> TaskExit>,
        stack_size: usize,
    ) {
        let id = handle.id;
        let handle_for_body = handle.clone();
        let coroutine = Coro::new(stack_size, move |yielder: &Suspender, ()| {
            let y = yielder as *const Suspender as *mut Suspender;
            handle_for_body.yielder.store(y, Ordering::Relaxed);
            // Leave a margin below which calls raise SystemStackError
            // (the marker is near the top; frames above it are the
            // coroutine's own entry frames).
            let marker = 0u8;
            let base = &marker as *const u8 as usize;
            let (limit, range) = coro::bounds(base, stack_size);
            handle_for_body.stack_limit.store(limit, Ordering::Relaxed);
            handle_for_body.stack_low.store(range.0, Ordering::Relaxed);
            handle_for_body.stack_high.store(range.1, Ordering::Relaxed);
            coro::enter(yielder, limit, range);
            body()
        });
        self.tasks.insert(id, handle);
        self.coroutines.insert(id, coroutine);
        self.ready.push_back(id);
    }

    /// Make a task of this worker ready, if it waits.
    pub fn wake(&mut self, id: TaskId) {
        let Some(task) = self.tasks.get(&id) else {
            return;
        };
        if task.state() == TaskState::Waiting {
            task.set_state(TaskState::Ready);
            self.ready.push_back(id);
        }
    }

    /// Make a task ready, if it waits, whichever worker runs it (another
    /// worker gets it in its inbox).
    pub fn wake_ref(&mut self, r: TaskRef) {
        if r.worker == self.worker {
            self.wake(r.id);
        } else {
            self.workers.post_wake(r);
        }
    }

    /// Mark the current task ready again (for `Task.yield`); the caller
    /// then suspends.
    pub fn requeue_current(&mut self) {
        let id = self.current.expect("no current task");
        self.task(id).set_state(TaskState::Ready);
        self.ready.push_back(id);
    }

    /// A host operation started for task `id` (wasm targets): its number,
    /// for the host to complete it with. The task waits until then (the
    /// caller parks it, as for a descriptor). The native that starts one
    /// (`JS::Value#await`, `natives/js.rs`) gives it up when its task
    /// stops waiting before taking the result (`abandon_host_op`), or it
    /// keeps the reactor from being idle and its result is never taken.
    #[cfg(target_family = "wasm")]
    pub fn start_host_op(&mut self, id: TaskId) -> u32 {
        let r = &mut self.reactor;
        let op = r.next_host_op;
        r.next_host_op = r.next_host_op.wrapping_add(1);
        r.host_ops.insert(op, id);
        op
    }

    /// The host completed operation `op`: keep its result and wake its
    /// task. False for a number not in progress (completed already, or
    /// never started).
    #[cfg(target_family = "wasm")]
    pub fn complete_host_op(&mut self, op: u32, result: HostResult) -> bool {
        let Some(id) = self.reactor.host_ops.remove(&op) else {
            return false;
        };
        self.reactor.host_results.insert(op, result);
        self.wake(id);
        true
    }

    /// The result of a completed host operation, once.
    #[cfg(target_family = "wasm")]
    pub fn take_host_result(&mut self, op: u32) -> Option<HostResult> {
        self.reactor.host_results.remove(&op)
    }

    /// Give up operation `op`, whose task no longer waits for it (it was
    /// cancelled): a later completion is refused (`complete_host_op`
    /// answers false, and the host drops what it had), and a result it
    /// got already is returned, for the caller to release what it holds.
    #[cfg(target_family = "wasm")]
    pub fn abandon_host_op(&mut self, op: u32) -> Option<HostResult> {
        self.reactor.host_ops.remove(&op);
        self.reactor.host_results.remove(&op)
    }

    /// Whether anything waits on the host: a host operation or a timer
    /// (wasm targets). The driven run loop then hands the host a turn
    /// after a run of turns (`Interp::run_steps`), so that what the host
    /// settles gets in, and a timer fires where the host's clock only
    /// moves between turns (a Worker's).
    #[cfg(target_family = "wasm")]
    pub fn waits_on_host(&mut self) -> bool {
        !self.reactor.host_ops.is_empty() || self.next_timer().is_some()
    }

    pub fn add_timer(&mut self, after: Duration, id: TaskId) -> u64 {
        self.add_timer_at(Instant::now() + after, id)
    }

    /// A timer that fires at `when` (a deadline the caller also tests).
    pub fn add_timer_at(&mut self, when: Instant, id: TaskId) -> u64 {
        self.timer_seq += 1;
        let seq = self.timer_seq;
        self.timers.push(Reverse((when, seq, id)));
        self.pending_timers.insert(seq);
        seq
    }

    /// Cancel a timer, whether or not it has fired (a task woken some
    /// other way cancels its timer, or the timer would wake it in its
    /// next wait).
    pub fn cancel_timer(&mut self, seq: u64) {
        self.pending_timers.remove(&seq);
    }

    /// Whether a timer has neither fired nor been cancelled.
    pub fn timer_pending(&self, seq: u64) -> bool {
        self.pending_timers.contains(&seq)
    }

    fn fire_due_timers(&mut self, block: bool) -> bool {
        let mut fired = false;
        loop {
            let Some(Reverse((when, seq, tid))) = self.timers.peek().cloned() else {
                return fired;
            };
            if !self.pending_timers.contains(&seq) {
                self.timers.pop();
                continue;
            }
            let now = Instant::now();
            if when > now {
                if block && !fired {
                    std::thread::sleep(when - now);
                } else {
                    return fired;
                }
            }
            self.timers.pop();
            self.pending_timers.remove(&seq);
            self.wake(tid);
            fired = true;
        }
    }

    /// What to do next: the next runnable task and its coroutine, or
    /// tasks to start. Sleeps for the earliest timer, IO, or (with other
    /// workers) a message, when nothing is ready.
    pub fn next_step(&mut self) -> Next {
        let multi = self.workers.count() > 1;
        self.fire_due_timers(false);
        // Keep IO flowing while tasks are busy (on Linux one epoll_wait:
        // polling only every 32 switches measured slower, the woken tasks
        // waiting longer).
        if !self.reactor.idle() {
            self.poll_io(Some(Duration::ZERO));
        }
        loop {
            if multi {
                if self.worker == 0 {
                    if let Some(code) = *lock(&self.workers.exit_code) {
                        return Next::Exit(code);
                    }
                } else if self.workers.stopping() {
                    return Next::Stop;
                }
                if let Some(inbox) = self.workers.take_inbox(self.worker) {
                    for id in inbox.wakes {
                        self.wake(id);
                    }
                    if !inbox.spawns.is_empty() {
                        return Next::Spawn(inbox.spawns);
                    }
                }
            }
            while let Some(id) = self.ready.pop_front() {
                // A finished task is gone from the table (a late wake can
                // still have queued it).
                let task = match self.tasks.get(&id) {
                    Some(t) if t.state() != TaskState::Done => t.clone(),
                    _ => continue,
                };
                if let Some(co) = self.coroutines.remove(&id) {
                    task.set_state(TaskState::Running);
                    self.current = Some(id);
                    return Next::Run(task, co);
                }
            }
            // Nothing runnable: what the program printed is written out
            // before it waits (#1726).
            if let Some(f) = &self.before_wait {
                f();
            }
            // On wasm the loop never blocks: it returns to the host when
            // nothing is runnable (#1679, #1676 plan §2a).
            #[cfg(target_family = "wasm")]
            {
                if self.fire_due_timers(false) {
                    continue;
                }
                let after = self
                    .next_timer()
                    .map(|when| when.saturating_duration_since(Instant::now()));
                if after.is_none() && self.reactor.idle() {
                    return Next::Idle;
                }
                return Next::Wait(after);
            }
            #[cfg(not(target_family = "wasm"))]
            {
                if !multi {
                    if self.reactor.idle() {
                        if !self.fire_due_timers(true) {
                            return Next::Idle;
                        }
                        continue;
                    }
                    // Nothing runnable: wait for IO, or for the next timer.
                    let timeout = self
                        .next_timer()
                        .map(|when| when.saturating_duration_since(Instant::now()));
                    self.poll_io(timeout);
                    self.fire_due_timers(false);
                    continue;
                }
                // Nothing runnable, with other workers: wait for IO, the next
                // timer, or a message (the poller's notification). A worker
                // with no timer and no IO is idle; when every worker is, with
                // nothing on its way, no task can run again.
                let timeout = self
                    .next_timer()
                    .map(|when| when.saturating_duration_since(Instant::now()));
                let idle = timeout.is_none() && self.reactor.idle();
                if idle && self.workers.set_idle(self.worker, true) {
                    if self.worker == 0 {
                        self.workers.set_idle(0, false);
                        return Next::Idle;
                    }
                    self.workers.notify(0);
                }
                self.poll_io(timeout);
                if self.worker != 0 {
                    self.workers
                        .add_report(self.worker, || self.blocked_tasks());
                }
                if idle {
                    self.workers.set_idle(self.worker, false);
                }
                self.fire_due_timers(false);
            }
        }
    }

    /// Put a task back after it yielded or finished.
    pub fn after_resume(
        &mut self,
        task: Rc<TaskHandle>,
        co: TaskCoroutine,
        result: Resumed<TaskExit>,
    ) -> Option<i32> {
        self.current = None;
        let id = task.id;
        match result {
            Resumed::Yield => {
                self.coroutines.insert(id, co);
                if task.state() == TaskState::Running {
                    task.set_state(TaskState::Ready);
                    self.ready.push_back(id);
                }
                None
            }
            Resumed::Return(exit) => {
                drop(co);
                match exit {
                    TaskExit::Exit(code) => {
                        // Under the joiners' lock, as below (`deliver_exit`).
                        {
                            let _joiners = lock(&task.joiners);
                            task.set_state(TaskState::Done);
                        }
                        if self.worker != 0 {
                            // The main worker ends the program.
                            self.workers.request_exit(code);
                            return None;
                        }
                        Some(code)
                    }
                    TaskExit::Result(r) => {
                        let failed = matches!(r, TaskResult::Error(_));
                        // A failure of its own (not the end of a
                        // cancellation it was asked for) is its scope's,
                        // noted before it is seen done (#1744).
                        if failed && !task.cancel_requested() {
                            if let Some(scope) = &task.scope {
                                scope.note_failure(task.task_ref());
                            }
                        }
                        // The result (or exception) passes to whoever
                        // awaits the task; it is in place before the task
                        // is seen done.
                        match &r {
                            TaskResult::Value(v) | TaskResult::Error(v) => v.share(),
                        }
                        // Readers of the result wait until this worker's
                        // references are gone (below).
                        let released = task.released.clone();
                        released.store(false, Ordering::Release);
                        *lock(&task.result) = Some(r);
                        let joiners = {
                            // Under the joiners' lock, so that a task
                            // registering as a joiner either sees it done or
                            // is woken.
                            let mut j = lock(&task.joiners);
                            task.set_state(TaskState::Done);
                            std::mem::take(&mut *j)
                        };
                        let me = task.task_ref();
                        let scope = if failed { task.scope.clone() } else { None };
                        // This worker lets the task go before anyone is
                        // woken: those who wait for it hold its handle, and
                        // the table lets it go (a program spawning a task
                        // per request would keep them all). Released after
                        // the wake, the handle (and the result in it) could
                        // be released last here, after the awaiter moved on:
                        // late, on this worker, or never if the program
                        // ended first (#374). A reader that saw it done
                        // without being a joiner waits for `released`.
                        self.tasks.remove(&id);
                        drop(task);
                        released.store(true, Ordering::Release);
                        for j in joiners {
                            self.wake_ref(j);
                        }
                        // A failing child cancels its siblings and wakes the
                        // scope's owner so that the failure propagates at
                        // once.
                        if let Some(scope) = scope {
                            if scope.cancel() {
                                for c in scope.cancel_children_except(me) {
                                    self.wake_ref(c);
                                }
                            }
                            self.wake_ref(scope.owner);
                        }
                        None
                    }
                }
            }
        }
    }

    /// This worker's blocked tasks: worker, number and name.
    fn blocked_tasks(&self) -> Vec<(u32, TaskId, String)> {
        self.tasks
            .values()
            .filter(|t| t.state() == TaskState::Waiting)
            .map(|t| (self.worker, t.id, t.name.clone()))
            .collect()
    }

    /// The tasks that are blocked, on every worker, for the deadlock
    /// report: `name (number)`, the number prefixed with the worker's
    /// (`1:3`) but on the main one.
    pub fn waiting_tasks(&self) -> Vec<String> {
        let mut waiting = self.blocked_tasks();
        if self.worker == 0 {
            waiting.extend(self.workers.collect_reports());
        }
        waiting.sort();
        waiting
            .into_iter()
            .map(|(w, id, name)| match w {
                0 => format!("{name} ({id})"),
                _ => format!("{name} ({w}:{id})"),
            })
            .collect()
    }
}

/// Resume a task's coroutine outside of the scheduler's borrow.
pub fn resume(task: &TaskHandle, co: &mut TaskCoroutine) -> Resumed<TaskExit> {
    coro::resume(
        co,
        task.yielder.load(Ordering::Relaxed),
        task.stack_limit.load(Ordering::Relaxed),
        task.stack_range(),
    )
}

// ----- the helper thread pools --------------------------------------------------------

/// A queued job: called with `None` on a helper thread to run it, or
/// with the error that leaves its pool without a thread to fail it.
type Job = Box<dyn FnOnce(Option<std::io::Error>) + Send + 'static>;

/// Which pool an offloaded job runs in (#1128).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum JobKind {
    /// Everything but name resolution: file IO, binds, child processes,
    /// `Task.blocking`. Never waits for a thread: when all are busy a new
    /// one is started, so a long `Task.blocking` computation cannot hold
    /// up file IO.
    General,
    /// Name resolution (`getaddrinfo`), which a peer choosing the names
    /// can make slow: at most `QUARZ_LOOKUP_THREADS` threads, further
    /// lookups waiting for one.
    Lookup,
}

/// The name-resolution threads by default.
pub const LOOKUP_THREADS: usize = 16;

/// `QUARZ_LOOKUP_THREADS`, read as `QUARZ_THREADS` is: unset, malformed
/// or below 1 gives the default.
pub fn lookup_threads_from_env() -> usize {
    std::env::var("QUARZ_LOOKUP_THREADS")
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .filter(|n| *n >= 1)
        .unwrap_or(LOOKUP_THREADS)
}

/// Threads for offloaded work of one kind, kept once started.
struct Pool {
    state: Mutex<PoolState>,
    available: std::sync::Condvar,
    /// The most threads; `None`: unbounded.
    max: Option<usize>,
}

/// The pool's counts change only under its lock, together with the
/// queue: a submit queues its job and decides on a thread in one step,
/// so another worker's submit sees both (#1128, review round 1).
///
/// Invariant: while `jobs` is not empty, `live + starting >= 1`, so some
/// thread will take them. A thread never ends once started.
#[derive(Default)]
struct PoolState {
    jobs: VecDeque<Job>,
    /// Threads waiting for a job, including ones still starting.
    idle: usize,
    /// Threads that have started, busy or idle.
    live: usize,
    /// Threads being started (the lock is released meanwhile).
    starting: usize,
}

fn pool(kind: JobKind) -> &'static Pool {
    static GENERAL: std::sync::OnceLock<Pool> = std::sync::OnceLock::new();
    static LOOKUP: std::sync::OnceLock<Pool> = std::sync::OnceLock::new();
    let (cell, max) = match kind {
        JobKind::General => (&GENERAL, None),
        JobKind::Lookup => (&LOOKUP, Some(lookup_threads_from_env())),
    };
    cell.get_or_init(|| Pool {
        state: Mutex::new(PoolState::default()),
        available: std::sync::Condvar::new(),
        max,
    })
}

/// Queue `job`, and start a thread when fewer are idle (or starting)
/// than jobs wait and the pool has room. A thread that cannot be
/// started is no error while the pool has another, started or starting,
/// which takes the jobs when free. When the failure leaves it with none,
/// every queued job is failed with the error (its task raises
/// `SystemCallError`), so that none waits for a thread that will not
/// come (#1128).
fn pool_submit(kind: JobKind, job: Job) {
    let pool = pool(kind);
    let mut q = pool.state.lock().unwrap();
    q.jobs.push_back(job);
    let room = pool.max.is_none_or(|m| q.live + q.starting < m);
    if q.idle >= q.jobs.len() || !room {
        drop(q);
        pool.available.notify_one();
        return;
    }
    // It counts as idle until it takes a job.
    q.idle += 1;
    q.starting += 1;
    drop(q);
    let started = debug_hooks::spawn_allowed().and_then(|()| {
        std::thread::Builder::new()
            .name("quarz-helper".to_string())
            .spawn(move || pool_worker(pool))
    });
    let mut q = pool.state.lock().unwrap();
    q.starting -= 1;
    let e = match started {
        Ok(_) => {
            q.live += 1;
            return;
        }
        Err(e) => e,
    };
    q.idle -= 1;
    if q.live + q.starting > 0 {
        // Another thread takes the queued jobs, ours among them.
        drop(q);
        pool.available.notify_one();
        return;
    }
    let stranded: Vec<Job> = q.jobs.drain(..).collect();
    drop(q);
    for job in stranded {
        let again = match e.raw_os_error() {
            Some(code) => std::io::Error::from_raw_os_error(code),
            None => std::io::Error::new(e.kind(), e.to_string()),
        };
        job(Some(again));
    }
}

/// Run `f` on a thread of the runtime's own (a worker, a helper): a panic
/// in it ends the program with status 101, as one on the main thread
/// does, the panic hook having printed it, and the program's output
/// written out first, with what a helper's block printed so far (#1719). Left to end only its thread,
/// it would leave tasks waiting for what that thread was doing: a
/// worker's tasks, or the task whose job a helper ran (#1156).
pub(crate) fn exit_on_panic<R>(f: impl FnOnce() -> R) -> R {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)) {
        Ok(r) => r,
        Err(_) => {
            crate::transfer::write_worker_output();
            crate::interp::flush_registered_output();
            std::process::exit(101)
        }
    }
}

fn pool_worker(pool: &'static Pool) {
    exit_on_panic(|| pool_loop(pool))
}

fn pool_loop(pool: &'static Pool) -> ! {
    loop {
        let job = {
            let mut q = pool.state.lock().unwrap();
            loop {
                if let Some(job) = q.jobs.pop_front() {
                    q.idle -= 1;
                    break job;
                }
                q = pool.available.wait(q).unwrap();
            }
        };
        job(None);
        pool.state.lock().unwrap().idle += 1;
    }
}

/// Test devices for the pools, read only in debug builds (#1128): a
/// release build has none of them.
///
/// - `QUARZ_TEST_SLOW_LOOKUP=ms`: a lookup job sleeps that long before
///   it runs (name resolution cannot be stubbed without root).
/// - `QUARZ_TEST_HELPER_SPAWNS=n`: after `n` helper threads, starting
///   one fails as under a thread limit (`RLIMIT_NPROC` counts every
///   thread of the user, other tests' included, so it cannot be set for
///   one program).
/// - `QUARZ_TEST_SPAWN_DELAY=ms`: starting a helper thread takes that
///   long, so that another worker's submit falls while it starts.
/// - `QUARZ_TEST_PANIC_JOB=1`: a job panics before it runs, as a bug in
///   a native's job would (#1156).
/// - `QUARZ_TEST_SLOW_LOOKUP` or `QUARZ_TEST_HELPER_SPAWNS` set: a job
///   dropped unrun (its task cancelled) prints `quarz: dropped a
///   cancelled helper job` on standard error.
mod debug_hooks {
    #[cfg(debug_assertions)]
    fn var(name: &str) -> Option<u64> {
        std::env::var(name).ok()?.trim().parse().ok()
    }

    #[cfg(debug_assertions)]
    pub(super) fn slow(kind: super::JobKind) {
        if kind != super::JobKind::Lookup {
            return;
        }
        if let Some(ms) = var("QUARZ_TEST_SLOW_LOOKUP") {
            std::thread::sleep(std::time::Duration::from_millis(ms));
        }
    }

    #[cfg(debug_assertions)]
    pub(super) fn spawn_allowed() -> std::io::Result<()> {
        use std::sync::atomic::{AtomicU64, Ordering};
        static STARTED: AtomicU64 = AtomicU64::new(0);
        if let Some(ms) = var("QUARZ_TEST_SPAWN_DELAY") {
            std::thread::sleep(std::time::Duration::from_millis(ms));
        }
        match var("QUARZ_TEST_HELPER_SPAWNS") {
            Some(n) if STARTED.fetch_add(1, Ordering::AcqRel) >= n => {
                Err(std::io::Error::from_raw_os_error(libc::EAGAIN))
            }
            _ => Ok(()),
        }
    }

    #[cfg(debug_assertions)]
    pub(super) fn skipped() {
        if var("QUARZ_TEST_SLOW_LOOKUP").is_some() || var("QUARZ_TEST_HELPER_SPAWNS").is_some() {
            eprintln!("quarz: dropped a cancelled helper job");
        }
    }

    #[cfg(debug_assertions)]
    pub(super) fn panic_in_job() {
        if var("QUARZ_TEST_PANIC_JOB").is_some_and(|n| n != 0) {
            panic!("a helper thread's job panicked (QUARZ_TEST_PANIC_JOB)");
        }
    }

    #[cfg(not(debug_assertions))]
    pub(super) fn slow(_: super::JobKind) {}

    #[cfg(not(debug_assertions))]
    pub(super) fn panic_in_job() {}

    #[cfg(not(debug_assertions))]
    pub(super) fn spawn_allowed() -> std::io::Result<()> {
        Ok(())
    }

    #[cfg(not(debug_assertions))]
    pub(super) fn skipped() {}
}

#[cfg(test)]
mod teardown_tests {
    use super::*;

    /// A frame as a cog's entry is: `extern "C"`, which a Rust unwind may
    /// not cross (it aborts). The task suspends inside it, as a task does
    /// in a block a cog's native called (`native_ext::call_block`).
    extern "C" fn parked_in_extern_c() {
        suspend_raw();
    }

    /// A scheduler holding `task`, suspended inside `parked_in_extern_c`,
    /// marked as waiting in a native when `in_native`, then dropped.
    fn drop_with_a_parked_task(in_native: bool) {
        let mut sched = Scheduler::new(0, Workers::new(1));
        let task = TaskHandle::new(0, 1, None, "parked".to_string());
        sched.adopt(
            task.clone(),
            Box::new(|| {
                parked_in_extern_c();
                TaskExit::Exit(0)
            }),
            256 * 1024,
        );
        let mut co = sched.coroutines.remove(&1).expect("the coroutine");
        assert!(matches!(resume(&task, &mut co), Resumed::Yield));
        if in_native {
            task.set_in_native(true);
        }
        sched.coroutines.insert(1, co);
        drop(sched);
    }

    /// A task parked inside a cog's native is not unwound when its
    /// scheduler goes (the unwind would abort at the `extern "C"` frame):
    /// the test returns. (With `in_native` false, or the forget of
    /// `Scheduler`'s `Drop` removed, the process aborts: checked by hand,
    /// as a test cannot survive it.)
    #[test]
    fn a_task_parked_in_a_native_is_not_unwound() {
        drop_with_a_parked_task(true);
    }
}
