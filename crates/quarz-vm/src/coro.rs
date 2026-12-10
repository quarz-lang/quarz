//! Task switching: what the scheduler (`sched.rs`) uses of a coroutine,
//! and nothing more (#1677, part of #1676):
//! - create a task's coroutine from a body and a stack size;
//! - resume it, which yields or returns;
//! - suspend the running one;
//! - drop a suspended one, which unwinds its stack, or forget it;
//! - the running task's stack bounds.
//!
//! The native implementation is corosensei. A second back end (wasm's
//! Asyncify) implements the same interface.

use std::cell::Cell;

use corosensei::{Coroutine, CoroutineResult, Yielder};

/// What a running coroutine suspends through: given to its body, kept by
/// the task (`TaskHandle`) for each later resume.
pub type Suspender = Yielder<(), ()>;

/// How a resume ended: the coroutine suspended, or its body returned.
pub enum Resumed<R> {
    Yield,
    Return(R),
}

/// A task's coroutine, on a stack of its own.
pub struct Coro<R>(Coroutine<(), (), R>);

impl<R: 'static> Coro<R> {
    /// A coroutine running `body` on a new stack of `stack_size` bytes,
    /// from its first resume. `body` is the coroutine's own entry
    /// function (no wrapper between it and the switch): the stack bounds
    /// it measures from a local of its frame are those of the stack's
    /// top.
    pub fn new(stack_size: usize, body: impl FnOnce(&Suspender, ()) -> R + 'static) -> Self {
        let stack = corosensei::stack::DefaultStack::new(stack_size).expect("coroutine stack");
        Coro(Coroutine::with_stack(stack, body))
    }

    /// Leave a suspended coroutine as it is: its stack is not unwound
    /// and the destructors on it do not run (a task parked in a cog's
    /// native, see `Scheduler`'s `Drop`). Dropping it instead unwinds its
    /// stack (corosensei's `force_unwind`).
    pub fn forget(self) {
        std::mem::forget(self);
    }
}

thread_local! {
    static YIELDER: Cell<Option<*const Suspender>> = const { Cell::new(None) };
    static STACK_LIMIT: Cell<usize> = const { Cell::new(0) };
    /// The running task's native stack, `(lowest, highest)` address: a
    /// backtrace keeps the frames found there (the unwinder continues
    /// into the stack a coroutine was resumed from).
    static STACK_RANGE: Cell<(usize, usize)> = const { Cell::new((0, usize::MAX)) };
}

/// A coroutine's body entering its task: its suspender and stack bounds
/// become this thread's (`suspend_raw`, `stack_exhausted`,
/// `stack_range`).
pub fn enter(suspender: &Suspender, limit: usize, range: (usize, usize)) {
    YIELDER.with(|c| c.set(Some(suspender as *const _)));
    STACK_LIMIT.with(|l| l.set(limit));
    STACK_RANGE.with(|r| r.set(range));
}

/// Resume `co`, its task's suspender (null before its first run) and
/// stack bounds this thread's while it runs, and this thread's own back
/// after (those of the run loop resuming it).
pub fn resume<R>(
    co: &mut Coro<R>,
    suspender: *const Suspender,
    limit: usize,
    range: (usize, usize),
) -> Resumed<R> {
    let outer = YIELDER.with(|y| y.get());
    let outer_limit = STACK_LIMIT.with(|l| l.get());
    let outer_range = STACK_RANGE.with(|r| r.get());
    YIELDER.with(|c| c.set((!suspender.is_null()).then_some(suspender)));
    STACK_LIMIT.with(|l| l.set(limit));
    STACK_RANGE.with(|r| r.set(range));
    let r = co.0.resume(());
    YIELDER.with(|y| y.set(outer));
    STACK_LIMIT.with(|l| l.set(outer_limit));
    STACK_RANGE.with(|r| r.set(outer_range));
    match r {
        CoroutineResult::Yield(()) => Resumed::Yield,
        CoroutineResult::Return(r) => Resumed::Return(r),
    }
}

/// Suspend the running coroutine. Only valid inside a task, with no
/// `RefCell` borrows of the scheduler held.
pub fn suspend_raw() {
    let yielder = YIELDER
        .with(|y| y.get())
        .expect("suspend outside of a task");
    // SAFETY: the yielder lives as long as the coroutine runs, and this is
    // only called from inside it.
    unsafe { (*yielder).suspend(()) };
}

/// This thread's stack-limit cell (compiled code reads it through
/// `Interp::hot`).
#[inline]
pub fn stack_limit_cell() -> *const Cell<usize> {
    STACK_LIMIT.with(|l| l as *const Cell<usize>)
}

/// The running task's native stack range (see `STACK_RANGE`).
pub fn stack_range() -> (usize, usize) {
    STACK_RANGE.with(|r| r.get())
}

/// Whether the current stack pointer is below the task's limit.
pub fn stack_exhausted() -> bool {
    let marker = 0u8;
    let sp = &marker as *const u8 as usize;
    STACK_LIMIT.with(|l| sp < l.get())
}
