//! Task switching: what the scheduler (`sched.rs`) uses of a coroutine,
//! and nothing more (#1677, part of #1676):
//! - create a task's coroutine from a body and a stack size;
//! - resume it, which yields or returns;
//! - suspend the running one;
//! - drop a suspended one, or forget it;
//! - the running task's stack bounds.
//!
//! Two back ends implement it (#1679):
//! - native: corosensei. Dropping a suspended coroutine unwinds its
//!   stack.
//! - `target_family = "wasm"`: a task runs on a shadow-stack area of its
//!   own in linear memory (`wasm_area`), and its wasm frames are switched
//!   by one of two back ends:
//!   - Asyncify (`wasm` below), in modules for WASI hosts and in
//!     `quarz.wasm`: a switch unwinds the task's wasm frames into a buffer
//!     and rewinds them on the next resume;
//!   - JSPI (`jspi`, the `jspi` feature, #1682), in `--js` modules: the
//!     engine keeps each task's frames on a stack of its own.
//!
//!   Dropping a suspended coroutine frees its area (and buffer) without
//!   running the destructors of the values on its stack (wasm has no
//!   unwinding).

use std::cell::Cell;

#[cfg(all(target_family = "wasm", feature = "jspi"))]
pub use jspi::{bounds, set_compact_frames, Coro, Suspender};
#[cfg(not(target_family = "wasm"))]
pub use native::{bounds, Coro, Suspender};
#[cfg(all(target_family = "wasm", not(feature = "jspi")))]
pub use wasm::{bounds, set_compact_frames, Coro, Suspender};

/// How this runtime switches tasks: `"native"`, `"asyncify"` or `"jspi"`.
/// `quarz-cli` checks it when built for wasm (it runs under WASI, which
/// has no JSPI).
pub const SWITCH: &str = if cfg!(not(target_family = "wasm")) {
    "native"
} else if cfg!(feature = "jspi") {
    "jspi"
} else {
    "asyncify"
};

/// How a resume ended: the coroutine suspended, or its body returned.
pub enum Resumed<R> {
    Yield,
    Return(R),
}

#[cfg(not(target_family = "wasm"))]
mod native {
    use super::Resumed;
    use corosensei::{Coroutine, CoroutineResult, Yielder};

    /// What a running coroutine suspends through: given to its body, kept
    /// by the task (`TaskHandle`) for each later resume.
    pub type Suspender = Yielder<(), ()>;

    /// A task's coroutine, on a stack of its own.
    pub struct Coro<R>(Coroutine<(), (), R>);

    impl<R: 'static> Coro<R> {
        /// A coroutine running `body` on a new stack of `stack_size`
        /// bytes, from its first resume. `body` is the coroutine's own
        /// entry function (no wrapper between it and the switch): the
        /// stack bounds it measures from a local of its frame are those of
        /// the stack's top.
        pub fn new(stack_size: usize, body: impl FnOnce(&Suspender, ()) -> R + 'static) -> Self {
            let stack = corosensei::stack::DefaultStack::new(stack_size).expect("coroutine stack");
            Coro(Coroutine::with_stack(stack, body))
        }

        /// Leave a suspended coroutine as it is: its stack is not unwound
        /// and the destructors on it do not run (a task parked in a cog's
        /// native, see `Scheduler`'s `Drop`). Dropping it instead unwinds
        /// its stack (corosensei's `force_unwind`).
        pub fn forget(self) {
            std::mem::forget(self);
        }

        #[inline]
        pub(super) fn switch(&mut self) -> Resumed<R> {
            match self.0.resume(()) {
                CoroutineResult::Yield(()) => Resumed::Yield,
                CoroutineResult::Return(r) => Resumed::Return(r),
            }
        }
    }

    /// Suspend the coroutine `s` belongs to, from inside it.
    ///
    /// # Safety
    /// `s` is the running coroutine's suspender.
    pub(super) unsafe fn suspend(s: *const Suspender) {
        unsafe { (*s).suspend(()) };
    }

    /// The stack limit and range of a task whose body's first frame has a
    /// local at `base`, on a stack of `stack_size` bytes: a margin of
    /// 512 KiB below which calls raise SystemStackError; the range's top
    /// leaves room for the coroutine's own entry frames above `base`.
    pub fn bounds(base: usize, stack_size: usize) -> (usize, (usize, usize)) {
        let limit = base.saturating_sub(stack_size.saturating_sub(512 * 1024));
        (limit, (base.saturating_sub(stack_size), base + 4096))
    }
}

#[cfg(target_family = "wasm")]
mod wasm_area {
    //! What both wasm back ends share: a task's shadow-stack area in
    //! linear memory, its canary, its size and its bounds. The shadow
    //! stack (`__stack_pointer`) is not an engine local: each task has an
    //! area of its own, and a resume sets the pointer to the task's
    //! (`wasm_sp.s`: Rust's `asm!` is unstable on wasm32,
    //! `asm_experimental_arch`).

    unsafe extern "C" {
        pub(super) fn quarz_sp_get() -> usize;
        pub(super) fn quarz_sp_set(sp: usize);
    }

    /// Memory that nothing reads before writing it, allocated without
    /// being cleared (#1713): under Asyncify, a task's buffer (Asyncify
    /// writes the saved locals when it unwinds, before the rewind reads
    /// them, between `current` and `end`) and, right after it, its
    /// shadow-stack area; under JSPI, the area alone (a stack, which no Rust code reads but for the canary at its
    /// low end, written at once; what the task's compiled frames may copy
    /// unwritten is some byte of linear memory, as a reused native
    /// stack's is). Clearing them touched every page, about 520 KB
    /// resident a task.
    ///
    /// The buffer comes first (#1734): Asyncify checks its end only when
    /// the unwind stops, after writing past it, so an unwind that
    /// overruns writes into the task's own area (its canary, then the
    /// low quarter its frames leave unused) before any other allocation,
    /// and `quarz_coro_switch` ends the process before the stop.
    pub(super) struct Raw {
        ptr: std::ptr::NonNull<u8>,
        len: usize,
    }

    impl Raw {
        /// Aligned for the stack (16 bytes, the stack pointer's).
        const ALIGN: usize = 16;

        /// `len` bytes; `what` names them in the out-of-memory message.
        pub(super) fn new(len: usize, what: &str) -> Self {
            let layout = std::alloc::Layout::from_size_align(len, Self::ALIGN)
                .expect("a task's area is a valid layout");
            assert!(len > 0);
            // SAFETY: the layout's size is not zero.
            let ptr = unsafe { std::alloc::alloc(layout) };
            let Some(ptr) = std::ptr::NonNull::new(ptr) else {
                // (Out of linear memory: a Worker's isolate has 128 MB,
                // about 380 parked tasks of 328 KiB each under Asyncify,
                // #1727, about 250 of 512 KiB in a module built at -O0,
                // and about 500 of 256 KiB under JSPI, counting linear
                // memory only: its engine stacks are V8's, which may
                // count against the isolate too, unmeasured on Workers. Said so before the
                // abort, which Rust's own message does not.)
                eprintln!(
                    "quarz: out of memory for a task's stack ({} KiB for {what}, wasm); aborting",
                    len / 1024
                );
                // What the program printed, as before the other aborts
                // (#1719; writing it out allocates nothing).
                crate::interp::flush_registered_output();
                std::process::abort();
            };
            Raw { ptr, len }
        }

        pub(super) fn start(&self) -> usize {
            self.ptr.as_ptr() as usize
        }

        #[cfg_attr(not(feature = "jspi"), allow(dead_code))]
        pub(super) fn len(&self) -> usize {
            self.len
        }
    }

    impl Drop for Raw {
        fn drop(&mut self) {
            // SAFETY: allocated by `Raw::new` with this layout, freed once.
            unsafe {
                std::alloc::dealloc(
                    self.ptr.as_ptr(),
                    std::alloc::Layout::from_size_align_unchecked(self.len, Self::ALIGN),
                )
            }
        }
    }

    /// The shadow-stack area for a requested native stack size: the
    /// native sizes (16 MiB per task, 256 MiB for a program's main task)
    /// scaled down, within [64 KiB, 1.5 MiB]. The upper bound keeps the
    /// main task's `SystemStackError` before the engine's stack trap on
    /// Node and workerd for every frame shape measured, with 27% of the
    /// engine stack spare for the worst (#1695: 2.07 MiB was the largest
    /// that still came first). The same under JSPI, whose engine stacks
    /// are V8's too.
    pub fn area_size(stack_size: usize) -> usize {
        (stack_size / 64).clamp(64 * 1024, 1536 * 1024)
    }

    /// The bytes at the bottom of each task's area. Its frames stay a
    /// quarter of the area above them (`bounds`, which `stack_exhausted`
    /// compares), but a native that recurses without that check could
    /// pass them: linear memory has no guard page, and what lies below
    /// the area is the task's Asyncify buffer (unused while it runs) or,
    /// under JSPI, the heap. Overwritten bytes end the process at the next
    /// switch, rather than leaving the heap silently corrupted. (A
    /// detection after the fact, of a write that reached the canary, not
    /// of one that skipped over it.)
    pub(super) const CANARY: [u8; 64] = [0xA5; 64];

    pub(super) fn check_canary(area: usize) {
        // SAFETY: the first bytes were written with the canary when the
        // area was made (and only ever overwritten since), within it.
        let head = unsafe { std::slice::from_raw_parts(area as *const u8, CANARY.len()) };
        if head != CANARY {
            eprintln!("quarz: a task overflowed its stack area (wasm); aborting");
            // (After the message: the overflow may have reached the heap
            // the output lives in.)
            crate::interp::flush_registered_output();
            std::process::abort();
        }
    }

    /// The stack limit and range of a task whose body's first frame has a
    /// local at `base`, in an area for `stack_size` (`area_size`): a
    /// quarter of the area is the margin below the limit.
    pub fn bounds(base: usize, stack_size: usize) -> (usize, (usize, usize)) {
        let area = area_size(stack_size);
        let limit = base.saturating_sub(area - area / 4);
        (limit, (base.saturating_sub(area), base + 4096))
    }
}

#[cfg(all(target_family = "wasm", not(feature = "jspi")))]
mod wasm {
    //! Asyncify (Binaryen's `--asyncify` pass, run on the linked module):
    //! - a suspension calls `asyncify.start_unwind`: every instrumented
    //!   frame up to `quarz_coro_switch` saves its locals into the task's
    //!   buffer and returns;
    //! - `quarz_coro_switch` is not instrumented (`asyncify-removelist`):
    //!   it stops the unwind and returns to the resume;
    //! - `quarz_coro_suspend`, which starts the unwind, is named in
    //!   `asyncify-addlist`, so that it and every caller up to the task's
    //!   entry are instrumented (the pass does not count a call of
    //!   `start_unwind` as an unwind);
    //! - the next resume calls `asyncify.start_rewind` with the buffer as
    //!   the unwind left it, and calls the task's entry again: each frame
    //!   restores its locals and goes back into the call it was in, down to
    //!   the suspension, which stops the rewind and returns.
    //!
    //! The shadow stack is switched as `wasm_area` says.
    pub use super::wasm_area::bounds;
    use super::wasm_area::{area_size, check_canary, quarz_sp_get, quarz_sp_set, Raw, CANARY};
    use super::Resumed;

    #[link(wasm_import_module = "asyncify")]
    unsafe extern "C" {
        #[link_name = "start_unwind"]
        fn asyncify_start_unwind(data: *mut Data);
        #[link_name = "stop_unwind"]
        fn asyncify_stop_unwind();
        #[link_name = "start_rewind"]
        fn asyncify_start_rewind(data: *mut Data);
        #[link_name = "stop_rewind"]
        fn asyncify_stop_rewind();
    }
    const NORMAL: u8 = 0;
    const UNWINDING: u8 = 1;
    const REWINDING: u8 = 2;

    // Plain `static mut`s, read and written by value: between the start
    // of an unwind and its stop, and of a rewind and its stop, the code
    // that runs must call no function the pass instruments, and in a debug
    // build that is any function that can panic (`AtomicU8::load` checks
    // its ordering) or calls through a pointer (`LocalKey::with`). A read
    // or write of these is one load or store.
    //
    // Sound without synchronization: this module is compiled for wasm
    // targets only, which Quarz builds without the threads proposal (no
    // shared memory, and `std::thread::spawn` fails there), so the one
    // thread that runs the module is the only one that can reach them.
    /// Asyncify's state as this module set it (the pass resolves only the
    /// four start/stop imports, not `get_state`).
    static mut STATE: u8 = NORMAL;
    /// The shadow stack pointer at the last suspension.
    static mut SUSPENDED_SP: usize = 0;

    /// The data of the unwind in progress (`quarz_coro_suspend` to
    /// `quarz_coro_switch`).
    static mut UNWIND_DATA: *mut Data = std::ptr::null_mut();

    /// Asyncify's data: the next free byte and the end of the buffer
    /// (the two words the pass reads), then what this module keeps: the
    /// bytes after the buffer that are the task's own (its area, which
    /// follows the buffer, #1734).
    #[repr(C)]
    struct Data {
        current: usize,
        end: usize,
        own_after: usize,
    }

    /// What a running task suspends through: its Asyncify data.
    pub struct Suspender {
        data: *mut Data,
    }

    type Body<R> = Box<dyn FnOnce(&Suspender, ()) -> R>;

    struct Inner<R> {
        data: Box<Data>,
        /// The Asyncify buffer (`buf` bytes), then the shadow-stack area
        /// (`half`).
        mem: Raw,
        buf: usize,
        half: usize,
        /// The shadow stack pointer where the task suspended.
        sp: usize,
        started: bool,
        /// Its body returned: it is never resumed again.
        done: bool,
        /// Its call depth where it suspended (`super::Depth`).
        depth: u32,
        body: Option<Body<R>>,
        result: Option<R>,
        suspender: Suspender,
    }

    /// A task's coroutine, on a shadow-stack area of its own.
    pub struct Coro<R>(Box<Inner<R>>);

    /// Whether the program's frames are known to fit a 9/32 buffer: set
    /// by a module built at -O1 or above (bit 1 of `qz_main`'s flags) and
    /// by the interpreter (`quarz.wasm`), before the first task. Unset,
    /// as in an object built before this existed or a module built at
    /// -O0, the buffer is the whole area: the runtime does not guess.
    static COMPACT_FRAMES: std::sync::atomic::AtomicBool =
        std::sync::atomic::AtomicBool::new(false);

    /// Say that the program's frames fit a 9/32 buffer (`buffer_size`).
    pub fn set_compact_frames(on: bool) {
        COMPACT_FRAMES.store(on, std::sync::atomic::Ordering::Relaxed);
    }

    /// The Asyncify buffer for an area of `half` bytes, so that a task
    /// waiting at any depth its area allows has room for its saved frames,
    /// and `SystemStackError` comes before the buffer's abort (#1727).
    /// Measured on wasmtime over eight frame shapes, as the fraction of
    /// the area a task needs at its deepest wait:
    /// - the interpreter (quarz.wasm): 0.248 in every shape (64,972
    ///   bytes in a 256 KiB area: about a third of the shadow stack used,
    ///   three quarters of the area at `SystemStackError`), so the need
    ///   scales with the area;
    /// - compiled code at -O1, -O2 or -O3: at most 0.17 (-O3's worst,
    ///   `map`, 45,296 bytes: 39% under 9/32);
    /// - compiled code at -O0: up to 0.78 (its frames are not optimized).
    ///
    /// So 9/32 of the area (a quarter and a 32nd: 13% to spare) where
    /// `set_compact_frames` said so, the whole area otherwise. With the
    /// `test-hooks` feature, `QUARZ_TEST_ASYNCIFY_BUFFER` bytes when set,
    /// so that a test can overrun it (#1734; a module that ships has no
    /// such device).
    fn buffer_size(half: usize) -> usize {
        #[cfg(feature = "test-hooks")]
        if let Some(n) = std::env::var("QUARZ_TEST_ASYNCIFY_BUFFER")
            .ok()
            .and_then(|v| v.parse::<usize>().ok())
        {
            return n.clamp(64, 1 << 30) & !15;
        }
        if COMPACT_FRAMES.load(std::sync::atomic::Ordering::Relaxed) {
            (half / 4 + half / 32) & !15
        } else {
            half
        }
    }

    impl<R: 'static> Coro<R> {
        /// A coroutine running `body` on a new shadow-stack area for a
        /// requested stack of `stack_size` bytes (`area_size`), from its
        /// first resume.
        pub fn new(stack_size: usize, body: impl FnOnce(&Suspender, ()) -> R + 'static) -> Self {
            let half = area_size(stack_size);
            let buf = buffer_size(half);
            let mut data = Box::new(Data {
                current: 0,
                end: 0,
                own_after: half,
            });
            let data_ptr: *mut Data = &mut *data;
            // The saved locals of the task's wasm frames, then the area.
            let mem = Raw::new(buf + half, "its stack area and its switching buffer");
            // SAFETY: the area holds more than the canary (64 KiB at least).
            unsafe {
                std::ptr::copy_nonoverlapping(
                    CANARY.as_ptr(),
                    (mem.start() + buf) as *mut u8,
                    CANARY.len(),
                )
            };
            Coro(Box::new(Inner {
                data,
                mem,
                buf,
                half,
                sp: 0,
                started: false,
                done: false,
                depth: 0,
                body: Some(Box::new(body)),
                result: None,
                suspender: Suspender { data: data_ptr },
            }))
        }

        /// Its call depth where it suspended, and the place to keep it.
        pub(super) fn depth_mut(&mut self) -> &mut u32 {
            &mut self.0.depth
        }

        /// Leave a suspended coroutine as it is: as dropping it on this
        /// target, but its area and buffer are not freed either.
        pub fn forget(self) {
            std::mem::forget(self);
        }

        pub(super) fn switch(&mut self) -> Resumed<R> {
            let inner: *mut Inner<R> = &mut *self.0;
            // SAFETY: `inner` is this coroutine's, alive for the call; the
            // body runs on the task's area and comes back here at its end
            // or at its suspension (the unwind stops in
            // `quarz_coro_switch`).
            unsafe {
                let outer_sp = quarz_sp_get();
                let i = &mut *inner;
                assert!(!i.done, "a finished coroutine resumed");
                if !i.started {
                    i.started = true;
                    i.data.current = i.mem.start();
                    i.data.end = i.data.current + i.buf;
                    quarz_sp_set((i.mem.start() + i.buf + i.half) & !15);
                } else {
                    // The buffer as the unwind left it.
                    quarz_sp_set(i.sp);
                    STATE = REWINDING;
                    asyncify_start_rewind(&mut *i.data);
                }
                let unwound = quarz_coro_switch(inner as *mut u8, entry::<R>);
                let i = &mut *inner;
                check_canary(i.mem.start() + i.buf);
                let r = if unwound {
                    i.sp = SUSPENDED_SP;
                    Resumed::Yield
                } else {
                    i.done = true;
                    Resumed::Return(i.result.take().expect("a task's body returned no result"))
                };
                quarz_sp_set(outer_sp);
                r
            }
        }
    }

    /// The task's entry, on its area: the same path on each rewind.
    extern "C" fn entry<R>(inner: *mut u8) {
        let inner = inner as *mut Inner<R>;
        // SAFETY: `inner` is the coroutine `switch` resumes. On a rewind
        // the pass skips the code before the call it goes back into, so the
        // body is taken once.
        unsafe {
            let body = (*inner).body.take().expect("a task's body runs once");
            let r = body(&(*inner).suspender, ());
            (*inner).result = Some(r);
        }
    }

    /// Call a task's entry and stop the unwind of its suspension, if it
    /// suspended. Not instrumented (`asyncify-removelist`), so the unwind
    /// ends here rather than going through it.
    #[unsafe(no_mangle)]
    #[inline(never)]
    extern "C" fn quarz_coro_switch(inner: *mut u8, entry: extern "C" fn(*mut u8)) -> bool {
        entry(inner);
        // SAFETY: the module's only thread reads the state this module set
        // (see `STATE`).
        unsafe {
            if STATE == UNWINDING {
                // An unwind is in progress and has reached here. One that
                // wrote past its buffer's end would trap in the stop, with
                // no word of why: let the stop pass, then end the process
                // (#1734).
                let d = &mut *UNWIND_DATA;
                let over = d.current.saturating_sub(d.end);
                if over > 0 {
                    d.end = d.current;
                }
                asyncify_stop_unwind();
                STATE = NORMAL;
                if over > 0 {
                    buffer_overrun(over, d.own_after);
                }
                true
            } else {
                false
            }
        }
    }

    /// End the process after an unwind wrote `over` bytes past its
    /// buffer, the first `own_after` of which are the task's own area
    /// (`Raw`): the task cannot be resumed, and past its area the heap is
    /// damaged.
    #[cold]
    fn buffer_overrun(over: usize, own_after: usize) -> ! {
        eprintln!(
            "quarz: a task's saved frames overflowed its switching buffer by {over} bytes (wasm); aborting"
        );
        // What the program printed, unless the overrun went past the
        // task's own area, where the heap the output lives in begins.
        if over <= own_after {
            crate::interp::flush_registered_output();
        }
        std::process::abort();
    }

    /// Suspend the task `s` belongs to, from inside it.
    ///
    /// # Safety
    /// `s` is the running task's suspender.
    pub(super) unsafe fn suspend(s: *const Suspender) {
        unsafe { quarz_coro_suspend((*s).data) };
    }

    /// Start the unwind of the running task into `data`; on the rewind,
    /// arriving back here, stop it and return. Named in `asyncify-addlist`:
    /// the pass does not see the start of an unwind as one, so it would
    /// not instrument this function and its callers otherwise (#1679).
    #[unsafe(no_mangle)]
    #[inline(never)]
    extern "C" fn quarz_coro_suspend(data: *mut Data) {
        // SAFETY: `data` is the running task's buffer; the state says
        // whether this call is the suspension or its rewind.
        unsafe {
            if STATE == REWINDING {
                asyncify_stop_rewind();
                STATE = NORMAL;
                return;
            }
            SUSPENDED_SP = quarz_sp_get();
            UNWIND_DATA = data;
            STATE = UNWINDING;
            asyncify_start_unwind(data);
        }
    }
}

#[cfg(all(target_family = "wasm", feature = "jspi"))]
mod jspi {
    //! JSPI (JavaScript Promise Integration, #1682), for `--js` modules:
    //! the engine keeps each task's wasm frames on a stack of its own, and
    //! a switch is a call of one of three imports the glue makes
    //! `WebAssembly.Suspending` (`quarz_jspi`, in quarz-aot's `glue.mjs`):
    //! - `start(id, f)` runs a task's entry, through `quarz_jspi_entry`
    //!   which the glue calls through `WebAssembly.promising`, on a new
    //!   engine stack;
    //! - `resume(id)` goes back into a suspended task;
    //! - each returns, to the scheduler, 1 when the task suspended and 0
    //!   when its body returned;
    //! - `suspend(id)`, called by the task, settles what its `start` or
    //!   `resume` waits for with 1, and returns at the next `resume`.
    //!
    //! So the scheduler's own engine stack suspends while a task runs: the
    //! glue calls the run loop's exports (`quarz_start`, `quarz_run`)
    //! through `promising` too. Nothing is saved into linear memory but
    //! the shadow stack pointer (`wasm_area`): there is no buffer, and a
    //! parked task takes its area only.
    //!
    //! A JS exception that leaves a task (the `Exit` of `proc_exit`, a
    //! trap) rejects its `start` or `resume`, and so goes on through the
    //! scheduler's frames to the glue, as without tasks.
    pub use super::wasm_area::bounds;
    use super::wasm_area::{area_size, check_canary, quarz_sp_get, quarz_sp_set, Raw, CANARY};
    use super::Resumed;

    #[link(wasm_import_module = "quarz_jspi")]
    unsafe extern "C" {
        /// Run the task `id`'s entry `f` on a new engine stack: 1 when it
        /// suspended, 0 when it returned.
        fn start(id: *mut u8, f: extern "C" fn(*mut u8)) -> i32;
        /// Go back into the suspended task `id`: as `start`.
        fn resume(id: *mut u8) -> i32;
        /// Suspend the running task `id` until its next `resume`.
        #[link_name = "suspend"]
        fn suspend_import(id: *mut u8);
        /// Forget the suspended task `id`, never resumed: its engine stack
        /// is the garbage collector's.
        fn release(id: *mut u8);
    }

    /// The shadow stack pointer at the last suspension. Sound without
    /// synchronization for the reason the Asyncify back end's statics
    /// are: one thread runs the module.
    static mut SUSPENDED_SP: usize = 0;

    /// What a running task suspends through: its coroutine's id (the
    /// address of its `Inner`).
    pub struct Suspender {
        id: *mut u8,
    }

    type Body<R> = Box<dyn FnOnce(&Suspender, ()) -> R>;

    struct Inner<R> {
        /// The shadow-stack area.
        area: Raw,
        /// The shadow stack pointer where the task suspended.
        sp: usize,
        started: bool,
        /// Its body returned: it is never resumed again.
        done: bool,
        /// Its call depth where it suspended (`super::Depth`).
        depth: u32,
        body: Option<Body<R>>,
        result: Option<R>,
        suspender: Suspender,
    }

    /// A task's coroutine, on a shadow-stack area and an engine stack of
    /// its own.
    pub struct Coro<R>(Box<Inner<R>>);

    /// A no-op here: there is no buffer to size (the Asyncify back end's
    /// `set_compact_frames`).
    pub fn set_compact_frames(_on: bool) {}

    impl<R: 'static> Coro<R> {
        /// A coroutine running `body` on a new shadow-stack area for a
        /// requested stack of `stack_size` bytes (`area_size`), from its
        /// first resume.
        pub fn new(stack_size: usize, body: impl FnOnce(&Suspender, ()) -> R + 'static) -> Self {
            let area = Raw::new(area_size(stack_size), "its stack area");
            // SAFETY: the area holds more than the canary (64 KiB at least).
            unsafe {
                std::ptr::copy_nonoverlapping(
                    CANARY.as_ptr(),
                    area.start() as *mut u8,
                    CANARY.len(),
                )
            };
            let mut inner = Box::new(Inner {
                area,
                sp: 0,
                started: false,
                done: false,
                depth: 0,
                body: Some(Box::new(body)),
                result: None,
                suspender: Suspender {
                    id: std::ptr::null_mut(),
                },
            });
            inner.suspender.id = (&mut *inner) as *mut Inner<R> as *mut u8;
            Coro(inner)
        }

        /// Its call depth where it suspended, and the place to keep it.
        pub(super) fn depth_mut(&mut self) -> &mut u32 {
            &mut self.0.depth
        }

        /// Leave a suspended coroutine as it is: its area is not freed and
        /// its engine stack stays suspended in the glue.
        pub fn forget(self) {
            std::mem::forget(self);
        }

        pub(super) fn switch(&mut self) -> Resumed<R> {
            let inner: *mut Inner<R> = &mut *self.0;
            // SAFETY: `inner` is this coroutine's, alive for the call; the
            // body runs on its own engine stack and the task's area, and
            // the import returns when it suspends or returns.
            unsafe {
                let outer_sp = quarz_sp_get();
                let i = &mut *inner;
                assert!(!i.done, "a finished coroutine resumed");
                let suspended = if !i.started {
                    i.started = true;
                    quarz_sp_set((i.area.start() + i.area.len()) & !15);
                    start(inner as *mut u8, entry::<R>)
                } else {
                    quarz_sp_set(i.sp);
                    resume(inner as *mut u8)
                };
                let i = &mut *inner;
                check_canary(i.area.start());
                let r = if suspended != 0 {
                    i.sp = SUSPENDED_SP;
                    Resumed::Yield
                } else {
                    i.done = true;
                    Resumed::Return(i.result.take().expect("a task's body returned no result"))
                };
                quarz_sp_set(outer_sp);
                r
            }
        }
    }

    impl<R> Drop for Inner<R> {
        fn drop(&mut self) {
            // A suspended task dropped (not forgotten): the glue lets go
            // of its engine stack. Its values are not dropped, as under
            // Asyncify: wasm has no unwinding.
            if self.started && !self.done {
                // SAFETY: the id is this task's, which the glue still
                // holds (it is suspended).
                unsafe { release(self.suspender.id) };
            }
        }
    }

    /// The task's entry, on its own engine stack.
    extern "C" fn entry<R>(inner: *mut u8) {
        let inner = inner as *mut Inner<R>;
        // SAFETY: `inner` is the coroutine `switch` started, alive until
        // its body returns (the scheduler holds it).
        unsafe {
            let body = (*inner).body.take().expect("a task's body runs once");
            let r = body(&(*inner).suspender, ());
            (*inner).result = Some(r);
        }
    }

    /// The export the glue runs a task's entry through, under
    /// `WebAssembly.promising` (`start`).
    #[unsafe(no_mangle)]
    pub extern "C" fn quarz_jspi_entry(inner: *mut u8, f: extern "C" fn(*mut u8)) {
        f(inner);
    }

    /// Suspend the task `s` belongs to, from inside it.
    ///
    /// # Safety
    /// `s` is the running task's suspender.
    pub(super) unsafe fn suspend(s: *const Suspender) {
        // SAFETY: as the caller says; one thread runs the module.
        unsafe {
            SUSPENDED_SP = quarz_sp_get();
            suspend_import((*s).id);
        }
    }
}

thread_local! {
    static YIELDER: Cell<Option<*const Suspender>> = const { Cell::new(None) };
    static STACK_LIMIT: Cell<usize> = const { Cell::new(0) };
    /// The running task's native stack, `(lowest, highest)` address: a
    /// backtrace keeps the frames found there (the unwinder continues
    /// into the stack a coroutine was resumed from).
    static STACK_RANGE: Cell<(usize, usize)> = const { Cell::new((0, usize::MAX)) };
    /// On wasm targets, the running task's count of interpreted calls in
    /// progress (`Depth`).
    #[cfg(target_family = "wasm")]
    static DEPTH: Cell<u32> = const { Cell::new(0) };
}

/// On wasm targets, one level in progress of a recursion that
/// `stack_exhausted` guards (an interpreted call, a walk into a nested
/// value), counted while it lives (`Depth::enter`).
///
/// The engine runs every wasm frame on a stack of its own, which the
/// module cannot see and the host sizes (V8's about 1 MiB, wasmtime's
/// 512 KiB by default); running out of it is a trap, which no `rescue`
/// sees. The task's shadow stack, which `stack_exhausted` compares, is
/// another one, in linear memory. So each place that checks
/// `stack_exhausted` also counts, and raises `SystemStackError` past
/// `max_depth()` levels (#1679).
///
/// An approximation, with a margin: a level's engine frames vary with
/// what it runs (the interpreter's own frame, about 1 KiB under V8, is
/// most of a call's; a native between a block and its caller adds frames
/// that count nothing). The error is the trap, for a program whose levels
/// take more than about twice that.
#[cfg(target_family = "wasm")]
pub struct Depth(());

#[cfg(target_family = "wasm")]
impl Depth {
    /// Count one more call, or `None` when the task has `max_depth()` in
    /// progress already.
    #[inline]
    pub fn enter() -> Option<Depth> {
        DEPTH.with(|d| {
            let n = d.get();
            if n >= max_depth() {
                return None;
            }
            d.set(n + 1);
            Some(Depth(()))
        })
    }
}

#[cfg(target_family = "wasm")]
impl Drop for Depth {
    #[inline]
    fn drop(&mut self) {
        DEPTH.with(|d| d.set(d.get() - 1));
    }
}

/// The most interpreted calls a task has in progress on wasm targets:
/// `QUARZ_MAX_DEPTH`, or `DEFAULT_MAX_DEPTH`.
#[cfg(target_family = "wasm")]
fn max_depth() -> u32 {
    use std::sync::OnceLock;
    static MAX: OnceLock<u32> = OnceLock::new();
    *MAX.get_or_init(|| {
        std::env::var("QUARZ_MAX_DEPTH")
            .ok()
            .and_then(|s| s.trim().parse().ok())
            .filter(|n| *n >= 1)
            .unwrap_or(DEFAULT_MAX_DEPTH)
    })
}

/// Measured (#1679) with recursions of methods, of blocks through a
/// native, and of string interpolation: V8 (node 26, a stack of about
/// 984 KiB) traps past about 940 levels, the same for each, and local
/// workerd's stack takes 4% fewer frames than node's. 512 keeps about
/// 55% of that; wasmtime traps past about 280 levels with its default
/// 512 KiB stack, which `tools/wasm-run.sh` raises to 4 MiB.
#[cfg(target_family = "wasm")]
const DEFAULT_MAX_DEPTH: u32 = 512;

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
pub fn resume<R: 'static>(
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
    #[cfg(target_family = "wasm")]
    let outer_depth = DEPTH.with(|d| d.replace(*co.depth_mut()));
    let r = co.switch();
    #[cfg(target_family = "wasm")]
    {
        *co.depth_mut() = DEPTH.with(|d| d.replace(outer_depth));
    }
    YIELDER.with(|y| y.set(outer));
    STACK_LIMIT.with(|l| l.set(outer_limit));
    STACK_RANGE.with(|r| r.set(outer_range));
    r
}

/// Suspend the running coroutine. Only valid inside a task, with no
/// `RefCell` borrows of the scheduler held.
pub fn suspend_raw() {
    let yielder = YIELDER
        .with(|y| y.get())
        .expect("suspend outside of a task");
    // SAFETY: the yielder lives as long as the coroutine runs, and this is
    // only called from inside it.
    #[cfg(not(target_family = "wasm"))]
    unsafe {
        native::suspend(yielder)
    };
    #[cfg(all(target_family = "wasm", feature = "jspi"))]
    unsafe {
        jspi::suspend(yielder)
    };
    #[cfg(all(target_family = "wasm", not(feature = "jspi")))]
    unsafe {
        wasm::suspend(yielder)
    };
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
