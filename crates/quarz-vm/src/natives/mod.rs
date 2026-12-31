//! Native implementations of the prelude's `native def` methods, keyed by
//! `Class#method` (instance) or `Class.method` (singleton).

use crate::rc::Rc;
use std::cell::RefCell;

use crate::interp::{Args, EvalResult, Flow, Interp, NativeFn, OwnedNativeFn};
use crate::value::Value;

/// Register a native under its keys (one, or a list), as a function of
/// its own per key, named `qzn.` and the key: a compiled program refers
/// to the natives it uses by these names (see `quarz_aot`), so that the
/// linker leaves out the others.
macro_rules! native {
    // One key: one function.
    ($m:expr, [$key:literal $(,)?], $f:expr $(,)?) => {{
        #[export_name = concat!("qzn.", $key)]
        fn native(
            i: &crate::interp::Interp,
            r: &crate::value::Value,
            a: crate::interp::Args,
        ) -> crate::interp::EvalResult {
            let f: crate::interp::NativeFn = $f;
            crate::natives::keys_raised(f(i, r, a))
        }
        $m.add(&[$key], native, concat!("qzn.", $key));
    }};
    // Several keys, one body: a symbol per key (`qzn.KEY`), each calling
    // the body, so that a key's symbol does not depend on which keys a
    // line groups. The groups differ between builds (a target's stubs, a
    // feature's), and a compiled program takes its symbols from the
    // host's (#1712).
    ($m:expr, [$($key:literal),+ $(,)?], $f:expr $(,)?) => {{
        fn body(
            i: &crate::interp::Interp,
            r: &crate::value::Value,
            a: crate::interp::Args,
        ) -> crate::interp::EvalResult {
            let f: crate::interp::NativeFn = $f;
            crate::natives::keys_raised(f(i, r, a))
        }
        $({
            #[export_name = concat!("qzn.", $key)]
            fn native(
                i: &crate::interp::Interp,
                r: &crate::value::Value,
                a: crate::interp::Args,
            ) -> crate::interp::EvalResult {
                body(i, r, a)
            }
            $m.add(&[$key], native, concat!("qzn.", $key));
        })+
    }};
    ($m:expr, $key:literal, $f:expr $(,)?) => {
        native!($m, [$key], $f)
    };
}

/// A native's result, or what a key's own `==` or `hash` raised during
/// it (`crate::keys`): every generic native's wrapper (`native!`,
/// `fast!`).
#[inline]
pub(crate) fn keys_raised(out: crate::interp::EvalResult) -> crate::interp::EvalResult {
    if crate::keys::pending() {
        if let Some(e) = crate::keys::take_error() {
            return match out {
                Err(f) if !matches!(f, crate::interp::Flow::Raise(_)) => Err(f),
                _ => Err(e),
            };
        }
    }
    out
}

/// Where `fast!` registers a native: its generic form into the plain
/// registry, its by-reference twin into the fast one, from the same line
/// (#1035), each under its keys once.
pub(crate) trait Sink {
    fn both(
        &mut self,
        keys: &[&'static str],
        generic: NativeFn,
        generic_symbol: &'static str,
        twin: crate::interp::FastNativeFn,
        twin_symbol: &'static str,
    );
}

impl Sink for Registry<NativeFn> {
    fn both(
        &mut self,
        keys: &[&'static str],
        generic: NativeFn,
        generic_symbol: &'static str,
        _: crate::interp::FastNativeFn,
        _: &'static str,
    ) {
        self.add(keys, generic, generic_symbol);
    }
}

impl Sink for Registry<crate::interp::FastNativeFn> {
    fn both(
        &mut self,
        keys: &[&'static str],
        _: NativeFn,
        _: &'static str,
        twin: crate::interp::FastNativeFn,
        twin_symbol: &'static str,
    ) {
        self.add(keys, twin, twin_symbol);
    }
}

/// The natives that keep no reference to their block beyond the call
/// (`quarz_ir::BLOCK_ONLY_DURING_CALL`, where the checker reads it too,
/// #1292): see there.
pub use quarz_ir::BLOCK_ONLY_DURING_CALL;

pub mod fast_call {
    //! How compiled code calls a `qzfc.` entry (#795, #1227): the
    //! receiver's and the arguments' homes by address, which compiled
    //! code computes (`regs + r * VALUE_SIZE`, or the activation's
    //! `self`), and the count; the answer comes back in two registers,
    //! or a decline. One signature for every arity: the slots past the
    //! count hold an address the entry never reads.

    use crate::interp::Interp;
    use crate::value::Value;

    /// The answer of a `qzfc.` entry: the 16 bytes of a `Value` (its tag
    /// in the first byte), or a decline, `w0`'s first byte
    /// `TAG_DECLINED`.
    ///
    /// The words are `MaybeUninit`: a `Value`'s variants leave padding
    /// (a `Bool`'s bytes after its flag, an `Int`'s after the tag), which
    /// is uninitialised, and an integer made from it would be undefined
    /// behaviour. Compiled code reads only the tag byte, always
    /// initialised, and stores the words as they are. `MaybeUninit<u64>`
    /// is `repr(transparent)`, so the struct is still two eightbytes,
    /// returned in two registers on both targets we build for: the
    /// x86-64 System V ABI returns an aggregate of two INTEGER
    /// eightbytes in RAX:RDX, and AAPCS64 a composite of at most 16
    /// bytes in X0:X1; LLVM lowers the `{ i64, i64 }` return of
    /// `RETURN_LLVM` to the same registers.
    #[repr(C)]
    pub struct FastOut {
        pub w0: std::mem::MaybeUninit<u64>,
        pub w1: std::mem::MaybeUninit<u64>,
    }

    /// `FastOut` as compiled code's LLVM text names it.
    pub const RETURN_LLVM: &str = "{ i64, i64 }";

    const _: () = assert!(std::mem::size_of::<Value>() == 16);
    const _: () = assert!(std::mem::align_of::<Value>() == 8);
    const _: () = assert!(std::mem::size_of::<FastOut>() == std::mem::size_of::<Value>());
    const _: () = assert!(std::mem::align_of::<FastOut>() == std::mem::align_of::<Value>());

    /// The tag a decline carries: no `Value` has it (`LAST_TAG`).
    pub const TAG_DECLINED: u8 = 0xFF;
    /// The largest tag a `Value` has (its last variant's, `Native`):
    /// checked against every variant by
    /// `value::tests::every_tag_is_at_most_last_tag`.
    pub const LAST_TAG: u8 = 35;
    const _: () = assert!(LAST_TAG < TAG_DECLINED);

    impl FastOut {
        /// The answer `v`, moved into the two words.
        #[inline(always)]
        pub fn answer(v: Value) -> FastOut {
            // SAFETY: the same size (asserted above); the value is moved.
            unsafe { std::mem::transmute::<Value, FastOut>(v) }
        }

        /// A decline: the caller makes the call through `qz_call_static`.
        #[inline(always)]
        pub fn declined() -> FastOut {
            FastOut {
                w0: std::mem::MaybeUninit::new(u64::from(TAG_DECLINED)),
                w1: std::mem::MaybeUninit::uninit(),
            }
        }
    }

    /// A `qzfc.` entry: the interpreter, the receiver's home, the three
    /// argument slots (the first `n` homes; the others any readable
    /// address, compiled code passing the receiver's), `n`.
    pub type Entry = unsafe extern "C" fn(
        *const Interp,
        *const Value,
        *const Value,
        *const Value,
        *const Value,
        u32,
    ) -> FastOut;

    /// A parameter's kind, as compiled code declares it.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Param {
        Ptr,
        I32,
    }

    /// The kind of a parameter type of `Entry`.
    pub trait ParamKind {
        const KIND: Param;
    }
    impl<T> ParamKind for *const T {
        const KIND: Param = Param::Ptr;
    }
    impl ParamKind for u32 {
        const KIND: Param = Param::I32;
    }

    /// The parameter kinds of a function type of six parameters.
    pub trait Shape {
        const PARAMS: [Param; 6];
    }
    impl<A, B, C, D, E, F, R> Shape for unsafe extern "C" fn(A, B, C, D, E, F) -> R
    where
        A: ParamKind,
        B: ParamKind,
        C: ParamKind,
        D: ParamKind,
        E: ParamKind,
        F: ParamKind,
    {
        const PARAMS: [Param; 6] = [A::KIND, B::KIND, C::KIND, D::KIND, E::KIND, F::KIND];
    }

    /// `Entry`'s parameters, which compiled code declares the entries
    /// with (`quarz-aot`'s `llvm.rs`): derived from the type, so the two
    /// sides read one definition.
    pub const ENTRY_PARAMS: [Param; 6] = <Entry as Shape>::PARAMS;

    #[cfg(test)]
    mod tests {
        use super::*;

        /// The tag byte, all compiled code reads of an answer before it
        /// stores the words: initialised whatever the value's padding.
        fn tag(out: &FastOut) -> u8 {
            // SAFETY: `w0`'s first byte is the tag, always written.
            unsafe { *(out as *const FastOut).cast::<u8>() }
        }

        /// An answer keeps its value's tag, and its words are the value
        /// (moved back to drop it); a decline's tag is `TAG_DECLINED`.
        #[test]
        fn an_answer_is_its_value_and_a_decline_is_marked() {
            for v in [
                Value::Bool(true),
                Value::Int(7),
                Value::str("a heap string, long enough"),
            ] {
                let t = v.type_tag();
                let out = FastOut::answer(v);
                assert_eq!(tag(&out), t);
                // SAFETY: the same 16 bytes `answer` moved in.
                let back = unsafe { std::mem::transmute::<FastOut, Value>(out) };
                assert_eq!(back.type_tag(), t);
            }
            assert_eq!(tag(&FastOut::declined()), TAG_DECLINED);
        }
    }
}

/// `native!` for a by-reference native (`qzf.`), with the entry compiled
/// code calls it through (`qzfc.`, #795): the twin and its entry come from
/// this one line, under its first key.
macro_rules! fast {
    ($m:expr, [$first:literal $(, $key:literal)* $(,)?], $f:expr, generic: $g:expr $(,)?) => {{
        // The twin, once: its `qzf.` export and its `qzfc.` entry both
        // run this body (the entry inlines it rather than calling the
        // export, which a position-independent program reaches through
        // its global offset table).
        #[inline(always)]
        fn body(
            i: &crate::interp::Interp,
            r: &crate::value::Value,
            a: &[&crate::value::Value],
        ) -> Option<crate::value::Value> {
            // (One that may run a key's `==` or `hash` leaves such a key
            // to the native. A walk over a key nested too deeply keeps a
            // `SystemStackError` (#437): the native runs instead, and
            // its wrapper raises it there.)
            let f: crate::interp::FastNativeFn = $f;
            let out = f(i, r, a);
            if crate::keys::pending() {
                return None;
            }
            out
        }
        #[export_name = concat!("qzf.", $first)]
        fn native(
            i: &crate::interp::Interp,
            r: &crate::value::Value,
            a: &[&crate::value::Value],
        ) -> Option<crate::value::Value> {
            body(i, r, a)
        }
        /// Compiled code's call of the twin (#795, #1227): the receiver
        /// and the first `n` arguments borrowed from their homes, whose
        /// addresses compiled code passes (`fast_call`); the answer in
        /// the two words returned, which compiled code stores into the
        /// destination, or a decline (`FastOut::declined`), nothing
        /// touched, the caller then making the call through
        /// `qz_call_static`.
        ///
        /// # Safety
        /// `recv` and the first `n` (at most three) of `a0`..`a2` are
        /// live homes, borrowed for the call.
        #[export_name = concat!("qzfc.", $first)]
        unsafe extern "C" fn entry(
            rt: *const crate::interp::Interp,
            recv: *const crate::value::Value,
            a0: *const crate::value::Value,
            a1: *const crate::value::Value,
            a2: *const crate::value::Value,
            n: u32,
        ) -> crate::natives::fast_call::FastOut {
            // SAFETY: as the caller promises (every slot is a readable
            // address; only the first `n` are read).
            unsafe {
                let refs = [&*a0, &*a1, &*a2];
                match body(&*rt, &*recv, &refs[..(n as usize).min(3)]) {
                    Some(v) => crate::natives::fast_call::FastOut::answer(v),
                    None => crate::natives::fast_call::FastOut::declined(),
                }
            }
        }
        let _: crate::natives::fast_call::Entry = entry;

        /// The generic form (`qzn.`): the twin on the positional
        /// arguments (as the generic forms read them, whatever block or
        /// keywords come with the call), then, where it declines, `$g`,
        /// which raises what the twin does not answer (a receiver or
        /// argument of another kind) or does what it leaves (#1035).
        #[export_name = concat!("qzn.", $first)]
        fn generic(
            i: &crate::interp::Interp,
            r: &crate::value::Value,
            a: crate::interp::Args,
        ) -> crate::interp::EvalResult {
            {
                let refs: smallvec::SmallVec<&crate::value::Value, 3> = a.pos.iter().collect();
                if let Some(v) = body(i, r, &refs) {
                    return Ok(v);
                }
            }
            let g: crate::interp::NativeFn = $g;
            crate::natives::keys_raised(g(i, r, a))
        }
        crate::natives::Sink::both(
            $m,
            &[$first $(, $key)*],
            generic,
            concat!("qzn.", $first),
            native,
            concat!("qzf.", $first),
        );
    }};
    ($m:expr, $key:literal, $f:expr, generic: $g:expr $(,)?) => {
        fast!($m, [$key], $f, generic: $g)
    };
}

/// `native!` for an in-place native (`qzo.`).
macro_rules! owned {
    ($m:expr, [$first:literal $(, $key:literal)* $(,)?], $f:expr $(,)?) => {{
        #[export_name = concat!("qzo.", $first)]
        fn native(
            i: &crate::interp::Interp,
            r: crate::value::Value,
            a: crate::interp::Args,
        ) -> Result<crate::value::Value, (crate::interp::Flow, crate::value::Value)> {
            let f: crate::interp::OwnedNativeFn = $f;
            let out = f(i, r, a);
            if crate::keys::pending() {
                if let Some(e) = crate::keys::take_error() {
                    return match out {
                        Ok(v) | Err((_, v)) => Err((e, v)),
                    };
                }
            }
            out
        }
        $m.add(&[$first $(, $key)*], native, concat!("qzo.", $first));
    }};
    ($m:expr, $key:literal, $f:expr $(,)?) => {
        owned!($m, [$key], $f)
    };
}

pub mod bytes;
mod bytes_search;
mod collections;
mod concurrency;
mod core;
mod digest;
pub(crate) use self::core::system_exit;
pub(crate) use core::raised;
#[cfg(feature = "crypto")]
mod crypto;
mod enumerable;
mod fast;
mod io;
pub(crate) mod js;
mod json;
mod matching;
mod math;
pub mod net;
mod numeric;
#[cfg(not(target_family = "wasm"))]
pub mod process;
#[cfg(target_family = "wasm")]
#[path = "wasm/process.rs"]
pub mod process;
pub mod random;
#[cfg(not(target_family = "wasm"))]
pub mod signal;
#[cfg(target_family = "wasm")]
#[path = "wasm/signal.rs"]
pub mod signal;
mod steps;
pub(crate) mod string;
mod text;
pub mod time;
#[cfg(feature = "tls")]
mod tls;
#[cfg(feature = "tls")]
mod tls_binding;
pub mod tls_io;
#[cfg(target_family = "wasm")]
#[path = "wasm/unix.rs"]
pub mod unix_wasm;

/// Natives with their keys (`Type#name`) and symbols, in the order they
/// are registered (a later one with the same key wins). Only what
/// interprets builds the registries (`all`): a compiled program has a
/// table of the natives it uses, made by its build (`symbols`).
pub struct Registry<F> {
    entries: Vec<(&'static str, F, &'static str)>,
}

/// Which registry: plain natives, by-reference ones, in-place ones.
pub const PLAIN: usize = 0;
pub const FAST: usize = 1;
pub const OWNED: usize = 2;

impl<F: Copy> Registry<F> {
    pub fn add(&mut self, keys: &[&'static str], f: F, symbol: &'static str) {
        for key in keys {
            self.entries.push((key, f, symbol));
        }
    }

    /// The natives by key.
    pub fn map(&self) -> quarz_ir::HashMap<&'static str, F> {
        self.entries.iter().map(|(k, f, _)| (*k, *f)).collect()
    }

    /// The symbols of the natives by key.
    pub fn symbols(&self) -> quarz_ir::HashMap<&'static str, &'static str> {
        self.entries.iter().map(|(k, _, s)| (*k, *s)).collect()
    }
}

fn registry_with<F>(n: usize) -> Registry<F> {
    Registry {
        entries: Vec::with_capacity(n),
    }
}

/// The three registries.
pub struct Natives {
    pub plain: Registry<NativeFn>,
    pub fast: Registry<crate::interp::FastNativeFn>,
    pub owned: Registry<OwnedNativeFn>,
}

/// Whether a native may run at compile time (docs/14 §3, §5): every
/// native key is classified here (`PURITY_BY_KEY`, else its class's line
/// in `PURITY_BY_CLASS`), and a key with no line is denied: a new native
/// is classified to land (`every_native_is_classified`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Purity {
    /// May run at compile time: depends only on its arguments. Printing
    /// counts (it goes to the compiler's standard error).
    Pure,
    /// Acts on the outside world, waits, or is nondeterministic (the
    /// moment, randomness).
    Denied,
    /// Exists at compile time only: the reflection on a class and the
    /// generation (docs/14 §4, §5). A method reaching one is compile-time
    /// only.
    CompileTimeOnly,
}

use Purity::{CompileTimeOnly as CtOnly, Denied, Pure};

/// The classification by class: the class of a key is its part before
/// `#`, or before `.` after the last `::` (`Crypto::RSA` of
/// `Crypto::RSA.public_der`).
const PURITY_BY_CLASS: &[(&str, Purity)] = &[
    // The world, waiting, the moment, randomness. Their values come only
    // from such natives (or a constant one initialized, `STDOUT`).
    ("IO", Denied),
    ("File", Denied),
    ("Dir", Denied),
    ("Process", Denied),
    ("Process::Child", Denied),
    ("Process::Output", Denied),
    ("Task", Denied),
    ("Task::Scope", Denied),
    // `Pure` here means "may run at compile time", not referential
    // transparency: `value` reads the running task's bindings and `with`
    // binds them (#1213). A compile-time run has bindings of its own, so a
    // run may make keys, bind and read them as at run time (decided on
    // #1213). This table feeds only that allowance: no lowering or AOT
    // pass reads it, so nothing folds or hoists a read across a `with`.
    // A key made at compile time is never baked (`static_run`'s `bake`):
    // its id is the compiler's.
    ("Task::Local", Pure),
    ("Channel", Denied),
    ("Channel::Selector", Denied),
    ("Atom", Denied),
    ("Signal", Denied),
    ("Random", Denied),
    ("Socket", Denied),
    ("TCPSocket", Denied),
    ("TCPServer", Denied),
    ("UDPSocket", Denied),
    ("UNIXSocket", Denied),
    ("UNIXServer", Denied),
    ("TLSSocket", Denied),
    // (A new key each time.)
    ("TLS::Testing", Denied),
    // Values and what computes from them.
    ("Object", Pure),
    ("Kernel", Pure),
    ("Nil", Pure),
    ("Bool", Pure),
    ("Int", Pure),
    ("Integer", Pure),
    ("Float", Pure),
    ("Math", Pure),
    ("Comparable", Pure),
    ("String", Pure),
    ("String::Builder", Pure),
    ("Symbol", Pure),
    ("Regexp", Pure),
    ("MatchData", Pure),
    ("Bytes", Pure),
    ("Bytes::Builder", Pure),
    ("Bytes::MatchData", Pure),
    ("Bytes::Secret", Pure),
    ("Array", Pure),
    ("Array::Builder", Pure),
    ("Hash", Pure),
    ("Hash::Builder", Pure),
    ("Set", Pure),
    ("Set::Builder", Pure),
    ("Range", Pure),
    ("Enumerable", Pure),
    ("Enumerator", Pure),
    ("Proc", Pure),
    ("Exception", Pure),
    ("Duration", Pure),
    // `Time` values made from parts or parsed; reading the clock is not.
    ("Time", Pure),
    // (`Date.parse` and `parse?`, natives since #932: a value of a text.)
    ("Date", Pure),
    ("Type", Pure),
    ("Cog", Pure),
    ("Meta", Pure),
    ("Meta::ClassDef", Pure),
    ("Meta::FieldRef", Pure),
    ("Meta::Method", Pure),
    // (`result`, #1011: reads the program's method tables, which a
    // compile-time run has as the program does.)
    ("Meta::MethodRef", Pure),
    ("Meta::StatementValues", Pure),
    ("JSON", Pure),
    // JS's world: only in a `--js` module, at run time.
    ("JS", Denied),
    ("JS::Value", Denied),
    ("Base64", Pure),
    ("Digest::MD5", Pure),
    ("Digest::SHA256", Pure),
    ("Digest::HMAC", Pure),
    ("Digest::PBKDF2", Pure),
    // Keys and signatures given; sealing with a given nonce. What draws
    // randomness is denied below (AES's `generate` and `encrypt`, and
    // Argon2's salted `hash`, draw it in Quarz through
    // `Crypto.random_bytes`).
    ("Crypto", Pure),
    ("Crypto::AES::GCM", Pure),
    ("Crypto::Argon2", Pure),
    ("Crypto::RSA", Pure),
    ("Crypto::RSA::PrivateKey", Pure),
    ("Crypto::RSA::PublicKey", Pure),
    ("TLS::Roots", Pure),
    ("TLS::ServerConfig", Pure),
];

/// The keys classified apart from their class's line.
const PURITY_BY_KEY: &[(&str, Purity)] = &[
    // Of denied classes, what touches nothing: path strings, a data
    // value's accessor.
    ("File.basename", Pure),
    ("File.dirname", Pure),
    ("File.extname", Pure),
    ("File.split", Pure),
    ("File.join", Pure),
    ("Process::Output#success?", Pure),
    ("Kernel#gets", Denied),
    ("Kernel#gets?", Denied),
    ("Kernel#readline", Denied),
    ("Kernel#readlines", Denied),
    ("Kernel#exit", Denied),
    ("Kernel#exit!", Denied),
    ("Kernel#abort", Denied),
    ("Kernel#at_exit", Denied),
    ("Kernel#sleep", Denied),
    ("Kernel#rand", Denied),
    ("Kernel#srand", Denied),
    // (The process's default random generator, seeded from the moment.)
    ("Array#shuffle", Denied),
    ("Array#sample", Denied),
    ("Array::Builder#shuffle!", Denied),
    ("Time.now", Denied),
    ("Time.monotonic", Denied),
    ("Crypto.random_bytes", Denied),
    ("Crypto.random_secret", Denied),
    ("Crypto::RSA::PrivateKey.generate_with", Denied),
    // (A random salt.)
    ("Crypto::RSA::PrivateKey#sign_pss", Denied),
    // (On a socket.)
    ("TLS::ServerConfig#accept", Denied),
];

/// The compile-time-only keys (their classes' lines say pure): apart, so
/// that what a compiled program reaches (`compile_time_allowed`, the
/// runtime guard) does not hold their names, which an executable must not
/// contain (`a_static_statement_runs_at_compile_time`).
const COMPILE_TIME_ONLY: &[(&str, Purity)] = &[
    ("Type#fields", CtOnly),
    ("Type#field", CtOnly),
    ("Type#methods", CtOnly),
    ("Type#method?", CtOnly),
    ("Type#constructors", CtOnly),
    ("Type#includes?", CtOnly),
    ("Meta::ClassDef#def_method", CtOnly),
    ("Meta::ClassDef#def_class_method", CtOnly),
    ("Meta::ClassDef#def_initialize", CtOnly),
    ("Meta::ClassDef#def_field", CtOnly),
    ("Meta::ClassDef#field_ref", CtOnly),
    ("Meta::ClassDef#method_ref", CtOnly),
    ("Meta::ClassDef#class_method_ref", CtOnly),
    ("Meta::ClassDef#doc", CtOnly),
    ("Meta.__static_enter", CtOnly),
    ("Meta.__static_leave", CtOnly),
];

/// The class a native key belongs to (`Crypto::RSA` of
/// `Crypto::RSA.public_der`, `Process::Child` of `Process::Child#wait`).
pub fn native_class(key: &str) -> &str {
    let start = key.rfind("::").map_or(0, |i| i + 2);
    match key[start..].find(['#', '.']) {
        Some(i) => &key[..start + i],
        None => key,
    }
}

/// The classification of native `key`; `None` for a key with no line,
/// which is denied.
pub fn purity(key: &str) -> Option<Purity> {
    if COMPILE_TIME_ONLY.iter().any(|(k, _)| *k == key) {
        return Some(CtOnly);
    }
    run_purity(key)
}

/// `purity`, but a compile-time-only key as its class's line (pure): what
/// the runtime reads.
fn run_purity(key: &str) -> Option<Purity> {
    if let Some(p) = purity_tables().0.get(key) {
        return Some(*p);
    }
    purity_tables().1.get(native_class(key)).copied()
}

/// `PURITY_BY_KEY` and `PURITY_BY_CLASS` as maps, made once: the
/// compile-time runs ask for every native a statement reaches, every
/// round (#1057). A key's first line counts, as a scan's would.
#[allow(clippy::type_complexity)]
fn purity_tables() -> &'static (
    rustc_hash::FxHashMap<&'static str, Purity>,
    rustc_hash::FxHashMap<&'static str, Purity>,
) {
    static TABLES: std::sync::OnceLock<(
        rustc_hash::FxHashMap<&'static str, Purity>,
        rustc_hash::FxHashMap<&'static str, Purity>,
    )> = std::sync::OnceLock::new();
    TABLES.get_or_init(|| {
        let map = |rows: &'static [(&'static str, Purity)]| {
            let mut m = rustc_hash::FxHashMap::default();
            for (k, p) in rows {
                m.entry(*k).or_insert(*p);
            }
            m
        };
        (map(PURITY_BY_KEY), map(PURITY_BY_CLASS))
    })
}

/// Whether the natives of `class` are all denied at compile time (its
/// line, or its outermost module's: `Process::Output` is `Process`'s).
/// Their values come only from such natives (or from a constant
/// initialized by one, `STDOUT`), so their methods (an override of
/// `Object#to_s`, say) cannot be reached otherwise.
pub fn compile_time_denied_class(class: &str) -> bool {
    let line = |c: &str| purity_tables().1.get(c).copied();
    line(class) == Some(Denied) || line(class.split("::").next().unwrap_or("")) == Some(Denied)
}

/// The by-reference natives not allowed at compile time: their twins
/// decline while a compile-time run's time limit is set
/// (`Interp::deadline`), so the generic native's wrapper refuses them as
/// it refuses every such native (`invoke_native_borrowed`). Any other
/// twin must be allowed at compile time (`fast_and_owned_natives_are_pure`).
pub const IMPURE_FAST: &[&str] = &["Atom#get", "Atom#value"];

/// Whether a native may run at compile time (docs/14 §3): one classified
/// pure or compile-time only (`purity`); an unclassified one is not.
///
/// `Interp::invoke` refuses a denied plain native under a deadline, as a
/// guard behind the analysis; the `fast!` and `owned!` paths skip that
/// guard, so their keys must all be allowed, but for the twins that
/// decline under a deadline by themselves (`IMPURE_FAST`;
/// `fast_and_owned_natives_are_pure` checks it).
pub fn compile_time_allowed(key: &str) -> bool {
    matches!(run_purity(key), Some(Pure | CtOnly))
}

/// The natives that exist at compile time only: the reflection on a class
/// (docs/14 §4). A method reaching one is compile-time only.
pub fn compile_time_only(key: &str) -> bool {
    purity(key) == Some(CtOnly)
}

pub fn all() -> Natives {
    Natives {
        plain: registry(),
        fast: fast_registry(),
        owned: owned_registry(),
    }
}

/// The symbols of the natives of the three registries (`PLAIN`, `FAST`,
/// `OWNED`), by key: what a build refers to.
pub fn symbols() -> [quarz_ir::HashMap<&'static str, &'static str>; 3] {
    let n = all();
    [n.plain.symbols(), n.fast.symbols(), n.owned.symbols()]
}

fn registry() -> Registry<NativeFn> {
    let mut m: Registry<NativeFn> = registry_with(1024);
    core::register(&mut m);
    numeric::register(&mut m);
    math::register(&mut m);
    random::register(&mut m);
    string::register(&mut m);
    text::register(&mut m);
    collections::register(&mut m);
    enumerable::register(&mut m);
    concurrency::register(&mut m);
    io::register(&mut m);
    net::register(&mut m);
    signal::register(&mut m);
    process::register(&mut m);
    bytes::register(&mut m);
    bytes_search::register(&mut m);
    time::register(&mut m);
    json::register(&mut m);
    js::register(&mut m);
    digest::register(&mut m);
    tls_io::register(&mut m);
    #[cfg(feature = "tls")]
    tls::register(&mut m);
    #[cfg(not(feature = "tls"))]
    no_tls(&mut m);
    #[cfg(feature = "crypto")]
    crypto::register(&mut m);
    #[cfg(not(feature = "crypto"))]
    no_crypto(&mut m);
    // The generic forms of the natives with a twin (#1035).
    fast::register(&mut m);
    m
}

/// Without the `crypto` feature: RSA, AES-GCM, argon2id, random bytes
/// and comparison in constant time raise.
#[cfg(not(feature = "crypto"))]
fn no_crypto(m: &mut Registry<NativeFn>) {
    native!(
        m,
        [
            "Crypto.random_bytes",
            "Crypto.secure_compare",
            "Crypto::AES::GCM.new",
            "Crypto::AES::GCM#bits",
            "Crypto::AES::GCM#seal",
            "Crypto::AES::GCM#open?",
            "Crypto::AES::GCM#open_secret?",
            "Crypto::AES::GCM#export_key",
            "Crypto::AES::GCM#wipe",
            "Crypto::AES::GCM#wiped?",
            "Crypto::AES::GCM#==",
            "Crypto::Argon2.hash_with",
            "Crypto::Argon2.verify_with",
            "Crypto::Argon2.params_with",
            "Crypto::RSA.public_der",
            "Crypto::RSA.public_pem",
            "Crypto::RSA::PrivateKey.new",
            "Crypto::RSA::PrivateKey.from_pem",
            "Crypto::RSA::PrivateKey.generate_with",
            "Crypto::RSA::PrivateKey#export_der",
            "Crypto::RSA::PrivateKey#export_pem",
            "Crypto::RSA::PrivateKey#public_der",
            "Crypto::RSA::PrivateKey#bits",
            "Crypto::RSA::PrivateKey#wipe",
            "Crypto::RSA::PrivateKey#wiped?",
            "Crypto::RSA::PrivateKey#==",
            "Crypto::RSA::PrivateKey#sign",
            "Crypto::RSA::PrivateKey#sign_pss",
            "Crypto::RSA::PublicKey#to_pem",
            "Crypto::RSA::PublicKey#bits",
            "Crypto::RSA::PublicKey#verify",
            "Crypto::RSA::PublicKey#verify_pss",
            "Crypto::RSA::PublicKey#fingerprint",
            "Crypto.random_secret"
        ],
        |i, _, _| {
            Err(i.raise(
                i.program.exc.not_implemented,
                "cryptography is not built in (the `crypto` feature of quarz-vm)",
            ))
        }
    );
}

/// Without the `tls` feature: making a TLS connection raises.
#[cfg(not(feature = "tls"))]
fn no_tls(m: &mut Registry<NativeFn>) {
    native!(
        m,
        [
            "TLSSocket.handshake",
            "TLS::Roots.check",
            "TLS::ServerConfig#accept",
            "TLS::ServerConfig#check",
            "TLS::Testing.generate"
        ],
        |i, _, _| {
            Err(i.raise(
                i.program.exc.not_implemented,
                "TLS is not built in (the `tls` feature of quarz-vm)",
            ))
        }
    );
}

/// Natives with a by-reference version.
fn fast_registry() -> Registry<crate::interp::FastNativeFn> {
    let mut m = registry_with(64);
    fast::register(&mut m);
    m
}

/// Natives that update a uniquely owned receiver in place.
fn owned_registry() -> Registry<OwnedNativeFn> {
    let mut m: Registry<OwnedNativeFn> = registry_with(16);
    collections::register_owned(&mut m);
    m
}

// ----- argument helpers -------------------------------------------------------

/// Above this many bytes, [`sized`] asks the allocator.
const ASK_ABOVE: usize = 1 << 24;

/// A result of the product of `factors` bytes (a count times an item's
/// size), made at once: an `ArgumentError`, "argument too big" (Ruby's
/// text, and `Array#fill`'s), when the product overflows or the
/// allocator would not grant it, where asking for it would abort the
/// process (#1141). Up to 16 MiB passes unasked; above, the room is
/// reserved and given back at once, which costs address space, not
/// memory. So the bound is what the allocator grants, not a fixed size:
/// a size it grants but the system cannot fill (overcommit) is still
/// ended by the system when the result is written.
pub fn sized(interp: &Interp, factors: &[usize]) -> Result<(), Flow> {
    let bytes = factors
        .iter()
        .try_fold(1usize, |acc, &f| acc.checked_mul(f));
    match bytes {
        Some(b) if b <= ASK_ABOVE || Vec::<u8>::new().try_reserve_exact(b).is_ok() => Ok(()),
        _ => Err(interp.err_arg("argument too big")),
    }
}

pub fn int(interp: &Interp, v: &Value, what: &str) -> Result<i64, Flow> {
    match v {
        Value::Int(i) => Ok(*i),
        // An integral float in `Int`'s range, exactly; one beyond it
        // overflows, as `Float#to_i` does, rather than saturating.
        Value::Float(f) if f.fract() == 0.0 => {
            if (-crate::value::TWO_TO_63..crate::value::TWO_TO_63).contains(f) {
                Ok(*f as i64)
            } else {
                Err(interp.err_overflow())
            }
        }
        _ => Err(interp.err_type(&format!(
            "{what} must be an Int, got {}",
            interp.class_name(v)
        ))),
    }
}

pub fn float(interp: &Interp, v: &Value, what: &str) -> Result<f64, Flow> {
    match v {
        Value::Int(i) => Ok(*i as f64),
        Value::Float(f) => Ok(*f),
        Value::BigInt(b) => {
            use num_traits::ToPrimitive;
            Ok(b.to_f64().unwrap_or(f64::INFINITY))
        }
        _ => Err(interp.err_type(&format!(
            "{what} must be a number, got {}",
            interp.class_name(v)
        ))),
    }
}

pub fn string<'a>(interp: &Interp, v: &'a Value, what: &str) -> Result<&'a str, Flow> {
    match v.as_str() {
        Some(s) => Ok(s),
        None => Err(interp.err_type(&format!(
            "{what} must be a String, got {}",
            interp.class_name(v)
        ))),
    }
}

pub fn block(interp: &Interp, args: &Args) -> Result<Value, Flow> {
    match &args.block {
        Some(b) => Ok(b.clone()),
        None => Err(interp.err_arg("a block is required")),
    }
}

/// Iterate any enumerable value into a vector (fast paths for the built-in
/// collections, `each` otherwise).
pub fn collect(interp: &Interp, recv: &Value) -> Result<Vec<Value>, Flow> {
    match recv {
        Value::Array(a) => Ok(a.to_values()),
        Value::ArrayBuilder(a) => Ok(a.borrow().clone()),
        Value::Set(s) => Ok(s.iter().cloned().collect()),
        Value::SetBuilder(s) => Ok(s.borrow().iter().cloned().collect()),
        Value::Hash(h) => Ok(h
            .as_map()
            .iter()
            .map(|(k, v)| Value::array(vec![k.clone(), v.clone()]))
            .collect()),
        Value::Range(r) => collections::range_to_vec(interp, r),
        _ => {
            let out = Rc::new(RefCell::new(Vec::new()));
            let out2 = out.clone();
            let block = interp.native_block(move |_, args| {
                out2.borrow_mut()
                    .push(args.into_iter().next().unwrap_or(Value::Nil));
                Ok(Value::Nil)
            });
            interp.send_requirement(
                recv,
                interp.req_each(),
                "each",
                smallvec::SmallVec::from([]),
                Some(block),
            )?;
            let v = out.borrow().clone();
            Ok(v)
        }
    }
}

/// Call `block` for each element; `break` propagates to the caller.
pub fn each_value(
    interp: &Interp,
    items: impl IntoIterator<Item = Value>,
    block: &Value,
) -> Result<(), Flow> {
    match interp.block_caller(block) {
        Some(caller) => {
            for v in items {
                caller.call(&[v])?;
            }
        }
        None => {
            for v in items {
                interp.call_block(block, smallvec::SmallVec::from([v]))?;
            }
        }
    }
    Ok(())
}

/// Call `block` once per item with one argument, collecting the results.
pub fn map_values(
    interp: &Interp,
    items: impl IntoIterator<Item = Value>,
    block: &Value,
) -> Result<Vec<Value>, Flow> {
    let mut out = Vec::new();
    match interp.block_caller(block) {
        Some(caller) => {
            for v in items {
                out.push(caller.call(&[v])?);
            }
        }
        None => {
            for v in items {
                out.push(interp.call_block(block, smallvec::SmallVec::from([v]))?);
            }
        }
    }
    Ok(out)
}

/// `hash` for the built-in collections (structural).
pub fn core_hash(_: &Interp, recv: &Value, _: Args) -> EvalResult {
    use std::hash::{Hash, Hasher};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    recv.hash(&mut h);
    Ok(Value::Int((h.finish() >> 1) as i64))
}

/// Read a line from standard input (`gets`).
pub fn core_gets(interp: &Interp, raise_on_eof: bool) -> EvalResult {
    match io::stdin_line(interp)? {
        Some(line) => Ok(Value::string(line)),
        None if raise_on_eof => {
            Err(interp.raise(interp.program.exc.eof_error, "end of file reached"))
        }
        None => Ok(Value::Nil),
    }
}

/// The origin of the monotonic clocks (`Process.clock`, `Time.monotonic`):
/// one for every thread, taken at the first reading.
pub(crate) fn clock_start() -> std::time::Instant {
    static START: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();
    *START.get_or_init(std::time::Instant::now)
}

#[cfg(test)]
mod compile_time_tests {
    /// Every key with a by-reference twin has its generic form in the
    /// plain registry under the same key and the same first key's symbol,
    /// from the same `fast!` line, and is registered once in each (#1035).
    #[test]
    fn twins_have_their_generic_form() {
        let plain = super::registry();
        let fast = super::fast_registry();
        for (key, _, sym) in &fast.entries {
            let generic: Vec<_> = plain.entries.iter().filter(|e| e.0 == *key).collect();
            assert_eq!(generic.len(), 1, "`{key}` in the plain registry");
            assert_eq!(
                generic[0].2.trim_start_matches("qzn."),
                sym.trim_start_matches("qzf."),
                "`{key}`"
            );
            assert_eq!(
                fast.entries.iter().filter(|e| e.0 == *key).count(),
                1,
                "`{key}` twice"
            );
        }
    }

    use super::*;

    #[test]
    fn fast_and_owned_natives_are_pure() {
        let mut keys: Vec<&str> = fast_registry().entries.iter().map(|e| e.0).collect();
        keys.extend(owned_registry().entries.iter().map(|e| e.0));
        for key in keys {
            assert!(
                compile_time_allowed(key) || super::IMPURE_FAST.contains(&key),
                "{key} bypasses the compile-time guard"
            );
        }
        // (The impure twins are not allowed at compile time, and decline
        // there by themselves.)
        for key in super::IMPURE_FAST {
            assert!(
                !compile_time_allowed(key),
                "{key} needs no entry in IMPURE_FAST"
            );
        }
    }

    /// Every native key, of the three registries.
    fn every_key() -> Vec<&'static str> {
        let mut keys: Vec<&str> = registry().entries.iter().map(|e| e.0).collect();
        keys.extend(fast_registry().entries.iter().map(|e| e.0));
        keys.extend(owned_registry().entries.iter().map(|e| e.0));
        keys
    }

    /// A new native is classified to land (docs/14 §3): an unclassified
    /// key would be denied at compile time by default, unnoticed.
    #[test]
    fn every_native_is_classified() {
        let missing: Vec<&str> = every_key()
            .into_iter()
            .filter(|k| purity(k).is_none())
            .collect();
        assert!(
            missing.is_empty(),
            "classify these natives in `PURITY_BY_CLASS` or `PURITY_BY_KEY` (natives/mod.rs): {missing:?}"
        );
    }

    /// Each native `BLOCK_ONLY_DURING_CALL` lists (#1233) is registered,
    /// and its prelude declaration takes a block (`&:`, anonymous: a
    /// native that only calls its block names none). Whether it keeps
    /// no reference is read from its code, and checked when compiled code
    /// calls it (`qz_op_end_stack_block`).
    #[test]
    fn the_natives_that_call_their_block_only_during_the_call_take_one() {
        let keys = every_key();
        let prelude = include_str!("../../../../std/prelude.qz");
        for k in super::BLOCK_ONLY_DURING_CALL {
            assert!(keys.contains(k), "{k} is no native");
            let (class, name) = k
                .split_once('#')
                .unwrap_or_else(|| k.split_once('.').unwrap());
            let short = class.rsplit("::").next().unwrap();
            let def = if k.contains('#') {
                format!("native def {name}")
            } else {
                format!("native def self.{name}")
            };
            // (In the class's body, after its own `class` line.)
            let at = prelude
                .find(&format!("class {short}"))
                .unwrap_or_else(|| panic!("no class {short} in the prelude"));
            let line = prelude[at..]
                .lines()
                .find(|l| l.trim_start().starts_with(&def))
                .unwrap_or_else(|| panic!("no `{def}` after `class {short}`"));
            assert!(line.contains("&:"), "{k} takes no anonymous block: {line}");
        }
    }

    /// What each native may call by name on the values it is given is
    /// decided on purpose (#394): an arm of `shake::native_calls_decided`
    /// takes it (a class's row, a key's, `CALLS_ANY_CLASSES`), so a new
    /// native fails here until someone says what it calls.
    #[test]
    fn every_native_calls_by_name_on_purpose() {
        let missing: Vec<&str> = every_key()
            .into_iter()
            .filter(|k| quarz_ir::shake::native_calls_decided(k).is_none())
            .collect();
        assert!(
            missing.is_empty(),
            "say what these natives call by name in `quarz_ir::shake` (`CALLS_NONE_CLASSES`, `CALLS_NONE_KEYS` or `CALLS_ANY_CLASSES`): {missing:?}"
        );
        // (Each listed key names a native.)
        let keys = every_key();
        for k in quarz_ir::shake::CALLS_NONE_KEYS {
            assert!(keys.contains(k), "{k} is no native");
        }
    }

    /// Every maker of an `Enumerator` (a call of `numeric::enumerator` with
    /// its native's key) names a key of `quarz_ir::STD_METHOD_IDS`, whose
    /// id it iterates (#1333), and every maker key of the table is used:
    /// a new maker fails here until it is listed with its source.
    #[test]
    fn every_enumerator_maker_is_in_the_table() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/natives");
        let mut used: Vec<String> = Vec::new();
        // The files of `natives/` and of its directories (`wasm/`).
        let mut files = Vec::new();
        let mut dirs = vec![dir];
        while let Some(d) = dirs.pop() {
            for e in std::fs::read_dir(&d).unwrap() {
                let path = e.unwrap().path();
                if path.is_dir() {
                    dirs.push(path);
                } else {
                    files.push(path);
                }
            }
        }
        for path in files {
            let text = std::fs::read_to_string(&path).unwrap();
            // (`enumerator(i, r, "Key", ...)`, the key the first string.)
            for (at, _) in text.match_indices("enumerator(") {
                // (Not a definition, nor a comment's mention.)
                let line_start = text[..at].rfind('\n').map_or(0, |n| n + 1);
                if text[..at].ends_with("fn ")
                    || text[line_start..at].trim_start().starts_with("//")
                {
                    continue;
                }
                // (A call: `enumerator(` after no identifier character, then
                // two plain arguments and the key, `enumerator(i, r, "Key"`.)
                let before = text[..at].chars().last();
                if before.is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '"') {
                    continue;
                }
                let rest = &text[at + "enumerator(".len()..];
                let Some(q) = rest.find('"') else { continue };
                let args = &rest[..q];
                if q > 60 || args.matches(',').count() != 2 || args.contains(['(', ')', '"', '\''])
                {
                    continue;
                }
                let key: String = rest[q + 1..].chars().take_while(|c| *c != '"').collect();
                used.push(key);
            }
        }
        assert!(!used.is_empty(), "no maker found: the scan is wrong");
        let keys: Vec<&str> = quarz_ir::STD_METHOD_IDS.iter().map(|e| e.0).collect();
        for k in &used {
            assert!(
                keys.contains(&k.as_str()),
                "`{k}` makes an enumerator but is not in quarz_ir::STD_METHOD_IDS: list it with the method it iterates"
            );
        }
        // (The table's other keys are what the run time calls by id itself.)
        let not_makers = [
            "Enumerable#each",
            "Enumerator#next",
            "Enumerator#rewind",
            "Object#==",
            "Object#===",
            "Object#to_s",
            "Object#inspect",
            "Comparable#<=>",
            "Date#<=>",
            "Date#succ",
            "JSON::Serializable#to_json",
            "Decimal#to_s",
        ];
        for k in keys.iter().filter(|k| !not_makers.contains(k)) {
            assert!(
                used.iter().any(|u| u == k),
                "`{k}` in STD_METHOD_IDS makes no enumerator"
            );
        }
    }

    /// The names of `shake::NATIVE_NAMES` beyond the common ones
    /// (`COMMON_CALLS`, which any native not read key by key is taken to
    /// call) are sent from these places only, by a literal name, and
    /// `shake::native_calls_decided` attributes each to the natives that
    /// reach its place (#394): a send of one anywhere else fails here
    /// until it is listed and attributed. A place is a file of `src/` and
    /// the function or native (its key) the send is in.
    ///
    /// The scan sees a name written as a literal in a call of one of
    /// `BY_NAME`, the `Interp` methods that dispatch, or look up to
    /// dispatch, by a name given as `&str`. It does not see a name passed
    /// through a `const` or a variable, nor a call by id: an enumerator's
    /// source, and `next`/`rewind` on a subclass of `Enumerator`, are
    /// called by the id `quarz_ir::STD_METHOD_IDS` gives (`send_by_id`,
    /// #1333), reaching the overrides of those methods, whose names
    /// `ENUMERATOR_CALLS` keeps for the `Enumerator` natives.
    /// So are `Object`'s hooks (`own_override`) and `JSON.generate`'s
    /// `to_json` (`JSON::Serializable`'s). `Interp::invoke` takes a
    /// `MethodId`, so it carries no name of its own.
    #[test]
    fn a_rare_name_is_sent_only_from_its_places() {
        // (None left: `Process::Output#success?` reads its `status` field,
        // #1333.)
        const PLACES: &[(&str, &str, &str)] = &[];
        let common = quarz_ir::shake::COMMON_CALLS;
        let rare: Vec<&str> = quarz_ir::shake::NATIVE_NAMES
            .iter()
            .copied()
            .filter(|n| !common.contains(n))
            .collect();
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
        let mut files = vec![root.clone()];
        let mut sources = Vec::new();
        while let Some(f) = files.pop() {
            if f.is_dir() {
                files.extend(std::fs::read_dir(&f).unwrap().map(|e| e.unwrap().path()));
            } else if f.extension().is_some_and(|e| e == "rs") {
                let rel = f
                    .strip_prefix(&root)
                    .unwrap()
                    .to_string_lossy()
                    .into_owned();
                sources.push((rel, std::fs::read_to_string(&f).unwrap()));
            }
        }
        let mut seen: Vec<(&str, &str, &str)> = Vec::new();
        let mut stray = Vec::new();
        for (file, text) in &sources {
            let mut place = String::new();
            for line in text.lines() {
                let t = line.trim_start();
                if let Some(rest) = ["native!(m, \"", "fast!(m, \"", "owned!(m, \""]
                    .iter()
                    .find_map(|p| t.strip_prefix(p))
                {
                    place = rest.split('"').next().unwrap_or("").to_string();
                } else if let Some(i) = t.find("fn ") {
                    let head = &t[..i];
                    if head.is_empty() || head.ends_with("pub ") || head.ends_with(") ") {
                        place = t[i + 3..]
                            .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                            .next()
                            .unwrap_or("")
                            .to_string();
                    }
                }
                for entry in BY_NAME {
                    let call = format!("{entry}(");
                    for (at, _) in line.match_indices(&call) {
                        // (The first string literal of the call: its name.)
                        let args = &line[at + call.len()..];
                        let Some(name) = args.split('"').nth(1) else {
                            continue;
                        };
                        if rare.contains(&name) {
                            let here = (name, file.as_str(), place.as_str());
                            if let Some(p) = PLACES.iter().find(|p| **p == here) {
                                seen.push(*p);
                            } else {
                                stray.push(format!("{name} in {file}, {place}"));
                            }
                        }
                    }
                }
            }
        }
        assert!(
            stray.is_empty(),
            "a native sends a name of `shake::NATIVE_NAMES` that only listed places send: list the place here and attribute the name to the natives reaching it in `shake::native_calls_decided`: {stray:?}"
        );
        for p in PLACES {
            assert!(seen.contains(p), "{p:?} sends no such name any more");
        }
        // (Every method of `Interp` given a name as `&str` is one of
        // `BY_NAME` or one that dispatches nothing by it: a new entry point
        // is an edit here.)
        let mut unlisted = Vec::new();
        for file in ["interp.rs", "vm.rs"] {
            let text = &sources.iter().find(|(f, _)| f == file).unwrap().1;
            let mut in_fn: Option<String> = None;
            for line in text.lines() {
                let t = line.trim_start();
                if let Some(i) = t.find("fn ") {
                    let head = &t[..i];
                    if head.is_empty() || head.ends_with("pub ") || head.ends_with(") ") {
                        in_fn = Some(
                            t[i + 3..]
                                .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                                .next()
                                .unwrap_or("")
                                .to_string(),
                        );
                    }
                }
                if t.starts_with("name: &str")
                    || t.contains(", name: &str")
                    || t.contains("(name: &str")
                {
                    if let Some(f) = in_fn.take() {
                        if !BY_NAME.contains(&f.as_str()) && !NOT_BY_NAME.contains(&f.as_str()) {
                            unlisted.push(format!("{file}: {f}"));
                        }
                    }
                }
            }
        }
        assert!(
            unlisted.is_empty(),
            "list each in `BY_NAME` (it dispatches by the name) or `NOT_BY_NAME`: {unlisted:?}"
        );
    }

    /// The methods of `Interp` that dispatch, or look up to dispatch, by
    /// a name given as `&str` (`a_rare_name_is_sent_only_from_its_places`).
    const BY_NAME: &[&str] = &[
        "send_requirement",
        // (A class's generated `==` or `hash`, for the keys.)
        "generated_key_method",
    ];

    /// Those of `interp.rs` and `vm.rs` given a `name: &str` that is not a
    /// method's to dispatch.
    const NOT_BY_NAME: &[&str] = &[
        // (An `&:name` procedure's, for the message: it calls the method
        // the checker recorded, never one by the name, #1333.)
        "call_named",
        // (A keyword argument's.)
        "kw",
        // (A symbol's.)
        "intern",
        // (A symbol's, looked up in the program's, #1129.)
        "declared_symbol",
        // (A task's, for messages.)
        "spawn_task",
        // (A field's.)
        "field_index",
        // (For the message of an internal error; the method is `req`.)
        "check_gated_key",
        // (For the message of a TypeError; the methods are given by id.)
        "among_method",
        // (#1333's count: writes the name a call by name was made with to
        // the report, `quarz_ir::by_name`; it dispatches nothing.)
        "count_by_name",
    ];

    /// Each line of the tables names natives that exist (with the
    /// optional features off too: their stubs register the same keys).
    #[test]
    fn every_line_names_a_native() {
        let keys = every_key();
        for (k, _) in PURITY_BY_KEY.iter().chain(COMPILE_TIME_ONLY) {
            assert!(keys.contains(k), "{k} is no native");
        }
        // (A compile-time-only key's class says pure, which the runtime
        // reads for it.)
        for (k, _) in COMPILE_TIME_ONLY {
            assert_eq!(run_purity(k), Some(Pure), "{k}");
        }
        for (c, _) in PURITY_BY_CLASS {
            assert!(
                keys.iter().any(|k| native_class(k) == *c),
                "{c} has no native"
            );
        }
    }

    #[test]
    fn the_registry_is_classified_as_intended() {
        for key in every_key() {
            let class = native_class(key);
            let denied = (matches!(
                class,
                "IO" | "File" | "Dir" | "Process" | "Process::Child" | "Task" | "Channel"
            ) && !matches!(
                key,
                "File.basename" | "File.dirname" | "File.extname" | "File.split" | "File.join"
            )) || matches!(
                key,
                "Time.now"
                    | "Kernel#sleep"
                    | "Kernel#exit"
                    | "Kernel#gets"
                    | "Crypto.random_bytes"
                    | "Crypto::RSA::PrivateKey.generate_with"
                    | "Array#shuffle"
                    | "Array#sample"
            );
            if denied {
                assert!(
                    !compile_time_allowed(key),
                    "{key} must be denied at compile time"
                );
            }
            if (matches!(
                class,
                "String" | "Array" | "Hash" | "Int" | "Float" | "Symbol" | "Type" | "JSON"
            ) && !matches!(key, "Array#shuffle" | "Array#sample"))
                || matches!(
                    key,
                    "Kernel#puts"
                        | "Kernel#p"
                        | "Duration#+"
                        | "Time#year"
                        | "Time.at"
                        | "Crypto::RSA::PublicKey#verify"
                        | "Crypto::AES::GCM#seal"
                )
            {
                assert!(
                    compile_time_allowed(key),
                    "{key} must be allowed at compile time"
                );
            }
        }
        assert_eq!(native_class("Crypto::RSA.public_der"), "Crypto::RSA");
        assert_eq!(native_class("Process::Child#wait"), "Process::Child");
        assert_eq!(native_class("Int#.."), "Int");
    }
}
