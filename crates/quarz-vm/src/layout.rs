//! The offsets compiled code uses to build activations and to reach the
//! interpreter's call stack, and a signature of them: a program built
//! against one runtime refuses to start on another.

use std::mem::{offset_of, size_of};

use crate::interp::{Hot, Interp};
use crate::vm::Activation;

pub const ACT_SIZE: usize = size_of::<Activation>();
/// `qz_leave`'s destination that keeps the result in the call's result
/// buffer (`out`) for the caller to take: a field default's value, which
/// `qz_ivar_set` then stores (#1000). (`u32::MAX` drops the result.)
pub const LEAVE_TO_OUT: u32 = u32::MAX - 1;
/// The bit of `qz_enter`'s receiver register that moves the receiver into
/// the activation's `self` (a dying receiver, `Call::moved`'s `MOVED_RECV`, as
/// the interpreter's call takes it) rather than copying it; `u32::MAX`
/// (the caller's own `self`) is never taken (#704).
pub const RECV_TAKE: u32 = 1 << 31;
/// Space compiled code reserves for an `Activation` it builds itself
/// (`qz_enter`): at least its size (asserted below).
pub const ACT_BUF_SIZE: usize = 320;
const _: () = assert!(ACT_SIZE <= ACT_BUF_SIZE);
const _: () = assert!(std::mem::align_of::<Activation>() <= 16);
pub const ACT_FID: usize = offset_of!(Activation, fid);
pub const ACT_TASK: usize = offset_of!(Activation, task);
pub const ACT_LINE: usize = offset_of!(Activation, line);
pub const ACT_FILE: usize = offset_of!(Activation, file);
pub const ACT_SELF: usize = offset_of!(Activation, self_val);
pub const ACT_FRAME: usize = offset_of!(Activation, frame);
pub const ACT_BLOCK: usize = offset_of!(Activation, block);
pub const ACT_METHOD_TAG: usize = offset_of!(Activation, method_tag);
pub const ACT_CLOSURE_TAG: usize = offset_of!(Activation, closure_tag);
pub const ACT_PROVIDED: usize = offset_of!(Activation, provided);
pub const ACT_ARGS_PTR: usize = offset_of!(Activation, args_ptr);
pub const ACT_NARGS: usize = offset_of!(Activation, nargs);
pub const ACT_YIELD_CALLER: usize = offset_of!(Activation, yield_caller);
pub const ACT_SP: usize = offset_of!(Activation, sp);
pub const ACT_NATIVE: usize = offset_of!(Activation, native);
pub const ACT_ARGS_OWNED: usize = offset_of!(Activation, args_owned);

pub const HOT_STACK_PTR: usize = offset_of!(Interp, hot) + offset_of!(Hot, stack_ptr);
pub const HOT_STACK_LEN: usize = offset_of!(Interp, hot) + offset_of!(Hot, stack_len);
pub const HOT_STACK_CAP: usize = offset_of!(Interp, hot) + offset_of!(Hot, stack_cap);
pub const HOT_LIMIT_PTR: usize = offset_of!(Interp, hot) + offset_of!(Hot, limit_ptr);
pub const HOT_TYPED_STATUS: usize = offset_of!(Interp, hot) + offset_of!(Hot, typed_status);
pub const CURRENT_TASK: usize = offset_of!(Interp, current_task_id);
/// The shared count's word in an allocation (`rc::Inner::shared`), which
/// compiled code reads to leave an immortal allocation alone (#1240).
pub const RC_SHARED_COUNT_OFF: usize = offset_of!(crate::rc::Inner<()>, shared);
/// `rc::IMMORTAL`: a shared count at or above it is an immortal
/// allocation's.
pub const RC_IMMORTAL: u64 = crate::rc::IMMORTAL;
/// `Hot::const_ready`: the table a compiled constant read loads from.
pub const HOT_CONST_READY: usize = offset_of!(Interp, hot) + offset_of!(Hot, const_ready);
/// `Hot::deinit_queued`: the count a compiled function's way out reads
/// before calling `qz_finalize` (#1301).
pub const HOT_DEINIT_QUEUED: usize = offset_of!(Interp, hot) + offset_of!(Hot, deinit_queued);
/// Where an object's fields start, from its allocation (after the counts
/// and the header: see `value::Object`).
pub const OBJECT_FIELDS_OFF: usize =
    size_of::<crate::rc::Inner<crate::value::ObjectOf<std::cell::UnsafeCell<[u64; 0]>>>>();
/// Where an object's layout keeps its field offsets (a pointer to `u32`
/// byte offsets from the fields' start; the layout's address is the
/// object's first word).
pub const FIELD_LAYOUT_OFFSETS: usize = std::mem::offset_of!(crate::value::FieldLayout, offsets);
/// The marks of word fields whose value is kept aside (see
/// `value::Object`).
pub const FIELD_INT_MARK: i64 = crate::value::INT_MARK;
pub const FIELD_FLOAT_MARK: u64 = crate::value::FLOAT_MARK;
pub const FIELD_BOOL_MARK: u64 = crate::value::BOOL_MARK;

/// The errors `ffi::qz_raise` raises.
pub const RAISE_OVERFLOW: u32 = 0;
pub const RAISE_ZERO_DIVISION: u32 = 1;
pub const RAISE_UNSOUND: u32 = 2;

/// The size of a value, as compiled code lays out its registers and an
/// object's value fields (`quarz_ir::VALUE_BYTES`, which the lowering's
/// field offsets use too; `value.rs` asserts `Value`'s size).
pub const VALUE_SIZE: usize = quarz_ir::VALUE_BYTES as usize;

/// The tags of the `Value`s compiled code builds and tests inline: they
/// are `Value`'s discriminants (`value.rs` declares them so, `repr(u8)`).
pub const TAG_NIL: u8 = 0;
pub const TAG_BOOL: u8 = 1;
pub const TAG_INT: u8 = 2;
pub const TAG_FLOAT: u8 = 3;
pub const TAG_CLASS: u8 = 5;
pub const TAG_SHORT: u8 = 7;
pub const TAG_ARRAY: u8 = 10;
pub const TAG_OBJECT: u8 = 16;
pub const TAG_BYTES: u8 = 29;
/// Tags below this hold no reference-counted payload (`Value` puts the
/// variants without reference counting first).
pub const NEEDS_DROP_FROM: u64 = 8;
/// Where a `Bool`'s byte and a `Class`'s id are in a value: right after
/// the tag, as `repr(u8)` lays out a variant whose payload is smaller than
/// a word (`check` verifies both at start-up). Every other payload is at
/// the next word.
pub const BOOL_OFF: usize = 1;
/// A short string's length byte and its bytes, from the value (its
/// `ShortStr` payload is at the byte after the tag, as a `Bool`'s): what
/// compiled code compares against a short literal (#795). Only the first
/// `len` bytes are the string's; what follows them is not compared.
pub const SHORT_LEN_OFF: usize = 1 + crate::value::ShortStr::LEN_OFF;
pub const SHORT_BYTES_OFF: usize = 1 + crate::value::ShortStr::BYTES_OFF;
pub const SHORT_MAX: usize = crate::value::ShortStr::MAX;
const _: () = assert!(SHORT_BYTES_OFF + SHORT_MAX <= VALUE_SIZE);
pub const CLASS_OFF: usize = 4;
/// A `Bytes` value's payload is the pointer `Rc<[u8]>` keeps (`rc.rs`):
/// its length is the word `BYTES_LEN_BEFORE` bytes before it (no ASCII
/// bit: that is a string's, never a byte string's), and its first byte
/// is `BYTES_DATA_OFF` after it, past the allocation's two counts
/// (`BytesIndex`, #972; `check` verifies both).
pub const BYTES_LEN_BEFORE: usize = 8;
pub const BYTES_DATA_OFF: usize = offset_of!(crate::rc::Inner<[u8; 0]>, value);
/// Where an object's field layout pointer is, from its allocation (the
/// header's first word, after the allocation's two counts).
pub const OBJECT_FIELDS_PTR_OFF: usize = offset_of!(
    crate::rc::Inner<crate::value::ObjectOf<std::cell::UnsafeCell<[u64; 0]>>>,
    value
) + offset_of!(
    crate::value::ObjectOf<std::cell::UnsafeCell<[u64; 0]>>,
    layout
);

/// The statuses the runtime's entries return to compiled code.
pub const STATUS_OK: u32 = 0;
pub const STATUS_RAISE: u32 = 1;
pub const STATUS_BREAK: u32 = 2;
pub const STATUS_NEXT: u32 = 3;
pub const STATUS_RETURN: u32 = 4;
pub const STATUS_RETRY: u32 = 5;
pub const STATUS_EXIT: u32 = 6;
/// `qz_enter_virtual` ran the whole call itself (the result is in
/// `regs[dst]`, the argument area is empty).
pub const STATUS_DONE: u32 = 7;
/// A typed entry's result did not fit its declared type: it is boxed in
/// the caller's `out` instead (compiled code writes and reads it).
pub const STATUS_BOXED: u32 = 8;

/// The operand tag of a call's kind in `qz_op_call`'s descriptor:
/// `CallKind`, written by the generator and decoded by `ffi_ops`.
pub const CALL_METHOD: u32 = 0;
pub const CALL_CONSTRUCT: u32 = 2;
pub const CALL_CONSTRUCT_RECV: u32 = 3;
pub const CALL_PROC: u32 = 4;
pub const CALL_YIELD: u32 = 5;
pub const CALL_SUPER: u32 = 6;
pub const CALL_RAISE: u32 = 7;
pub const CALL_INSTANCE_EXEC: u32 = 8;
pub const CALL_FUNCTION: u32 = 9;
pub const CALL_REFUSED: u32 = 10;
pub const CALL_DEAD: u32 = 11;
pub const CALL_MISSING: u32 = 12;

// The numbers compiled code is generated with, on every target: the
// generator runs on the host and uses the host's, so a 32-bit runtime
// must have the same (#1680). (`vec_layout` is the one that differs, and
// travels with the program.)
const _: () = {
    assert!(ACT_SIZE == 120);
    assert!(ACT_FID == 0);
    assert!(ACT_TASK == 4);
    assert!(ACT_LINE == 8);
    assert!(ACT_FILE == 12);
    assert!(ACT_FRAME == 16);
    assert!(ACT_SELF == 24);
    assert!(ACT_BLOCK == 40);
    assert!(ACT_METHOD_TAG == 56);
    assert!(ACT_CLOSURE_TAG == 64);
    assert!(ACT_PROVIDED == 72);
    assert!(ACT_ARGS_PTR == 80);
    assert!(ACT_NARGS == 88);
    assert!(ACT_SP == 96);
    assert!(ACT_NATIVE == 104);
    assert!(ACT_ARGS_OWNED == 105);
    assert!(ACT_YIELD_CALLER == 112);
    assert!(HOT_STACK_PTR == 0);
    assert!(HOT_STACK_LEN == 8);
    assert!(HOT_STACK_CAP == 16);
    assert!(HOT_LIMIT_PTR == 24);
    assert!(HOT_TYPED_STATUS == 32);
    assert!(HOT_CONST_READY == 40);
    assert!(HOT_DEINIT_QUEUED == 48);
    assert!(CURRENT_TASK == 56);
    assert!(RC_SHARED_COUNT_OFF == 8);
    assert!(RC_IMMORTAL == 1 << 61);
    assert!(OBJECT_FIELDS_OFF == 32);
    assert!(OBJECT_FIELDS_PTR_OFF == 16);
    assert!(FIELD_LAYOUT_OFFSETS == 0);
    assert!(VALUE_SIZE == 16);
    assert!(std::mem::size_of::<crate::value::Value>() == 16);
    assert!(BYTES_DATA_OFF == 16);
    assert!(
        std::mem::offset_of!(
            crate::value::ObjectOf<std::cell::UnsafeCell<[u64; 0]>>,
            class
        ) == OBJECT_CLASS_OFF
    );
    assert!(std::mem::size_of::<crate::interp::Hot>() == 56);
    assert!(std::mem::size_of::<crate::rc::Rc<crate::value::Object>>() == 8);
    assert!(std::mem::size_of::<Option<crate::rc::Rc<crate::value::Frame>>>() == 8);
};

/// Everything above, folded into one number: as 64-bit values, so that
/// it is the same number on every target (#1680).
pub const SIGNATURE: u64 = {
    let xs = [
        ACT_SIZE as u64,
        ACT_FID as u64,
        ACT_TASK as u64,
        ACT_LINE as u64,
        ACT_FILE as u64,
        ACT_SELF as u64,
        ACT_FRAME as u64,
        ACT_BLOCK as u64,
        ACT_METHOD_TAG as u64,
        ACT_CLOSURE_TAG as u64,
        ACT_PROVIDED as u64,
        RECV_TAKE as u64,
        ACT_ARGS_PTR as u64,
        ACT_NARGS as u64,
        ACT_YIELD_CALLER as u64,
        ACT_SP as u64,
        ACT_NATIVE as u64,
        HOT_STACK_PTR as u64,
        HOT_STACK_LEN as u64,
        HOT_STACK_CAP as u64,
        HOT_LIMIT_PTR as u64,
        HOT_TYPED_STATUS as u64,
        HOT_CONST_READY as u64,
        HOT_DEINIT_QUEUED as u64,
        CURRENT_TASK as u64,
        RC_SHARED_COUNT_OFF as u64,
        RC_IMMORTAL,
        OBJECT_FIELDS_OFF as u64,
        FIELD_LAYOUT_OFFSETS as u64,
        FIELD_INT_MARK as u64,
        FIELD_FLOAT_MARK,
        FIELD_BOOL_MARK,
        quarz_ir::VALUE_BYTES as u64,
        RAISE_OVERFLOW as u64,
        RAISE_ZERO_DIVISION as u64,
        RAISE_UNSOUND as u64,
        ACT_BUF_SIZE as u64,
        VALUE_SIZE as u64,
        TAG_NIL as u64,
        TAG_BOOL as u64,
        TAG_INT as u64,
        TAG_FLOAT as u64,
        TAG_CLASS as u64,
        TAG_ARRAY as u64,
        TAG_OBJECT as u64,
        TAG_BYTES as u64,
        BYTES_LEN_BEFORE as u64,
        BYTES_DATA_OFF as u64,
        NEEDS_DROP_FROM,
        BOOL_OFF as u64,
        CLASS_OFF as u64,
        OBJECT_FIELDS_PTR_OFF as u64,
        STATUS_OK as u64,
        STATUS_RAISE as u64,
        STATUS_BREAK as u64,
        STATUS_NEXT as u64,
        STATUS_RETURN as u64,
        STATUS_RETRY as u64,
        STATUS_EXIT as u64,
        STATUS_DONE as u64,
        STATUS_BOXED as u64,
        CALL_METHOD as u64,
        CALL_CONSTRUCT as u64,
        CALL_CONSTRUCT_RECV as u64,
        CALL_PROC as u64,
        CALL_YIELD as u64,
        CALL_SUPER as u64,
        CALL_RAISE as u64,
        CALL_INSTANCE_EXEC as u64,
        CALL_FUNCTION as u64,
        CALL_REFUSED as u64,
        CALL_DEAD as u64,
        CALL_MISSING as u64,
    ];
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mut i = 0;
    while i < xs.len() {
        h ^= xs[i];
        h = h.wrapping_mul(0x0100_0000_01b3);
        i += 1;
    }
    h
};

/// Where a `Vec<Value>` keeps its pointer, length and capacity (byte
/// offsets), found by probing one: the standard library does not fix
/// them. Compiled code reads arrays through them, at the target's word
/// size: the one layout that differs between targets, the host's word
/// order at a 4-byte stride on a 32-bit target (#1680, decided h2),
/// which the program carries (`vec_layout_packed`) and `check` compares
/// at start-up, failing closed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VecLayout {
    pub ptr: usize,
    pub len: usize,
    pub cap: usize,
}

pub fn vec_layout() -> VecLayout {
    let mut v: Vec<crate::value::Value> = Vec::with_capacity(7);
    v.push(crate::value::Value::Nil);
    v.push(crate::value::Value::Nil);
    v.push(crate::value::Value::Nil);
    let ptr = v.as_ptr() as usize;
    // SAFETY: a `Vec` is three words; which is which is what we find out.
    let words: [usize; 3] = unsafe { std::ptr::read(&v as *const Vec<_> as *const [usize; 3]) };
    let find = |x: usize| words.iter().position(|w| *w == x).expect("Vec layout") * WORD;
    let layout = VecLayout {
        ptr: find(ptr),
        len: find(3),
        cap: find(7),
    };
    assert!(
        layout.ptr != layout.len && layout.len != layout.cap && layout.ptr != layout.cap,
        "Vec layout"
    );
    layout
}

/// The target's word, in bytes: the stride of a `Vec`'s three words.
const WORD: usize = size_of::<usize>();

/// `vec_layout` for a target whose word is `word` bytes: the host's
/// order of the three words, at that stride (#1680, decided h2). The
/// generator, which runs on the host, lays out a 32-bit target's arrays
/// with it; the program carries it (`vec_layout_packed_at`), and the
/// target's runtime compares it with its own probe at start-up (`check`),
/// failing closed where the orders differ.
pub fn vec_layout_at(word: usize) -> VecLayout {
    let l = vec_layout();
    VecLayout {
        ptr: l.ptr / WORD * word,
        len: l.len / WORD * word,
        cap: l.cap / WORD * word,
    }
}

/// `vec_layout_at` as one word, as `vec_layout_packed` gives the
/// host's.
pub fn vec_layout_packed_at(word: usize) -> u64 {
    let l = vec_layout_at(word);
    (l.ptr as u64) | ((l.len as u64) << 8) | ((l.cap as u64) << 16)
}

/// `vec_layout` as one word (for the start-up check).
pub fn vec_layout_packed() -> u64 {
    let l = vec_layout();
    (l.ptr as u64) | ((l.len as u64) << 8) | ((l.cap as u64) << 16)
}

/// Where an array's data keeps its kind byte and its vector (byte
/// offsets from the `ArrayData`, which sits after the allocation's two
/// counts); `repr(C, u64)` fixes them.
/// Where an object keeps its class id (byte offset from the `Object`,
/// which sits after the allocation's two counts).
pub const OBJECT_CLASS_OFF: usize = 12;

pub const ARRAY_KIND_OFF: usize = 0;
pub const ARRAY_VEC_OFF: usize = 8;

/// Refuse to run code built against another layout, and check the bit
/// patterns the compiled code writes for "nothing". The same checks on
/// every target (#1680): a pointer is read at the target's width, where
/// compiled code reads it, never the padding of its 8-byte slot.
pub fn check(sig: u64, vec: u64) {
    if sig != SIGNATURE || vec != vec_layout_packed() {
        eprintln!("quarz: this program was built against a different runtime; rebuild it");
        std::process::exit(70);
    }
    assert_eq!(
        std::mem::offset_of!(crate::value::Object, class),
        OBJECT_CLASS_OFF,
        "Object layout changed: class"
    );
    // A `Bytes` value's length and bytes, as compiled code reads them
    // (`BytesIndex`, #972).
    {
        let v = crate::value::Value::bytes(vec![7, 8, 255]);
        assert_eq!(v.type_tag(), TAG_BYTES, "Value layout changed: Bytes tag");
        // SAFETY: reading the payload word of a live value, then the words
        // and bytes around the allocation it points into.
        let (len, bytes) = unsafe {
            let p = *(&v as *const crate::value::Value as *const u8)
                .add(8)
                .cast::<*const u8>();
            let len = *(p.sub(BYTES_LEN_BEFORE) as *const u64);
            let data = p.add(BYTES_DATA_OFF);
            (len, [*data, *data.add(1), *data.add(2)])
        };
        assert_eq!(len, 3, "Bytes layout changed: length word");
        assert_eq!(bytes, [7, 8, 255], "Bytes layout changed: data");
    }
    // The array data layout compiled code reads.
    {
        use crate::value::{ArrayData, ARRAY_KIND_INTS};
        let mut v: Vec<i64> = Vec::with_capacity(7);
        v.extend([1, 2, 3]);
        let ptr = v.as_ptr() as usize;
        let data = ArrayData::Ints(v);
        // SAFETY: reading the bytes of a live value.
        let (kind, words) = unsafe {
            let base = &data as *const ArrayData as *const u8;
            let kind = *base.add(ARRAY_KIND_OFF);
            let words = std::ptr::read(base.add(ARRAY_VEC_OFF) as *const [usize; 3]);
            (kind, words)
        };
        let l = vec_layout();
        assert_eq!(kind, ARRAY_KIND_INTS, "ArrayData layout changed: kind byte");
        assert_eq!(words[l.ptr / WORD], ptr, "ArrayData layout changed: vector");
        assert_eq!(words[l.len / WORD], 3, "ArrayData layout changed: vector");
        assert_eq!(words[l.cap / WORD], 7, "ArrayData layout changed: vector");
        // Objects: their kind, the references a word each, as `Vec`.
        let o = crate::value::Object::new(0, crate::value::Fields::new());
        let objects = ArrayData::Objects(vec![o]);
        // SAFETY: reading the bytes of a live value.
        let (kind, words) = unsafe {
            let base = &objects as *const ArrayData as *const u8;
            let kind = *base.add(ARRAY_KIND_OFF);
            let words = std::ptr::read(base.add(ARRAY_VEC_OFF) as *const [usize; 3]);
            (kind, words)
        };
        assert_eq!(
            kind,
            crate::value::ARRAY_KIND_OBJECTS,
            "ArrayData layout changed: kind byte"
        );
        assert_eq!(words[l.len / WORD], 1, "ArrayData layout changed: objects");
        assert_eq!(
            std::mem::size_of::<crate::rc::Rc<crate::value::Object>>(),
            8
        );
    }
    assert_eq!(
        crate::value::Value::array(Vec::new()).type_tag(),
        10,
        "Value layout changed: Array tag"
    );
    // SAFETY: a null pointer in an `Option<Rc<_>>`'s slot is `None`,
    // verified here before compiled code relies on it (it writes the
    // pointer only, at the target's width).
    unsafe {
        let none: Option<crate::rc::Rc<crate::value::Frame>> = None;
        assert_eq!(
            std::ptr::read(
                &none as *const Option<crate::rc::Rc<crate::value::Frame>> as *const usize
            ),
            0,
            "Option<Rc> layout changed"
        );
    }
    assert_eq!(
        crate::value::Value::Nil.type_tag(),
        0,
        "Value layout changed: Nil tag"
    );
    // A `Bool`'s byte and a `Class`'s id where compiled code reads and
    // writes them (`BOOL_OFF`, `CLASS_OFF`).
    {
        let b = crate::value::Value::Bool(true);
        let c = crate::value::Value::Class(0x0102_0304);
        // SAFETY: reading the bytes of live values, within their size.
        let (byte, id) = unsafe {
            let bp = &b as *const crate::value::Value as *const u8;
            let cp = &c as *const crate::value::Value as *const u8;
            (
                *bp.add(BOOL_OFF),
                std::ptr::read_unaligned(cp.add(CLASS_OFF) as *const u32),
            )
        };
        assert_eq!(byte, 1, "Value layout changed: a Bool's byte");
        assert_eq!(id, 0x0102_0304, "Value layout changed: a Class's id");
    }
}

// (The native numbers: a 32-bit target's are asserted above.)
#[cfg(all(test, target_pointer_width = "64"))]
mod tests {
    use super::*;
    use std::mem::{align_of, offset_of, size_of};

    /// What compiled code reads, by name: every constant above and the
    /// layout of the structs it reads by offset.
    fn dump() -> String {
        use crate::interp::Hot;
        use crate::value::{FieldLayout, FrameOf, ObjectOf, Value};
        type FrameHeader = FrameOf<std::cell::UnsafeCell<[std::mem::ManuallyDrop<Value>; 0]>>;
        use crate::vm::Activation;
        type Header = ObjectOf<std::cell::UnsafeCell<[u64; 0]>>;
        let xs: &[(&str, u64)] = &[
            ("SIGNATURE", SIGNATURE),
            ("vec_layout_packed", vec_layout_packed()),
            ("ACT_SIZE", ACT_SIZE as u64),
            ("ACT_FID", ACT_FID as u64),
            ("ACT_TASK", ACT_TASK as u64),
            ("ACT_LINE", ACT_LINE as u64),
            ("ACT_FILE", ACT_FILE as u64),
            ("ACT_SELF", ACT_SELF as u64),
            ("ACT_FRAME", ACT_FRAME as u64),
            ("ACT_BLOCK", ACT_BLOCK as u64),
            ("ACT_METHOD_TAG", ACT_METHOD_TAG as u64),
            ("ACT_CLOSURE_TAG", ACT_CLOSURE_TAG as u64),
            ("ACT_PROVIDED", ACT_PROVIDED as u64),
            ("ACT_ARGS_PTR", ACT_ARGS_PTR as u64),
            ("ACT_NARGS", ACT_NARGS as u64),
            ("ACT_YIELD_CALLER", ACT_YIELD_CALLER as u64),
            ("ACT_SP", ACT_SP as u64),
            ("ACT_NATIVE", ACT_NATIVE as u64),
            ("ACT_ARGS_OWNED", ACT_ARGS_OWNED as u64),
            ("ACT_BUF_SIZE", ACT_BUF_SIZE as u64),
            ("HOT_STACK_PTR", HOT_STACK_PTR as u64),
            ("HOT_STACK_LEN", HOT_STACK_LEN as u64),
            ("HOT_STACK_CAP", HOT_STACK_CAP as u64),
            ("HOT_LIMIT_PTR", HOT_LIMIT_PTR as u64),
            ("HOT_TYPED_STATUS", HOT_TYPED_STATUS as u64),
            ("HOT_CONST_READY", HOT_CONST_READY as u64),
            ("HOT_DEINIT_QUEUED", HOT_DEINIT_QUEUED as u64),
            ("CURRENT_TASK", CURRENT_TASK as u64),
            ("RC_SHARED_COUNT_OFF", RC_SHARED_COUNT_OFF as u64),
            ("RC_IMMORTAL", RC_IMMORTAL),
            ("OBJECT_FIELDS_OFF", OBJECT_FIELDS_OFF as u64),
            ("OBJECT_FIELDS_PTR_OFF", OBJECT_FIELDS_PTR_OFF as u64),
            ("OBJECT_CLASS_OFF", OBJECT_CLASS_OFF as u64),
            ("FIELD_LAYOUT_OFFSETS", FIELD_LAYOUT_OFFSETS as u64),
            ("VALUE_SIZE", VALUE_SIZE as u64),
            ("BOOL_OFF", BOOL_OFF as u64),
            ("CLASS_OFF", CLASS_OFF as u64),
            ("SHORT_LEN_OFF", SHORT_LEN_OFF as u64),
            ("SHORT_BYTES_OFF", SHORT_BYTES_OFF as u64),
            ("SHORT_MAX", SHORT_MAX as u64),
            ("BYTES_LEN_BEFORE", BYTES_LEN_BEFORE as u64),
            ("BYTES_DATA_OFF", BYTES_DATA_OFF as u64),
            ("ARRAY_KIND_OFF", ARRAY_KIND_OFF as u64),
            ("ARRAY_VEC_OFF", ARRAY_VEC_OFF as u64),
            ("size Value", size_of::<Value>() as u64),
            ("align Value", align_of::<Value>() as u64),
            ("size Activation", size_of::<Activation>() as u64),
            ("align Activation", align_of::<Activation>() as u64),
            ("size Hot", size_of::<Hot>() as u64),
            (
                "size Rc",
                size_of::<crate::rc::Rc<crate::value::Object>>() as u64,
            ),
            (
                "size Option<Rc>",
                size_of::<Option<crate::rc::Rc<crate::value::Frame>>>() as u64,
            ),
            ("size Inner<()>", size_of::<crate::rc::Inner<()>>() as u64),
            (
                "Inner.local",
                offset_of!(crate::rc::Inner<()>, local) as u64,
            ),
            (
                "Inner.value",
                offset_of!(crate::rc::Inner<Header>, value) as u64,
            ),
            ("size ObjectHeader", size_of::<Header>() as u64),
            ("ObjectOf.layout", offset_of!(Header, layout) as u64),
            ("ObjectOf.class", offset_of!(Header, class) as u64),
            ("size FieldLayout", size_of::<FieldLayout>() as u64),
            ("FieldLayout.kinds", offset_of!(FieldLayout, kinds) as u64),
            ("FieldLayout.words", offset_of!(FieldLayout, words) as u64),
            ("size FrameHeader", size_of::<FrameHeader>() as u64),
            (
                "FrameHeader.slots_ptr",
                offset_of!(FrameHeader, slots_ptr) as u64,
            ),
            ("FrameHeader.nslots", offset_of!(FrameHeader, nslots) as u64),
            (
                "FrameHeader.parent_ptr",
                offset_of!(FrameHeader, parent_ptr) as u64,
            ),
            ("FrameHeader.parent", offset_of!(FrameHeader, parent) as u64),
            (
                "size ArrayData",
                size_of::<crate::value::ArrayData>() as u64,
            ),
            ("size CogInit", size_of::<crate::ffi::CogInit>() as u64),
            ("size Closure", size_of::<crate::value::Closure>() as u64),
        ];
        xs.iter().map(|(k, v)| format!("{k} {v}\n")).collect()
    }

    /// The native layout, pinned: a change to any of these is a change
    /// of what compiled code reads, made on purpose and shown here (the
    /// layout of 32-bit targets is asserted against the same numbers,
    /// below `SIGNATURE`'s inputs, #1680).
    #[test]
    fn the_native_layout_is_pinned() {
        let expected = "\
SIGNATURE 1425922468687627094\n\
vec_layout_packed 4104\n\
ACT_SIZE 120\n\
ACT_FID 0\n\
ACT_TASK 4\n\
ACT_LINE 8\n\
ACT_FILE 12\n\
ACT_SELF 24\n\
ACT_FRAME 16\n\
ACT_BLOCK 40\n\
ACT_METHOD_TAG 56\n\
ACT_CLOSURE_TAG 64\n\
ACT_PROVIDED 72\n\
ACT_ARGS_PTR 80\n\
ACT_NARGS 88\n\
ACT_YIELD_CALLER 112\n\
ACT_SP 96\n\
ACT_NATIVE 104\n\
ACT_ARGS_OWNED 105\n\
ACT_BUF_SIZE 320\n\
HOT_STACK_PTR 0\n\
HOT_STACK_LEN 8\n\
HOT_STACK_CAP 16\n\
HOT_LIMIT_PTR 24\n\
HOT_TYPED_STATUS 32\n\
HOT_CONST_READY 40\n\
HOT_DEINIT_QUEUED 48\n\
CURRENT_TASK 56\n\
RC_SHARED_COUNT_OFF 8\n\
RC_IMMORTAL 2305843009213693952\n\
OBJECT_FIELDS_OFF 32\n\
OBJECT_FIELDS_PTR_OFF 16\n\
OBJECT_CLASS_OFF 12\n\
FIELD_LAYOUT_OFFSETS 0\n\
VALUE_SIZE 16\n\
BOOL_OFF 1\n\
CLASS_OFF 4\n\
SHORT_LEN_OFF 1\n\
SHORT_BYTES_OFF 2\n\
SHORT_MAX 14\n\
BYTES_LEN_BEFORE 8\n\
BYTES_DATA_OFF 16\n\
ARRAY_KIND_OFF 0\n\
ARRAY_VEC_OFF 8\n\
size Value 16\n\
align Value 8\n\
size Activation 120\n\
align Activation 8\n\
size Hot 56\n\
size Rc 8\n\
size Option<Rc> 8\n\
size Inner<()> 16\n\
Inner.local 0\n\
Inner.value 16\n\
size ObjectHeader 16\n\
ObjectOf.layout 0\n\
ObjectOf.class 12\n\
size FieldLayout 56\n\
FieldLayout.kinds 8\n\
FieldLayout.words 40\n\
size FrameHeader 40\n\
FrameHeader.slots_ptr 0\n\
FrameHeader.nslots 8\n\
FrameHeader.parent_ptr 16\n\
FrameHeader.parent 24\n\
size ArrayData 32\n\
size CogInit 24\n\
size Closure 120\n\
";
        let got = dump();
        let changed: Vec<String> = expected
            .lines()
            .zip(got.lines())
            .filter(|(e, g)| e != g)
            .map(|(e, g)| format!("{e} -> {g}"))
            .collect();
        assert!(changed.is_empty(), "changed:\n{}", changed.join("\n"));
        assert_eq!(expected.lines().count(), got.lines().count());
    }
}
