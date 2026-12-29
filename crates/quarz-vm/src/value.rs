//! Run-time values.
//!
//! Immutable collections are reference-counted; updates use
//! `Rc::make_mut`, which modifies in place when the value is uniquely
//! referenced and copies otherwise (the "functional but in place"
//! behaviour described in the design documents).

#[cfg(target_family = "wasm")]
use crate::natives::unix_wasm::{UnixListener, UnixStream};
use crate::ptr64::Ptr64;
use crate::rc::{BytesBuf, Rc, StrBuf};
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::hash::{Hash, Hasher};
#[cfg(not(target_family = "wasm"))]
use std::os::unix::net::{UnixListener, UnixStream};

use indexmap::IndexMap;

/// The maps and sets of values, hashed with keys of the process
/// (`table_hasher`).
pub type ValueMap = IndexMap<Value, Value, crate::table_hasher::TableHasher>;
/// A set's members, in insertion order: a map to nothing, so that a
/// member can be looked up by a hash computed once and placed without
/// comparing again (the raw entries `crate::keys` uses), which an
/// `IndexSet` does not offer. Its methods are an `IndexSet`'s.
#[derive(Clone, Default, Debug)]
pub struct ValueSet(pub IndexMap<Value, (), crate::table_hasher::TableHasher>);

impl ValueSet {
    pub fn with_capacity_and_hasher(n: usize, h: crate::table_hasher::TableHasher) -> ValueSet {
        ValueSet(IndexMap::with_capacity_and_hasher(n, h))
    }
    pub fn len(&self) -> usize {
        self.0.len()
    }
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    pub fn insert(&mut self, v: Value) -> bool {
        self.0.insert(v, ()).is_none()
    }
    pub fn insert_full(&mut self, v: Value) -> (usize, bool) {
        let (i, old) = self.0.insert_full(v, ());
        (i, old.is_none())
    }
    pub fn contains(&self, v: &Value) -> bool {
        self.0.contains_key(v)
    }
    pub fn get_index_of(&self, v: &Value) -> Option<usize> {
        self.0.get_index_of(v)
    }
    pub fn get_index(&self, i: usize) -> Option<&Value> {
        self.0.get_index(i).map(|(k, _)| k)
    }
    pub fn first(&self) -> Option<&Value> {
        self.0.first().map(|(k, _)| k)
    }
    pub fn last(&self) -> Option<&Value> {
        self.0.last().map(|(k, _)| k)
    }
    pub fn iter(&self) -> indexmap::map::Keys<'_, Value, ()> {
        self.0.keys()
    }
    pub fn shift_remove(&mut self, v: &Value) -> bool {
        self.0.shift_remove(v).is_some()
    }
    pub fn swap_remove(&mut self, v: &Value) -> bool {
        self.0.swap_remove(v).is_some()
    }
    pub fn shift_remove_index(&mut self, i: usize) -> Option<Value> {
        self.0.shift_remove_index(i).map(|(k, _)| k)
    }
    pub fn retain(&mut self, mut f: impl FnMut(&Value) -> bool) {
        self.0.retain(|k, _| f(k))
    }
    pub fn clear(&mut self) {
        self.0.clear()
    }
    pub fn is_subset(&self, other: &ValueSet) -> bool {
        self.len() <= other.len() && self.iter().all(|v| other.contains(v))
    }
    pub fn is_superset(&self, other: &ValueSet) -> bool {
        other.is_subset(self)
    }
    pub fn is_disjoint(&self, other: &ValueSet) -> bool {
        self.iter().all(|v| !other.contains(v))
    }
    pub fn sort_by(&mut self, mut f: impl FnMut(&Value, &Value) -> std::cmp::Ordering) {
        self.0.sort_by(|a, _, b, _| f(a, b))
    }
    pub fn reverse(&mut self) {
        self.0.reverse()
    }
}

impl PartialEq for ValueSet {
    fn eq(&self, other: &ValueSet) -> bool {
        self.len() == other.len() && self.iter().all(|v| other.contains(v))
    }
}

impl Eq for ValueSet {}

impl FromIterator<Value> for ValueSet {
    fn from_iter<I: IntoIterator<Item = Value>>(items: I) -> ValueSet {
        ValueSet(items.into_iter().map(|v| (v, ())).collect())
    }
}

impl Extend<Value> for ValueSet {
    fn extend<I: IntoIterator<Item = Value>>(&mut self, items: I) {
        self.0.extend(items.into_iter().map(|v| (v, ())))
    }
}

impl IntoIterator for ValueSet {
    type Item = Value;
    type IntoIter = indexmap::map::IntoKeys<Value, ()>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_keys()
    }
}

impl<'a> IntoIterator for &'a ValueSet {
    type Item = &'a Value;
    type IntoIter = indexmap::map::Keys<'a, Value, ()>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.keys()
    }
}
/// A hash whose keys and values are all `Int`, stored unboxed.
pub type IntMap = IndexMap<i64, i64, crate::table_hasher::TableHasher>;

/// The updates that had to copy a shared collection, on every thread (a
/// copy is rare enough for an atomic count).
static COPIES: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// The contents of a collection, for an update: in place when this is
/// its only reference, else a copy (counted: see `copies`).
pub fn unique_mut<T: Clone>(rc: &mut Rc<T>) -> &mut T {
    // The empty array (`Value::empty_array`) is shared by design, and has
    // nothing to copy; any other shared collection counts.
    if Rc::get_mut(rc).is_none() && !is_the_empty_array(Rc::as_ptr(rc).cast()) {
        COPIES.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }
    Rc::make_mut(rc)
}

/// The empty array every `Value::array` of no elements returns.
static EMPTY_ARRAY: std::sync::OnceLock<SharedValue> = std::sync::OnceLock::new();

/// Whether `p` is the address of the shared empty array's `ArrayData`.
fn is_the_empty_array(p: *const u8) -> bool {
    match EMPTY_ARRAY.get().map(SharedValue::get) {
        Some(Value::Array(a)) => std::ptr::eq(Rc::as_ptr(a).cast(), p),
        _ => false,
    }
}

/// How many updates had to copy a shared collection.
/// `QUARZ_COUNT_COPIES=1` prints it at exit; tests use it to check that
/// the updates the compiler means to be in place are.
pub fn copies() -> u64 {
    COPIES.load(std::sync::atomic::Ordering::Relaxed)
}

/// The entries of a `Hash`: unboxed while every key and value is an
/// `Int` (the storage becomes boxed values, once, when anything else is
/// stored), boxed values otherwise. Iteration order is insertion order
/// either way.
#[derive(Clone, Debug)]
pub enum HashData {
    Values(ValueMap),
    Ints(IntMap),
}

impl Default for HashData {
    fn default() -> Self {
        HashData::Values(ValueMap::default())
    }
}

impl From<ValueMap> for HashData {
    /// A map of `Int` keys and values is stored unboxed.
    fn from(map: ValueMap) -> HashData {
        if !map.is_empty()
            && map
                .iter()
                .all(|(k, v)| matches!((k, v), (Value::Int(_), Value::Int(_))))
        {
            let mut ints = IntMap::with_capacity_and_hasher(map.len(), Default::default());
            for (k, v) in &map {
                if let (Value::Int(k), Value::Int(v)) = (k, v) {
                    ints.insert(*k, *v);
                }
            }
            return HashData::Ints(ints);
        }
        HashData::Values(map)
    }
}

impl FromIterator<(Value, Value)> for HashData {
    fn from_iter<I: IntoIterator<Item = (Value, Value)>>(items: I) -> HashData {
        HashData::from(items.into_iter().collect::<ValueMap>())
    }
}

impl HashData {
    pub fn len(&self) -> usize {
        match self {
            HashData::Values(m) => m.len(),
            HashData::Ints(m) => m.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The entries as boxed values: borrowed, or built for unboxed
    /// storage.
    pub fn as_map(&self) -> std::borrow::Cow<'_, ValueMap> {
        match self {
            HashData::Values(m) => std::borrow::Cow::Borrowed(m),
            HashData::Ints(m) => std::borrow::Cow::Owned(
                m.iter()
                    .map(|(k, v)| (Value::Int(*k), Value::Int(*v)))
                    .collect(),
            ),
        }
    }

    /// The entries as boxed values, to change (unboxed storage is
    /// converted, once).
    pub fn values_mut(&mut self) -> &mut ValueMap {
        if let HashData::Ints(m) = self {
            let map: ValueMap = m
                .iter()
                .map(|(k, v)| (Value::Int(*k), Value::Int(*v)))
                .collect();
            *self = HashData::Values(map);
        }
        match self {
            HashData::Values(m) => m,
            HashData::Ints(_) => unreachable!(),
        }
    }

    /// Change the entries as boxed values (unboxed storage is converted
    /// first).
    pub fn with_values<R>(&mut self, f: impl FnOnce(&mut ValueMap) -> R) -> R {
        f(self.values_mut())
    }

    pub fn get(&self, k: &Value) -> Option<Value> {
        match (self, k) {
            (HashData::Values(m), _) => m.get(k).cloned(),
            (HashData::Ints(m), Value::Int(k)) => m.get(k).map(|v| Value::Int(*v)),
            // An Int-keyed hash holds no other key (`1.0 == 1` is a key
            // equal to 1); an integral float of `Int`'s range is exactly
            // one (#888).
            (HashData::Ints(m), Value::Float(f))
                if f.fract() == 0.0 && (-TWO_TO_63..TWO_TO_63).contains(f) =>
            {
                m.get(&(*f as i64)).map(|v| Value::Int(*v))
            }
            (HashData::Ints(_), _) => None,
        }
    }

    pub fn contains_key(&self, k: &Value) -> bool {
        match (self, k) {
            (HashData::Values(m), _) => m.contains_key(k),
            (HashData::Ints(m), Value::Int(k)) => m.contains_key(k),
            (HashData::Ints(_), _) => self.get(k).is_some(),
        }
    }

    /// Insert or replace (keeping the key's position).
    pub fn insert(&mut self, k: Value, v: Value) {
        match (&mut *self, &k, &v) {
            (HashData::Ints(m), Value::Int(a), Value::Int(b)) => {
                m.insert(*a, *b);
            }
            (HashData::Values(m), Value::Int(a), Value::Int(b)) if m.is_empty() => {
                let mut ints = IntMap::default();
                ints.insert(*a, *b);
                *self = HashData::Ints(ints);
            }
            _ => {
                self.values_mut().insert(k, v);
            }
        }
    }

    /// Remove a key, keeping the order of the others.
    pub fn shift_remove(&mut self, k: &Value) -> Option<Value> {
        if let (HashData::Ints(m), Value::Int(a)) = (&mut *self, k) {
            return m.shift_remove(a).map(Value::Int);
        }
        if matches!(self, HashData::Ints(_)) && !self.contains_key(k) {
            return None;
        }
        self.values_mut().shift_remove(k)
    }
}
use num_bigint::BigInt;
use quarz_ir::{ClassId, FuncId, MethodId};
use smallvec::SmallVec;

use crate::interp::Flow;
use crate::sched::{ChannelInner, ScopeInner, SelectorState, TaskHandle};

/// An interned symbol.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Symbol(pub u32);

/// The names of the symbols, which every task (and so every worker
/// thread) uses: the names are shared allocations.
#[derive(Default)]
pub struct SymbolTable {
    names: Vec<Rc<str>>,
    ids: HashMap<Rc<str>, Symbol>,
}

// SAFETY: the table holds only shared allocations (marked by `intern`),
// whose counts are updated atomically and which nothing changes.
unsafe impl Send for SymbolTable {}
unsafe impl Sync for SymbolTable {}

impl SymbolTable {
    pub fn intern(&mut self, name: &str) -> Symbol {
        if let Some(s) = self.ids.get(name) {
            return *s;
        }
        let rc: Rc<str> = Rc::from(name);
        Rc::mark_shared(&rc);
        let sym = Symbol(self.names.len() as u32);
        self.names.push(rc.clone());
        self.ids.insert(rc, sym);
        sym
    }

    pub fn len(&self) -> usize {
        self.names.len()
    }

    pub fn is_empty(&self) -> bool {
        self.names.is_empty()
    }

    pub fn lookup(&self, name: &str) -> Option<Symbol> {
        self.ids.get(name).copied()
    }

    pub fn name(&self, sym: Symbol) -> &Rc<str> {
        &self.names[sym.0 as usize]
    }
}

/// A local variable frame. Blocks keep a reference to the frame they were
/// created in. One allocation: the header, then the slots (`FrameOf` with
/// its tail; a frame that grows past it, which only a REPL's top level
/// does, moves its slots to a vector of their own).
pub type Frame = FrameOf<std::cell::UnsafeCell<[ManuallyDrop<Value>]>>;

/// The header with no slots, which gives the layout.
type FrameHeader = FrameOf<std::cell::UnsafeCell<[ManuallyDrop<Value>; 0]>>;

use std::mem::ManuallyDrop;

#[repr(C)]
pub struct FrameOf<S: ?Sized + FrameTail> {
    /// Where the slots live and how many there are, for compiled code
    /// (set by `bind` when the slots are created or moved).
    pub slots_ptr: Ptr64<Cell<*const Value>>,
    pub nslots: Cell<u32>,
    /// How many slots follow the header (the tail's length).
    tail_len: u32,
    /// The parent frame's header, for compiled code (null at the top).
    pub parent_ptr: Ptr64<Cell<*const u8>>,
    pub parent: Option<Rc<Frame>>,
    /// The slots once the frame grew past its tail, which then holds
    /// nothing (they were moved here). Boxed: one word in every frame
    /// rather than three, for what few frames need.
    #[allow(clippy::box_collection)]
    grown: std::cell::UnsafeCell<Option<Box<Vec<Value>>>>,
    /// Written through the slot view while the frame is borrowed.
    tail: S,
}

/// The slots after a frame's header.
pub trait FrameTail {}

impl FrameTail for std::cell::UnsafeCell<[ManuallyDrop<Value>]> {}
impl FrameTail for std::cell::UnsafeCell<[ManuallyDrop<Value>; 0]> {}

// What compiled code reads (`gen.rs`'s frame access): the slot view at
// 0, 8 and 16 of the frame, on every target (#1680).
const _: () = {
    assert!(std::mem::offset_of!(FrameHeader, slots_ptr) == 0);
    assert!(std::mem::offset_of!(FrameHeader, nslots) == 8);
    assert!(std::mem::offset_of!(FrameHeader, parent_ptr) == 16);
};

// SAFETY: a frame's allocation is the counts, then the header, which
// gives the tail's length (see `Frame::from_iter`).
unsafe impl crate::rc::Target for Frame {
    #[inline(always)]
    unsafe fn inner(p: *mut u8) -> *mut crate::rc::Inner<Frame> {
        type Inner = crate::rc::Inner<FrameHeader>;
        // SAFETY: the header of a live frame, as the caller promises.
        let len = unsafe {
            *p.add(std::mem::offset_of!(Inner, value) + std::mem::offset_of!(FrameHeader, tail_len))
                .cast::<u32>() as usize
        };
        std::ptr::slice_from_raw_parts_mut(p.cast::<ManuallyDrop<Value>>(), len)
            as *mut crate::rc::Inner<Frame>
    }
}

impl<S: ?Sized + FrameTail> Drop for FrameOf<S> {
    fn drop(&mut self) {
        crate::verify::frame_dropped(std::ptr::from_mut(self).cast::<u8>());
        if self.grown.get_mut().is_some() {
            // The tail's slots were moved out; the vector drops its own.
            return;
        }
        let n = self.tail_len as usize;
        let tail = (&raw mut self.tail).cast::<Value>();
        // SAFETY: the tail holds `n` live values, dropped once, here.
        unsafe { std::ptr::drop_in_place(std::ptr::slice_from_raw_parts_mut(tail, n)) }
    }
}

impl std::fmt::Debug for Frame {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Frame")
            .field("slots", &self.slots())
            .field("parent", &self.parent)
            .finish()
    }
}

impl Frame {
    pub fn new(size: usize, parent: Option<Rc<Frame>>) -> Rc<Frame> {
        Frame::from_iter(std::iter::repeat_n(Value::Nil, size), parent)
    }

    pub fn from_slots(slots: Vec<Value>, parent: Option<Rc<Frame>>) -> Rc<Frame> {
        Frame::from_iter(slots.into_iter(), parent)
    }

    fn from_iter(
        slots: impl ExactSizeIterator<Item = Value>,
        parent: Option<Rc<Frame>>,
    ) -> Rc<Frame> {
        let n = slots.len();
        let header = std::alloc::Layout::new::<crate::rc::Inner<FrameHeader>>();
        let layout = std::alloc::Layout::from_size_align(
            header.size() + n * std::mem::size_of::<Value>(),
            header.align(),
        )
        .expect("frame too large");
        let parent_ptr = parent
            .as_ref()
            .map_or(std::ptr::null(), |p| Rc::as_ptr(p) as *const u8);
        // SAFETY: the layout is not zero-sized; every field of the header
        // and every slot is written before the reference is made.
        unsafe {
            let mem = std::alloc::alloc(layout);
            if mem.is_null() {
                std::alloc::handle_alloc_error(layout);
            }
            let p = std::ptr::slice_from_raw_parts_mut(mem.cast::<ManuallyDrop<Value>>(), n)
                as *mut crate::rc::Inner<Frame>;
            let f = &raw mut (*p).value;
            let tail = &raw mut (*f).tail as *mut ManuallyDrop<Value> as *mut Value;
            // Nil for what an iterator shorter than it said leaves.
            let mut slots = slots.fuse();
            for k in 0..n {
                tail.add(k).write(slots.next().unwrap_or(Value::Nil));
            }
            (&raw mut (*f).slots_ptr).write(Ptr64(Cell::new(tail)));
            (&raw mut (*f).nslots).write(Cell::new(n as u32));
            (&raw mut (*f).tail_len).write(n as u32);
            (&raw mut (*f).parent_ptr).write(Ptr64(Cell::new(parent_ptr)));
            (&raw mut (*f).parent).write(parent);
            (&raw mut (*f).grown).write(std::cell::UnsafeCell::new(None));
            let rc = Rc::from_fresh(p);
            if n > 0 {
                // A captured variable may come to hold what captures it.
                crate::cycles::register(Rc::addr(&rc), crate::cycles::Kind::Frame);
            }
            rc
        }
    }

    /// Set every slot to nil, dropping what they held (the cycle
    /// collector freeing garbage).
    ///
    /// # Safety
    /// Nothing reads or writes the slots meanwhile.
    pub(crate) unsafe fn clear_slots(&self) {
        let n = self.nslots.get() as usize;
        for i in 0..n {
            // SAFETY: a live slot, as the caller promises; the value is
            // dropped after the store, outside the slots.
            let old = unsafe {
                std::mem::replace(
                    &mut *(self.slots_ptr.get() as *mut Value).add(i),
                    Value::Nil,
                )
            };
            drop(old);
        }
    }

    /// The slots, through the slot view (as `get` reads them).
    pub fn slots(&self) -> &[Value] {
        // SAFETY: `slots_ptr`/`nslots` describe the live slots; see `get`
        // for why reading them without a borrow is sound.
        unsafe { std::slice::from_raw_parts(self.slots_ptr.get(), self.nslots.get() as usize) }
    }

    pub fn get(&self, depth: u32, slot: u32) -> Value {
        let mut frame = self;
        for _ in 0..depth {
            frame = frame.parent.as_deref().expect("frame depth");
        }
        // Through the slot view, as compiled code reads, not a borrow: the
        // frames a shareable procedure (or a `Task.spawn` block) copied are read
        // by every task that calls it, at once, and a borrow would update
        // the cell's count from several threads. Nothing writes them (the
        // checker rejects assigning a variable captured that way), and a
        // frame being written is read by its own task only.
        if slot < frame.nslots.get() {
            // SAFETY: `slots_ptr`/`nslots` describe the live slots, set
            // when they are created or moved.
            unsafe { (*frame.slots_ptr.get().add(slot as usize)).clone() }
        } else {
            Value::Nil
        }
    }

    /// Set a slot (its frame's own task only, as for `get`), growing the
    /// frame when the slot is beyond it.
    pub fn set(&self, depth: u32, slot: u32, value: Value) {
        let mut frame = self;
        for _ in 0..depth {
            frame = frame.parent.as_deref().expect("frame depth");
        }
        let i = slot as usize;
        if i >= frame.nslots.get() as usize {
            frame.grow(i + 1);
        }
        // SAFETY: a live slot (see `get`); no reference into the slots is
        // held across this store.
        unsafe { *(frame.slots_ptr.get() as *mut Value).add(i) = value }
    }

    /// Make room for `n` slots: in a vector of the frame's own, the tail's
    /// slots moved into it the first time.
    fn grow(&self, n: usize) {
        // SAFETY: only the frame's own task changes its slots, and no
        // reference into them is held across this call.
        unsafe {
            let grown = &mut *self.grown.get();
            if grown.is_none() {
                let tail = self.tail.get() as *const ManuallyDrop<Value> as *const Value;
                let moved: Vec<Value> = (0..self.tail_len as usize)
                    .map(|k| std::ptr::read(tail.add(k)))
                    .collect();
                *grown = Some(Box::new(moved));
            }
            let vec = grown.as_mut().unwrap();
            vec.resize(n, Value::Nil);
            self.slots_ptr.set(vec.as_ptr());
            self.nslots.set(vec.len() as u32);
        }
    }
}

/// The fields of an object, stored inline for up to four.
pub type Fields = SmallVec<[Value; 4]>;

/// The elements of an array: boxed values, or unboxed machine integers
/// or floats when every element is one (`Array[Int]`/`Array[Float]`
/// usually are), or the references alone when every element is an object
/// (an instance of a class, data type, variant or exception: a word each
/// rather than a value's two). The layout is fixed (`repr(C, u64)`: the
/// kind in the first byte, then the vector at offset 8, on every target:
/// a 64-bit tag, which a 32-bit target's `Vec` does not align past, #1680)
/// so that compiled code reads elements directly.
#[derive(Clone, Debug)]
#[repr(C, u64)]
pub enum ArrayData {
    Values(Vec<Value>),
    Ints(Vec<i64>),
    Floats(Vec<f64>),
    Objects(Vec<Rc<Object>>),
}

pub const ARRAY_KIND_VALUES: u8 = 0;
pub const ARRAY_KIND_INTS: u8 = 1;
pub const ARRAY_KIND_FLOATS: u8 = 2;
pub const ARRAY_KIND_OBJECTS: u8 = 3;

/// Iterates an array's elements as values.
pub enum ArrayIter<'a> {
    Values(std::slice::Iter<'a, Value>),
    Ints(std::slice::Iter<'a, i64>),
    Floats(std::slice::Iter<'a, f64>),
    Objects(std::slice::Iter<'a, Rc<Object>>),
}

impl Iterator for ArrayIter<'_> {
    type Item = Value;

    fn next(&mut self) -> Option<Value> {
        match self {
            ArrayIter::Values(it) => it.next().cloned(),
            ArrayIter::Ints(it) => it.next().map(|i| Value::Int(*i)),
            ArrayIter::Floats(it) => it.next().map(|f| Value::Float(*f)),
            ArrayIter::Objects(it) => it.next().map(|o| Value::Object(o.clone())),
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        match self {
            ArrayIter::Values(it) => it.size_hint(),
            ArrayIter::Ints(it) => it.size_hint(),
            ArrayIter::Floats(it) => it.size_hint(),
            ArrayIter::Objects(it) => it.size_hint(),
        }
    }
}

impl ExactSizeIterator for ArrayIter<'_> {}

impl DoubleEndedIterator for ArrayIter<'_> {
    fn next_back(&mut self) -> Option<Value> {
        match self {
            ArrayIter::Values(it) => it.next_back().cloned(),
            ArrayIter::Ints(it) => it.next_back().map(|i| Value::Int(*i)),
            ArrayIter::Floats(it) => it.next_back().map(|f| Value::Float(*f)),
            ArrayIter::Objects(it) => it.next_back().map(|o| Value::Object(o.clone())),
        }
    }
}

impl ArrayData {
    /// Store `items` unboxed when they are all machine integers or all
    /// floats, as references when they are all objects (and there are
    /// some), boxed otherwise.
    pub fn from_values(items: Vec<Value>) -> ArrayData {
        if items.is_empty() {
            return ArrayData::Values(items);
        }
        if items.iter().all(|v| matches!(v, Value::Int(_))) {
            return ArrayData::Ints(
                items
                    .iter()
                    .map(|v| match v {
                        Value::Int(i) => *i,
                        _ => unreachable!(),
                    })
                    .collect(),
            );
        }
        if items.iter().all(|v| matches!(v, Value::Float(_))) {
            return ArrayData::Floats(
                items
                    .iter()
                    .map(|v| match v {
                        Value::Float(f) => *f,
                        _ => unreachable!(),
                    })
                    .collect(),
            );
        }
        if items.iter().all(|v| matches!(v, Value::Object(_))) {
            return ArrayData::Objects(
                items
                    .into_iter()
                    .map(|v| match v {
                        Value::Object(o) => o,
                        _ => unreachable!(),
                    })
                    .collect(),
            );
        }
        ArrayData::Values(items)
    }

    pub fn kind(&self) -> u8 {
        match self {
            ArrayData::Values(_) => ARRAY_KIND_VALUES,
            ArrayData::Ints(_) => ARRAY_KIND_INTS,
            ArrayData::Floats(_) => ARRAY_KIND_FLOATS,
            ArrayData::Objects(_) => ARRAY_KIND_OBJECTS,
        }
    }

    pub fn len(&self) -> usize {
        match self {
            ArrayData::Values(v) => v.len(),
            ArrayData::Ints(v) => v.len(),
            ArrayData::Floats(v) => v.len(),
            ArrayData::Objects(v) => v.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn get(&self, i: usize) -> Option<Value> {
        match self {
            ArrayData::Values(v) => v.get(i).cloned(),
            ArrayData::Ints(v) => v.get(i).map(|i| Value::Int(*i)),
            ArrayData::Floats(v) => v.get(i).map(|f| Value::Float(*f)),
            ArrayData::Objects(v) => v.get(i).map(|o| Value::Object(o.clone())),
        }
    }

    pub fn iter(&self) -> ArrayIter<'_> {
        match self {
            ArrayData::Values(v) => ArrayIter::Values(v.iter()),
            ArrayData::Ints(v) => ArrayIter::Ints(v.iter()),
            ArrayData::Floats(v) => ArrayIter::Floats(v.iter()),
            ArrayData::Objects(v) => ArrayIter::Objects(v.iter()),
        }
    }

    /// The elements as boxed values: borrowed when they are stored so,
    /// a fresh vector otherwise.
    pub fn values(&self) -> std::borrow::Cow<'_, [Value]> {
        match self {
            ArrayData::Values(v) => std::borrow::Cow::Borrowed(v.as_slice()),
            _ => std::borrow::Cow::Owned(self.iter().collect()),
        }
    }

    pub fn to_values(&self) -> Vec<Value> {
        self.iter().collect()
    }

    pub fn into_values(self) -> Vec<Value> {
        match self {
            ArrayData::Values(v) => v,
            other => other.iter().collect(),
        }
    }

    /// Switch to boxed storage and give the vector to `f`.
    pub fn with_values<R>(&mut self, f: impl FnOnce(&mut Vec<Value>) -> R) -> R {
        if !matches!(self, ArrayData::Values(_)) {
            *self = ArrayData::Values(self.to_values());
        }
        match self {
            ArrayData::Values(v) => f(v),
            _ => unreachable!(),
        }
    }

    /// Append `v`: in the unboxed storage when it fits (an empty boxed
    /// array takes the kind of its first element), boxing everything
    /// otherwise.
    pub fn push(&mut self, v: Value) {
        match (&mut *self, &v) {
            (ArrayData::Ints(xs), Value::Int(i)) => xs.push(*i),
            (ArrayData::Floats(xs), Value::Float(f)) => xs.push(*f),
            (ArrayData::Values(xs), Value::Int(i)) if xs.is_empty() => {
                *self = ArrayData::Ints(vec![*i]);
            }
            (ArrayData::Values(xs), Value::Float(f)) if xs.is_empty() => {
                *self = ArrayData::Floats(vec![*f]);
            }
            (ArrayData::Objects(xs), Value::Object(_)) => {
                let Value::Object(o) = v else { unreachable!() };
                xs.push(o);
            }
            (ArrayData::Values(xs), Value::Object(_)) if xs.is_empty() => {
                let Value::Object(o) = v else { unreachable!() };
                *self = ArrayData::Objects(vec![o]);
            }
            (ArrayData::Values(xs), _) => xs.push(v),
            _ => self.with_values(|xs| xs.push(v)),
        }
    }

    /// `self[i] = v` for an index in range.
    pub fn set(&mut self, i: usize, v: Value) {
        match (&mut *self, &v) {
            (ArrayData::Ints(xs), Value::Int(x)) => xs[i] = *x,
            (ArrayData::Floats(xs), Value::Float(x)) => xs[i] = *x,
            (ArrayData::Objects(xs), Value::Object(_)) => {
                let Value::Object(o) = v else { unreachable!() };
                xs[i] = o;
            }
            (ArrayData::Values(xs), _) => xs[i] = v,
            _ => self.with_values(|xs| xs[i] = v),
        }
    }

    /// Elements `from..to` (within the array), as an array of the same
    /// storage.
    pub fn slice(&self, from: usize, to: usize) -> Value {
        if from >= to {
            return Value::empty_array();
        }
        Value::Array(Rc::new(match self {
            ArrayData::Values(v) => ArrayData::Values(v[from..to].to_vec()),
            ArrayData::Ints(v) => ArrayData::Ints(v[from..to].to_vec()),
            ArrayData::Floats(v) => ArrayData::Floats(v[from..to].to_vec()),
            ArrayData::Objects(v) => ArrayData::Objects(v[from..to].to_vec()),
        }))
    }

    pub fn extend_from(&mut self, other: &ArrayData) {
        match (&mut *self, other) {
            (ArrayData::Ints(xs), ArrayData::Ints(ys)) => xs.extend_from_slice(ys),
            (ArrayData::Floats(xs), ArrayData::Floats(ys)) => xs.extend_from_slice(ys),
            (ArrayData::Objects(xs), ArrayData::Objects(ys)) => xs.extend_from_slice(ys),
            (ArrayData::Values(xs), ArrayData::Values(ys)) => xs.extend_from_slice(ys),
            (ArrayData::Values(xs), _) if xs.is_empty() => *self = other.clone(),
            _ => {
                let more = other.to_values();
                self.with_values(|xs| xs.extend(more));
            }
        }
    }
}

/// An instance of a user-defined class, data type, enum variant or
/// exception: `ObjectOf` with its fields as the tail of the allocation,
/// laid out as its class's `FieldLayout` says (an object is as large as
/// its class needs, so objects with different fields fall in different
/// size classes of the allocator, and none has a second allocation
/// unless a field declared `Int` holds a big integer).
///
/// A field declared `Int`, `Float` or `Bool` is the machine word of the
/// number or boolean (`quarz_ir::field_slots`); what the word cannot
/// hold is marked in it and kept aside: nil before the field is
/// assigned, a big integer or `i64::MIN` in an `Int` field (and, should
/// one ever be stored, a value of another type). The marks are
/// `INT_MARK`, `FLOAT_MARK` (a NaN no arithmetic produces: Quarz cannot
/// observe NaN payloads, and one stored with these bits would be kept
/// aside like the rest) and `BOOL_MARK`.
pub type Object = ObjectOf<std::cell::UnsafeCell<[u64]>>;

/// The mark of an `Int` field whose value is kept aside.
pub const INT_MARK: i64 = i64::MIN;
/// The mark of a `Float` field whose value is kept aside.
pub const FLOAT_MARK: u64 = 0xFFF4_0000_0000_C0DE;
/// The mark of a `Bool` field whose value is kept aside.
pub const BOOL_MARK: u64 = 2;

/// An object's header, then its fields `F` (see `Object`; the header
/// with no fields, `ObjectOf<UnsafeCell<[u64; 0]>>`, gives the layout).
#[repr(C)]
pub struct ObjectOf<F: ?Sized + FieldTail> {
    /// Where its fields are. First in the layout, right after the
    /// allocation's two counts (compiled code reads the offsets there).
    pub layout: Ptr64<&'static FieldLayout>,
    /// `DEINITIALIZED`, `HAS_EXC` and `USABLE`.
    flags: std::sync::atomic::AtomicU32,
    pub class: ClassId,
    /// The fields, without a borrow flag: an object that tasks share (its
    /// class has no `var` fields, or is an exception) is read by several
    /// threads at once and written by none once built, and a mutable one
    /// is only ever touched by its own task, so what guards them is that
    /// no reference into them outlives the operation that took it.
    fields: F,
}

// SAFETY: an object's allocation is the counts, then the header, whose
// layout (its first field) gives the fields' size in words, the length of
// the tail (see `Object::with_fields_from`).
unsafe impl crate::rc::Target for Object {
    #[inline(always)]
    unsafe fn inner(p: *mut u8) -> *mut crate::rc::Inner<Object> {
        type Header = crate::rc::Inner<ObjectOf<std::cell::UnsafeCell<[u64; 0]>>>;
        // SAFETY: the header of a live object, as the caller promises.
        let words = unsafe {
            let at = p.add(
                std::mem::offset_of!(Header, value)
                    + std::mem::offset_of!(ObjectOf<std::cell::UnsafeCell<[u64; 0]>>, layout),
            );
            (*at.cast::<&'static FieldLayout>()).words
        };
        std::ptr::slice_from_raw_parts_mut(p.cast::<u64>(), words) as *mut crate::rc::Inner<Object>
    }
}

/// An object's flag: its `deinitialize` has run (or is to run), so that
/// released again it is freed (see `crate::deinit`). Set before the
/// object is reachable, by the thread that makes it.
const DEINITIALIZED: u32 = 1;
/// An object's flag: it was raised, and `EXC_INFO` holds what was
/// captured then (set once, under the table's lock, by whichever of
/// several threads raising a shared exception gets there first).
const HAS_EXC: u32 = 2;
/// An object's flag: its `initialize` reached the point where the object
/// is usable (`Inst::MarkUsable`): failing after it, `initialize` leaves
/// an object to finalize as any other (see `Interp::construct`).
const USABLE: u32 = 4;

/// What raised exceptions captured, by the address of their allocation,
/// for an exception whose layout has no word for it (one made with other
/// fields than its class's layout has: `FieldLayout::values`). An entry lives as long as its
/// object, which removes it when freed.
static EXC_INFO: std::sync::Mutex<HashMap<usize, ExcEntry, rustc_hash::FxBuildHasher>> =
    std::sync::Mutex::new(HashMap::with_hasher(rustc_hash::FxBuildHasher));

/// An entry of `EXC_INFO`.
struct ExcEntry(Box<ExcInfo>);

// SAFETY: the table only moves the box; what it holds is reached through
// its object, as a field of the object would be: by the object's thread
// while it is local, and by any once it is shared, `Value::share` having
// marked the entry's values shared too (an entry is set into a shared
// object only empty, `natives::raised`). It is dropped when the object
// is.
unsafe impl Send for ExcEntry {}

/// An object's key in `EXC_INFO`: the address of its header.
fn exc_key(object: *const u8) -> usize {
    object as usize
}

fn exc_table() -> std::sync::MutexGuard<'static, HashMap<usize, ExcEntry, rustc_hash::FxBuildHasher>>
{
    // A panic while the lock was held leaves the table as it was.
    EXC_INFO.lock().unwrap_or_else(|e| e.into_inner())
}

/// The fields at the end of an object, as words.
pub trait FieldTail {}

impl FieldTail for std::cell::UnsafeCell<[u64]> {}
impl FieldTail for std::cell::UnsafeCell<[u64; 0]> {}

/// Where an object keeps each field (from `quarz_ir::field_slots`),
/// shared by all the objects of a class and never freed.
#[repr(C)]
pub struct FieldLayout {
    /// Byte offsets from the start of the fields (first: compiled code
    /// reads them through `layout::FIELD_LAYOUT_OFFSETS`).
    pub offsets: Ptr64<*const u32>,
    pub kinds: &'static [FieldKind],
    /// The byte offset of the pointer to what is kept aside, if any.
    pub aside: Option<u32>,
    /// Exception classes only: the byte offset of the word that points
    /// at what the exception captured when raised (null until then).
    pub exc: Option<u32>,
    /// The fields' size, in words.
    pub words: usize,
    /// An object with this layout may be in a cycle (a field may hold
    /// what leads back to it): it is a candidate of the cycle collector.
    pub cyclic: bool,
}

// SAFETY: a layout is immutable once made; `offsets` points at a leaked
// slice as long as `kinds`.
unsafe impl Sync for FieldLayout {}
unsafe impl Send for FieldLayout {}

pub use quarz_ir::FieldKind;

/// What `Int` fields cannot hold (see `Object`), by field index.
type Aside = Vec<(u32, Value)>;

static NO_FIELDS: FieldLayout = FieldLayout {
    offsets: Ptr64(std::ptr::null()),
    kinds: &[],
    aside: None,
    exc: None,
    words: 0,
    cyclic: false,
};

impl FieldLayout {
    /// `exc`: the objects are exceptions, with a word for what they
    /// capture after the fields. `cyclic`: see the field.
    fn leak(slots: &quarz_ir::FieldSlots, exc: bool, cyclic: bool) -> &'static FieldLayout {
        if slots.kinds.is_empty() && !exc {
            return &NO_FIELDS;
        }
        let offsets: &'static [u32] = Box::leak(slots.offsets.clone().into_boxed_slice());
        let kinds: &'static [FieldKind] = Box::leak(slots.kinds.clone().into_boxed_slice());
        Box::leak(Box::new(FieldLayout {
            offsets: Ptr64(offsets.as_ptr()),
            kinds,
            aside: slots.aside,
            exc: exc.then_some(slots.size),
            words: slots.size as usize / 8 + usize::from(exc),
            cyclic,
        }))
    }

    #[inline(always)]
    fn offset(&self, i: usize) -> usize {
        // SAFETY: `i` is below `kinds.len()`, as long as `offsets`.
        unsafe { *self.offsets.add(i) as usize }
    }

    /// `n` fields that are all values (a class the registry does not know
    /// or whose fields changed: what a REPL input redefines, say).
    fn values(n: usize) -> &'static FieldLayout {
        static CACHE: std::sync::Mutex<Vec<&'static FieldLayout>> =
            std::sync::Mutex::new(Vec::new());
        let mut cache = CACHE.lock().unwrap_or_else(|e| e.into_inner());
        while cache.len() <= n {
            let k = cache.len();
            let slots = quarz_ir::FieldSlots {
                kinds: vec![FieldKind::Value; k],
                offsets: (0..k as u32).map(|i| i * quarz_ir::VALUE_BYTES).collect(),
                aside: None,
                size: k as u32 * quarz_ir::VALUE_BYTES,
            };
            // Not knowing the fields' types, a candidate.
            cache.push(FieldLayout::leak(&slots, false, k > 0));
        }
        cache[n]
    }
}

thread_local! {
    /// The layouts of the classes of the program this thread runs, by
    /// class id: set by `register_layouts` when the program's interpreter
    /// is made on the thread (every thread that runs a program makes one:
    /// the main one, each worker, a helper running an image), read when
    /// an object is made. Per thread, not per process: programs run at
    /// once in one process (the test binaries do) each make objects with
    /// their own classes' layouts, which another program's ids would
    /// mismatch (#502).
    static LAYOUTS: std::cell::Cell<&'static [&'static FieldLayout]> =
        const { std::cell::Cell::new(&[]) };
}

/// Make the layouts of `classes` (a program's, by id) the ones new
/// objects made on this thread get. A class whose fields are as in the
/// thread's table before (the REPL's earlier inputs, or a program run on
/// the thread before) keeps its layout.
pub fn register_layouts(classes: &[quarz_ir::RtClass]) {
    let old = LAYOUTS.with(|l| l.get());
    // Exceptions get a word for what a raise captures (see `exc_info`).
    let table: Vec<&'static FieldLayout> = classes
        .iter()
        .enumerate()
        .map(|(id, c)| {
            let slots = quarz_ir::field_slots(&c.fields);
            let exc = c.is_exception;
            let cyclic = may_be_cyclic(c, &slots);
            match old.get(id) {
                Some(l)
                    if l.kinds == slots.kinds.as_slice()
                        && l.exc.is_some() == exc
                        && l.cyclic == cyclic =>
                {
                    *l
                }
                _ => FieldLayout::leak(&slots, exc, cyclic),
            }
        })
        .collect();
    let same = table.len() == old.len() && table.iter().zip(old).all(|(a, b)| std::ptr::eq(*a, *b));
    if !same {
        // (Leaked: an object made with a layout keeps referring to it.)
        let table: &'static [&'static FieldLayout] = Box::leak(table.into_boxed_slice());
        LAYOUTS.with(|l| l.set(table));
    }
}

/// Whether an instance of `c` may be in a cycle: a class (not a data
/// type or variant, whose values are made from older ones) with a field
/// whose declared type may hold a value that leads back to the object
/// (anything but numbers, strings, symbols and the like, and collections
/// of those).
fn may_be_cyclic(c: &quarz_ir::RtClass, slots: &quarz_ir::FieldSlots) -> bool {
    if c.structural {
        return false;
    }
    c.fields
        .iter()
        .zip(&slots.kinds)
        .any(|(f, k)| *k == FieldKind::Value && !f.ty.as_deref().is_some_and(acyclic_type))
}

/// Whether values of the type named `ty` (as `World::type_name` writes
/// it) never lead to a value that can refer back.
fn acyclic_type(ty: &str) -> bool {
    let ty = ty.trim();
    // Each part is shorter than the whole, so this ends.
    let alternatives = split_top(ty, '|');
    if alternatives.len() > 1 {
        return alternatives.iter().all(|t| acyclic_type(t));
    }
    let ty = ty.strip_suffix('?').unwrap_or(ty);
    if let Some(inner) = ty.strip_prefix('[').and_then(|t| t.strip_suffix(']')) {
        return split_top(inner, ',').iter().all(|t| acyclic_type(t));
    }
    if let Some(open) = ty.find('[') {
        // `[` is one byte, so `open + 1` is a character boundary.
        let Some(args) = ty.strip_suffix(']').and_then(|t| t.get(open + 1..)) else {
            return false;
        };
        return matches!(&ty[..open], "Array" | "Hash" | "Set" | "Range")
            && split_top(args, ',').iter().all(|t| acyclic_type(t));
    }
    matches!(
        ty,
        "Int"
            | "Float"
            | "Bool"
            | "Nil"
            | "String"
            | "Symbol"
            | "Integer"
            | "Bytes"
            | "Regexp"
            | "Time"
            | "Duration"
            | "MatchData"
            | "Bytes::MatchData"
            | "String::Builder"
            | "Bytes::Builder"
            | "Random"
    )
}

/// `s` split at `sep` outside brackets.
fn split_top(s: &str, sep: char) -> Vec<&str> {
    let mut out = Vec::new();
    let (mut depth, mut start) = (0i32, 0);
    for (i, ch) in s.char_indices() {
        match ch {
            '[' | '(' => depth += 1,
            ']' | ')' => depth -= 1,
            c if c == sep && depth == 0 => {
                out.push(&s[start..i]);
                start = i + ch.len_utf8();
            }
            _ => {}
        }
    }
    out.push(&s[start..]);
    out
}

/// The layout of a new object of `class` with `n` fields.
fn layout_for(class: ClassId, n: usize) -> &'static FieldLayout {
    if let Some(l) = LAYOUTS.with(|l| l.get()).get(class as usize) {
        if l.kinds.len() == n {
            return l;
        }
    }
    FieldLayout::values(n)
}

/// Whether `TAKEN` is in use: set once a `FieldTake` records a field,
/// which it does only while the facts are checked (`Interp::verify`).
/// Freeing an object reads it (a relaxed load) and touches `TAKEN` only
/// when it is set (#704). The record exists only in a build with
/// `debug_assertions` (where the facts are checked by default, and the
/// tests run): a release build under `QUARZ_VERIFY` keeps none, and its
/// `Drop` reads nothing for it.
#[cfg(debug_assertions)]
static TAKE_RECORD: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// The fields `FieldTake` took out of objects (#704), by the object's
/// address and the field's index, while the facts are checked: a later
/// read of one is a violation, and the object is freed with each still
/// taken (nil). Process-wide: an object may be freed on another worker
/// than the one that took its field, and its entry goes with it there.
#[cfg(debug_assertions)]
static TAKEN: std::sync::Mutex<Option<std::collections::HashSet<(usize, usize)>>> =
    std::sync::Mutex::new(None);

#[cfg(debug_assertions)]
fn taken_set<R>(f: impl FnOnce(&mut std::collections::HashSet<(usize, usize)>) -> R) -> R {
    let mut t = TAKEN.lock().unwrap_or_else(|e| e.into_inner());
    f(t.get_or_insert_with(std::collections::HashSet::default))
}

/// Record that field `i` of `o` was taken (`FieldTake`, under `verify`;
/// nothing in a release build).
#[cfg(debug_assertions)]
pub(crate) fn note_taken(o: &Object, i: usize) {
    let addr = o as *const Object as *const u8 as usize;
    TAKE_RECORD.store(true, std::sync::atomic::Ordering::Relaxed);
    taken_set(|t| t.insert((addr, i)));
}

#[cfg(not(debug_assertions))]
pub(crate) fn note_taken(_: &Object, _: usize) {}

/// Whether field `i` of `o` was taken (`FieldTake`, under `verify`;
/// never known in a release build).
#[cfg(debug_assertions)]
pub(crate) fn was_taken(o: &Object, i: usize) -> bool {
    if !TAKE_RECORD.load(std::sync::atomic::Ordering::Relaxed) {
        return false;
    }
    let addr = o as *const Object as *const u8 as usize;
    taken_set(|t| t.contains(&(addr, i)))
}

#[cfg(not(debug_assertions))]
pub(crate) fn was_taken(_: &Object, _: usize) -> bool {
    false
}

/// The fields of the object at `addr` (fields at `base`) that `FieldTake`
/// took: forgotten, each asserted still nil (#704).
///
/// # Safety
/// `base` is the fields of a live object laid out by `layout`.
#[cfg(debug_assertions)]
#[cold]
#[inline(never)]
unsafe fn check_taken_on_free(layout: &FieldLayout, base: *mut u8, addr: usize) {
    let taken: Vec<usize> = taken_set(|t| {
        (0..layout.kinds.len())
            .filter(|i| t.remove(&(addr, *i)))
            .collect()
    });
    for i in taken {
        // SAFETY: a value field slot of a live object (`FieldTake` takes
        // only value fields).
        let nil = layout.kinds[i] == FieldKind::Value
            && unsafe { matches!(&*(base.add(layout.offset(i)) as *const Value), Value::Nil) };
        assert!(
            nil,
            "a field FieldTake took was written back before the object was freed (#704)"
        );
    }
}

impl<F: ?Sized + FieldTail> Drop for ObjectOf<F> {
    fn drop(&mut self) {
        let layout = *self.layout;
        // (A field `FieldTake` took is freed still taken: nothing wrote it
        // back, #704. Recorded only while the facts are checked, in a
        // build with `debug_assertions`: one relaxed load otherwise, and
        // nothing in a release build.)
        #[cfg(debug_assertions)]
        if TAKE_RECORD.load(std::sync::atomic::Ordering::Relaxed) {
            let base = &raw mut self.fields as *mut u8;
            let addr = self as *const Self as *const u8 as usize;
            // SAFETY: the object's fields, still alive.
            unsafe { check_taken_on_free(layout, base, addr) };
        }
        let base = &raw mut self.fields as *mut u8;
        // The last reference went: an object whose class defines
        // `deinitialize` lives on, rebuilt from its fields, until the
        // method has run on it.
        let flags = self.flags.load(std::sync::atomic::Ordering::Relaxed);
        if flags & DEINITIALIZED == 0 && crate::deinit::has(self.class) {
            // SAFETY: nothing else refers to the object now.
            let fields: Fields = (0..layout.kinds.len())
                .map(|i| unsafe { take_field_at(layout, base, i) })
                .collect();
            // No collection now: the value this is dropped from may still
            // be in a place a collection would look at.
            let o = crate::cycles::quietly(|| Object::new(self.class, fields));
            o.flags
                .fetch_or(DEINITIALIZED, std::sync::atomic::Ordering::Relaxed);
            crate::deinit::queue(o);
        }
        // SAFETY: as above; each value is dropped once, here.
        unsafe {
            for (i, k) in layout.kinds.iter().enumerate() {
                if *k == FieldKind::Value {
                    std::ptr::drop_in_place(base.add(layout.offset(i)) as *mut Value);
                }
            }
            if let Some(a) = layout.aside {
                let p = *(base.add(a as usize) as *const *mut Aside);
                if !p.is_null() {
                    drop(Box::from_raw(p));
                }
            }
        }
        // Last, as when it was a field.
        if let Some(e) = layout.exc {
            // SAFETY: the word `with_fields_from` made, now this thread's
            // alone; a non-null pointer is a box `init_exc` leaked.
            unsafe {
                let p = *(base.add(e as usize) as *const *mut ExcInfo);
                if !p.is_null() {
                    drop(Box::from_raw(p));
                }
            }
        }
        // Taken out under the lock, dropped after it (its cause may be an
        // exception freed in turn).
        if flags & HAS_EXC != 0 {
            let info = exc_table().remove(&exc_key(self as *const Self as *const u8));
            drop(info);
        }
    }
}

/// Field `i` of the object whose fields start at `base`, leaving nil
/// there.
///
/// # Safety
/// A short write of field `i` (see `ObjectOf::fields`).
unsafe fn take_field_at(layout: &FieldLayout, base: *mut u8, i: usize) -> Value {
    // SAFETY: as the caller promises.
    unsafe {
        let k = layout.kinds[i];
        let at = base.add(layout.offset(i));
        if k == FieldKind::Value {
            return std::mem::replace(&mut *(at as *mut Value), Value::Nil);
        }
        let v = read_word(layout, base, i, k);
        store_word(layout, base, i, k, Value::Nil);
        v
    }
}

/// Word field `i` (of kind `k`) as a value.
///
/// # Safety
/// A short read of field `i`.
#[inline(always)]
unsafe fn read_word(layout: &FieldLayout, base: *mut u8, i: usize, k: FieldKind) -> Value {
    // SAFETY: as the caller promises.
    unsafe {
        let at = base.add(layout.offset(i));
        match k {
            FieldKind::Int => match *(at as *const i64) {
                INT_MARK => aside_get(layout, base, i),
                x => Value::Int(x),
            },
            FieldKind::Float => match *(at as *const u64) {
                FLOAT_MARK => aside_get(layout, base, i),
                bits => Value::Float(f64::from_bits(bits)),
            },
            _ => match *(at as *const u64) {
                0 => Value::Bool(false),
                1 => Value::Bool(true),
                _ => aside_get(layout, base, i),
            },
        }
    }
}

impl std::fmt::Debug for Object {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Object")
            .field("class", &self.class)
            .field("fields", &self.fields())
            .finish()
    }
}

/// What an exception got from being raised: its identity, backtrace and
/// cause. Set into an exception only while nothing else refers to it, or
/// to give a copy's original the copy's identity (`natives::raised`).
#[derive(Debug)]
pub struct ExcInfo {
    /// Which exception this is: the same in a copy made to raise it with
    /// what it lacked (`natives::raised`) or to send it to a thread
    /// (`Task.blocking`), so that a copy counts as its original.
    pub id: u64,
    /// Set at most once: at the first raise (none in an original that
    /// was only copied to be raised).
    pub backtrace: std::sync::OnceLock<Rc<Vec<String>>>,
    /// Set at most once: when raised, or handed over by another task,
    /// while another is handled (Ruby's `$!`).
    pub cause: std::sync::OnceLock<Value>,
}

impl ExcInfo {
    /// The capture of an exception raised for the first time.
    pub fn new(backtrace: Option<Rc<Vec<String>>>, cause: Option<Value>) -> ExcInfo {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
        let id = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        ExcInfo::with_id(id, backtrace, cause)
    }

    /// The capture of a copy of exception `id`.
    pub fn with_id(id: u64, backtrace: Option<Rc<Vec<String>>>, cause: Option<Value>) -> ExcInfo {
        let cell = std::sync::OnceLock::new();
        if let Some(c) = cause {
            let _ = cell.set(c);
        }
        let bt = std::sync::OnceLock::new();
        if let Some(b) = backtrace {
            let _ = bt.set(b);
        }
        ExcInfo {
            id,
            backtrace: bt,
            cause: cell,
        }
    }
}

impl Object {
    pub fn new(class: ClassId, mut fields: Fields) -> Rc<Object> {
        let n = fields.len();
        // SAFETY: the values are moved into the object, and the vector
        // forgets them.
        unsafe {
            let o = Object::with_fields_from(class, fields.as_ptr(), n);
            fields.set_len(0);
            o
        }
    }

    /// An object whose `n` fields are moved in from `src`, built in its
    /// allocation (no temporary to copy).
    ///
    /// # Safety
    /// `src` points at `n` initialized values that the caller gives up
    /// (they are moved, not cloned, and must not be dropped by it).
    pub unsafe fn with_fields_from(class: ClassId, src: *const Value, n: usize) -> Rc<Object> {
        // SAFETY: as the caller promises.
        unsafe {
            Object::allocate(class, n, |layout_of, base| {
                for (i, k) in layout_of.kinds.iter().enumerate() {
                    let at = base.add(layout_of.offset(i));
                    let v = std::ptr::read(src.add(i));
                    match k {
                        FieldKind::Value => std::ptr::write(at as *mut Value, v),
                        _ => {
                            // Marked first: what the word cannot hold goes
                            // aside (the object is not yet shared).
                            std::ptr::write(at as *mut u64, mark(*k));
                            store_word(layout_of, base, i, *k, v);
                        }
                    }
                }
            })
        }
    }

    /// An object of `n` fields, all nil (before its `initialize` runs),
    /// built in its allocation: a word field holds its mark with nothing
    /// aside, which reads as nil (#1000).
    pub fn with_nil_fields(class: ClassId, n: usize) -> Rc<Object> {
        // SAFETY: every field slot is written.
        unsafe {
            Object::allocate(class, n, |layout_of, base| {
                for (i, k) in layout_of.kinds.iter().enumerate() {
                    let at = base.add(layout_of.offset(i));
                    match k {
                        FieldKind::Value => std::ptr::write(at as *mut Value, Value::Nil),
                        _ => std::ptr::write(at as *mut u64, mark(*k)),
                    }
                }
            })
        }
    }

    /// An object of class `class` and `n` fields, its header written
    /// and its fields by `fill` (given the layout and the fields' base).
    ///
    /// # Safety
    /// `fill` writes every field slot of the layout.
    #[inline]
    unsafe fn allocate(
        class: ClassId,
        n: usize,
        fill: impl FnOnce(&FieldLayout, *mut u8),
    ) -> Rc<Object> {
        type Header = crate::rc::Inner<ObjectOf<std::cell::UnsafeCell<[u64; 0]>>>;
        let layout_of = layout_for(class, n);
        let words = layout_of.words;
        let header = std::alloc::Layout::new::<Header>();
        // The fields follow the header (whose size is a multiple of a
        // word), as `Layout::for_value` finds them when the object is
        // freed.
        let layout = std::alloc::Layout::from_size_align(header.size() + words * 8, header.align())
            .expect("object too large");
        // SAFETY: the layout is not zero-sized; every field of the header
        // and every field slot is written before the reference is made.
        unsafe {
            let mem = std::alloc::alloc(layout);
            if mem.is_null() {
                std::alloc::handle_alloc_error(layout);
            }
            let p = std::ptr::slice_from_raw_parts_mut(mem as *mut u64, words)
                as *mut crate::rc::Inner<Object>;
            let o = &raw mut (*p).value;
            std::ptr::write(&raw mut (*o).layout, Ptr64(layout_of));
            std::ptr::write(&raw mut (*o).flags, std::sync::atomic::AtomicU32::new(0));
            std::ptr::write(&raw mut (*o).class, class);
            let base = mem.add(header.size());
            if let Some(a) = layout_of.aside {
                std::ptr::write(
                    base.add(a as usize) as *mut *mut Aside,
                    std::ptr::null_mut(),
                );
            }
            if let Some(e) = layout_of.exc {
                std::ptr::write(
                    base.add(e as usize) as *mut std::sync::atomic::AtomicPtr<ExcInfo>,
                    std::sync::atomic::AtomicPtr::new(std::ptr::null_mut()),
                );
            }
            fill(layout_of, base);
            let rc = crate::rc::Rc::from_fresh(p);
            debug_assert_eq!(std::alloc::Layout::for_value(&*p), layout);
            if layout_of.cyclic {
                crate::cycles::register(Rc::addr(&rc), crate::cycles::Kind::Object);
            }
            rc
        }
    }

    /// Whether freeing the object must run its `deinitialize` first.
    pub(crate) fn needs_deinitialize(&self) -> bool {
        self.flags.load(std::sync::atomic::Ordering::Relaxed) & DEINITIALIZED == 0
            && crate::deinit::has(self.class)
    }

    /// Record that the object is usable (see `USABLE`).
    pub(crate) fn set_usable(&self) {
        self.flags
            .fetch_or(USABLE, std::sync::atomic::Ordering::Relaxed);
    }

    /// Whether the object became usable in its `initialize`.
    pub(crate) fn is_usable(&self) -> bool {
        self.flags.load(std::sync::atomic::Ordering::Relaxed) & USABLE != 0
    }

    /// Record that the object's `deinitialize` has run or is queued.
    pub(crate) fn set_deinitialized(&self) {
        self.flags
            .fetch_or(DEINITIALIZED, std::sync::atomic::Ordering::Relaxed);
    }

    /// Set every value the object holds (in place or aside) to nil,
    /// dropping what they held (the cycle collector freeing garbage).
    ///
    /// # Safety
    /// The object is local, and nothing reads or writes it meanwhile.
    pub(crate) unsafe fn clear_values(&self) {
        // SAFETY: as the caller promises (the fields are an `UnsafeCell`,
        // and the aside list is reached through its raw pointer).
        // Dropping what a value held runs no user code (a `deinitialize`
        // is queued) and frees nothing this object holds the place of:
        // the caller holds the object.
        unsafe {
            let base = self.base();
            for (i, k) in self.layout.kinds.iter().enumerate() {
                if *k == FieldKind::Value {
                    let at = base.add(self.layout.offset(i)) as *mut Value;
                    drop(std::mem::replace(&mut *at, Value::Nil));
                }
            }
            if let Some(a) = self.layout.aside {
                let p = *(base.add(a as usize) as *const *mut Aside);
                if !p.is_null() {
                    for (_, v) in (*p).iter_mut() {
                        drop(std::mem::replace(v, Value::Nil));
                    }
                }
            }
        }
    }

    /// The start of the fields.
    #[inline(always)]
    fn base(&self) -> *mut u8 {
        self.fields.get() as *mut u64 as *mut u8
    }

    /// The backtrace captured when this (exception) object was raised.
    pub fn backtrace(&self) -> Option<Rc<Vec<String>>> {
        self.exc_info().and_then(|e| e.backtrace.get().cloned())
    }

    pub fn cause(&self) -> Option<Value> {
        self.exc_info().and_then(|e| e.cause.get().cloned())
    }

    /// Give a raised exception, which nothing else refers to, what it
    /// lacks of a backtrace and a cause (`natives::raised`).
    pub fn complete_exc(&self, backtrace: Option<Rc<Vec<String>>>, cause: Option<Value>) {
        let Some(info) = self.exc_info() else {
            return;
        };
        if let Some(b) = backtrace {
            let _ = info.backtrace.set(b);
        }
        if let Some(c) = cause {
            let _ = info.cause.set(c);
        }
    }

    /// The word an exception's capture is in, when its layout has one
    /// (a class the registry knew; the others use `EXC_INFO`).
    #[inline]
    fn exc_cell(&self) -> Option<&std::sync::atomic::AtomicPtr<ExcInfo>> {
        let e = self.layout.exc?;
        // SAFETY: the word `with_fields_from` made, only ever accessed
        // atomically once the object is built.
        Some(unsafe {
            &*(self.base().add(e as usize) as *const std::sync::atomic::AtomicPtr<ExcInfo>)
        })
    }

    /// What was captured when the exception was raised, if anything.
    pub fn exc_info(&self) -> Option<&ExcInfo> {
        if let Some(cell) = self.exc_cell() {
            // Acquire: what the pointer points at was written before it.
            let p = cell.load(std::sync::atomic::Ordering::Acquire);
            // SAFETY: set once, to a box freed only with the object, which
            // `&self` outlives.
            return (!p.is_null()).then(|| unsafe { &*p });
        }
        // Acquire: the entry was inserted before the flag was set.
        if self.flags.load(std::sync::atomic::Ordering::Acquire) & HAS_EXC == 0 {
            return None;
        }
        let info: *const ExcInfo = &*exc_table()
            .get(&exc_key(self as *const Self as *const u8))?
            .0;
        // SAFETY: the entry is never changed, and removed only when the
        // object is freed, which `&self` outlives.
        Some(unsafe { &*info })
    }

    /// Record what raising gave the exception, unless it has a record
    /// already. Only an exception nothing else refers to gets one with a
    /// backtrace or cause; a shared one only an empty one, its identity
    /// (`natives::raised`), of which, set by several threads at once, one
    /// wins.
    pub fn init_exc(&self, info: ExcInfo) {
        if self.exc_info().is_some() {
            return;
        }
        if let Some(cell) = self.exc_cell() {
            let p = Box::into_raw(Box::new(info));
            // Release: the box's contents before the pointer; the first
            // raise wins, and a later one's capture is dropped.
            if cell
                .compare_exchange(
                    std::ptr::null_mut(),
                    p,
                    std::sync::atomic::Ordering::Release,
                    std::sync::atomic::Ordering::Relaxed,
                )
                .is_err()
            {
                // SAFETY: the box was not published.
                drop(unsafe { Box::from_raw(p) });
            }
            return;
        }
        let mut table = exc_table();
        if self.flags.load(std::sync::atomic::Ordering::Relaxed) & HAS_EXC != 0 {
            // Another thread was first; what this one captured is dropped
            // after the lock.
            drop(table);
            drop(info);
            return;
        }
        let old = table.insert(
            exc_key(self as *const Self as *const u8),
            ExcEntry(Box::new(info)),
        );
        self.flags
            .fetch_or(HAS_EXC, std::sync::atomic::Ordering::Release);
        drop(table);
        // A freed object removes its entry, so its address, given to
        // another, has none.
        debug_assert!(old.is_none(), "a stale exception entry");
        drop(old);
    }

    pub fn field_count(&self) -> usize {
        self.layout.kinds.len()
    }

    /// Field `i`, if the object has it.
    #[inline]
    pub fn field(&self, i: usize) -> Option<Value> {
        let k = *self.layout.kinds.get(i)?;
        // SAFETY: a short read of field `i`, which the object has (see
        // `ObjectOf::fields`).
        unsafe {
            Some(match k {
                FieldKind::Value => {
                    (*(self.base().add(self.layout.offset(i)) as *const Value)).clone()
                }
                _ => read_word(*self.layout, self.base(), i, k),
            })
        }
    }

    /// Field `i` into `slot`, its old value dropped; false when the object
    /// has no such field. Built where it goes (see `vm::put`): a value
    /// returned and copied in is read back before its stores are done.
    ///
    /// # Safety
    /// `slot` holds a live value, is not inside this object, and dropping
    /// its old value cannot free this object.
    #[inline(always)]
    pub unsafe fn field_into(&self, i: usize, slot: *mut Value) -> bool {
        let Some(&k) = self.layout.kinds.get(i) else {
            return false;
        };
        // SAFETY: as the caller promises, and a short read of field `i`.
        unsafe {
            if (*slot).type_tag() as u64 >= NEEDS_DROP_FROM {
                std::ptr::drop_in_place(slot);
            }
            let at = self.base().add(self.layout.offset(i));
            match k {
                FieldKind::Value => Value::clone_into(slot, &*(at as *const Value)),
                FieldKind::Int => match *(at as *const i64) {
                    INT_MARK => slot.write(aside_get(*self.layout, self.base(), i)),
                    x => slot.write(Value::Int(x)),
                },
                FieldKind::Float => match *(at as *const u64) {
                    FLOAT_MARK => slot.write(aside_get(*self.layout, self.base(), i)),
                    bits => slot.write(Value::Float(f64::from_bits(bits))),
                },
                FieldKind::Bool => match *(at as *const u64) {
                    0 => slot.write(Value::Bool(false)),
                    1 => slot.write(Value::Bool(true)),
                    _ => slot.write(aside_get(*self.layout, self.base(), i)),
                },
            }
        }
        true
    }

    /// Field `i` as a value in place, when it is stored as one (to read
    /// without a count).
    #[inline]
    pub fn field_ref(&self, i: usize) -> Option<&Value> {
        if *self.layout.kinds.get(i)? != FieldKind::Value {
            return None;
        }
        // SAFETY: as for `field`; the reference lasts as the caller's
        // operation does (it runs no Quarz code).
        unsafe { Some(&*(self.base().add(self.layout.offset(i)) as *const Value)) }
    }

    /// A copy of the field values.
    pub fn fields(&self) -> Fields {
        (0..self.field_count())
            .map(|i| self.field(i).unwrap_or(Value::Nil))
            .collect()
    }

    /// Store `v` in field `i` (which the object has: it is built with all
    /// of its class's).
    #[inline(always)]
    pub fn set_field(&self, i: usize, v: Value) {
        let Some(&k) = self.layout.kinds.get(i) else {
            no_field(i, self.field_count())
        };
        // SAFETY: a short write of field `i` (see `ObjectOf::fields`); the
        // replaced value is dropped after it.
        unsafe {
            let base = self.base();
            if k == FieldKind::Value {
                let at = base.add(self.layout.offset(i)) as *mut Value;
                let old = std::mem::replace(&mut *at, v);
                drop(old);
            } else {
                store_word(*self.layout, base, i, k, v);
            }
        }
    }

    /// Field `i`, leaving nil there (`nil` when absent).
    pub fn take_field(&self, i: usize) -> Value {
        if i >= self.field_count() {
            return Value::Nil;
        }
        // SAFETY: a short write of field `i`.
        unsafe { take_field_at(*self.layout, self.base(), i) }
    }

    /// Field `i` in place, to change, when it is stored as a value.
    ///
    /// # Safety
    /// No other reference into the fields may be alive or taken while
    /// this one is (an operation that runs no Quarz code), and the object
    /// is not shared with another thread.
    #[allow(clippy::mut_from_ref)]
    pub unsafe fn field_value_mut(&self, i: usize) -> Option<&mut Value> {
        if *self.layout.kinds.get(i)? != FieldKind::Value {
            return None;
        }
        // SAFETY: as the caller promises.
        unsafe { Some(&mut *(self.base().add(self.layout.offset(i)) as *mut Value)) }
    }

    /// Replace every field (as many as the object has).
    pub fn set_fields(&self, fields: Fields) {
        assert_eq!(
            fields.len(),
            self.field_count(),
            "an object's fields replaced"
        );
        for (i, v) in fields.into_iter().enumerate() {
            self.set_field(i, v);
        }
    }

    /// Whether two objects of one class have equal fields.
    pub fn fields_eq(&self, other: &Object) -> bool {
        self.field_count() == other.field_count()
            && (0..self.field_count()).all(|i| match (self.field_ref(i), other.field_ref(i)) {
                (Some(a), Some(b)) => a == b,
                _ => self.field(i) == other.field(i),
            })
    }

    /// Hash the fields (as `fields_eq` compares them).
    pub fn hash_fields<H: Hasher>(&self, state: &mut H) {
        for i in 0..self.field_count() {
            match self.field_ref(i) {
                Some(v) => v.hash(state),
                None => self.field(i).unwrap_or(Value::Nil).hash(state),
            }
        }
    }

    /// Each value the object holds in place or aside (what it refers to).
    ///
    /// # Safety
    /// The pointers are valid while the object is and is not changed.
    pub unsafe fn value_ptrs(&self, mut f: impl FnMut(*const Value)) {
        // SAFETY: as the caller promises.
        unsafe {
            let base = self.base();
            for (i, k) in self.layout.kinds.iter().enumerate() {
                if *k == FieldKind::Value {
                    f(base.add(self.layout.offset(i)) as *const Value);
                }
            }
            if let Some(a) = self.layout.aside {
                let p = *(base.add(a as usize) as *const *mut Aside);
                if !p.is_null() {
                    for (_, v) in (*p).iter() {
                        f(v as *const Value);
                    }
                }
            }
        }
    }
}

/// Write `v` into word field `i` (of kind `k`) of the object whose
/// fields start at `base`: the word, or its mark with `v` aside.
///
/// # Safety
/// A short write of field `i` (see `ObjectOf::fields`), whose word and
/// aside pointer are initialized.
#[inline(always)]
unsafe fn store_word(layout: &FieldLayout, base: *mut u8, i: usize, k: FieldKind, v: Value) {
    // SAFETY: as the caller promises.
    unsafe {
        let at = base.add(layout.offset(i)) as *mut u64;
        let word = match (k, &v) {
            (FieldKind::Int, Value::Int(x)) if *x != INT_MARK => Some(*x as u64),
            (FieldKind::Float, Value::Float(x)) if x.to_bits() != FLOAT_MARK => Some(x.to_bits()),
            (FieldKind::Bool, Value::Bool(b)) => Some(u64::from(*b)),
            _ => None,
        };
        match word {
            Some(w) => {
                *at = w;
                // (Most objects keep nothing aside.)
                if let Some(a) = layout.aside {
                    if !(*(base.add(a as usize) as *const *mut Aside)).is_null() {
                        aside_set(layout, base, i, Value::Nil);
                    }
                }
            }
            None => {
                *at = mark(k);
                aside_set(layout, base, i, v);
            }
        }
    }
}

/// What field `i` keeps aside (nil when nothing).
#[cold]
#[inline(never)]
fn aside_get(layout: &FieldLayout, base: *mut u8, i: usize) -> Value {
    let Some(a) = layout.aside else {
        return Value::Nil;
    };
    // SAFETY: a short read of the aside pointer and its list.
    unsafe {
        let p = *(base.add(a as usize) as *const *mut Aside);
        if p.is_null() {
            return Value::Nil;
        }
        (*p).iter()
            .find(|(j, _)| *j as usize == i)
            .map(|(_, v)| v.clone())
            .unwrap_or(Value::Nil)
    }
}

/// Keep `v` aside for field `i` (nil: nothing).
///
/// # Safety
/// A short write (see `ObjectOf::fields`) of an initialized aside
/// pointer.
#[cold]
#[inline(never)]
unsafe fn aside_set(layout: &FieldLayout, base: *mut u8, i: usize, v: Value) {
    let Some(a) = layout.aside else {
        return;
    };
    // SAFETY: as the caller promises.
    unsafe {
        let slot = base.add(a as usize) as *mut *mut Aside;
        if (*slot).is_null() {
            if matches!(v, Value::Nil) {
                return;
            }
            *slot = Box::into_raw(Box::default());
        }
        let list = &mut **slot;
        let at = list.iter().position(|(j, _)| *j as usize == i);
        let old = match (at, matches!(v, Value::Nil)) {
            (Some(at), true) => Some(list.swap_remove(at).1),
            (Some(at), false) => Some(std::mem::replace(&mut list[at].1, v)),
            (None, true) => None,
            (None, false) => {
                list.push((i as u32, v));
                None
            }
        };
        drop(old);
    }
}

/// The mark of a word field of kind `k`.
fn mark(k: FieldKind) -> u64 {
    match k {
        FieldKind::Int => INT_MARK as u64,
        FieldKind::Float => FLOAT_MARK,
        _ => BOOL_MARK,
    }
}

#[cold]
fn no_field(i: usize, n: usize) -> ! {
    panic!("field {i} of an object with {n}")
}

/// A block implemented in Rust (used by natives that iterate). It stays
/// `std::rc::Rc`: a trait object needs std's unsized coercion, and such
/// a block never leaves the task that made it (no procedure type is
/// Shareable).
pub type NativeBlock =
    std::rc::Rc<dyn Fn(&crate::interp::Interp, crate::interp::ArgVec) -> crate::interp::EvalResult>;

/// The body a closure runs: a QIR function, a method reference
/// (`&:name`), or a native function.
#[derive(Clone)]
pub enum ClosureBody {
    Func(FuncId),
    /// `&:name`: call `name` on the first argument. The cache holds the
    /// method found for the last (class, argument count); the method is
    /// the checker's resolution for the parameter's static type (an
    /// extension method is only reachable through it). With `true`, the
    /// call's value is discarded: the procedure gives nil (`&:name` for a
    /// `Void` block).
    /// With a table (the checks of a block found different methods by the
    /// argument's type), the method of the first type the argument is.
    MethodName(
        Rc<str>,
        Option<MethodId>,
        bool,
        Option<Rc<Vec<(quarz_ir::RtType, MethodId)>>>,
    ),
    /// `obj.:name`: call `name` on a captured receiver.
    BoundMethod {
        recv: Value,
        name: Rc<str>,
        /// A method handle's (docs/14 §5): called as a call of it
        /// dispatches, not by name.
        method: Option<MethodId>,
        /// `.:name` that names a function (#1980): `method` is called
        /// itself, not looked up on `recv` (which is `nil`).
        function: bool,
    },
    Native(NativeBlock),
}

impl std::fmt::Debug for ClosureBody {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ClosureBody::Func(id) => write!(f, "Func({id})"),
            ClosureBody::MethodName(n, ..) => write!(f, "MethodName({n})"),
            ClosureBody::BoundMethod { name, .. } => write!(f, "BoundMethod({name})"),
            ClosureBody::Native(_) => write!(f, "Native"),
        }
    }
}

// The `shareable` flag sits in the padding: a closure keeps its size
// (#706).
#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<Closure>() == 120);

/// A block, lambda or procedure value.
#[derive(Debug)]
pub struct Closure {
    pub body: ClosureBody,
    pub frame: Option<Rc<Frame>>,
    pub self_val: Value,
    /// How many parameters a single tuple argument is spread over.
    pub destructure: Option<usize>,
    pub is_lambda: bool,
    /// Identifies the block for `break`.
    pub tag: u64,
    /// The method the block was written in (for `yield` and `return`).
    pub method_block: Option<Value>,
    pub method_tag: u64,
    /// Source file index (for `__FILE__`).
    pub file: u32,
    /// Made where a `shareable` procedure is expected (`spawn`'s copy,
    /// `__copy_captures`): `Object#shareable?` then answers by what it
    /// holds (`transfer::Rule::Shareable`), any other procedure being
    /// false (#706).
    pub shareable: bool,
}

#[derive(Debug)]
pub struct RangeVal {
    pub lo: Value,
    pub hi: Value,
    pub exclusive: bool,
}

#[derive(Debug)]
pub struct RegexpVal {
    /// The searches of a String, `^`/`$` at each line as in Ruby.
    pub regex: RegexEngine,
    pub source: String,
    pub flags: String,
    /// The searches of Bytes, byte by byte: built when first used.
    pub bytes: std::sync::OnceLock<Result<RegexEngine, String>>,
}

impl RegexpVal {
    pub fn new(source: &str, flags: &str) -> Result<RegexpVal, String> {
        Ok(RegexpVal {
            regex: RegexEngine::new(source, flags, true)?,
            source: source.to_string(),
            flags: flags.to_string(),
            bytes: Default::default(),
        })
    }

    /// The searches of Bytes (an error if the pattern needs Unicode).
    pub fn for_bytes(&self) -> Result<&RegexEngine, &str> {
        self.bytes
            .get_or_init(|| {
                RegexEngine::new(&self.source, &self.flags, false)
                    .map_err(|e| format!("invalid regexp for Bytes /{}/: {e}", self.source))
            })
            .as_ref()
            .map_err(|e| e.as_str())
    }
}

/// The byte ranges of a match and of its groups (`None`: a group that
/// took no part).
pub type Groups = Vec<Option<(usize, usize)>>;

/// A Ruby pattern's searches, on the bytes of a String (`unicode`: UTF-8,
/// matches at character boundaries) or of Bytes (byte by byte: `.` is
/// any byte, `\xFF` the byte 0xFF, classes ASCII). Ruby's empty-match
/// and anchor rules are kept here for both.
#[derive(Debug)]
pub struct RegexEngine {
    /// Built with `^`/`$` matching at each line.
    multi: regex::bytes::Regex,
    unicode: bool,
    source: String,
    flags: String,
    /// The same pattern with `^` at the text's start only (`$` at its
    /// end is the same): built when a match at the end needs checking.
    single_line: std::sync::OnceLock<Option<regex::bytes::Regex>>,
    /// The same pattern for anchored searches: built at the first
    /// `rindex` or `rpartition`.
    anchored: std::sync::OnceLock<Option<regex_automata::meta::Regex>>,
}

/// A Ruby pattern and flags as the regex crate's: `\h` is a hex digit
/// (`\A`/`\z` are the same), `i`/`x` are the same, and Ruby's `m`, in the
/// flags or inline (`(?m)`, `(?m:...)`), makes `.` match a newline (the
/// regex crate's `s`). `^` and `$` match at each line (`multi_line`) as
/// in Ruby.
fn build_regex(
    source: &str,
    flags: &str,
    unicode: bool,
    multi_line: bool,
) -> Result<regex::bytes::Regex, String> {
    regex::bytes::RegexBuilder::new(&translate_regex(source, flags, unicode)?)
        .unicode(unicode)
        .multi_line(multi_line)
        .case_insensitive(flags.contains('i'))
        .dot_matches_new_line(flags.contains('m'))
        .ignore_whitespace(flags.contains('x'))
        .build()
        .map_err(|e| e.to_string())
}

/// The same pattern for searches anchored at a position (`rindex`).
fn build_anchored(source: &str, flags: &str, unicode: bool) -> Option<regex_automata::meta::Regex> {
    regex_automata::meta::Builder::new()
        .configure(regex_automata::meta::Config::new().utf8_empty(unicode))
        .syntax(
            regex_automata::util::syntax::Config::new()
                .unicode(unicode)
                .utf8(unicode)
                .multi_line(true)
                .case_insensitive(flags.contains('i'))
                .dot_matches_new_line(flags.contains('m'))
                .ignore_whitespace(flags.contains('x')),
        )
        .build(&translate_regex(source, flags, unicode).ok()?)
        .ok()
}

/// A Ruby pattern in the regex crate's syntax: `\h` is a hex digit, an
/// inline `m` (`(?m)`, `(?m:...)`) is `s`, and with a named group the
/// plain groups do not capture (`(...)` is `(?:...)`), as in Ruby. A
/// comment of extended mode (`x`) is copied as it is.
fn translate_regex(source: &str, flags: &str, unicode: bool) -> Result<String, String> {
    let (pattern, named) = translate_pass(source, flags, unicode, false)?;
    if named {
        Ok(translate_pass(source, flags, unicode, true)?.0)
    } else {
        Ok(pattern)
    }
}

/// One pass of `translate_regex`, plain groups not capturing when
/// `named`: the pattern, and whether it has a named group.
fn translate_pass(
    source: &str,
    flags: &str,
    unicode: bool,
    named: bool,
) -> Result<(String, bool), String> {
    // A character written out: by code point, or byte by byte for Bytes
    // (where `\x{e9}` would be the character, not the byte), grouped so a
    // quantifier takes them all; in a class, its bytes would be separate
    // members, so there it is an error (as Ruby's `/[é]/n` is).
    let literal = |pattern: &mut String, c: char, class: usize| -> Result<(), String> {
        if unicode || c.is_ascii() {
            pattern.push_str(&format!("\\x{{{:x}}}", c as u32));
        } else if class > 0 {
            return Err(format!(
                "`{c}` in a character class cannot match Bytes, which are searched byte by byte"
            ));
        } else {
            pattern.push_str("(?:");
            for b in c.to_string().bytes() {
                pattern.push_str(&format!("\\x{b:02X}"));
            }
            pattern.push(')');
        }
        Ok(())
    };
    let mut has_named = false;
    // Extended mode (`x`), as the regex crate scopes it: set by the flags
    // or `(?x)`, for a group by `(?x:`, cleared by `-x`; restored at the
    // end of each group.
    let mut extended = flags.contains('x');
    let mut groups: Vec<bool> = Vec::new();
    let mut pattern = String::with_capacity(source.len());
    let mut chars = source.chars().peekable();
    let mut class = 0usize;
    while let Some(c) = chars.next() {
        match c {
            '\\' => match chars.next() {
                Some('h') if class == 0 => pattern.push_str("[0-9a-fA-F]"),
                Some('h') => pattern.push_str("0-9a-fA-F"),
                Some('H') => pattern.push_str("[^0-9a-fA-F]"),
                // Ruby takes an escaped character beyond ASCII as itself;
                // the regex crate rejects the escape.
                Some(d) if !d.is_ascii() => literal(&mut pattern, d, class)?,
                Some(d) => {
                    pattern.push('\\');
                    pattern.push(d);
                }
                None => pattern.push('\\'),
            },
            // In extended mode the regex crate skips any whitespace, and
            // `#` comments in a class too; Ruby only skips space, tab, CR,
            // LF and FF outside a class.
            '#' if extended && class > 0 => pattern.push_str("\\#"),
            c if extended
                && c.is_whitespace()
                && (class > 0 || !matches!(c, ' ' | '\t' | '\n' | '\r' | '\x0c')) =>
            {
                literal(&mut pattern, c, class)?;
            }
            '#' if extended && class == 0 => {
                pattern.push(c);
                for d in chars.by_ref() {
                    pattern.push(d);
                    if d == '\n' {
                        break;
                    }
                }
            }
            // A POSIX class is Unicode in Ruby, ASCII in the regex crate.
            '[' if unicode && class > 0 && chars.peek() == Some(&':') => {
                let rest: String = chars.clone().collect();
                let posix = rest[1..].find(":]").map(|end| end + 1).and_then(|end| {
                    let name = &rest[1..end];
                    let (negated, name) = match name.strip_prefix('^') {
                        Some(n) => (true, n),
                        None => (false, name),
                    };
                    let class = match name {
                        "alpha" => r"\p{Alphabetic}",
                        "digit" => r"\p{Nd}",
                        "alnum" => r"\p{Alphabetic}\p{Nd}",
                        "upper" => r"\p{Uppercase}",
                        "lower" => r"\p{Lowercase}",
                        "space" => r"\s",
                        "word" => r"\w",
                        // Ruby's: Unicode punctuation and the ASCII symbols.
                        "punct" => r"\p{P}\$+<=>\^`|~",
                        _ => return None,
                    };
                    Some((end + 2, negated, class))
                });
                match posix {
                    Some((len, false, class)) => {
                        pattern.push_str(class);
                        for _ in 0..rest[..len].chars().count() {
                            chars.next();
                        }
                    }
                    Some((len, true, class)) => {
                        // `[[:^alpha:]]`: the negation as a nested class.
                        pattern.push_str("[^");
                        pattern.push_str(class);
                        pattern.push(']');
                        for _ in 0..rest[..len].chars().count() {
                            chars.next();
                        }
                    }
                    None => {
                        class += 1;
                        pattern.push(c);
                    }
                }
            }
            '[' => {
                class += 1;
                pattern.push(c);
            }
            ']' if class > 0 => {
                class -= 1;
                pattern.push(c);
            }
            ')' if class == 0 => {
                extended = groups.pop().unwrap_or(extended);
                pattern.push(c);
            }
            '(' if class == 0 && chars.peek() == Some(&'?') => {
                pattern.push_str("(?");
                chars.next();
                let mut ahead = chars.clone();
                if (ahead.next() == Some('<') && !matches!(ahead.next(), Some('=' | '!')))
                    || chars.peek() == Some(&'P')
                {
                    has_named = true;
                    // The name as it is (it may be beyond ASCII).
                    for d in chars.by_ref() {
                        pattern.push(d);
                        if d == '>' {
                            break;
                        }
                    }
                    groups.push(extended);
                    continue;
                }
                // Inline flags: Ruby's `m` is the regex crate's `s`.
                let mut inline = String::new();
                while let Some(f) = chars.next_if(|f| f.is_ascii_alphabetic() || *f == '-') {
                    inline.push(f);
                }
                let flagged = matches!(chars.peek(), Some(':' | ')'));
                if flagged {
                    // Ruby has no `u`: the regex crate's would let a String's
                    // match end inside a character.
                    inline = inline.replace('m', "s").replace('u', "");
                }
                pattern.push_str(&inline);
                // `(?flags)` sets them for the rest of the enclosing group;
                // any other `(?` opens a group.
                if chars.peek() == Some(&')') && flagged {
                    pattern.push(')');
                    chars.next();
                } else {
                    groups.push(extended);
                }
                if flagged {
                    let (on, off) = inline.split_once('-').unwrap_or((&inline, ""));
                    extended = (extended || on.contains('x')) && !off.contains('x');
                }
            }
            '(' if class == 0 => {
                groups.push(extended);
                pattern.push_str(if named { "(?:" } else { "(" });
            }
            c if !unicode && !c.is_ascii() => literal(&mut pattern, c, class)?,
            _ => pattern.push(c),
        }
    }
    Ok((pattern, has_named))
}

impl RegexEngine {
    pub fn new(source: &str, flags: &str, unicode: bool) -> Result<RegexEngine, String> {
        Ok(RegexEngine {
            multi: build_regex(source, flags, unicode, true)?,
            unicode,
            source: source.to_string(),
            flags: flags.to_string(),
            single_line: Default::default(),
            anchored: Default::default(),
        })
    }

    /// The names of the groups, by number.
    pub fn capture_names(&self) -> regex::bytes::CaptureNames<'_> {
        self.multi.capture_names()
    }

    /// The number of groups, the match itself included.
    pub fn captures_len(&self) -> usize {
        self.multi.captures_len()
    }

    pub fn capture_locations(&self) -> regex::bytes::CaptureLocations {
        self.multi.capture_locations()
    }

    /// Where the search goes on after an empty match at `pos`: the next
    /// character (or byte), `None` at the end.
    pub fn after_empty(&self, text: &[u8], pos: usize) -> Option<usize> {
        if pos >= text.len() {
            return None;
        }
        let mut next = pos + 1;
        while self.unicode && next < text.len() && text[next] & 0xC0 == 0x80 {
            next += 1;
        }
        Some(next)
    }

    /// Whether a match from `st` to `en` stands: the regex crate's `^`
    /// matches after a newline that ends the text, Ruby's does not, so an
    /// empty match there stands only if the pattern matches there with
    /// `^` at the text's start only. (A match that is not empty and ends
    /// with such a `^`, as `/\n^/` on "a\n", stands: telling would need a
    /// lookahead the regex crate lacks.)
    fn stands(&self, text: &[u8], st: usize, en: usize) -> bool {
        if st != text.len() || en != st || !text.ends_with(b"\n") {
            return true;
        }
        self.single_line().is_none_or(|r| r.is_match_at(text, st))
    }

    fn single_line(&self) -> Option<&regex::bytes::Regex> {
        self.single_line
            .get_or_init(|| build_regex(&self.source, &self.flags, self.unicode, false).ok())
            .as_ref()
    }

    pub fn find_at(&self, text: &[u8], pos: usize) -> Option<(usize, usize)> {
        let m = self.multi.find_at(text, pos)?;
        self.stands(text, m.start(), m.end())
            .then_some((m.start(), m.end()))
    }

    pub fn find(&self, text: &[u8]) -> Option<(usize, usize)> {
        self.find_at(text, 0)
    }

    pub fn is_match(&self, text: &[u8]) -> bool {
        if text.ends_with(b"\n") {
            self.find(text).is_some()
        } else {
            self.multi.is_match(text)
        }
    }

    /// The match found from `pos` with its groups. An empty match at the
    /// end that stands takes its groups from the single-line pattern (the
    /// other may have matched there through `^`).
    pub fn captures_at(&self, text: &[u8], pos: usize) -> Option<Groups> {
        let c = self.multi.captures_at(text, pos)?;
        let m = c.get(0)?;
        if !self.stands(text, m.start(), m.end()) {
            return None;
        }
        let groups = |c: &regex::bytes::Captures| -> Groups {
            c.iter().map(|m| m.map(|m| (m.start(), m.end()))).collect()
        };
        if m.start() == text.len() && text.ends_with(b"\n") {
            if let Some(single) = self.single_line() {
                return single.captures_at(text, m.start()).map(|c| groups(&c));
            }
        }
        Some(groups(&c))
    }

    /// Into `locs`, the match found from `pos` with its groups (for many
    /// searches with one `locs`). An empty match at the end after a
    /// newline gives `None` too: take it from `captures_at`.
    pub fn captures_read_at(
        &self,
        locs: &mut regex::bytes::CaptureLocations,
        text: &[u8],
        pos: usize,
    ) -> Option<(usize, usize)> {
        let m = self.multi.captures_read_at(locs, text, pos)?;
        (m.start() < text.len() || !text.ends_with(b"\n")).then_some((m.start(), m.end()))
    }

    pub fn captures(&self, text: &[u8]) -> Option<Groups> {
        self.captures_at(text, 0)
    }

    /// The match starting nearest before `limit` (a byte offset): Ruby's
    /// `rindex` and `rpartition`, which try each position from `limit`
    /// back, anchored there.
    pub fn last_match_before(&self, text: &[u8], limit: usize) -> Option<(usize, usize)> {
        let anchored = self
            .anchored
            .get_or_init(|| build_anchored(&self.source, &self.flags, self.unicode))
            .as_ref()?;
        // The last start of the non-overlapping matches from the left: the
        // answer is there or right of it (a match overlapping it).
        let mut floor = None;
        let mut pos = 0;
        while let Some((st, en)) = self.find_at(text, pos) {
            if st > limit {
                break;
            }
            floor = Some((st, en));
            pos = if en > st {
                en
            } else {
                match self.after_empty(text, en) {
                    Some(next) => next,
                    None => break,
                }
            };
        }
        let floor = floor?;
        let boundary = |p: usize| !self.unicode || p >= text.len() || text[p] & 0xC0 != 0x80;
        let mut p = limit.min(text.len());
        while !boundary(p) {
            p -= 1;
        }
        while p > floor.0 {
            let input = regex_automata::Input::new(text)
                .range(p..)
                .anchored(regex_automata::Anchored::Yes);
            if let Some(m) = anchored.search(&input) {
                if self.stands(text, m.start(), m.end()) {
                    return Some((m.start(), m.end()));
                }
            }
            p -= 1;
            while !boundary(p) {
                p -= 1;
            }
        }
        Some(floor)
    }
}

#[derive(Debug)]
pub struct MatchDataVal {
    /// The text matched in: a String's (`data` is `None`) or, for a
    /// `Bytes::MatchData`, empty.
    pub text: Rc<str>,
    /// The Bytes matched in, for a `Bytes::MatchData`.
    pub data: Option<Rc<[u8]>>,
    /// Byte ranges of the whole match and the groups.
    pub groups: Vec<Option<(usize, usize)>>,
    pub names: Vec<(String, usize)>,
}

impl MatchDataVal {
    /// The text from byte `st` to `en`: a String, or Bytes.
    pub fn piece(&self, st: usize, en: usize) -> Value {
        match &self.data {
            Some(data) => Value::bytes_of(&data[st..en]),
            None => Value::str(&self.text[st..en]),
        }
    }

    /// Group `k`'s text (`nil` when it took no part or is past the groups).
    pub fn group(&self, k: usize) -> Value {
        match self.groups.get(k).copied().flatten() {
            Some((st, en)) => self.piece(st, en),
            None => Value::Nil,
        }
    }

    /// The length of the text matched in.
    pub fn len(&self) -> usize {
        match &self.data {
            Some(data) => data.len(),
            None => self.text.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// A position as the text counts it: characters, or bytes.
    pub fn offset(&self, byte: usize) -> i64 {
        match &self.data {
            Some(_) => byte as i64,
            None => self.text[..byte].chars().count() as i64,
        }
    }
}

/// A lazily evaluated enumerator: re-invokes `method` on `recv` with a
/// block.
#[derive(Debug)]
pub struct EnumeratorVal {
    pub recv: Value,
    /// The method its iteration calls, by id (#1333): the standard
    /// library's source of its maker (`quarz_ir::STD_METHOD_IDS`),
    /// dispatched for `recv` as a typed call is.
    pub source: MethodId,
    /// That method's name: for messages, `inspect` and the choice of a
    /// stepper (a function of `source`, which only the table gives).
    pub method: Rc<str>,
    pub args: Vec<Value>,
    /// The element `peek` took, which `next` returns. (Not Shareable: an
    /// enumerator stays in its task.)
    peeked: RefCell<Option<Value>>,
    /// Where `next` is in the source, set at the first.
    stepper: RefCell<Option<Stepper>>,
}

/// Where `Enumerator#next` is in a source it can step (one of the
/// built-in collections, ranges and counting methods, or an enumerator
/// over one): its state only, the source being the enumerator's.
#[derive(Debug)]
pub enum Stepper {
    /// The next index of an array, a hash or a set (or a builder).
    Index(usize),
    /// Integers from `next` by `step`, up to (or down to) `last`.
    Ints {
        next: i64,
        step: i64,
        last: Option<i64>,
    },
    /// The byte offset of a string's next character.
    Chars(usize),
    /// `each_with_index`: the source's elements, with the next index.
    Pairs(Box<Stepper>, i64),
    /// `each_slice(n)`.
    Slices(Box<Stepper>, usize),
    /// `each_cons(n)`: the window so far.
    Windows(Box<Stepper>, usize, std::collections::VecDeque<Value>),
    /// An enumerator over an enumerator: that one's source, stepped apart
    /// from its own `next`.
    Inner(Box<Stepper>),
    /// A subclass of `Enumerator`: its own `next`.
    ByNext,
    /// A `String` range's strings (`natives::text::StringSteps`, which
    /// holds no value).
    Strings(Box<dyn std::any::Any>),
    /// A `Date` range's dates (#884): the next one, if any, and the end,
    /// stepped as `Range#each` steps them
    /// (`natives::collections::date_next`).
    Dates {
        next: Option<Value>,
        last: Value,
        exclusive: bool,
    },
    /// Past the end.
    Done,
    /// Out of the enumerator, being stepped: a step may run a subclass's
    /// `next`, which may look into the enumerator (share it, or come back
    /// to it).
    Running,
}

impl Stepper {
    /// The values it holds (an `each_cons` window).
    fn each_held(&self, f: &mut impl FnMut(&Value)) {
        match self {
            Stepper::Windows(base, _, window) => {
                window.iter().for_each(&mut *f);
                base.each_held(f);
            }
            Stepper::Dates { next, last, .. } => {
                next.iter().for_each(&mut *f);
                f(last);
            }
            Stepper::Pairs(base, _) | Stepper::Slices(base, _) | Stepper::Inner(base) => {
                base.each_held(f)
            }
            Stepper::Index(_)
            | Stepper::Ints { .. }
            | Stepper::Chars(_)
            | Stepper::ByNext
            | Stepper::Strings(_)
            | Stepper::Done
            | Stepper::Running => {}
        }
    }
}

impl EnumeratorVal {
    pub fn new(recv: Value, source: MethodId, method: Rc<str>, args: Vec<Value>) -> EnumeratorVal {
        EnumeratorVal {
            recv,
            source,
            method,
            args,
            peeked: RefCell::new(None),
            stepper: RefCell::new(None),
        }
    }

    /// The element `peek` took, taken.
    pub fn take_peeked(&self) -> Option<Value> {
        self.peeked.borrow_mut().take()
    }

    /// Keep an element for the next `next`.
    pub fn set_peeked(&self, v: Value) {
        *self.peeked.borrow_mut() = Some(v);
    }

    /// The stepper taken out to step (`None` before the first `next`),
    /// `Running` left in its place; `Err` while a step is in progress.
    pub(crate) fn begin_step(&self) -> Result<Option<Stepper>, ()> {
        let mut cell = self.stepper.borrow_mut();
        if matches!(*cell, Some(Stepper::Running)) {
            return Err(());
        }
        Ok(cell.replace(Stepper::Running))
    }

    /// Put the stepper back after a step (`None`: not started).
    pub(crate) fn end_step(&self, st: Option<Stepper>) {
        let old = std::mem::replace(&mut *self.stepper.borrow_mut(), st);
        drop(old);
    }

    /// Back to the start: the next `next` begins again. `false`, doing
    /// nothing, while a step is in progress.
    pub fn rewind(&self) -> bool {
        let Ok(mut stepper) = self.stepper.try_borrow_mut() else {
            return false;
        };
        if matches!(*stepper, Some(Stepper::Running)) {
            return false;
        }
        let taken = (self.peeked.borrow_mut().take(), stepper.take());
        drop(stepper);
        drop(taken);
        true
    }

    /// Call `f` on the values it holds (for `Value::share`).
    fn each_buffered(&self, mut f: impl FnMut(&Value)) {
        self.peeked.borrow().iter().for_each(&mut f);
        if let Some(s) = &*self.stepper.borrow() {
            s.each_held(&mut f);
        }
    }

    /// Call `f` on the values it holds, unless they are borrowed (`false`
    /// then): the cycle collector's look into it.
    pub(crate) fn try_each_buffered(&self, mut f: impl FnMut(&Value)) -> bool {
        let (Ok(peeked), Ok(stepper)) = (self.peeked.try_borrow(), self.stepper.try_borrow())
        else {
            return false;
        };
        peeked.iter().for_each(&mut f);
        if let Some(s) = &*stepper {
            s.each_held(&mut f);
        }
        true
    }

    /// Drop the values it holds (the cycle collector freeing garbage).
    pub(crate) fn clear_buffer(&self) {
        if let (Ok(mut p), Ok(mut s)) =
            (self.peeked.try_borrow_mut(), self.stepper.try_borrow_mut())
        {
            let taken = (p.take(), s.take());
            drop(p);
            drop(s);
            drop(taken);
        }
    }
}

#[derive(Debug)]
pub enum IoKind {
    Stdin,
    Stdout,
    Stderr,
    /// An open file (`File.open`).
    File(IoCell<FileHandle>),
    /// A connected stream socket (TCP or Unix), non-blocking, driven by
    /// the scheduler's reactor.
    Socket(IoCell<SocketState>),
    /// A listening socket (`TCPServer`, `UNIXServer`).
    Listener(IoCell<ListenerState>),
    Udp(IoCell<UdpState>),
    /// A TLS connection over a stream socket it took over
    /// (`TLSSocket`, `std/tls.qz`).
    Tls(IoCell<crate::natives::tls_io::TlsState>),
    /// A child process (`Process.spawn`, `Process::Child`).
    Child(IoCell<crate::natives::process::ChildState>),
}

#[derive(Debug)]
pub enum Stream {
    Tcp(std::net::TcpStream),
    Unix(UnixStream),
    /// One end of a pipe to a child process (`Process.spawn` with
    /// `:pipe`), non-blocking: an `IO`, read and written as a socket.
    Pipe(std::fs::File),
}

impl Stream {
    pub fn fd(&self) -> std::os::fd::RawFd {
        use std::os::fd::AsRawFd;
        match self {
            Stream::Tcp(s) => s.as_raw_fd(),
            Stream::Unix(s) => s.as_raw_fd(),
            Stream::Pipe(s) => s.as_raw_fd(),
        }
    }
}

impl std::io::Read for Stream {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        match self {
            Stream::Tcp(s) => s.read(buf),
            Stream::Unix(s) => s.read(buf),
            Stream::Pipe(s) => s.read(buf),
        }
    }
}

impl std::io::Write for Stream {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        match self {
            Stream::Tcp(s) => s.write(buf),
            Stream::Unix(s) => s.write(buf),
            Stream::Pipe(s) => s.write(buf),
        }
    }

    fn flush(&mut self) -> std::io::Result<()> {
        match self {
            Stream::Tcp(s) => s.flush(),
            Stream::Unix(s) => s.flush(),
            Stream::Pipe(s) => s.flush(),
        }
    }
}

/// The state of an IO handle, which tasks on any worker may use: behind a
/// lock that, like the `RefCell` it replaces, is only held for an
/// operation that does not wait (a task releases it before it parks).
/// Taking it twice on one thread is a bug, and panics rather than
/// deadlocking.
pub struct IoCell<T> {
    lock: std::sync::Mutex<T>,
    /// The thread holding it (see `thread_mark`), 0 when none.
    holder: std::sync::atomic::AtomicUsize,
}

pub struct IoGuard<'a, T> {
    guard: std::sync::MutexGuard<'a, T>,
    holder: &'a std::sync::atomic::AtomicUsize,
}

/// A number that tells the current thread from the others.
fn thread_mark() -> usize {
    thread_local! { static MARK: u8 = const { 0 }; }
    MARK.with(|m| m as *const u8 as usize)
}

impl<T> IoCell<T> {
    pub fn new(value: T) -> IoCell<T> {
        IoCell {
            lock: std::sync::Mutex::new(value),
            holder: std::sync::atomic::AtomicUsize::new(0),
        }
    }

    pub fn borrow(&self) -> IoGuard<'_, T> {
        use std::sync::atomic::Ordering;
        let me = thread_mark();
        assert!(
            self.holder.load(Ordering::Relaxed) != me,
            "an IO handle's state taken twice"
        );
        let guard = crate::sched::lock(&self.lock);
        self.holder.store(me, Ordering::Relaxed);
        IoGuard {
            guard,
            holder: &self.holder,
        }
    }

    pub fn borrow_mut(&self) -> IoGuard<'_, T> {
        self.borrow()
    }
}

impl<T> std::ops::Deref for IoGuard<'_, T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.guard
    }
}

impl<T> std::ops::DerefMut for IoGuard<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        &mut self.guard
    }
}

impl<T> Drop for IoGuard<'_, T> {
    fn drop(&mut self) {
        self.holder.store(0, std::sync::atomic::Ordering::Relaxed);
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for IoCell<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("IoCell(..)")
    }
}

/// What waiting on a descriptor needs besides its number: a serial that
/// tells it from an earlier descriptor with the same number (a worker
/// registers a descriptor with its poller when one of its tasks first
/// waits on it), and the tasks waiting on it, on any worker, which
/// closing it wakes.
#[derive(Debug)]
pub struct IoWatch {
    pub serial: u64,
    pub waiters: Vec<crate::sched::TaskRef>,
}

impl IoWatch {
    pub fn new() -> IoWatch {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
        IoWatch {
            serial: NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed),
            waiters: Vec::new(),
        }
    }
}

impl Default for IoWatch {
    fn default() -> IoWatch {
        IoWatch::new()
    }
}

/// An IO state with a descriptor tasks wait on.
pub trait Watched {
    fn watch(&mut self) -> &mut IoWatch;
    /// Whether the descriptor was closed (`close` took the waiters and
    /// dropped it): a wait registered after that would never be woken
    /// (`Interp::wait_io_held`, #1134).
    fn closed(&self) -> bool;
}

impl Watched for SocketState {
    fn watch(&mut self) -> &mut IoWatch {
        &mut self.watch
    }
    fn closed(&self) -> bool {
        self.closed
    }
}

impl Watched for ListenerState {
    fn watch(&mut self) -> &mut IoWatch {
        &mut self.watch
    }
    fn closed(&self) -> bool {
        self.closed
    }
}

impl Watched for UdpState {
    fn watch(&mut self) -> &mut IoWatch {
        &mut self.watch
    }
    fn closed(&self) -> bool {
        self.closed
    }
}

/// Which end of a pipe the program holds: it reads the one, writes the
/// other.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PipeEnd {
    Read,
    Write,
}

#[derive(Debug)]
pub struct SocketState {
    /// `None` once closed: the descriptor is released at `close`, not
    /// when the value is dropped.
    pub stream: Option<Stream>,
    pub unix: bool,
    /// A pipe to a child process (`Stream::Pipe`), and which end: an
    /// `IO`, not a socket.
    pub pipe: Option<PipeEnd>,
    /// Bytes read from the socket but not yet consumed.
    pub rbuf: Vec<u8>,
    /// How many bytes were ever appended to `rbuf`
    /// (`net::Readable::appended`).
    pub rbuf_appended: u64,
    pub eof: bool,
    pub closed: bool,
    /// The path of a Unix socket.
    pub path: Option<String>,
    /// The addresses as of the connection (valid after the peer hangs
    /// up, when the system no longer reports them).
    pub local: Option<std::net::SocketAddr>,
    pub peer: Option<std::net::SocketAddr>,
    /// A task is in the middle of a write: one call goes out whole, and
    /// the other writers wait here for their turn.
    pub writing: bool,
    pub write_waiters: std::collections::VecDeque<crate::sched::TaskRef>,
    pub watch: IoWatch,
}

#[derive(Debug)]
pub enum Listener {
    Tcp(std::net::TcpListener),
    Unix(UnixListener),
}

impl Listener {
    pub fn fd(&self) -> std::os::fd::RawFd {
        use std::os::fd::AsRawFd;
        match self {
            Listener::Tcp(l) => l.as_raw_fd(),
            Listener::Unix(l) => l.as_raw_fd(),
        }
    }
}

#[derive(Debug)]
pub struct ListenerState {
    pub listener: Option<Listener>,
    /// The address a TCP listener is bound to, taken when it is made:
    /// kept after `close`, which drops the descriptor (#1184).
    pub local: Option<std::net::SocketAddr>,
    pub unix: bool,
    pub closed: bool,
    pub path: Option<String>,
    pub watch: IoWatch,
}

#[derive(Debug)]
pub struct UdpState {
    pub socket: Option<std::net::UdpSocket>,
    /// The address it is bound to, taken when it is made, at each `bind`,
    /// at each `local_address` while open and at `close` (`connect` may
    /// change it): the last one is kept after `close` (#1184).
    pub local: Option<std::net::SocketAddr>,
    pub closed: bool,
    pub watch: IoWatch,
}

/// The state of an open file: a buffered reader or writer over it.
#[derive(Debug, Default)]
pub struct FileHandle {
    pub path: String,
    /// The buffered descriptors, shared with the helper thread that runs
    /// an operation needing a system call (the calling task waits, the
    /// others run; see `natives::io`).
    pub io: std::sync::Arc<std::sync::Mutex<FileIo>>,
    pub readable: bool,
    pub writable: bool,
    pub closed: bool,
}

#[derive(Debug, Default)]
pub struct FileIo {
    pub reader: Option<std::io::BufReader<std::fs::File>>,
    pub writer: Option<std::io::BufWriter<std::fs::File>>,
}

#[derive(Debug)]
pub struct IoVal {
    pub kind: IoKind,
}

/// A non-local flow caught by an `ensure` handler, carried through the
/// handler's body and continued by `Resume`.
pub type FlowBox = RefCell<Option<Flow>>;

/// The layout is fixed (`repr(u8)`: a tag byte, then the payload, at
/// the next byte for a short string and at the next word for the rest) so
/// that compiled code can build and test values inline. Two words: every
/// heap payload is a one-word `Rc`. The variants without reference
/// counting come first; see `NEEDS_DROP_FROM`.
#[derive(Clone, Debug)]
#[repr(u8)]
pub enum Value {
    // (The tags compiled code uses are `layout`'s: the compiler then
    // refuses an order that gives them other values.)
    Nil = crate::layout::TAG_NIL,
    Bool(bool) = crate::layout::TAG_BOOL,
    Int(i64) = crate::layout::TAG_INT,
    Float(f64) = crate::layout::TAG_FLOAT,
    Symbol(Symbol),
    Class(ClassId) = crate::layout::TAG_CLASS,
    /// Nanoseconds.
    Duration(i64),
    /// A string of at most 14 bytes, kept in the value itself.
    Short(ShortStr) = crate::layout::TAG_SHORT,
    // The first variant with a counted payload: every variant before it
    // has none, every one from it on has one (`NEEDS_DROP_FROM`, which
    // compiled code compares tags with).
    BigInt(Rc<BigInt>) = crate::layout::NEEDS_DROP_FROM as u8,
    /// A longer string.
    Str(Rc<str>),
    Array(Rc<ArrayData>) = crate::layout::TAG_ARRAY,
    Hash(Rc<HashData>),
    Set(Rc<ValueSet>),
    Range(Rc<RangeVal>),
    Regexp(Rc<RegexpVal>),
    MatchData(Rc<MatchDataVal>),
    Object(Rc<Object>) = crate::layout::TAG_OBJECT,
    Proc(Rc<Closure>),
    ArrayBuilder(Rc<RefCell<Vec<Value>>>),
    HashBuilder(Rc<RefCell<ValueMap>>),
    SetBuilder(Rc<RefCell<ValueSet>>),
    StringBuilder(Rc<RefCell<StrBuf>>),
    Channel(Rc<ChannelInner>),
    Task(Rc<TaskHandle>),
    Scope(Rc<ScopeInner>),
    Atom(Rc<std::sync::Mutex<Value>>),
    Selector(Rc<RefCell<SelectorState>>),
    Enumerator(Rc<EnumeratorVal>),
    Io(Rc<IoVal>),
    Bytes(Rc<[u8]>) = crate::layout::TAG_BYTES,
    BytesBuilder(Rc<RefCell<BytesBuf>>),
    Time(Rc<TimeVal>),
    Random(Rc<RefCell<RandomState>>),
    /// Key material the runtime clears (`Bytes::Secret`, #963): its
    /// buffer is overwritten when it is wiped and when the last reference
    /// goes. Shareable: the allocation is the runtime's `Rc`, whose count
    /// is atomic once the value is marked shared, and what it holds is
    /// behind a lock, so tasks on any worker hold one buffer.
    Secret(Rc<SecretVal>),
    /// Internal: a flow in transit through an `ensure` handler.
    Flow(Rc<FlowBox>),
    /// An object of a cog's `native class` (#677, docs/15): the cog's data
    /// and how to drop it (`native_ext::object_new`). Last, so that no
    /// other variant's tag moves.
    Native(Rc<crate::native_ext::NativeObject>),
}

/// A pseudo-random generator (xoshiro256**), seeded with splitmix64.
#[derive(Clone, Debug)]
pub struct RandomState {
    pub seed: i64,
    s: [u64; 4],
}

impl RandomState {
    pub fn new(seed: i64) -> RandomState {
        let mut x = seed as u64;
        let mut s = [0u64; 4];
        for word in &mut s {
            x = x.wrapping_add(0x9E3779B97F4A7C15);
            let mut z = x;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
            *word = z ^ (z >> 31);
        }
        RandomState { seed, s }
    }

    pub fn next_u64(&mut self) -> u64 {
        let s = &mut self.s;
        let result = s[1].wrapping_mul(5).rotate_left(7).wrapping_mul(9);
        let t = s[1] << 17;
        s[2] ^= s[0];
        s[3] ^= s[1];
        s[1] ^= s[2];
        s[0] ^= s[3];
        s[2] ^= t;
        s[3] = s[3].rotate_left(45);
        result
    }

    /// A float in `[0, 1)`.
    pub fn next_f64(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 / (1u64 << 53) as f64
    }

    /// An integer in `[0, bound)` without modulo bias.
    pub fn below(&mut self, bound: u64) -> u64 {
        let zone = u64::MAX - u64::MAX % bound;
        loop {
            let x = self.next_u64();
            if x < zone {
                return x % bound;
            }
        }
    }
}

pub use crate::layout::NEEDS_DROP_FROM;

/// A string short enough to live in a value's payload: its length,
/// then the bytes (valid UTF-8).
#[derive(Clone, Copy)]
#[repr(C)]
pub struct ShortStr {
    len: u8,
    bytes: [u8; ShortStr::MAX],
}

impl ShortStr {
    pub const MAX: usize = 14;
    /// Where the length and the bytes are in a `ShortStr` (`layout`'s
    /// `SHORT_LEN_OFF` and `SHORT_BYTES_OFF` add the payload's offset).
    pub const LEN_OFF: usize = std::mem::offset_of!(ShortStr, len);
    pub const BYTES_OFF: usize = std::mem::offset_of!(ShortStr, bytes);

    pub fn new(s: &str) -> Option<ShortStr> {
        if s.len() > ShortStr::MAX {
            return None;
        }
        let mut bytes = [0u8; ShortStr::MAX];
        bytes[..s.len()].copy_from_slice(s.as_bytes());
        Some(ShortStr {
            len: s.len() as u8,
            bytes,
        })
    }

    #[inline]
    pub fn as_str(&self) -> &str {
        // SAFETY: built from a `str`, so the bytes are UTF-8.
        unsafe { std::str::from_utf8_unchecked(&self.bytes[..self.len as usize]) }
    }

    /// The bytes with the zeros after them, which `new`, the one maker,
    /// leaves there (compiled code's constants are its values), as do the
    /// changes of case below.
    #[inline(always)]
    pub(crate) fn padded(&self) -> &[u8; ShortStr::MAX] {
        &self.bytes
    }
}

impl ShortStr {
    pub fn make_ascii_uppercase(&mut self) {
        let n = self.len as usize;
        self.bytes[..n].make_ascii_uppercase();
    }

    pub fn make_ascii_lowercase(&mut self) {
        let n = self.len as usize;
        self.bytes[..n].make_ascii_lowercase();
    }
}

/// Write `i` in decimal into `buf`, returning the text (two digits at
/// a time; `fmt` is several times slower).
pub fn format_int(buf: &mut [u8; 20], i: i64) -> &str {
    const DIGITS: &[u8; 200] = b"0001020304050607080910111213141516171819\
2021222324252627282930313233343536373839\
4041424344454647484950515253545556575859\
6061626364656667686970717273747576777879\
8081828384858687888990919293949596979899";
    let mut n = i.unsigned_abs();
    let mut pos = buf.len();
    while n >= 100 {
        let d = (n % 100) as usize * 2;
        n /= 100;
        pos -= 2;
        buf[pos] = DIGITS[d];
        buf[pos + 1] = DIGITS[d + 1];
    }
    if n >= 10 {
        let d = n as usize * 2;
        pos -= 2;
        buf[pos] = DIGITS[d];
        buf[pos + 1] = DIGITS[d + 1];
    } else {
        pos -= 1;
        buf[pos] = b'0' + n as u8;
    }
    if i < 0 {
        pos -= 1;
        buf[pos] = b'-';
    }
    // SAFETY: only ASCII digits and '-' were written.
    unsafe { std::str::from_utf8_unchecked(&buf[pos..]) }
}

impl std::ops::Deref for ShortStr {
    type Target = str;

    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl std::fmt::Debug for ShortStr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:?}", self.as_str())
    }
}

impl Value {
    /// Whether `clone` makes a bitwise copy of this value, changing no
    /// count: a variant without a heap payload, or one whose allocation
    /// is immortal (`Rc::is_immortal`). Compiled code copies a constant's
    /// value only then (`Interp::publish_const`, #1214). Every variant is
    /// named, so a new one is classified here.
    pub fn clone_is_copy(&self) -> bool {
        match self {
            Value::Nil
            | Value::Bool(_)
            | Value::Int(_)
            | Value::Float(_)
            | Value::Symbol(_)
            | Value::Class(_)
            | Value::Duration(_)
            | Value::Short(_) => true,
            Value::BigInt(r) => Rc::is_immortal(r),
            Value::Str(r) => Rc::is_immortal(r),
            Value::Array(r) => Rc::is_immortal(r),
            Value::Hash(r) => Rc::is_immortal(r),
            Value::Set(r) => Rc::is_immortal(r),
            Value::Range(r) => Rc::is_immortal(r),
            Value::Regexp(r) => Rc::is_immortal(r),
            Value::MatchData(r) => Rc::is_immortal(r),
            Value::Object(r) => Rc::is_immortal(r),
            Value::Proc(r) => Rc::is_immortal(r),
            Value::ArrayBuilder(r) => Rc::is_immortal(r),
            Value::HashBuilder(r) => Rc::is_immortal(r),
            Value::SetBuilder(r) => Rc::is_immortal(r),
            Value::StringBuilder(r) => Rc::is_immortal(r),
            Value::Channel(r) => Rc::is_immortal(r),
            Value::Task(r) => Rc::is_immortal(r),
            Value::Scope(r) => Rc::is_immortal(r),
            Value::Atom(r) => Rc::is_immortal(r),
            Value::Selector(r) => Rc::is_immortal(r),
            Value::Enumerator(r) => Rc::is_immortal(r),
            Value::Io(r) => Rc::is_immortal(r),
            Value::Bytes(r) => Rc::is_immortal(r),
            Value::BytesBuilder(r) => Rc::is_immortal(r),
            Value::Time(r) => Rc::is_immortal(r),
            Value::Random(r) => Rc::is_immortal(r),
            Value::Secret(r) => Rc::is_immortal(r),
            Value::Flow(r) => Rc::is_immortal(r),
            Value::Native(r) => Rc::is_immortal(r),
        }
    }

    /// A copy that skips the reference count machinery for values that
    /// have none.
    #[inline]
    pub fn fast_clone(&self) -> Value {
        if (self.type_tag() as u64) < NEEDS_DROP_FROM {
            // SAFETY: the variant holds no heap payload, so a bitwise
            // copy is a complete value.
            unsafe { std::ptr::read(self) }
        } else {
            self.clone()
        }
    }

    /// `*dst = *src` without a temporary: a plain copy for values without
    /// a reference count.
    ///
    /// # Safety
    /// `dst` must point to writable space holding no live value.
    #[inline]
    pub unsafe fn clone_into(dst: *mut Value, src: &Value) {
        if (src.type_tag() as u64) < NEEDS_DROP_FROM {
            std::ptr::copy_nonoverlapping(src as *const Value, dst, 1);
        } else {
            std::ptr::write(dst, src.clone());
        }
    }

    /// Drop a value, skipping the destructor for those that need none.
    #[inline]
    pub fn fast_drop(self) {
        if (self.type_tag() as u64) < NEEDS_DROP_FROM {
            std::mem::forget(self);
        }
    }
}

/// A value that any thread may hold: it is marked shared when wrapped
/// (`Value::share`), so its counts are updated atomically, and nothing
/// changes what it refers to (what is Shareable is immutable, and a
/// value that is not, such as an `at_exit` block, is only used by one
/// thread at a time).
pub struct SharedValue(Value);

// SAFETY: as said above; see `rc.rs`.
unsafe impl Send for SharedValue {}
unsafe impl Sync for SharedValue {}

impl SharedValue {
    pub fn new(v: Value) -> SharedValue {
        v.share();
        SharedValue(v)
    }

    /// A value that lives as long as the program (see `rc::IMMORTAL`).
    pub fn immortal(v: Value) -> SharedValue {
        v.make_immortal();
        SharedValue(v)
    }

    pub fn get(&self) -> &Value {
        &self.0
    }

    pub fn into_inner(self) -> Value {
        self.0
    }
}

impl Clone for SharedValue {
    fn clone(&self) -> SharedValue {
        SharedValue(self.0.clone())
    }
}

impl std::fmt::Debug for SharedValue {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

/// Mark one allocation shared or immortal; whether it was not yet.
fn mark_rc<T: ?Sized + crate::rc::Target>(immortal: bool, r: &Rc<T>) -> bool {
    if immortal {
        Rc::make_immortal(r)
    } else {
        Rc::mark_shared(r)
    }
}

/// Mark an object (see `Value::share`), and queue what it refers to.
///
/// # Safety
/// As `Value::share`'s walk: the object is alive and unchanged while the
/// queued pointers are followed.
unsafe fn share_object(immortal: bool, r: &Rc<Object>, work: &mut Vec<ShareItem>) {
    if mark_rc(immortal, r) {
        // SAFETY: as the caller promises.
        unsafe { r.value_ptrs(|x| work.push(ShareItem::Value(x))) };
        if let Some(e) = r.exc_info() {
            if let Some(b) = e.backtrace.get() {
                mark_rc(immortal, b);
            }
            if let Some(c) = e.cause.get() {
                work.push(ShareItem::Value(c));
            }
        }
    }
}

/// What `Value::share` has still to mark.
enum ShareItem {
    Value(*const Value),
    Frame(*const Frame),
    /// An element of an array of objects (a reference, not a value).
    Object(*const Rc<Object>),
}

impl Value {
    /// Mark the value and everything it refers to shared, before it
    /// becomes reachable from another task (and so, under an M:N
    /// scheduler, another thread): their counts are then updated
    /// atomically (see `rc.rs`). The walk stops at what is shared
    /// already, whose contents are shared too.
    ///
    /// The checker lets only Shareable values cross, but a `spawn`
    /// block's copied frames also hold the variables it does not capture,
    /// whatever their type: those are marked as well, so that their counts
    /// stay sound when the other task releases them (it never reads them).
    pub fn share(&self) {
        self.mark(false)
    }

    /// Mark the value and everything it refers to immortal (see
    /// `rc::IMMORTAL`): for what lives as long as the program, used by
    /// every worker at once (a constant's value, the top level's `self`).
    pub fn make_immortal(&self) {
        self.mark(true)
    }

    fn mark(&self, immortal: bool) {
        // An explicit worklist: a long list of `data` values would
        // overflow the native stack.
        let mut work = vec![ShareItem::Value(self as *const Value)];
        while let Some(item) = work.pop() {
            // SAFETY: every pointer is into a value that `self` keeps
            // alive, and nothing changes while the walk runs (it reads
            // the contents of `RefCell`s without borrowing them, as no
            // borrow can be in progress across this call).
            unsafe {
                let v = match item {
                    ShareItem::Value(v) => &*v,
                    ShareItem::Frame(f) => {
                        let f = &*f;
                        for s in f.slots().iter() {
                            work.push(ShareItem::Value(s));
                        }
                        if let Some(p) = &f.parent {
                            if mark_rc(immortal, p) {
                                work.push(ShareItem::Frame(Rc::as_ptr(p)));
                            }
                        }
                        continue;
                    }
                    ShareItem::Object(o) => {
                        share_object(immortal, &*o, &mut work);
                        continue;
                    }
                };
                let push = |work: &mut Vec<ShareItem>, v: &Value| work.push(ShareItem::Value(v));
                match v {
                    Value::Nil
                    | Value::Bool(_)
                    | Value::Int(_)
                    | Value::Float(_)
                    | Value::Symbol(_)
                    | Value::Class(_)
                    | Value::Duration(_)
                    | Value::Short(_) => {}
                    Value::BigInt(r) => {
                        mark_rc(immortal, r);
                    }
                    Value::Str(r) => {
                        mark_rc(immortal, r);
                    }
                    Value::Regexp(r) => {
                        mark_rc(immortal, r);
                    }
                    Value::Bytes(r) => {
                        mark_rc(immortal, r);
                    }
                    Value::Time(r) => {
                        mark_rc(immortal, r);
                    }
                    Value::Random(r) => {
                        mark_rc(immortal, r);
                    }
                    // Holds no value: nothing further to mark.
                    Value::Secret(r) => {
                        mark_rc(immortal, r);
                    }
                    // A cog's data, no value of Quarz's.
                    Value::Native(r) => {
                        mark_rc(immortal, r);
                    }
                    Value::StringBuilder(r) => {
                        mark_rc(immortal, r);
                    }
                    Value::BytesBuilder(r) => {
                        mark_rc(immortal, r);
                    }
                    Value::Array(r) => {
                        if mark_rc(immortal, r) {
                            match &**r {
                                ArrayData::Values(xs) => xs.iter().for_each(|x| push(&mut work, x)),
                                ArrayData::Objects(xs) => {
                                    xs.iter().for_each(|o| work.push(ShareItem::Object(o)))
                                }
                                ArrayData::Ints(_) | ArrayData::Floats(_) => {}
                            }
                        }
                    }
                    Value::Hash(r) => {
                        if mark_rc(immortal, r) {
                            if let HashData::Values(m) = &**r {
                                for (k, x) in m {
                                    push(&mut work, k);
                                    push(&mut work, x);
                                }
                            }
                        }
                    }
                    Value::Set(r) => {
                        if mark_rc(immortal, r) {
                            r.iter().for_each(|x| push(&mut work, x));
                        }
                    }
                    Value::Range(r) => {
                        if mark_rc(immortal, r) {
                            push(&mut work, &r.lo);
                            push(&mut work, &r.hi);
                        }
                    }
                    Value::MatchData(r) => {
                        if mark_rc(immortal, r) {
                            mark_rc(immortal, &r.text);
                            if let Some(data) = &r.data {
                                mark_rc(immortal, data);
                            }
                        }
                    }
                    Value::Object(r) => share_object(immortal, r, &mut work),
                    Value::Proc(r) => {
                        if mark_rc(immortal, r) {
                            match &r.body {
                                ClosureBody::Func(_) | ClosureBody::Native(_) => {}
                                ClosureBody::MethodName(name, _, _, among) => {
                                    mark_rc(immortal, name);
                                    if let Some(among) = among {
                                        mark_rc(immortal, among);
                                    }
                                }
                                ClosureBody::BoundMethod { recv, name, .. } => {
                                    push(&mut work, recv);
                                    mark_rc(immortal, name);
                                }
                            }
                            if let Some(f) = &r.frame {
                                if mark_rc(immortal, f) {
                                    work.push(ShareItem::Frame(Rc::as_ptr(f)));
                                }
                            }
                            push(&mut work, &r.self_val);
                            if let Some(b) = &r.method_block {
                                push(&mut work, b);
                            }
                        }
                    }
                    Value::ArrayBuilder(r) => {
                        if mark_rc(immortal, r) {
                            (*r.as_ptr()).iter().for_each(|x| push(&mut work, x));
                        }
                    }
                    Value::HashBuilder(r) => {
                        if mark_rc(immortal, r) {
                            for (k, x) in (*r.as_ptr()).iter() {
                                push(&mut work, k);
                                push(&mut work, x);
                            }
                        }
                    }
                    Value::SetBuilder(r) => {
                        if mark_rc(immortal, r) {
                            (*r.as_ptr()).iter().for_each(|x| push(&mut work, x));
                        }
                    }
                    Value::Enumerator(r) => {
                        if mark_rc(immortal, r) {
                            push(&mut work, &r.recv);
                            mark_rc(immortal, &r.method);
                            r.args.iter().for_each(|x| push(&mut work, x));
                            // The vector stays put while the walk runs.
                            r.each_buffered(|x| push(&mut work, x));
                        }
                    }
                    // Made shared when created (`Rc::new_shared`), and
                    // their contents when they enter; a selector or a flow
                    // in transit never crosses.
                    Value::Channel(r) => {
                        mark_rc(immortal, r);
                    }
                    Value::Atom(r) => {
                        mark_rc(immortal, r);
                    }
                    Value::Task(r) => {
                        mark_rc(immortal, r);
                    }
                    Value::Scope(r) => {
                        mark_rc(immortal, r);
                    }
                    Value::Io(r) => {
                        mark_rc(immortal, r);
                    }
                    Value::Selector(r) => {
                        mark_rc(immortal, r);
                    }
                    Value::Flow(r) => {
                        mark_rc(immortal, r);
                    }
                }
            }
        }
    }
}

/// Compiled code bumps and lowers reference counts inline, assuming the
/// layout of `Rc`'s allocation: the strong count is its first word
/// (`rc.rs` fixes it at compile time). This checks it once at start-up,
/// through a value, together with the tags and offsets compiled code uses.
pub fn check_rc_layout() {
    let a: Rc<str> = Rc::from("layout");
    let value = Value::Str(a.clone());
    // The payload is the pointer `Rc` keeps, the allocation, at 8 on
    // every target (read at the pointer's width, #1680).
    let strong_of = |v: &Value| -> u64 {
        // SAFETY: `Value` is `repr(u8)`: the tag, then the payload at 8.
        unsafe {
            let allocation = *(v as *const Value as *const u8).add(8).cast::<*const u64>();
            *allocation
        }
    };
    assert_eq!(
        strong_of(&value),
        2,
        "Rc layout changed: the strong count must come first"
    );
    // The tags compiled code tests for, and the field view's place.
    assert_eq!(
        Value::Class(0).type_tag(),
        5,
        "Value layout changed: Class tag"
    );
    let object = Value::Object(Object::new(0, Fields::new()));
    assert_eq!(object.type_tag(), 16, "Value layout changed: Object tag");
    // A payload smaller than a word follows the tag (`repr(u8)`).
    let t = Value::Bool(true);
    let c = Value::Class(0x0102_0304);
    // SAFETY: the bytes read are the payloads.
    unsafe {
        let t = &t as *const Value as *const u8;
        assert_eq!(*t.add(1), 1, "Value layout changed: Bool");
        let c = &c as *const Value as *const u8;
        assert_eq!(
            c.add(4).cast::<u32>().read(),
            0x0102_0304,
            "Value layout changed: Class"
        );
    }
    let short = Value::str("short");
    assert_eq!(short.type_tag(), 7, "Value layout changed: Short tag");
    assert!(
        (short.type_tag() as u64) < NEEDS_DROP_FROM,
        "a short string must need no release"
    );
    assert_eq!(std::mem::offset_of!(Object, layout), 0);
    assert_eq!(std::mem::offset_of!(FieldLayout, offsets), 0);
    assert_eq!(std::mem::size_of::<Value>(), quarz_ir::VALUE_BYTES as usize);
    assert_eq!(std::mem::offset_of!(Frame, slots_ptr), 0);
    assert_eq!(std::mem::offset_of!(Frame, nslots), 8);
    assert_eq!(std::mem::offset_of!(Frame, parent_ptr), 16);
    let b = a.clone();
    assert_eq!(
        strong_of(&value),
        3,
        "Rc layout changed: the strong count must come first"
    );
    drop(b);
    assert_eq!(
        strong_of(&value),
        2,
        "Rc layout changed: the strong count must come first"
    );
}

pub use crate::layout::VALUE_SIZE;

const _: () = assert!(std::mem::size_of::<Value>() == VALUE_SIZE);

/// What a `Value::Secret` holds (#963), one case per class, as `IoKind`
/// is for the `IO`s: `Bytes::Secret`'s bytes, and the keys held natively
/// (`Crypto::RSA::PrivateKey`, `Crypto::AES::GCM`: `KeyKind`).
#[derive(Debug)]
pub enum SecretVal {
    /// `Bytes::Secret`.
    Bytes(SecretBytes),
    /// A key held natively, of the class its `KeyKind` names.
    Key(KeyCell),
}

impl SecretVal {
    /// `Value`'s `==` of two secrets: the same allocation is equal (wiped
    /// or not), others by `SecretBytes::equal`, a wiped one equal to no
    /// other. It cannot raise, and collections need a value equal to
    /// itself (a `Hash` key found again, `uniq`), so a wiped secret is
    /// equal to itself here, while `Bytes::Secret#==` raises for it
    /// (#963: every use of a wiped secret raises).
    pub fn same_contents(a: &Rc<SecretVal>, b: &Rc<SecretVal>) -> bool {
        if Rc::ptr_eq(a, b) {
            return true;
        }
        match (&**a, &**b) {
            (SecretVal::Bytes(x), SecretVal::Bytes(y)) => SecretBytes::equal(x, y).unwrap_or(false),
            (SecretVal::Key(x), SecretVal::Key(y)) => KeyCell::equal(x, y).unwrap_or(false),
            _ => false,
        }
    }
}

/// The classes of the keys held natively (`SecretVal::Key`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeyKind {
    /// `Crypto::RSA::PrivateKey`.
    RsaPrivate,
    /// `Crypto::AES::GCM`.
    Aes,
}

/// A key held natively: its material is the `crypto` natives' own type
/// (an `rsa` private key, an AES key and its cipher), which clears itself
/// when dropped.
pub trait KeyMaterial: Send + Sync + std::any::Any {
    /// Whether `other`, of the same kind, is the same key, compared in
    /// constant time in its secret parts.
    fn same_key(&self, other: &dyn KeyMaterial) -> bool;
    fn as_any(&self) -> &dyn std::any::Any;
}

/// A key held natively, which `wipe` ends for every holder at once
/// (#963). The material is behind an `Arc` that only the cell and the
/// operations in flight hold: an operation clones it under the lock (two
/// atomic operations) and runs on its own reference, so no lock is held
/// over a long `sign`; `wipe` sets `None` and returns at once. The
/// material is cleared by its `Drop` when the last reference goes: at
/// once when no operation is in flight, or when the last one begun before
/// the wipe ends (about a `sign`'s time), never later. So an operation
/// completes with the whole key or raises; none sees a half-cleared one.
pub struct KeyCell {
    key: std::sync::Mutex<Option<std::sync::Arc<dyn KeyMaterial>>>,
    kind: KeyKind,
    /// The key's size in bits, answerable once wiped.
    bits: usize,
}

impl std::fmt::Debug for KeyCell {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "KeyCell({:?}, {} bits)", self.kind, self.bits)
    }
}

impl KeyCell {
    pub fn new(kind: KeyKind, bits: usize, key: std::sync::Arc<dyn KeyMaterial>) -> KeyCell {
        KeyCell {
            key: std::sync::Mutex::new(Some(key)),
            kind,
            bits,
        }
    }

    pub fn kind(&self) -> KeyKind {
        self.kind
    }

    pub fn bits(&self) -> usize {
        self.bits
    }

    /// The material, for one operation; `None` once wiped.
    pub fn get(&self) -> Option<std::sync::Arc<dyn KeyMaterial>> {
        crate::sched::lock(&self.key).clone()
    }

    pub fn wiped(&self) -> bool {
        crate::sched::lock(&self.key).is_none()
    }

    /// Ends the key for every holder: later uses see it wiped. The
    /// material is dropped (and so cleared) here, after the lock is
    /// released, unless an operation in flight still holds it.
    pub fn wipe(&self) {
        let taken = crate::sched::lock(&self.key).take();
        drop(taken);
    }

    /// Whether `a` and `b` hold the same key (`KeyMaterial::same_key`);
    /// `None` when either is wiped. Each lock is taken alone, in turn.
    pub fn equal(a: &KeyCell, b: &KeyCell) -> Option<bool> {
        let x = a.get()?;
        let y = b.get()?;
        Some(a.kind == b.kind && x.same_key(&*y))
    }
}

/// Secret bytes in one buffer, allocated at its final size and never
/// grown (so no old copy is left behind by a reallocation), overwritten
/// with zeros by `wipe` and when dropped (whichever worker drops the last
/// reference). The lock orders a `wipe` against a read in progress on
/// another worker: a read sees the whole contents or the wiped state,
/// never a half-cleared buffer.
pub struct SecretBytes {
    inner: std::sync::Mutex<SecretInner>,
    size: usize,
}

struct SecretInner {
    bytes: Vec<u8>,
    wiped: bool,
}

impl std::fmt::Debug for SecretBytes {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("SecretBytes(..)")
    }
}

impl SecretBytes {
    /// Takes `bytes` over (the caller made it at its final size).
    pub fn new(bytes: Vec<u8>) -> SecretBytes {
        SecretBytes {
            size: bytes.len(),
            inner: std::sync::Mutex::new(SecretInner {
                bytes,
                wiped: false,
            }),
        }
    }

    /// Its size in bytes, wiped or not.
    pub fn size(&self) -> usize {
        self.size
    }

    /// `f` of the contents, under the lock; `None` once wiped. `f` must
    /// take no other secret's lock: for two secrets, `with2`.
    pub fn with<R>(&self, f: impl FnOnce(&[u8]) -> R) -> Option<R> {
        let inner = crate::sched::lock(&self.inner);
        (!inner.wiped).then(|| f(&inner.bytes))
    }

    /// `f` of the contents of `a` and `b`, under both locks; `None` when
    /// either is wiped. The one way to hold two secrets' locks: the same
    /// secret twice is locked once (a second lock of it on this thread
    /// would never be granted), and two are locked in the order of their
    /// addresses, whatever the order of the arguments, so that `a == b`
    /// on one worker and `b == a` on another cannot each wait for the
    /// other.
    pub fn with2<R>(
        a: &SecretBytes,
        b: &SecretBytes,
        f: impl FnOnce(&[u8], &[u8]) -> R,
    ) -> Option<R> {
        if std::ptr::eq(a, b) {
            let inner = crate::sched::lock(&a.inner);
            return (!inner.wiped).then(|| f(&inner.bytes, &inner.bytes));
        }
        let a_first = (a as *const SecretBytes) < (b as *const SecretBytes);
        let (first, second) = if a_first { (a, b) } else { (b, a) };
        let first = crate::sched::lock(&first.inner);
        let second = crate::sched::lock(&second.inner);
        let (x, y) = if a_first {
            (&first, &second)
        } else {
            (&second, &first)
        };
        (!x.wiped && !y.wiped).then(|| f(&x.bytes, &y.bytes))
    }

    /// Whether `a` and `b` hold the same bytes, compared in constant time
    /// for equal sizes; `None` when either is wiped. Both `==`s of
    /// secrets go through it (`SecretVal::same_contents`, the native
    /// `Bytes::Secret#==`).
    pub fn equal(a: &SecretBytes, b: &SecretBytes) -> Option<bool> {
        SecretBytes::with2(a, b, constant_time_eq)
    }

    pub fn wiped(&self) -> bool {
        crate::sched::lock(&self.inner).wiped
    }

    /// Overwrites the contents with zeros, now, for every holder.
    pub fn wipe(&self) {
        let mut inner = crate::sched::lock(&self.inner);
        clear_bytes(&mut inner.bytes);
        inner.wiped = true;
    }

    /// Whether every byte of the buffer is zero: what a test reads after
    /// `wipe` (the buffer keeps its length, cleared, until the drop).
    pub fn all_zero(&self) -> bool {
        crate::sched::lock(&self.inner)
            .bytes
            .iter()
            .all(|&b| b == 0)
    }
}

impl Drop for SecretBytes {
    fn drop(&mut self) {
        let inner = self.inner.get_mut().unwrap_or_else(|e| e.into_inner());
        clear_bytes(&mut inner.bytes);
    }
}

/// Overwrites `buf` with zeros in a way the optimizer keeps (volatile
/// writes, then a fence), as `zeroize` does, keeping its length.
pub fn clear_bytes(buf: &mut [u8]) {
    for b in buf.iter_mut() {
        // SAFETY: a valid, aligned pointer to a byte of the buffer.
        unsafe { std::ptr::write_volatile(b, 0) };
    }
    std::sync::atomic::compiler_fence(std::sync::atomic::Ordering::SeqCst);
    CLEARS.with(|c| c.set(c.get() + 1));
}

thread_local! {
    /// How many buffers this thread cleared (`clear_bytes`): read by the
    /// unit test that a secret's drop clears it.
    static CLEARS: Cell<u64> = const { Cell::new(0) };
}

/// How many buffers this thread cleared so far.
pub fn clears() -> u64 {
    CLEARS.with(|c| c.get())
}

/// Equality of two byte strings in time that depends on their length
/// only, not on where they differ.
pub fn constant_time_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut d = 0u8;
    for (x, y) in a.iter().zip(b) {
        d |= x ^ y;
    }
    std::hint::black_box(d) == 0
}

/// A point in time: nanoseconds since the Unix epoch and the UTC offset
/// it is displayed in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TimeVal {
    pub ns: i64,
    /// Seconds east of UTC.
    pub offset: i32,
    /// Displayed as UTC (`Time.utc`, `Time#utc`).
    pub utc: bool,
}

impl Value {
    /// A new `Array::Builder` holding `items` (a candidate of the cycle
    /// collector: it may come to hold what refers to it).
    pub fn array_builder(items: Vec<Value>) -> Rc<RefCell<Vec<Value>>> {
        let b = Rc::new(RefCell::new(items));
        crate::cycles::register(Rc::addr(&b), crate::cycles::Kind::ArrayBuilder);
        b
    }

    /// A new `Hash::Builder` holding `map` (see `array_builder`).
    pub fn hash_builder(map: ValueMap) -> Rc<RefCell<ValueMap>> {
        let b = Rc::new(RefCell::new(map));
        crate::cycles::register(Rc::addr(&b), crate::cycles::Kind::HashBuilder);
        b
    }

    /// A new `Set::Builder` holding `set` (see `array_builder`).
    pub fn set_builder(set: ValueSet) -> Rc<RefCell<ValueSet>> {
        let b = Rc::new(RefCell::new(set));
        crate::cycles::register(Rc::addr(&b), crate::cycles::Kind::SetBuilder);
        b
    }

    /// A string of one character, kept in the value: no allocation, as a
    /// character is at most 4 bytes (`ShortStr::MAX` is 14). What
    /// `String#chars`, `#each_char` and the like make per character
    /// (#836).
    #[inline]
    pub fn char(c: char) -> Value {
        let mut buf = [0u8; 4];
        Value::str(c.encode_utf8(&mut buf))
    }

    /// A string value: in the value itself when short, shared on the
    /// heap otherwise.
    pub fn str(s: &str) -> Value {
        match ShortStr::new(s) {
            Some(short) => Value::Short(short),
            None => Value::Str(Rc::from(s)),
        }
    }

    /// A string value from a shared string (kept shared when long).
    pub fn str_rc(s: Rc<str>) -> Value {
        match ShortStr::new(&s) {
            Some(short) => Value::Short(short),
            None => Value::Str(s),
        }
    }

    pub fn string(s: String) -> Value {
        match ShortStr::new(&s) {
            Some(short) => Value::Short(short),
            None => Value::Str(Rc::from(s)),
        }
    }

    /// The contents of a string builder, leaving it empty: handed over
    /// (`StrBuf::finish`), or copied into the value when they fit in one,
    /// where the builder keeps its buffer if that is a small one: what
    /// longer contents made it grow to is given back, as it is when they
    /// are handed over.
    pub fn drain_text(buf: &mut StrBuf) -> Value {
        match ShortStr::new(buf) {
            Some(short) => {
                buf.clear_for_reuse();
                Value::Short(short)
            }
            None => Value::Str(buf.finish()),
        }
    }

    /// A string built by `f` in a reused buffer: one allocation (the
    /// `Rc<str>`), none for the buffer. Reentrant (a nested build gets a
    /// fresh buffer).
    pub fn build_string(f: impl FnOnce(&mut String)) -> Value {
        Value::with_scratch(|buf| {
            f(buf);
            Value::str(buf.as_str())
        })
    }

    /// Run `f` on an empty, reused buffer (reentrant: a nested call gets
    /// a fresh one).
    pub fn with_scratch<R>(f: impl FnOnce(&mut String) -> R) -> R {
        thread_local! {
            static SCRATCH: RefCell<String> = const { RefCell::new(String::new()) };
        }
        let mut buf = SCRATCH.with(|s| std::mem::take(&mut *s.borrow_mut()));
        buf.clear();
        let r = f(&mut buf);
        if buf.capacity() <= 1 << 16 {
            SCRATCH.with(|s| *s.borrow_mut() = buf);
        }
        r
    }

    pub fn array(items: Vec<Value>) -> Value {
        if items.is_empty() {
            return Value::empty_array();
        }
        Value::Array(Rc::new(ArrayData::from_values(items)))
    }

    /// The empty array: one immortal allocation for the whole program
    /// (an append copies it, as it does any shared array).
    pub fn empty_array() -> Value {
        EMPTY_ARRAY
            .get_or_init(|| {
                SharedValue::immortal(Value::Array(Rc::new(ArrayData::Values(Vec::new()))))
            })
            .get()
            .clone()
    }

    pub fn ints(items: Vec<i64>) -> Value {
        Value::Array(Rc::new(ArrayData::Ints(items)))
    }

    pub fn floats(items: Vec<f64>) -> Value {
        Value::Array(Rc::new(ArrayData::Floats(items)))
    }

    pub fn bytes(bytes: Vec<u8>) -> Value {
        Value::Bytes(Rc::from(bytes))
    }

    /// A byte string with the contents of `bytes`, copied once, into the
    /// shared allocation: `Value::bytes` of a copy made for it would copy
    /// them twice (#1984).
    pub fn bytes_of(bytes: &[u8]) -> Value {
        Value::Bytes(Rc::from(bytes))
    }

    pub fn is_truthy(&self) -> bool {
        !matches!(self, Value::Nil | Value::Bool(false))
    }

    pub fn is_nil(&self) -> bool {
        matches!(self, Value::Nil)
    }

    pub fn as_int(&self) -> Option<i64> {
        match self {
            Value::Int(i) => Some(*i),
            _ => None,
        }
    }

    /// The text of a string value (short or long).
    #[inline]
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Value::Short(s) => Some(s.as_str()),
            Value::Str(s) => Some(s),
            _ => None,
        }
    }

    pub fn is_str(&self) -> bool {
        matches!(self, Value::Short(_) | Value::Str(_))
    }

    /// The discriminant (the first byte of the `repr(u8)` layout).
    pub fn type_tag(&self) -> u8 {
        // SAFETY: `Value` is `repr(u8)`, so it starts with its tag.
        unsafe { *(self as *const Value as *const u8) }
    }

    /// Identity comparison (`equal?`): values without a heap payload are
    /// identical when equal, the others when they share the allocation.
    pub fn identical(&self, other: &Value) -> bool {
        match (self, other) {
            (Value::Nil, Value::Nil) => true,
            (Value::Bool(a), Value::Bool(b)) => a == b,
            (Value::Int(a), Value::Int(b)) => a == b,
            (Value::Float(a), Value::Float(b)) => a.to_bits() == b.to_bits(),
            (Value::Symbol(a), Value::Symbol(b)) => a == b,
            (Value::Class(a), Value::Class(b)) => a == b,
            (Value::Duration(a), Value::Duration(b)) => a == b,
            (Value::BigInt(a), Value::BigInt(b)) => Rc::ptr_eq(a, b) || a == b,
            // (Strings and byte strings are values: identical when equal,
            // by `String#==`'s and `Bytes#==`'s definitions, #1035.)
            (Value::Str(_) | Value::Short(_), _) => {
                crate::natives::string::equal(self.as_str().expect("a string"), other)
            }
            (Value::Array(a), Value::Array(b)) => Rc::ptr_eq(a, b),
            (Value::Hash(a), Value::Hash(b)) => Rc::ptr_eq(a, b),
            (Value::Set(a), Value::Set(b)) => Rc::ptr_eq(a, b),
            (Value::Range(a), Value::Range(b)) => Rc::ptr_eq(a, b),
            (Value::Regexp(a), Value::Regexp(b)) => Rc::ptr_eq(a, b),
            (Value::MatchData(a), Value::MatchData(b)) => Rc::ptr_eq(a, b),
            (Value::Object(a), Value::Object(b)) => Rc::ptr_eq(a, b),
            (Value::Native(a), Value::Native(b)) => Rc::ptr_eq(a, b),
            (Value::Proc(a), Value::Proc(b)) => Rc::ptr_eq(a, b),
            (Value::ArrayBuilder(a), Value::ArrayBuilder(b)) => Rc::ptr_eq(a, b),
            (Value::HashBuilder(a), Value::HashBuilder(b)) => Rc::ptr_eq(a, b),
            (Value::SetBuilder(a), Value::SetBuilder(b)) => Rc::ptr_eq(a, b),
            (Value::StringBuilder(a), Value::StringBuilder(b)) => Rc::ptr_eq(a, b),
            (Value::Channel(a), Value::Channel(b)) => Rc::ptr_eq(a, b),
            (Value::Task(a), Value::Task(b)) => Rc::ptr_eq(a, b),
            (Value::Scope(a), Value::Scope(b)) => Rc::ptr_eq(a, b),
            (Value::Atom(a), Value::Atom(b)) => Rc::ptr_eq(a, b),
            (Value::Selector(a), Value::Selector(b)) => Rc::ptr_eq(a, b),
            (Value::Enumerator(a), Value::Enumerator(b)) => Rc::ptr_eq(a, b),
            (Value::Io(a), Value::Io(b)) => Rc::ptr_eq(a, b),
            (Value::Bytes(a), _) => crate::natives::bytes::equal(a, other),
            (Value::BytesBuilder(a), Value::BytesBuilder(b)) => Rc::ptr_eq(a, b),
            (Value::Time(a), Value::Time(b)) => a.ns == b.ns,
            (Value::Random(a), Value::Random(b)) => Rc::ptr_eq(a, b),
            // By contents, in constant time (a wiped one equals only
            // itself), so that collections agree with `Bytes::Secret#==`.
            (Value::Secret(a), Value::Secret(b)) => SecretVal::same_contents(a, b),
            (Value::Flow(a), Value::Flow(b)) => Rc::ptr_eq(a, b),
            _ => false,
        }
    }
}

impl Value {
    /// The hash by the default (`Object#hash`): an object is not hashed
    /// by its class's own `hash`, which `super` from it reaches this to
    /// avoid (it would find that very method again); its fields still
    /// are, by theirs. As `default_eq` for `==`.
    pub fn default_hash<H: Hasher>(&self, state: &mut H) {
        match self {
            Value::Object(o) if crate::keys::of(o.class).and_then(|k| k.hash).is_some() => {
                if o.layout.exc.is_some() || o.exc_info().is_some() {
                    if o.exc_info().is_none() {
                        o.init_exc(ExcInfo::new(None, None));
                    }
                    32u8.hash(state);
                    o.exc_info().map_or(0, |i| i.id).hash(state);
                    return;
                }
                12u8.hash(state);
                o.class.hash(state);
                if is_structural(o) {
                    o.hash_fields(state);
                } else {
                    (Rc::as_ptr(o).cast::<u8>() as usize).hash(state);
                }
            }
            _ => self.hash(state),
        }
    }

    /// `==` by the default equality (`Object#==`): an object is not
    /// compared by its class's own `==`, which `super` from it reaches
    /// this to avoid; its fields still are, by theirs.
    pub fn default_eq(&self, other: &Value) -> bool {
        match (self, other) {
            (Value::Object(a), Value::Object(b)) => {
                if Rc::ptr_eq(a, b) {
                    return true;
                }
                if let (Some(x), Some(y)) = (a.exc_info(), b.exc_info()) {
                    return x.id == y.id;
                }
                a.class == b.class && is_structural(a) && a.fields_eq(b)
            }
            (Value::Object(_), _) => false,
            _ => self == other,
        }
    }
}

/// 2^63 as a float: the integers of `[-TWO_TO_63, TWO_TO_63)` are `i64`s.
pub(crate) const TWO_TO_63: f64 = 9_223_372_036_854_775_808.0;

/// The order of an `Int` and a `Float`, exactly (#888): the float's
/// integer part compared with the integer, then its fraction. The
/// integer is never rounded to a float (`2**53 + 1` is not `2**53 + 1.0`,
/// which is `2**53`). `None` for NaN, which every caller orders or
/// compares as it did.
pub fn cmp_int_float(i: i64, f: f64) -> Option<std::cmp::Ordering> {
    use std::cmp::Ordering;
    if f.is_nan() {
        return None;
    }
    if f >= TWO_TO_63 {
        return Some(Ordering::Less);
    }
    if f < -TWO_TO_63 {
        return Some(Ordering::Greater);
    }
    // (`t` is an integer in `[-2^63, 2^63)`: exactly an `i64`.)
    let t = f.trunc();
    Some(match i.cmp(&(t as i64)) {
        Ordering::Equal => fraction_order(f - t),
        o => o,
    })
}

/// `cmp_int_float` for an integer of any size (`Integer`).
pub fn cmp_big_float(b: &BigInt, f: f64) -> Option<std::cmp::Ordering> {
    use num_traits::FromPrimitive;
    use std::cmp::Ordering;
    if f.is_nan() {
        return None;
    }
    if f.is_infinite() {
        return Some(if f > 0.0 {
            Ordering::Less
        } else {
            Ordering::Greater
        });
    }
    let t = f.trunc();
    // (An integral float is exactly a `BigInt`.)
    let tb = BigInt::from_f64(t)?;
    Some(match b.cmp(&tb) {
        Ordering::Equal => fraction_order(f - t),
        o => o,
    })
}

/// How an integer compares with a float whose integer part it equals:
/// below a positive fraction, above a negative one.
fn fraction_order(frac: f64) -> std::cmp::Ordering {
    use std::cmp::Ordering;
    if frac > 0.0 {
        Ordering::Less
    } else if frac < 0.0 {
        Ordering::Greater
    } else {
        Ordering::Equal
    }
}

/// Whether `i` converts to a float exactly (`|i| <= 2^53`): there, the
/// float comparison of the converted integer is the exact one, which the
/// fast paths keep (#888).
#[inline(always)]
pub fn exact_as_float(i: i64) -> bool {
    i.unsigned_abs() <= 1 << 53
}

/// Structural equality for immutable values (used for hash keys and as the
/// default `==`). Mutable objects compare by identity; data types and enum
/// variants compare field-wise.
impl PartialEq for Value {
    fn eq(&self, other: &Value) -> bool {
        // A walk into nested values: stopped, and raised by the operation,
        // before the stack runs out (#437).
        if matches!(
            self,
            Value::Array(_) | Value::Hash(_) | Value::Set(_) | Value::Object(_)
        ) && crate::keys::stack_low()
        {
            crate::keys::too_deep("compare");
            return false;
        }
        // (On wasm, the engine's stack too: `coro::Depth`.)
        #[cfg(target_family = "wasm")]
        let _depth = if matches!(
            self,
            Value::Array(_) | Value::Hash(_) | Value::Set(_) | Value::Object(_)
        ) {
            let Some(d) = crate::coro::Depth::enter() else {
                crate::keys::too_deep("compare");
                return false;
            };
            Some(d)
        } else {
            None
        };
        match (self, other) {
            (Value::Int(a), Value::Int(b)) => a == b,
            // (Exactly, #888: not as the integer rounded to a float.)
            (Value::Int(a), Value::Float(b)) | (Value::Float(b), Value::Int(a)) => {
                cmp_int_float(*a, *b) == Some(std::cmp::Ordering::Equal)
            }
            (Value::BigInt(a), Value::Float(b)) | (Value::Float(b), Value::BigInt(a)) => {
                cmp_big_float(a, *b) == Some(std::cmp::Ordering::Equal)
            }
            (Value::Int(a), Value::BigInt(b)) | (Value::BigInt(b), Value::Int(a)) => {
                **b == BigInt::from(*a)
            }
            (Value::BigInt(a), Value::BigInt(b)) => a == b,
            (Value::Float(a), Value::Float(b)) => a == b,
            // (A string or a byte string: by its content, `identical`'s
            // arms below, #1035.)
            (Value::Array(a), Value::Array(b)) => {
                a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x == y)
            }
            // The same table is equal to itself.
            (Value::Hash(a), Value::Hash(b)) if Rc::ptr_eq(a, b) => true,
            (Value::Set(a), Value::Set(b)) if Rc::ptr_eq(a, b) => true,
            (Value::Hash(a), Value::Hash(b)) => match (&**a, &**b) {
                (HashData::Ints(x), HashData::Ints(y)) => {
                    x.len() == y.len() && x.iter().all(|(k, v)| y.get(k) == Some(v))
                }
                _ => {
                    let (a, b) = (a.as_map(), b.as_map());
                    // `self`'s values the receivers, as its keys are the
                    // ones looked up (`crate::keys`).
                    a.len() == b.len() && a.iter().all(|(k, v)| b.get(k).is_some_and(|w| v == w))
                }
            },
            (Value::Set(a), Value::Set(b)) => a.len() == b.len() && a.iter().all(|x| b.contains(x)),
            (Value::Range(a), Value::Range(b)) => {
                a.lo == b.lo && a.hi == b.hi && a.exclusive == b.exclusive
            }
            (Value::Regexp(a), Value::Regexp(b)) => a.source == b.source && a.flags == b.flags,
            (Value::Object(a), Value::Object(b)) => {
                if Rc::ptr_eq(a, b) {
                    return true;
                }
                // An instance of a class with its own `==` is compared by
                // it (`crate::keys`), the receiver being `self`: the key
                // looked up.
                if let Some(m) = crate::keys::of(a.class).and_then(|k| k.eq) {
                    return crate::keys::eq(a, other, m);
                }
                // An exception is equal to its copies (`Exception#==`).
                if let (Some(x), Some(y)) = (a.exc_info(), b.exc_info()) {
                    return x.id == y.id;
                }
                // Data-like objects (no mutable fields) compare structurally.
                // The interpreter decides which classes are structural by
                // the `structural` flag kept on the object.
                a.class == b.class && is_structural(a) && a.fields_eq(b)
            }
            (Value::Object(a), _) if crate::keys::of(a.class).is_some_and(|k| k.eq.is_some()) => {
                let m = crate::keys::of(a.class)
                    .and_then(|k| k.eq)
                    .unwrap_or_default();
                crate::keys::eq(a, other, m)
            }
            _ => self.identical(other),
        }
    }
}

impl Eq for Value {}

thread_local! {
    /// Classes whose instances compare and hash structurally (data types,
    /// enum variants). Set up by the interpreter.
    pub static STRUCTURAL_CLASSES: RefCell<Vec<bool>> = const { RefCell::new(Vec::new()) };
}

pub fn is_structural(obj: &Object) -> bool {
    STRUCTURAL_CLASSES.with(|s| s.borrow().get(obj.class as usize).copied().unwrap_or(false))
}

/// A length, hashed as a 64-bit word on every target: what a `usize`
/// hashes as on a 64-bit one. A value hashes alike on the host and on
/// wasm32 then, so that what a `static` computed on the host equals the
/// program's own on the target (#1702; `wasm_hash_width.qz` pins it).
pub(crate) fn hash_len<H: Hasher>(len: usize, state: &mut H) {
    (len as u64).hash(state);
}

/// A big integer hashed as num-bigint hashes it on a 64-bit target (its
/// sign's discriminant as an `isize`, then its 64-bit digits as a slice)
/// on every target, from its public API: num-bigint's own hash uses 32-bit
/// digits and a 32-bit `isize` on wasm32 (#1702). The discriminants are
/// `Sign`'s declaration order; the fixture's numbers, taken before this
/// function, check that the bytes are num-bigint's on a 64-bit host.
fn hash_bigint<H: Hasher>(b: &BigInt, state: &mut H) {
    use num_bigint::Sign;
    let sign: i64 = match b.sign() {
        Sign::Minus => 0,
        Sign::NoSign => 1,
        Sign::Plus => 2,
    };
    sign.hash(state);
    if b.sign() != Sign::NoSign {
        let digits = b.magnitude().to_u64_digits();
        hash_len(digits.len(), state);
        for d in digits {
            state.write(&d.to_ne_bytes());
        }
    }
}

impl Hash for Value {
    fn hash<H: Hasher>(&self, state: &mut H) {
        // As `eq`: a walk stopped before the stack runs out (#437).
        if matches!(
            self,
            Value::Array(_) | Value::Hash(_) | Value::Set(_) | Value::Object(_)
        ) && crate::keys::stack_low()
        {
            crate::keys::too_deep("hash");
            return;
        }
        // (On wasm, the engine's stack too: `coro::Depth`.)
        #[cfg(target_family = "wasm")]
        let _depth = if matches!(
            self,
            Value::Array(_) | Value::Hash(_) | Value::Set(_) | Value::Object(_)
        ) {
            let Some(d) = crate::coro::Depth::enter() else {
                crate::keys::too_deep("hash");
                return;
            };
            Some(d)
        } else {
            None
        };
        match self {
            Value::Nil => 0u8.hash(state),
            Value::Bool(b) => b.hash(state),
            // Numbers that are equal hash the same (`1 == 1.0`): an
            // integral value hashes as the integer it is, which keeps
            // the common Int key a plain integer hash.
            Value::Int(i) => {
                2u8.hash(state);
                i.hash(state);
            }
            Value::BigInt(b) => {
                2u8.hash(state);
                match i64::try_from(&**b) {
                    Ok(i) => i.hash(state),
                    Err(_) => hash_bigint(b, state),
                }
            }
            // (An integral float as the integer it is, of any magnitude, as
            // an `Int` or a big `Integer` of that value hashes: equal
            // numbers hash alike, #888.)
            Value::Float(f) => {
                2u8.hash(state);
                if f.fract() == 0.0 && f.is_finite() {
                    if (-TWO_TO_63..TWO_TO_63).contains(f) {
                        (*f as i64).hash(state);
                    } else {
                        use num_traits::FromPrimitive;
                        match BigInt::from_f64(*f) {
                            Some(b) => hash_bigint(&b, state),
                            None => f.to_bits().hash(state),
                        }
                    }
                } else {
                    f.to_bits().hash(state);
                }
            }
            Value::Str(s) => {
                4u8.hash(state);
                (**s).hash(state);
            }
            Value::Short(s) => {
                4u8.hash(state);
                s.as_str().hash(state);
            }
            Value::Symbol(s) => {
                5u8.hash(state);
                s.hash(state);
            }
            Value::Array(a) => {
                6u8.hash(state);
                hash_len(a.len(), state);
                for x in a.iter() {
                    x.hash(state);
                }
            }
            Value::Hash(h) => {
                7u8.hash(state);
                hash_len(h.len(), state);
            }
            Value::Set(s) => {
                8u8.hash(state);
                hash_len(s.len(), state);
            }
            Value::Range(r) => {
                9u8.hash(state);
                r.lo.hash(state);
                r.hi.hash(state);
            }
            Value::Object(o) => {
                // By its own `hash` (`crate::keys`), whatever its class: its
                // `==` may hold an instance of another one equal.
                if let Some(m) = crate::keys::of(o.class).and_then(|k| k.hash) {
                    31u8.hash(state);
                    crate::keys::hash(o, m).unwrap_or(0).hash(state);
                    return;
                }
                // An exception as its copies (`Exception#hash`): by its
                // identity, recorded now if it has none, so that it never
                // changes.
                if o.layout.exc.is_some() || o.exc_info().is_some() {
                    if o.exc_info().is_none() {
                        o.init_exc(ExcInfo::new(None, None));
                    }
                    32u8.hash(state);
                    o.exc_info().map_or(0, |i| i.id).hash(state);
                    return;
                }
                12u8.hash(state);
                o.class.hash(state);
                if is_structural(o) {
                    o.hash_fields(state);
                } else {
                    (Rc::as_ptr(o).cast::<u8>() as usize).hash(state);
                }
            }
            Value::Class(c) => {
                13u8.hash(state);
                c.hash(state);
            }
            Value::Duration(d) => {
                24u8.hash(state);
                d.hash(state);
            }
            Value::Bytes(b) => {
                27u8.hash(state);
                hash_len(b.len(), state);
                state.write(b);
            }
            Value::Time(t) => {
                29u8.hash(state);
                t.ns.hash(state);
            }
            other => {
                other.type_tag().hash(state);
                // Identity for the rest.
                match other {
                    Value::Proc(p) => (Rc::as_ptr(p) as usize).hash(state),
                    Value::ArrayBuilder(p) => (Rc::as_ptr(p) as usize).hash(state),
                    Value::HashBuilder(p) => (Rc::as_ptr(p) as usize).hash(state),
                    Value::StringBuilder(p) => (Rc::as_ptr(p) as usize).hash(state),
                    Value::Channel(p) => (Rc::as_ptr(p) as usize).hash(state),
                    Value::Task(p) => (Rc::as_ptr(p) as usize).hash(state),
                    Value::Atom(p) => (Rc::as_ptr(p) as usize).hash(state),
                    Value::BytesBuilder(p) => (Rc::as_ptr(p) as usize).hash(state),
                    Value::Random(p) => (Rc::as_ptr(p) as usize).hash(state),
                    Value::Native(p) => (Rc::as_ptr(p) as usize).hash(state),
                    // Nothing of its contents: equal secrets hash alike by
                    // their tag alone.
                    Value::Secret(_) => {}
                    _ => {}
                }
            }
        }
    }
}

/// An `Integer` (of any size): always a `BigInt`, small or not, so that
/// it is told from an `Int` (its class, its methods).
pub fn integer(b: BigInt) -> Value {
    Value::BigInt(Rc::new(b))
}

/// `b` as an `Int`, if it fits.
pub fn fit_int(b: &BigInt) -> Option<Value> {
    use num_traits::ToPrimitive;
    b.to_i64().map(Value::Int)
}

/// A regexp as the literal that makes it: `/source/flags`, with a `/` the
/// source holds unescaped (from `%r{a/b}`, or `/a\/b/`, whose escape the
/// lexer does not keep) escaped.
pub fn regexp_literal(source: &str, flags: &str) -> String {
    let mut out = String::from("/");
    let mut chars = source.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' => {
                out.push(c);
                if let Some(next) = chars.next() {
                    out.push(next);
                }
            }
            '/' => out.push_str("\\/"),
            c => out.push(c),
        }
    }
    out.push('/');
    out.push_str(flags);
    out
}

#[cfg(test)]
mod tests {
    use super::acyclic_type;

    /// Every `Value` variant's tag, its actual discriminant read from a
    /// value of it, is at most `fast_call::LAST_TAG`, so that no value has
    /// `TAG_DECLINED` (a `qzfc.` entry's decline, #1227). The match makes a
    /// new variant fail to compile here until it is listed; the values
    /// must cover every arm. (A heap variant's reference is dangling, never
    /// read: only the tag byte is, then the value is forgotten.)
    #[test]
    fn every_tag_is_at_most_last_tag() {
        use super::{Symbol, Value};
        use crate::rc::Rc;
        fn index(v: &Value) -> usize {
            match v {
                Value::Nil => 0,
                Value::Bool(_) => 1,
                Value::Int(_) => 2,
                Value::Float(_) => 3,
                Value::Symbol(_) => 4,
                Value::Class(_) => 5,
                Value::Duration(_) => 6,
                Value::Short(_) => 7,
                Value::BigInt(_) => 8,
                Value::Str(_) => 9,
                Value::Array(_) => 10,
                Value::Hash(_) => 11,
                Value::Set(_) => 12,
                Value::Range(_) => 13,
                Value::Regexp(_) => 14,
                Value::MatchData(_) => 15,
                Value::Object(_) => 16,
                Value::Proc(_) => 17,
                Value::ArrayBuilder(_) => 18,
                Value::HashBuilder(_) => 19,
                Value::SetBuilder(_) => 20,
                Value::StringBuilder(_) => 21,
                Value::Channel(_) => 22,
                Value::Task(_) => 23,
                Value::Scope(_) => 24,
                Value::Atom(_) => 25,
                Value::Selector(_) => 26,
                Value::Enumerator(_) => 27,
                Value::Io(_) => 28,
                Value::Bytes(_) => 29,
                Value::BytesBuilder(_) => 30,
                Value::Time(_) => 31,
                Value::Random(_) => 32,
                Value::Secret(_) => 33,
                Value::Flow(_) => 34,
                Value::Native(_) => 35,
            }
        }
        let Value::Short(short) = Value::str("x") else {
            unreachable!("a one-byte string is short")
        };
        let values = vec![
            Value::Nil,
            Value::Bool(true),
            Value::Int(0),
            Value::Float(0.0),
            Value::Symbol(Symbol(0)),
            Value::Class(0),
            Value::Duration(0),
            Value::Short(short),
            Value::BigInt(Rc::dangling()),
            Value::Str(Rc::dangling()),
            Value::Array(Rc::dangling()),
            Value::Hash(Rc::dangling()),
            Value::Set(Rc::dangling()),
            Value::Range(Rc::dangling()),
            Value::Regexp(Rc::dangling()),
            Value::MatchData(Rc::dangling()),
            Value::Object(Rc::dangling()),
            Value::Proc(Rc::dangling()),
            Value::ArrayBuilder(Rc::dangling()),
            Value::HashBuilder(Rc::dangling()),
            Value::SetBuilder(Rc::dangling()),
            Value::StringBuilder(Rc::dangling()),
            Value::Channel(Rc::dangling()),
            Value::Task(Rc::dangling()),
            Value::Scope(Rc::dangling()),
            Value::Atom(Rc::dangling()),
            Value::Selector(Rc::dangling()),
            Value::Enumerator(Rc::dangling()),
            Value::Io(Rc::dangling()),
            Value::Bytes(Rc::dangling()),
            Value::BytesBuilder(Rc::dangling()),
            Value::Time(Rc::dangling()),
            Value::Random(Rc::dangling()),
            Value::Secret(Rc::dangling()),
            Value::Flow(Rc::dangling()),
            Value::Native(Rc::dangling()),
        ];
        let mut seen = vec![false; 36];
        // (Each value forgotten before anything can panic: a dangling
        // reference must never be dropped.)
        let mut tags = Vec::new();
        for v in values {
            let at = index(&v);
            seen[at] = true;
            tags.push((at, v.type_tag()));
            std::mem::forget(v);
        }
        assert!(
            seen.iter().all(|s| *s),
            "a variant without a value: {seen:?}"
        );
        for (at, tag) in tags {
            assert!(
                tag <= crate::natives::fast_call::LAST_TAG,
                "variant {at} has tag {tag}, past LAST_TAG"
            );
        }
    }

    /// A short string's length and bytes are where `layout` says, for
    /// every length (what compiled code's inline compare reads, #795).

    #[test]
    fn short_string_layout() {
        use crate::layout::{SHORT_BYTES_OFF, SHORT_LEN_OFF, SHORT_MAX, TAG_SHORT};
        for n in 0..=SHORT_MAX {
            let text: String = (0..n).map(|k| char::from(b'a' + k as u8)).collect();
            let v = super::Value::str(&text);
            assert!(matches!(v, super::Value::Short(_)), "length {n}");
            // SAFETY: a value is two words, a short string's all inline.
            let raw: [u8; 16] = unsafe { std::mem::transmute_copy(&v) };
            assert_eq!(raw[0], TAG_SHORT, "length {n}");
            assert_eq!(raw[SHORT_LEN_OFF] as usize, n, "length {n}");
            assert_eq!(&raw[SHORT_BYTES_OFF..SHORT_BYTES_OFF + n], text.as_bytes());
        }
    }

    /// `String#==`'s one definition sees the bytes, whichever form holds
    /// them: a short string kept as `Str` equals its `Short` form.
    #[test]
    fn string_equal_across_forms() {
        use crate::natives::string::equal;
        let long = super::Value::Str(crate::rc::Rc::from("ab"));
        assert!(equal("ab", &long));
        assert!(equal("ab", &super::Value::str("ab")));
        assert!(!equal("ab", &super::Value::str("a")));
        assert!(!equal("ab", &super::Value::Int(1)));
        assert!(!equal("ab", &super::Value::Nil));
    }

    /// A class `name` with fields of the declared types `fields`.
    fn class(name: &str, fields: &[&str]) -> quarz_ir::RtClass {
        quarz_ir::RtClass {
            name: name.to_string(),
            applied: Vec::new(),
            kind: quarz_ir::RtClassKind::Class,
            superclass: None,
            ancestors: Vec::new(),
            lookup: Vec::new(),
            fields: fields
                .iter()
                .enumerate()
                .map(|(i, ty)| quarz_ir::RtField {
                    name: format!("f{i}"),
                    default: None,
                    ty: Some(ty.to_string()),
                    classes: Vec::new(),
                })
                .collect(),
            ivars: Vec::new(),
            inherited_inits: Vec::new(),
            with_init: None,
            methods: Default::default(),
            singleton_methods: Default::default(),
            class_side: Vec::new(),
            built_by_runtime: false,
            raisable_by_native: false,
            members: Default::default(),
            variants: Vec::new(),
            variant_of: None,
            structural: false,
            key_methods: (None, None),
            is_exception: false,
            is_abstract: false,
            generic: false,
            objects: true,
            file: 1,
            cog: None,
        }
    }

    /// A program running on one thread makes its objects with its own
    /// classes' layouts, whatever another program publishes on another
    /// thread meanwhile (#502: one process-wide table let a program's
    /// class id name another program's class).
    #[test]
    fn each_thread_makes_objects_with_its_programs_layouts() {
        // Class 0 of this program: a word field (not a cycle candidate;
        // the layout of an unregistered class would be a value slot and a
        // candidate).
        super::register_layouts(&[class("Counter", &["Int"])]);
        let mine = super::layout_for(0, 1);
        assert!(!mine.cyclic);
        assert_ne!(mine.kinds, super::FieldLayout::values(1).kinds);
        // Another program on another thread: class 0 has a field that may
        // lead back, a value slot.
        std::thread::spawn(|| {
            super::register_layouts(&[class("Node", &["Node?"])]);
            assert!(super::layout_for(0, 1).cyclic);
        })
        .join()
        .unwrap();
        // This thread's objects keep this program's layout.
        let after = super::layout_for(0, 1);
        assert!(std::ptr::eq(mine, after));
        assert!(!after.cyclic);
    }

    /// `Object::with_nil_fields` makes the object `Object::new` makes
    /// from nils (#1000): every field reads nil, word fields (`Int`,
    /// `Float`, `Bool`) and value fields (`Int?`, `String`) alike, and a
    /// later store and read round-trip the same on both, a value that
    /// goes aside (`INT_MARK`) and a nil again included.
    #[test]
    fn nil_fields_are_those_of_an_object_made_from_nils() {
        use super::{Object, Value, INT_MARK};
        super::register_layouts(&[class("W", &["Int", "Float", "Bool", "Int?", "String"])]);
        let n = 5;
        let direct = Object::with_nil_fields(0, n);
        let from_nils = Object::new(0, smallvec::smallvec![Value::Nil; n]);
        let shown = |o: &Object| -> Vec<String> {
            (0..n)
                .map(|i| format!("{:?}", o.field(i).unwrap()))
                .collect()
        };
        assert!(
            shown(&direct).iter().all(|f| f == "Nil"),
            "{:?}",
            shown(&direct)
        );
        assert_eq!(shown(&direct), shown(&from_nils));
        let values = || {
            vec![
                Value::Int(7),
                Value::Float(1.5),
                Value::Bool(true),
                Value::Int(3),
                Value::Nil,
            ]
        };
        for o in [&direct, &from_nils] {
            for (i, v) in values().into_iter().enumerate() {
                o.set_field(i, v);
            }
        }
        assert_eq!(shown(&direct), shown(&from_nils));
        assert_eq!(
            shown(&direct)[..4],
            ["Int(7)", "Float(1.5)", "Bool(true)", "Int(3)"]
        );
        // A value the word cannot hold goes aside, and a nil comes back.
        for o in [&direct, &from_nils] {
            o.set_field(0, Value::Int(INT_MARK));
            o.set_field(1, Value::Nil);
        }
        assert_eq!(shown(&direct), shown(&from_nils));
        assert_eq!(
            shown(&direct)[..2],
            [format!("Int({INT_MARK})"), "Nil".to_string()]
        );
    }

    #[test]
    fn field_types_that_cannot_lead_back() {
        for ty in [
            "Int",
            "String?",
            "Array[Int]",
            "Hash[String, Array[Symbol]]",
            "[Int, String]",
            "Int | String",
            "Array[Int | String]",
            "Hash[String, Int | Symbol]",
        ] {
            assert!(acyclic_type(ty), "{ty}");
        }
        for ty in [
            "Node",
            "Node?",
            "Array[Node]",
            "Int | Node",
            "Array[Int | Node]",
            "(Int) -> Int",
            "(Array[Int]) -> Café",
            "Array[",
            "Object",
        ] {
            assert!(!acyclic_type(ty), "{ty}");
        }
    }
}

#[cfg(test)]
mod secret_tests {
    use super::*;

    /// `wipe` zeroes the buffer it keeps; the drop of the last reference
    /// runs the same clear (`clear_bytes`), on whichever thread drops it.
    #[test]
    fn a_secret_is_cleared_on_wipe_and_on_its_last_release() {
        let s = SecretBytes::new(b"hunter2".to_vec());
        assert!(!s.all_zero());
        s.wipe();
        assert!(s.wiped() && s.all_zero());
        assert_eq!(s.with(|b| b.len()), None);
        assert_eq!(s.size(), 7);

        let before = clears();
        drop(SecretBytes::new(b"hunter2".to_vec()));
        assert_eq!(clears(), before + 1);

        // Shared, then released by another thread.
        let v = Value::Secret(Rc::new(SecretVal::Bytes(SecretBytes::new(b"k".to_vec()))));
        let shared = SharedValue::new(v.clone());
        drop(v);
        let here = clears();
        let there = std::thread::spawn(move || {
            let before = clears();
            drop(shared);
            clears() - before
        })
        .join()
        .unwrap();
        assert_eq!((there, clears()), (1, here));
    }

    /// A key whose drop (its clear) is counted.
    struct Counted(std::sync::Arc<std::sync::atomic::AtomicUsize>, u8);
    impl Drop for Counted {
        fn drop(&mut self) {
            self.0.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        }
    }
    impl KeyMaterial for Counted {
        fn same_key(&self, other: &dyn KeyMaterial) -> bool {
            other
                .as_any()
                .downcast_ref::<Counted>()
                .is_some_and(|o| o.1 == self.1)
        }
        fn as_any(&self) -> &dyn std::any::Any {
            self
        }
    }

    /// `wipe` with no operation in flight drops (clears) the key at once;
    /// with one in flight (a snapshot held), when that one ends, not
    /// before; `wiped` is true at once either way, and a new use gets
    /// nothing.
    #[test]
    fn a_key_is_cleared_when_wiped_or_when_the_operation_in_flight_ends() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        use std::sync::Arc;
        let drops = Arc::new(AtomicUsize::new(0));
        let cell = KeyCell::new(KeyKind::Aes, 256, Arc::new(Counted(drops.clone(), 1)));
        cell.wipe();
        assert_eq!(drops.load(Ordering::SeqCst), 1);
        assert!(cell.wiped() && cell.get().is_none());
        assert_eq!(cell.bits(), 256);

        let cell = KeyCell::new(KeyKind::Aes, 256, Arc::new(Counted(drops.clone(), 1)));
        let in_flight = cell.get().unwrap();
        cell.wipe();
        assert!(cell.wiped() && cell.get().is_none());
        assert_eq!(drops.load(Ordering::SeqCst), 1);
        drop(in_flight);
        assert_eq!(drops.load(Ordering::SeqCst), 2);

        // Dropped with the value when never wiped.
        drop(KeyCell::new(
            KeyKind::Aes,
            256,
            Arc::new(Counted(drops.clone(), 1)),
        ));
        assert_eq!(drops.load(Ordering::SeqCst), 3);
    }

    #[test]
    fn keys_compare_by_key_and_not_once_wiped() {
        use std::sync::atomic::AtomicUsize;
        use std::sync::Arc;
        let d = Arc::new(AtomicUsize::new(0));
        let new = |n| {
            Rc::new(SecretVal::Key(KeyCell::new(
                KeyKind::Aes,
                128,
                Arc::new(Counted(d.clone(), n)),
            )))
        };
        let (a, b, c) = (new(1), new(1), new(2));
        assert!(SecretVal::same_contents(&a, &b));
        assert!(!SecretVal::same_contents(&a, &c));
        let SecretVal::Key(k) = &*b else {
            unreachable!()
        };
        k.wipe();
        assert!(!SecretVal::same_contents(&a, &b));
        assert!(SecretVal::same_contents(&b, &b));
        assert_eq!(KeyCell::equal(k, k), None);
    }

    #[test]
    fn secrets_compare_by_contents_in_constant_time() {
        let new = |b: &[u8]| Rc::new(SecretVal::Bytes(SecretBytes::new(b.to_vec())));
        let (a, b, c) = (new(b"same"), new(b"same"), new(b"diff"));
        assert!(SecretVal::same_contents(&a, &b));
        assert!(SecretVal::same_contents(&b, &a));
        assert!(!SecretVal::same_contents(&a, &c));
        assert!(SecretVal::same_contents(&a, &a));
        let (SecretVal::Bytes(x), SecretVal::Bytes(y)) = (&*a, &*b) else {
            unreachable!()
        };
        assert_eq!(SecretBytes::equal(x, x), Some(true));
        y.wipe();
        assert!(!SecretVal::same_contents(&a, &b));
        assert!(SecretVal::same_contents(&b, &b));
        assert_eq!(SecretBytes::equal(y, y), None);
        assert_eq!(SecretBytes::equal(x, y), None);
        assert!(constant_time_eq(b"", b""));
        assert!(!constant_time_eq(b"a", b"ab"));
    }
}
