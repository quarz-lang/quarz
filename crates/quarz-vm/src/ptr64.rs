//! `Ptr64`: a pointer-sized value in a slot of 8 bytes on every target, so
//! that the structs compiled code reads by offset have one layout on 64-bit
//! and 32-bit targets alike (#1680).
//!
//! On a 32-bit target the slot is the value, then 4 bytes of padding that
//! nothing writes: compiled code loads, stores and compares such a slot
//! only at the pointer's width, and never reads its upper half (#1680,
//! decided (n) (i)).

use std::ops::{Deref, DerefMut};

/// A pointer-sized `T` (a pointer, a reference, a `Cell` or an atomic of
/// one) in an 8-byte, 8-aligned slot (see the module comment).
#[repr(C)]
#[cfg_attr(target_pointer_width = "32", repr(align(8)))]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Ptr64<T>(pub T);

impl<T> Ptr64<T> {
    #[inline(always)]
    pub const fn new(value: T) -> Ptr64<T> {
        Ptr64(value)
    }
}

impl<T> Deref for Ptr64<T> {
    type Target = T;

    #[inline(always)]
    fn deref(&self) -> &T {
        &self.0
    }
}

impl<T> DerefMut for Ptr64<T> {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut T {
        &mut self.0
    }
}

const _: () = {
    assert!(std::mem::size_of::<Ptr64<*const u8>>() == 8);
    assert!(std::mem::align_of::<Ptr64<*const u8>>() == 8);
    assert!(std::mem::size_of::<Ptr64<std::cell::Cell<*const u8>>>() == 8);
    assert!(std::mem::size_of::<Ptr64<std::sync::atomic::AtomicPtr<u8>>>() == 8);
};
