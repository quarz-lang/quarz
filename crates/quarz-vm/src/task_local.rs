//! `Task::Local`'s bindings (#1213, docs/04): what `with` binds for its
//! block, on the current task, read by `value`.
//!
//! The bindings are an immutable list, innermost first: `with` puts a
//! node in front for its block and puts back the head it found when the
//! block ends, however it ends (`Task::Local#with`). No node is ever
//! written, so a child task given the head at its spawn keeps seeing
//! what was bound then, whatever its parent binds later.
//!
//! The running task's head is in its worker's `Interp`
//! (`Interp::bindings`): `value` and `with` touch only that cell. While
//! the task is not running, it is in the task's handle
//! (`TaskHandle::bindings`), moved there and back in
//! `Interp::resume_task`.
//!
//! A node `with` made and got back unshared, when its block ended, is
//! kept for the next `with` on the same thread (`unbind`, `bind`,
//! #1234): its allocation is reused instead of being freed and made
//! again. A node a spawned task inherited is marked shared (`inherit`)
//! and is never kept: it is freed as any other.

use crate::rc::Rc;
use crate::value::Value;

/// One binding: the key's id (`Task::Local`'s `@id`), its value, and the
/// bindings around it.
pub struct Bind {
    pub key: i64,
    pub value: Value,
    pub next: Bindings,
}

/// A task's bindings: `None` when nothing is bound (every key reads its
/// default).
pub type Bindings = Option<Rc<Bind>>;

/// How many nodes a thread keeps for reuse: the depth of nested `with`s
/// that reuse covers.
const KEPT: usize = 16;

thread_local! {
    /// This thread's nodes kept for reuse (`unbind`): each local, the
    /// only reference to its allocation, its value `nil` and no next.
    static FREE: std::cell::RefCell<Vec<Rc<Bind>>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// `head` with `key` bound to `value` in front: the task's own node (a
/// count of its own), marked shared when a spawned task inherits it
/// (`inherit`). A node kept by `unbind` is reused when there is one.
pub fn bind(head: &Bindings, key: i64, value: Value) -> Bindings {
    if let Some(mut node) = FREE.with(|f| f.borrow_mut().pop()) {
        if let Some(b) = Rc::get_mut(&mut node) {
            b.key = key;
            b.value = value;
            b.next = head.clone();
            return Some(node);
        }
    }
    Some(Rc::new(Bind {
        key,
        value,
        next: head.clone(),
    }))
}

/// The node `with` put in front, given back when its block ended: kept
/// for the next `bind` on this thread when nothing else holds it and it
/// was never shared (a spawned task's bindings, `inherit`), else dropped
/// as before. Its value and next are let go first, here, when the `with`
/// ends (a value's `deinitialize` runs now, not when the node is reused),
/// and outside the pool's borrow (dropping a value may run code that
/// binds again): a kept node holds `nil` and no next, nothing of its
/// `with`.
pub fn unbind(node: Bindings) {
    let Some(mut node) = node else {
        return;
    };
    if Rc::is_shared(&node) {
        return;
    }
    let Some(b) = Rc::get_mut(&mut node) else {
        return;
    };
    let value = std::mem::replace(&mut b.value, Value::Nil);
    let next = b.next.take();
    drop(value);
    drop(next);
    FREE.with(|f| {
        let mut f = f.borrow_mut();
        if f.len() < KEPT {
            f.push(node);
        }
    });
}

/// The innermost binding of `key` in `head`, if any.
pub fn lookup(head: &Bindings, key: i64) -> Option<&Value> {
    let mut at = head.as_deref();
    while let Some(b) = at {
        if b.key == key {
            return Some(&b.value);
        }
        at = b.next.as_deref();
    }
    None
}

/// The bindings a spawned task starts with: `head`, its nodes and their
/// values marked shared (the child may run on another worker), as a
/// spawned block's captures are (`Value::share`). The walk stops at a
/// node shared already: everything below it was marked with it.
pub fn inherit(head: &Bindings) -> Bindings {
    let mut at = head.as_ref();
    while let Some(node) = at {
        if !Rc::mark_shared(node) {
            break;
        }
        node.value.share();
        at = node.next.as_ref();
    }
    head.clone()
}
