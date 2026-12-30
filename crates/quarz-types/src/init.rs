//! Definite initialization of fields.
//!
//! A *required* field (a declared type that does not admit `nil`, and no
//! default) must be assigned on every path through `initialize`, and the
//! new object must not be used before all of them are: no `self`, no
//! call on the implicit receiver (but to a built-in `Kernel` function,
//! which takes no `self`: a native method on `self` may read its fields
//! too),
//! no read of a field that is not assigned yet. `raise`, and a call of a
//! method whose result type is `Nothing` (`exit`, `abort`; not one `&.`
//! may skip), ends a path. A
//! field's default does not use the object at all. A subclass assigns
//! its own required fields before `super`, which assigns the inherited
//! ones (so a method the superclass's `initialize` calls, and the
//! subclass overrides, sees them). Hence a field's value always has the
//! field's declared type, which compiled code relies on.
//!
//! A field declared without `var` is not assigned once the object may
//! have left `initialize` (#1423, decided 2026-12-04): that rule is the
//! checker's, in its own flow state (`Env::left`, #1550). `Leave` and
//! `LeftError` here are its vocabulary. Definite assignment is followed
//! in the same flow state too (#1560): the state is the checker's
//! (`InitSt`, in its snapshots), the facts and records `InitScope`'s.

use std::collections::BTreeSet;

use quarz_syntax::ast::*;
use quarz_syntax::Span;

use crate::types::MethodId;

/// Assigned fields at a point; `None` once control cannot reach it.
/// It also holds `NO_SUPER` while `super` has been called on no path to
/// the point (joins intersect, so it stays only where no path called it).
pub(crate) type St = Option<BTreeSet<String>>;

/// In a state: no path to the point called `super` (no field name).
pub(crate) const NO_SUPER: &str = "\0super";

/// Two paths' states joined: what both assigned (`None`, an unreachable
/// path, adds nothing).
pub(crate) fn join(a: St, b: St) -> St {
    match (a, b) {
        (None, x) | (x, None) => x,
        (Some(a), Some(b)) => Some(a.intersection(&b).cloned().collect()),
    }
}

/// `st` where `super` may have been called.
pub(crate) fn called(st: St) -> St {
    st.map(|mut s| {
        s.remove(NO_SUPER);
        s
    })
}

/// Definite assignment followed in the checker's flow (#1560): the
/// method's facts and what its check found, the state itself being the
/// flow state's (`Checker`'s `InitSt`). Set where `initialize`, the block
/// given to `def_initialize`, a field's default or `deinitialize` is
/// checked.
#[derive(Clone, Debug)]
pub(crate) struct InitScope {
    /// Every required field, own and inherited; the class's own.
    pub required: BTreeSet<String>,
    pub own: BTreeSet<String>,
    /// `initialize` or `deinitialize`, for messages.
    pub what: &'static str,
    /// Checking a field's default, where the object is not usable.
    pub in_default: bool,
    /// Checking a default in the header of a `data` type or a variant: a
    /// default of the constructor's parameter, run before any field is
    /// stored, so that reading a field is a use of the object (#2285).
    pub header_default: bool,
    /// The `super` calls seen, the `while` loops around, and the `rescue`
    /// clauses being checked (whether their `begin` body may have called
    /// `super`, and whether none was called on entering).
    pub supers: u32,
    pub loops: u32,
    pub rescues: Vec<(bool, bool)>,
    /// The states where the lifted block's top-level `next`s leave it.
    pub nexts: Option<St>,
    /// The `break`s and `next`s of each `while` around, joined.
    pub exits: Vec<St>,
    /// The implicit calls with a block being checked (their ids and
    /// places): the call uses the object before its block runs.
    pub calls: Vec<(NodeId, Span)>,
    /// The errors found, each with the field it says is unassigned.
    pub errors: Vec<(String, Span, Option<String>)>,
    /// The expressions after which the object becomes usable.
    pub usable_after: Vec<NodeId>,
    pub usable_on_entry: bool,
    /// The "used before" errors reported (one each is enough).
    pub reported: Vec<&'static str>,
}

/// Where an `InitScope`'s records stood, to rewind a check given up to.
#[derive(Clone, Debug)]
pub(crate) struct InitMark {
    errors: usize,
    usable_after: usize,
    reported: Vec<&'static str>,
    supers: u32,
    nexts: Option<St>,
    exits: Vec<St>,
}

impl InitScope {
    pub fn new(required: BTreeSet<String>, own: BTreeSet<String>, what: &'static str) -> Self {
        InitScope {
            required,
            own,
            what,
            in_default: false,
            header_default: false,
            supers: 0,
            loops: 0,
            rescues: Vec::new(),
            nexts: None,
            exits: Vec::new(),
            calls: Vec::new(),
            errors: Vec::new(),
            usable_after: Vec::new(),
            usable_on_entry: false,
            reported: Vec::new(),
        }
    }

    pub fn mark(&self) -> InitMark {
        InitMark {
            errors: self.errors.len(),
            usable_after: self.usable_after.len(),
            reported: self.reported.clone(),
            supers: self.supers,
            nexts: self.nexts.clone(),
            exits: self.exits.clone(),
        }
    }

    pub fn rewind(&mut self, m: &InitMark) {
        self.errors.truncate(m.errors);
        self.usable_after.truncate(m.usable_after);
        self.reported = m.reported.clone();
        self.supers = m.supers;
        self.nexts = m.nexts.clone();
        self.exits = m.exits.clone();
    }

    /// Whether every required field is assigned (where control reaches).
    pub fn complete(&self, st: &St) -> bool {
        st.is_some() && self.missing(st, &self.required).is_none()
    }

    pub fn missing(&self, st: &St, of: &BTreeSet<String>) -> Option<String> {
        let s = st.as_ref()?;
        of.iter().find(|f| !s.contains(*f)).cloned()
    }

    pub fn check_complete(&mut self, st: &St, span: Span, what: &str) {
        if let Some(f) = self.missing(st, &self.required) {
            self.errors
                .push((format!("field `@{f}` {what}"), span, Some(f.clone())));
        }
    }

    /// A use of the object at `span`.
    pub fn self_use(&mut self, st: &St, span: Span) {
        if self.reported.contains(&"self") {
            return;
        }
        if self.in_default {
            if st.is_some() {
                self.reported.push("self");
                self.errors.push((
                    "a field's default cannot use the object".to_string(),
                    span,
                    None,
                ));
            }
            return;
        }
        if let Some(f) = self.missing(st, &self.required) {
            self.reported.push("self");
            self.errors.push((
                format!("the object is used before field `@{f}` is assigned"),
                span,
                None,
            ));
        }
    }

    /// A read of field `name` at `span`.
    pub fn read(&mut self, st: &St, name: &str, span: Span) {
        if self.header_default {
            return self.self_use(st, span);
        }
        if self.required.contains(name)
            && st.as_ref().is_some_and(|s| !s.contains(name))
            && !self.reported.contains(&"read")
        {
            self.reported.push("read");
            self.errors.push((
                format!("field `@{name}` is read before it is assigned"),
                span,
                None,
            ));
        }
    }

    /// `st`, or, when a `super` was seen since `supers`, `st` where it
    /// may have been called.
    pub fn since(&self, st: St, supers: u32) -> St {
        if self.supers != supers {
            called(st)
        } else {
            st
        }
    }
}

/// How the object may leave `initialize`, for the note at the place.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Leave {
    /// An explicit `self`.
    SelfRef,
    /// A call of the method of this name on the implicit receiver (the
    /// method, when the call resolved to one).
    Call(String, Option<MethodId>),
    /// `super`.
    Super,
    /// A closure that may run later and uses the object.
    Closure,
}

/// A field assigned after the object may have left (the checker's leave rule):
/// the field, the assignment, and the first place it may have left.
#[derive(Clone, Debug)]
pub struct LeftError {
    /// The field, or none for a `super` that assigns the inherited
    /// fields after the object may have left.
    pub field: Option<String>,
    pub at: Span,
    pub leave: Span,
    pub kind: Leave,
}
