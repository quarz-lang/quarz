//! Why the lowering makes a call by name for a program the checker
//! accepted (#1333's plan, step 2: the count; `quarz_ir::by_name`). One
//! category per site, decided by `FnBuilder::by_name_category`; the
//! categories are the steps that will each remove theirs.

/// The category of a call made by name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ByName {
    /// The call is on a dead path: its node typed `Nothing` (`x && x.m`
    /// with `x` narrowed to `Nil`, a call after `raise`, `&.` on `Nil`).
    DeadContext,
    /// A union receiver whose members answer with different methods
    /// (`Output::dynamic_calls`).
    Dynamic,
    /// Checks of the call (a block's, once per type) that disagree, or
    /// members a class test cannot tell apart (`Output::union_conflicts`).
    Conflict,
    /// No method recorded for an accepted call.
    Unresolved,
    /// A compound assignment's read (`f.w` in `f.w += 1`) with no method
    /// recorded (`Output::op_getters`).
    OpReader,
    /// A compound assignment's operator on checks that found different
    /// natives, or by the receiver's type.
    OpOperator,
    /// A compound assignment's writer with no method recorded.
    OpWriter,
    /// An attribute writer in a multiple assignment (`a.x, b = 1, 2`).
    MultiAssignWriter,
    /// `recv.:name` without a method recorded.
    MethodRef,
    /// `&:name` without a method or table recorded.
    SymbolProc,
    /// A by-name call whose site did not say why (a site to name).
    Other,
}

impl ByName {
    pub fn as_str(self) -> &'static str {
        match self {
            ByName::DeadContext => "dead-context",
            ByName::Dynamic => "dynamic",
            ByName::Conflict => "conflict",
            ByName::Unresolved => "unresolved",
            ByName::OpReader => "op-reader",
            ByName::OpOperator => "op-operator",
            ByName::OpWriter => "op-writer",
            ByName::MultiAssignWriter => "multi-assign-writer",
            ByName::MethodRef => "method-ref",
            ByName::SymbolProc => "symbol-proc",
            ByName::Other => "other",
        }
    }
}

/// A site the lowering made, kept for `QUARZ_BY_NAME=strict`: the file's
/// name, the line, the method's name and the category.
#[derive(Clone, Debug)]
pub struct Site {
    pub file: String,
    pub line: u32,
    pub col: u32,
    pub name: String,
    pub why: ByName,
}
