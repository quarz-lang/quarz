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
//! have left `initialize` (#1423, decided 2026-12-04), so that a method
//! running meanwhile, in a task or called from `initialize`, never sees
//! it change under a narrowing. The object leaves at an explicit `self`
//! (but `self.class`), a call on the implicit receiver that uses the
//! object (`uses_self`), `super`, and a closure that may run later (a
//! lambda, a block given to a method that may keep it) and uses the
//! object. Each leave is a marker in the state (`LEFT`), kept on a join
//! when a path has it: "may have left on some path".

use rustc_hash::FxHashSet as HashSet;
use std::collections::BTreeSet;

use quarz_syntax::ast::*;
use quarz_syntax::token::OpAssign;
use quarz_syntax::Span;

use crate::check::CallTarget;
use crate::types::MethodId;

/// Assigned fields at a point; `None` once control cannot reach it.
/// It also holds `NO_SUPER` while `super` has been called on no path to
/// the point (joins intersect, so it stays only where no path called it).
type St = Option<BTreeSet<String>>;

/// In a state: no path to the point called `super` (no field name).
const NO_SUPER: &str = "\0super";

/// In a state, followed by an index into `InitCheck::leaves`: a path to
/// the point lets the object leave there (joins keep it).
const LEFT: &str = "\0left:";

/// How the object may leave `initialize`, for the note at the place.
#[derive(Clone, Debug, PartialEq, Eq)]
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

/// A field assigned after the object may have left (`InitCheck::left`):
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

pub struct InitCheck<'a> {
    /// Every required field, own and inherited.
    pub required: &'a BTreeSet<String>,
    /// The class's own required fields.
    pub own: &'a BTreeSet<String>,
    pub calls: &'a dyn Fn(NodeId) -> Option<CallTarget>,
    /// Whether calling `method` on the implicit receiver uses the object
    /// (anything but a built-in `Kernel` function).
    pub uses_self: &'a dyn Fn(MethodId) -> bool,
    /// Whether `method`'s result type is `Nothing`: control does not get
    /// past a call of it.
    pub diverges: &'a dyn Fn(MethodId) -> bool,
    /// The errors, each with the field it says is unassigned, if one (for
    /// the checker's note naming the field's declaration, #513).
    pub errors: Vec<(String, Span, Option<String>)>,
    /// The assignments and `super` calls after which the object becomes
    /// usable (every required field assigned) on some path, and whether
    /// it is from the start (after the parameters).
    pub usable_after: Vec<NodeId>,
    pub usable_on_entry: bool,
    /// Checking a field's default, where the object is not usable.
    in_default: bool,
    /// For each enclosing loop or block (innermost last): the states
    /// where a `break` or `next` leaves it (joined).
    exits: Vec<St>,
    /// Lambdas around the expression: a `return` there leaves the
    /// innermost one, not `initialize`.
    lambdas: u32,
    /// One "used before" error is enough.
    reported: HashSet<&'static str>,
    /// The method checked, for messages: `initialize`, or `deinitialize`
    /// (checked for its `super` only, with no field required).
    pub what: &'static str,
    /// The `super` calls seen so far, and the `while` loops around the
    /// expression: `super` runs the parent's once (docs/01 §3).
    supers: u32,
    loops: u32,
    /// For each `rescue` clause being checked (innermost last): whether
    /// its `begin` body may have called `super`, which a `retry` would
    /// call again, and whether no `super` was called on entering the
    /// clause (one the clause calls before a `retry` runs again too).
    rescues: Vec<(bool, bool)>,
    /// The `super` calls seen when the pattern being checked began
    /// (`pattern_st`): one of its expressions sees those after as called.
    pattern_supers: u32,
    /// The fields declared without `var`, which may not be assigned once
    /// the object may have left; none where that is not checked (a
    /// field's default, `deinitialize`).
    pub immutable: Option<&'a BTreeSet<String>>,
    /// Whether `method` may keep the block it is given
    /// (`Method::may_keep_block`): a block given to it may run later.
    pub keeps_block: &'a dyn Fn(MethodId) -> bool,
    /// Whether the block given to the call `id` is checked with another
    /// receiver as its `self` (`Output::receiver_blocks`: `T.() -> R`,
    /// `instance_exec`'s).
    pub receiver_block: &'a dyn Fn(NodeId) -> bool,
    /// For a call on the implicit receiver inside blocks with another
    /// receiver that the checker sent to an enclosing `self`
    /// (`Output::outer_self_calls`), how many of those blocks out
    /// (`Output::outer_self_depths`; `None` past the outermost).
    pub outer_self: &'a dyn Fn(NodeId) -> Option<Option<u32>>,
    /// The blocks with another receiver around the point.
    receivers: u32,
    /// The block given to `super` being walked, until a use of the object
    /// in it is found.
    super_block: Option<Span>,
    /// The blocks given to `super` that use the object: the block, and
    /// the first use.
    pub super_uses: Vec<(Span, Span)>,
    /// Whether the superclass's `initialize` assigns a field without
    /// `var` (`super` then may not run once the object may have left).
    pub super_assigns: bool,
    /// The places the object may leave, in the order the walk meets
    /// them (`LEFT` markers index them).
    leaves: Vec<(Span, Leave)>,
    /// The fields assigned after the object may have left, one per field.
    pub left: Vec<LeftError>,
    /// For each enclosing closure that may run later (innermost last):
    /// where it is written, and whether it uses the object.
    late: Vec<(Span, bool)>,
    /// A `retry` seen in the rescue clauses being checked.
    retried: bool,
}

impl<'a> InitCheck<'a> {
    pub fn new(
        required: &'a BTreeSet<String>,
        own: &'a BTreeSet<String>,
        calls: &'a dyn Fn(NodeId) -> Option<CallTarget>,
        uses_self: &'a dyn Fn(MethodId) -> bool,
        diverges: &'a dyn Fn(MethodId) -> bool,
    ) -> Self {
        InitCheck {
            required,
            own,
            calls,
            uses_self,
            diverges,
            errors: Vec::new(),
            usable_after: Vec::new(),
            usable_on_entry: false,
            in_default: false,
            exits: Vec::new(),
            lambdas: 0,
            reported: HashSet::default(),
            what: "initialize",
            supers: 0,
            loops: 0,
            rescues: Vec::new(),
            pattern_supers: 0,
            immutable: None,
            keeps_block: &|_| false,
            receiver_block: &|_| false,
            outer_self: &|_| None,
            receivers: 0,
            super_block: None,
            super_uses: Vec::new(),
            super_assigns: false,
            leaves: Vec::new(),
            left: Vec::new(),
            late: Vec::new(),
            retried: false,
        }
    }

    /// Check `initialize`: `params` are its parameters in order (a
    /// default to evaluate, the field a `@x` parameter assigns).
    pub fn method(
        &mut self,
        params: &[(Option<&Expr>, Option<String>)],
        body: &[Expr],
        span: Span,
    ) {
        let mut st: St = Some(BTreeSet::from([NO_SUPER.to_string()]));
        // A default runs only when its argument is left out: what it
        // assigns does not count, nor is the object usable after it (it
        // runs before `initialize` proper, as Swift's default arguments).
        // The `@x` parameters are assigned after all the parameters.
        let noted = self.usable_after.len();
        let supers = self.supers;
        for (default, _) in params {
            if let Some(d) = default {
                // (After another default's `super`, as called.)
                let at = self.since(&st, supers);
                self.expr(d, at);
            }
        }
        // (A `super` in a default may have run before the body, and the
        // object may have left in one.)
        if self.supers != supers {
            st = Self::called(st);
        }
        st = self.left_since(st, 0);
        self.usable_after.truncate(noted);
        for f in params.iter().filter_map(|(_, f)| f.as_ref()) {
            self.check_left(f, &st, span);
        }
        if let Some(s) = st.as_mut() {
            s.extend(params.iter().filter_map(|(_, f)| f.clone()));
        }
        self.usable_on_entry = self.complete(&st);
        let st = self.body(body, st);
        self.check_complete(
            &st,
            span,
            "is not assigned on every path through `initialize`",
        );
    }

    /// Check a block given to `def_initialize` (docs/14 §5), the body of
    /// an `initialize` whose parameters assign no field: a `next` at its
    /// top level ends it, as a `return` would a written one.
    pub fn lifted_block(&mut self, body: &[Expr], span: Span) {
        let st: St = Some(BTreeSet::from([NO_SUPER.to_string()]));
        self.usable_on_entry = self.complete(&st);
        self.exits.push(None);
        let end = self.body(body, st);
        let nexts = self.exits.pop().flatten();
        let st = Self::join(end, nexts);
        self.check_complete(
            &st,
            span,
            "is not assigned on every path through the generated `initialize`",
        );
    }

    /// Check a field's default, run when the fields in `set` are: it may
    /// read those, and not use the object otherwise (docs/01 §3), even
    /// once it has assigned every field.
    pub fn default(&mut self, e: &Expr, set: &[String]) {
        self.in_default = true;
        self.expr(e, Some(set.iter().cloned().collect()));
    }

    /// Whether every required field is assigned (at a point control
    /// reaches).
    fn complete(&self, st: &St) -> bool {
        st.is_some() && self.missing(st, self.required).is_none()
    }

    fn missing(&self, st: &St, of: &BTreeSet<String>) -> Option<String> {
        let s = st.as_ref()?;
        of.iter().find(|f| !s.contains(*f)).cloned()
    }

    fn check_complete(&mut self, st: &St, span: Span, what: &str) {
        if let Some(f) = self.missing(st, self.required) {
            self.errors
                .push((format!("field `@{f}` {what}"), span, Some(f.clone())));
        }
    }

    fn self_use(&mut self, st: &St, span: Span) {
        if self.reported.contains("self") {
            return;
        }
        if self.in_default {
            if st.is_some() {
                self.reported.insert("self");
                self.errors.push((
                    "a field's default cannot use the object".to_string(),
                    span,
                    None,
                ));
            }
            return;
        }
        if let Some(f) = self.missing(st, self.required) {
            self.reported.insert("self");
            self.errors.push((
                format!("the object is used before field `@{f}` is assigned"),
                span,
                None,
            ));
        }
    }

    fn body(&mut self, es: &[Expr], mut st: St) -> St {
        for e in es {
            st = self.expr(e, st);
        }
        st
    }

    fn args(&mut self, args: &[Arg], mut st: St) -> St {
        for a in args {
            st = match a {
                Arg::Positional(e)
                | Arg::Splat(e)
                | Arg::DoubleSplat(e)
                | Arg::BlockPass(e)
                | Arg::Keyword { value: e, .. } => self.expr(e, st),
                // (It reads the parameters.)
                Arg::Forward { .. } => st,
            };
        }
        st
    }

    fn parts(&mut self, parts: &[StrPart], mut st: St) -> St {
        for p in parts {
            if let StrPart::Interp(e) = p {
                st = self.expr(e, st);
            }
        }
        st
    }

    /// A block may run at any later time, or never: what it uses is
    /// checked against the state where it is written, what it assigns
    /// does not count. The state after it: a closure that may run later
    /// (`late`) and uses the object lets it leave where it is written;
    /// one run at once may have let it leave inside, and may run again
    /// (walked a second time from there, for what it assigns after).
    fn block(&mut self, b: &Block, st: St, late: bool) -> St {
        self.block_with(b, st, late, false)
    }

    /// `block`, for a block whose `self` is another object when
    /// `receiver` (`T.() -> R`, `instance_exec`'s).
    fn block_with(&mut self, b: &Block, st: St, late: bool, receiver: bool) -> St {
        self.receivers += receiver as u32;
        let st = self.block_inner(b, st, late);
        self.receivers -= receiver as u32;
        st
    }

    fn block_inner(&mut self, b: &Block, st: St, late: bool) -> St {
        let from = self.leaves.len();
        // Its `next` and `break` leave the block, not a loop around it.
        self.exits.push(None);
        if late {
            self.late.push((b.span, false));
        }
        self.block_body(b, &st);
        let used = late && self.late.pop().is_some_and(|(_, used)| used);
        self.exits.pop();
        if used {
            // (Inside a block with another receiver, the closure is that
            // one's, but uses the object through what it reaches of it.)
            // (Any enclosing closure that may run later uses it too.)
            self.use_object(b.span);
            return self.leave(st, b.span, Leave::Closure);
        }
        if late || self.leaves.len() == from {
            return st;
        }
        let again = self.left_since(st.clone(), from);
        self.walk_again(|c| {
            c.exits.push(None);
            c.block_body(b, &again);
            c.exits.pop();
        });
        self.left_since(st, from)
    }

    /// Whether a block given to the call `id` may run later: a lambda's,
    /// or one given to a method that may keep it (a task's), or to a call
    /// not resolved to a method that does not (a constructor's
    /// `initialize` is asked as a method).
    fn late_block(&self, id: NodeId) -> bool {
        match (self.calls)(id) {
            Some(CallTarget::Method { method }) | Some(CallTarget::Super { method }) => {
                (self.keeps_block)(method)
            }
            Some(CallTarget::Constructor { init, .. }) => {
                init.is_some_and(|m| (self.keeps_block)(m))
            }
            Some(CallTarget::InstanceExec) => false,
            _ => true,
        }
    }

    /// Whether a call on the implicit receiver at `id` is a call on the
    /// object: outside blocks with another receiver, or sent past all of
    /// them to the lexical `self`.
    fn on_object(&self, id: NodeId) -> bool {
        if self.receivers == 0 {
            return true;
        }
        match (self.outer_self)(id) {
            Some(None) => true,
            Some(Some(d)) => d >= self.receivers,
            None => false,
        }
    }

    /// The object is used inside the closures that may run later around
    /// the point (each lets it leave where it is written).
    fn use_object(&mut self, span: Span) {
        for l in self.late.iter_mut() {
            l.1 = true;
        }
        // In a block given to `super`, which the parent's `initialize`
        // may run before it has assigned its fields (decided 2026-12-05,
        // #1423): one error for the block, at the first use.
        if let Some(block) = self.super_block.take() {
            self.super_uses.push((block, span));
        }
    }

    /// `st` after the object may leave at `span`.
    fn leave(&mut self, st: St, span: Span, kind: Leave) -> St {
        if self.immutable.is_none() {
            return st;
        }
        let mut s = st?;
        let i = self.leaves.len();
        self.leaves.push((span, kind));
        s.insert(format!("{LEFT}{i}"));
        Some(s)
    }

    /// `st` where the object may have left at any place met since the
    /// `from`th (in code whose state is not carried on).
    fn left_since(&self, st: St, from: usize) -> St {
        st.map(|mut s| {
            s.extend((from..self.leaves.len()).map(|i| format!("{LEFT}{i}")));
            s
        })
    }

    /// The first place the object may have left on a path to `st`.
    fn first_left(&self, st: &St) -> Option<usize> {
        st.as_ref()?
            .iter()
            .filter_map(|m| m.strip_prefix(LEFT)?.parse::<usize>().ok())
            .min()
    }

    /// An assignment to field `f` at `span` from `st`: an error for a
    /// field without `var` once the object may have left, or inside a
    /// closure that may run later (which leaves where it is written).
    fn check_left(&mut self, f: &str, st: &St, span: Span) {
        let Some(immutable) = self.immutable else {
            return;
        };
        if !immutable.contains(f) || self.left.iter().any(|l| l.field.as_deref() == Some(f)) {
            return;
        }
        let (leave, kind) = match (self.late.first(), self.first_left(st)) {
            (_, Some(i)) => self.leaves[i].clone(),
            (Some(&(at, _)), None) => (at, Leave::Closure),
            (None, None) => return,
        };
        self.left.push(LeftError {
            field: Some(f.to_string()),
            at: span,
            leave,
            kind,
        });
    }

    /// Walk code a second time, for the fields it assigns after a leave
    /// it makes itself (a loop's next round): every other finding of the
    /// walk is the first walk's.
    fn walk_again(&mut self, walk: impl FnOnce(&mut Self)) {
        let saved = (
            self.errors.len(),
            self.usable_after.len(),
            self.supers,
            self.reported.clone(),
            self.leaves.len(),
        );
        walk(self);
        self.errors.truncate(saved.0);
        self.usable_after.truncate(saved.1);
        self.supers = saved.2;
        self.reported = saved.3;
        self.leaves.truncate(saved.4);
    }

    fn block_body(&mut self, b: &Block, st: &St) {
        let mut inner = st.clone();
        for p in &b.params.list {
            if let Some(d) = &p.default {
                inner = self.expr(d, inner);
            }
        }
        self.body(&b.body, inner);
    }

    /// The expressions a pattern evaluates (values, pins, bounds) are
    /// checked against `st`; they assign nothing that counts.
    fn pattern(&mut self, p: &Pattern, st: &St) {
        match &p.kind {
            PatternKind::Value(e) | PatternKind::Pin(e) => {
                let at = self.since(st, self.pattern_supers);
                self.expr(e, at);
            }
            PatternKind::Range { lo, hi, .. } => {
                for e in [lo, hi].into_iter().flatten() {
                    let at = self.since(st, self.pattern_supers);
                    self.expr(e, at);
                }
            }
            PatternKind::Capture(p, _) => self.pattern(p, st),
            PatternKind::Alt(ps) | PatternKind::Find { middle: ps, .. } => {
                for p in ps {
                    self.pattern(p, st);
                }
            }
            PatternKind::ConstArray(_, a) => self.array_pattern(a, st),
            PatternKind::Array(a) => self.array_pattern(a, st),
            PatternKind::ConstHash(_, h) => self.hash_pattern(h, st),
            PatternKind::Hash(h) => self.hash_pattern(h, st),
            PatternKind::Bind(_) | PatternKind::Const(_) => {}
        }
    }

    fn array_pattern(&mut self, a: &ArrayPattern, st: &St) {
        for p in a.pre.iter().chain(&a.post) {
            self.pattern(p, st);
        }
    }

    fn hash_pattern(&mut self, h: &HashPattern, st: &St) {
        for pair in &h.pairs {
            if let Some(p) = &pair.pattern {
                self.pattern(p, st);
            }
        }
    }

    /// `pattern`, giving the state after it: what its expressions assign
    /// does not count, but a `super` in one has been called.
    fn pattern_st(&mut self, p: &Pattern, st: St) -> St {
        let supers = self.supers;
        let from = self.leaves.len();
        let outer = std::mem::replace(&mut self.pattern_supers, supers);
        self.pattern(p, &st);
        self.pattern_supers = outer;
        let st = self.left_since(st, from);
        if self.supers != supers {
            Self::called(st)
        } else {
            st
        }
    }

    /// `st`, or, when a `super` was seen since `supers` (in an expression
    /// whose state is not carried on), `st` where it may have been called.
    fn since(&self, st: &St, supers: u32) -> St {
        if self.supers != supers {
            Self::called(st.clone())
        } else {
            st.clone()
        }
    }

    /// `st` where `super` may have been called.
    fn called(st: St) -> St {
        st.map(|mut s| {
            s.remove(NO_SUPER);
            s
        })
    }

    fn join(a: St, b: St) -> St {
        match (a, b) {
            (None, x) | (x, None) => x,
            // (A leave on either path is kept: "may have left".)
            (Some(a), Some(b)) => Some(
                a.intersection(&b)
                    .chain(a.iter().chain(&b).filter(|m| m.starts_with(LEFT)))
                    .cloned()
                    .collect(),
            ),
        }
    }

    fn assign(&mut self, target: &LValue, st: St, span: Span) -> St {
        let st = self.operands(target, st);
        self.set(target, st, span)
    }

    /// What a target evaluates before the value it is given (the
    /// receiver, the index): `recv[i] = v` runs `recv`, `i`, then `v`.
    fn operands(&mut self, target: &LValue, st: St) -> St {
        match target {
            LValue::Attr { recv, .. } => self.expr(recv, st),
            LValue::Index { recv, args } => {
                let st = self.expr(recv, st);
                self.args(args, st)
            }
            LValue::IVar(_) | LValue::Local { .. } | LValue::Const(_) => st,
        }
    }

    /// The assignment itself, once the operands and the value ran.
    fn set(&mut self, target: &LValue, st: St, span: Span) -> St {
        match target {
            LValue::IVar(name) => {
                self.use_object(span);
                self.check_left(name, &st, span);
                st.map(|mut s| {
                    s.insert(name.clone());
                    s
                })
            }
            _ => st,
        }
    }

    fn multi(&mut self, targets: &[MultiTarget], mut st: St, span: Span) -> St {
        for t in targets {
            st = match t {
                MultiTarget::Single(l) | MultiTarget::Splat(Some(l)) => self.assign(l, st, span),
                MultiTarget::Splat(None) => st,
                MultiTarget::Nested(ts) => self.multi(ts, st, span),
            };
        }
        st
    }

    /// The state after `e`. Each expression after which it becomes
    /// complete is noted (an assignment, `super`, a `begin` whose `ensure`
    /// assigns the rest, and what encloses them, since a path may become
    /// complete only there): the object is usable after it.
    fn expr(&mut self, e: &Expr, st: St) -> St {
        let before = self.complete(&st);
        let after = self.expr_inner(e, st);
        if !before && self.complete(&after) {
            self.usable_after.push(e.id);
        }
        after
    }

    fn expr_inner(&mut self, e: &Expr, st: St) -> St {
        match &e.kind {
            // Both expansions assign the same.
            ExprKind::For(f) => self.expr(&f.comprehension, st),
            ExprKind::Nil
            | ExprKind::True
            | ExprKind::False
            | ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bytes(_)
            | ExprKind::Symbol(_)
            | ExprKind::Magic(_)
            | ExprKind::Const(_)
            | ExprKind::TypeApp(_)
            | ExprKind::ClassDef(_)
            | ExprKind::ModuleDef(_)
            | ExprKind::DataDef(_)
            | ExprKind::EnumDef(_)
            | ExprKind::ExtensionDef(_)
            | ExprKind::MethodDef(_)
            | ExprKind::FieldDecl(_)
            | ExprKind::AttrDecl { .. }
            | ExprKind::Mixin { .. }
            | ExprKind::Visibility { .. }
            | ExprKind::Alias { .. }
            | ExprKind::TypeAlias { .. }
            | ExprKind::Using(_)
            | ExprKind::Require { .. }
            | ExprKind::Extern { .. } => st,
            ExprKind::Local(_) => st,
            ExprKind::SelfRef => {
                self.self_use(&st, e.span);
                // (In a block with another receiver, `self` is that one.)
                if self.receivers > 0 {
                    return st;
                }
                self.use_object(e.span);
                self.leave(st, e.span, Leave::SelfRef)
            }
            ExprKind::IVar(name) => {
                self.use_object(e.span);
                if self.required.contains(name)
                    && st.as_ref().is_some_and(|s| !s.contains(name))
                    && self.reported.insert("read")
                {
                    self.errors.push((
                        format!("field `@{name}` is read before it is assigned"),
                        e.span,
                        None,
                    ));
                }
                st
            }
            ExprKind::Str(parts) | ExprKind::DSymbol(parts) => self.parts(parts, st),
            ExprKind::Regexp { parts, .. } => self.parts(parts, st),
            ExprKind::Array(items) => self.args(items, st),
            ExprKind::Hash(entries) => {
                let mut st = st;
                for h in entries {
                    st = match h {
                        HashEntry::Pair { key, value } => {
                            let st = self.expr(key, st);
                            self.expr(value, st)
                        }
                        HashEntry::DoubleSplat(e) => self.expr(e, st),
                    };
                }
                st
            }
            ExprKind::Range { lo, hi, .. } => {
                let mut st = st;
                for x in [lo, hi].into_iter().flatten() {
                    st = self.expr(x, st);
                }
                st
            }
            ExprKind::Lambda(b) => {
                self.lambdas += 1;
                let st = self.block(b, st, true);
                self.lambdas -= 1;
                st
            }
            ExprKind::Call(call) => {
                let st = match &call.recv {
                    // `self.class`: the class, nothing of the object, does
                    // not let it leave (it is still a use of `self` before
                    // the fields are assigned).
                    Some(r)
                        if matches!(r.kind, ExprKind::SelfRef)
                            && call.name == "class"
                            && call.args.is_empty()
                            && call.block.is_none() =>
                    {
                        self.self_use(&st, r.span);
                        st
                    }
                    Some(r) => self.expr(r, st),
                    None => st,
                };
                // `recv&.m(args)` runs nothing more on a nil receiver.
                let skipped = call.safe_nav.then(|| st.clone());
                let from = self.leaves.len();
                let st = self.args(&call.args, st);
                // `raise` (the special form, docs/02): control does not
                // get past it.
                if call.recv.is_none() && call.name == "raise" {
                    return None;
                }
                let mut st = st;
                if call.recv.is_none() {
                    let target = (self.calls)(e.id);
                    let uses = match &target {
                        Some(CallTarget::Method { method }) => (self.uses_self)(*method),
                        _ => false,
                    };
                    if uses {
                        self.self_use(&st, e.span);
                    }
                    // What lets the object leave: a method that takes it
                    // as `self`, and `instance_exec` and `as`, which give
                    // it to a block or back (the keyword form of
                    // `instance_exec` is not a method).
                    let leaves = uses
                        || matches!(
                            target,
                            Some(CallTarget::InstanceExec) | Some(CallTarget::As { .. })
                        );
                    if leaves && self.on_object(e.id) {
                        self.use_object(e.span);
                        let method = match target {
                            Some(CallTarget::Method { method }) => Some(method),
                            _ => None,
                        };
                        // (Before its block runs: `chk { @x = 1 }`.)
                        st = self.leave(st, e.span, Leave::Call(call.name.clone(), method));
                    }
                }
                if let Some(b) = &call.block {
                    let late = self.late_block(e.id);
                    let receiver = (self.receiver_block)(e.id);
                    st = self.block_with(b, st, late, receiver);
                }
                if let Some(CallTarget::Method { method }) = (self.calls)(e.id) {
                    // (Unless `recv&.m` skipped it.)
                    if (self.diverges)(method) {
                        return skipped.unwrap_or(None);
                    }
                }
                match skipped {
                    Some(nil) => Self::join(st, self.left_since(nil, from)),
                    None => st,
                }
            }
            ExprKind::MethodRef { recv, .. } => self.expr(recv, st),
            // (`yield`, and a call of the block parameter, run `new`'s
            // caller's block, which cannot name the object, or a
            // subclass's `super` block, which may not use it: the block
            // given to `super` below.)
            ExprKind::Yield(args) => self.args(args, st),
            ExprKind::Super { args, block } => {
                let st = match args {
                    Some(a) => self.args(a, st),
                    None => st,
                };
                // Once per path (docs/01 §3): not again after one, nor in a
                // loop.
                self.supers += 1;
                let again = if self.loops > 0 {
                    Some("it is called in a loop")
                } else if st.as_ref().is_some_and(|s| !s.contains(NO_SUPER)) {
                    Some("it is already called on this path")
                } else {
                    None
                };
                if let Some(why) = again {
                    self.errors.push((
                        format!("`super` runs the parent's `{}` once: {why}", self.what),
                        e.span,
                        None,
                    ));
                }
                let st = st.map(|mut s| {
                    s.remove(NO_SUPER);
                    s
                });
                if self.super_assigns && !self.left.iter().any(|l| l.field.is_none()) {
                    if let Some(i) = self.first_left(&st) {
                        let (leave, kind) = self.leaves[i].clone();
                        self.left.push(LeftError {
                            field: None,
                            at: e.span,
                            leave,
                            kind,
                        });
                    }
                }
                self.use_object(e.span);
                let st = self.leave(st, e.span, Leave::Super);
                if let Some(f) = self.missing(&st, self.own) {
                    self.errors.push((
                        format!("field `@{f}` must be assigned before `super`"),
                        e.span,
                        None,
                    ));
                }
                let st = match block {
                    Some(b) => {
                        let late = self.late_block(e.id);
                        let saved = match self.immutable {
                            Some(_) => self.super_block.replace(b.span),
                            None => self.super_block.take(),
                        };
                        let st = self.block(b, st, late);
                        self.super_block = saved;
                        st
                    }
                    None => st,
                };
                // The superclass's `initialize` assigned the rest.
                st.map(|mut s| {
                    s.extend(self.required.iter().cloned());
                    s
                })
            }
            ExprKind::Assign { target, value } => match &**target {
                // `recv&.x = value`: no value on a nil receiver.
                LValue::Attr {
                    recv,
                    safe_nav: true,
                    ..
                } => {
                    let st = self.expr(recv, st);
                    let after = self.expr(value, st.clone());
                    Self::join(st, after)
                }
                _ => {
                    let st = self.operands(target, st);
                    let st = self.expr(value, st);
                    self.set(target, st, e.span)
                }
            },
            ExprKind::OpAssign { target, op, value } => {
                let st = match &**target {
                    LValue::IVar(name) => self.expr(
                        &Expr {
                            id: e.id,
                            span: e.span,
                            kind: ExprKind::IVar(name.clone()),
                        },
                        st,
                    ),
                    _ => st,
                };
                let st = self.operands(target, st);
                // `x ||= v` and `x &&= v` may leave `v` unevaluated.
                let skipped = matches!(op, OpAssign::OrOr | OpAssign::AndAnd).then(|| st.clone());
                let from = self.leaves.len();
                let st = self.expr(value, st);
                let st = self.set(target, st, e.span);
                match skipped {
                    Some(kept) => Self::join(st, self.left_since(kept, from)),
                    None => st,
                }
            }
            ExprKind::MultiAssign { targets, value } => {
                let st = self.expr(value, st);
                self.multi(targets, st, e.span)
            }
            ExprKind::TypedDecl { value, .. } => self.expr(value, st),
            ExprKind::And(a, b) | ExprKind::Or(a, b) => {
                let st = self.expr(a, st);
                let after_b = self.expr(b, st.clone());
                Self::join(st, after_b)
            }
            ExprKind::Not(a) => self.expr(a, st),
            ExprKind::Static(a) => self.expr(a, st),
            ExprKind::If { cond, then, els } => {
                let st = self.expr(cond, st);
                let t = self.body(then, st.clone());
                let f = match els {
                    Some(els) => self.body(els, st),
                    None => st,
                };
                Self::join(t, f)
            }
            ExprKind::While {
                cond,
                body,
                do_while,
                ..
            } => {
                let supers = self.supers;
                let from = self.leaves.len();
                let entry = st.clone();
                self.loops += 1;
                let out = if *do_while {
                    // A `next` goes to the test and a `break` out of the
                    // loop, with what was assigned where they are.
                    self.exits.push(None);
                    let end = self.body(body, st);
                    let exits = self.exits.pop().flatten();
                    let tested = self.expr(cond, Self::join(end, exits.clone()));
                    Self::join(tested, exits)
                } else {
                    // The body may not run at all, and a `break` leaves
                    // it with no less than the state after the test.
                    let st = self.expr(cond, st);
                    self.exits.push(None);
                    self.body(body, st.clone());
                    self.exits.pop();
                    st
                };
                // (A next round, after a leave in this one.)
                if self.leaves.len() > from {
                    let again = self.left_since(entry, from);
                    self.walk_again(|c| {
                        let st = c.expr(cond, again);
                        c.exits.push(None);
                        c.body(body, st);
                        c.exits.pop();
                    });
                }
                self.loops -= 1;
                let out = self.left_since(out, from);
                // (A `super` in it may have run.)
                if self.supers != supers {
                    Self::called(out)
                } else {
                    out
                }
            }
            ExprKind::Case {
                subject,
                whens,
                els,
            } => {
                let mut st = match subject {
                    Some(s) => self.expr(s, st),
                    None => st,
                };
                let mut out: St = None;
                for w in whens {
                    // The body runs after whichever condition matched.
                    let mut matched: St = None;
                    for c in &w.conds {
                        st = self.args(std::slice::from_ref(c), st);
                        matched = Self::join(matched, st.clone());
                    }
                    let b = self.body(&w.body, matched.or_else(|| st.clone()));
                    out = Self::join(out, b);
                }
                let e = match els {
                    Some(els) => self.body(els, st),
                    None => st,
                };
                Self::join(out, e)
            }
            ExprKind::CaseIn { subject, arms, els } => {
                let st = self.expr(subject, st);
                let mut out: St = None;
                // What reaches the next arm's test: a pattern or guard
                // tested before may have called `super` and not matched.
                let mut cur = st;
                for arm in arms {
                    let mut a = self.pattern_st(&arm.pattern, cur.clone());
                    if let Some(g) = &arm.guard {
                        a = self.expr(&g.cond, a);
                    }
                    cur = Self::join(cur, a.clone());
                    let b = self.body(&arm.body, a);
                    out = Self::join(out, b);
                }
                // No arm matching raises unless there is an `else`.
                match els {
                    Some(els) => {
                        let e = self.body(els, cur);
                        Self::join(out, e)
                    }
                    None => out,
                }
            }
            ExprKind::MatchPattern { value, pattern, .. } => {
                let st = self.expr(value, st);
                self.pattern_st(pattern, st)
            }
            ExprKind::Begin(b) => {
                let entry = st.clone();
                let supers = self.supers;
                let from = self.leaves.len();
                let mut end = self.body(&b.body, st);
                // (Raised from anywhere in the body, after a leave there.)
                let first = entry.clone();
                let entry = self.left_since(entry, from);
                // A `super` in the body may have run before a rescue
                // clause (and `retry` would run it again).
                let body_super = self.supers != supers;
                let entry = if body_super {
                    Self::called(entry)
                } else {
                    entry
                };
                if let Some(els) = &b.else_body {
                    end = self.body(els, end);
                }
                let retried = std::mem::replace(&mut self.retried, false);
                for r in &b.rescues {
                    // Raised from anywhere in the body.
                    let fresh = entry.as_ref().is_some_and(|s| s.contains(NO_SUPER));
                    self.rescues.push((body_super, fresh));
                    let rescued = self.body(&r.body, entry.clone());
                    self.rescues.pop();
                    end = Self::join(end, rescued);
                }
                // `retry` runs the body again, after a leave in the body
                // or a clause.
                if std::mem::replace(&mut self.retried, retried) && self.leaves.len() > from {
                    // (From the state with every leave of the `begin`: a
                    // second round can reach no place the first did not.)
                    let again = self.left_since(first, from);
                    self.walk_again(|c| {
                        let end = c.body(&b.body, again.clone());
                        if let Some(els) = &b.else_body {
                            c.body(els, end);
                        }
                        let entry = c.left_since(again.clone(), from);
                        for r in &b.rescues {
                            c.rescues.push((false, false));
                            c.body(&r.body, entry.clone());
                            c.rescues.pop();
                        }
                    });
                }
                if let Some(ens) = &b.ensure {
                    // Runs on every exit, possibly right after the entry
                    // (or after a `super` anywhere before it).
                    let entry = if self.supers != supers {
                        Self::called(entry)
                    } else {
                        entry
                    };
                    let entry = self.left_since(entry, from);
                    let before = self.supers;
                    let ensure_from = self.leaves.len();
                    let at_ensure = self.body(ens, entry);
                    // (What falls through called `super` if it did before
                    // the `ensure`, or the `ensure` does.)
                    let ensure_super = self.supers != before;
                    // (An `ensure` that never completes leaves nothing
                    // after the `begin`.)
                    if at_ensure.is_none() {
                        end = None;
                    }
                    if let (Some(e), Some(a)) = (end.as_mut(), at_ensure) {
                        let had = e.contains(NO_SUPER);
                        // (What falls through left where it did before the
                        // `ensure`, or in it: not where a path that did
                        // not fall through left, which the `ensure`'s own
                        // entry holds.)
                        let own = |m: &String| {
                            m.strip_prefix(LEFT)
                                .and_then(|i| i.parse::<usize>().ok())
                                .is_none_or(|i| i >= ensure_from)
                        };
                        e.extend(a.into_iter().filter(own));
                        if !had || ensure_super {
                            e.remove(NO_SUPER);
                        }
                    }
                }
                end
            }
            ExprKind::Retry => {
                self.retried = true;
                let again = self.rescues.last().is_some_and(|&(body, fresh)| {
                    body || (fresh && st.as_ref().is_some_and(|s| !s.contains(NO_SUPER)))
                });
                if again {
                    self.errors.push((
                        format!(
                            "`super` runs the parent's `{}` once: `retry` runs the `begin` body and this clause, which call it, again",
                            self.what
                        ),
                        e.span, None));
                }
                // Control goes back to the `begin`, not past it.
                None
            }
            ExprKind::Return(v) => {
                let st = match v {
                    Some(v) => self.expr(v, st),
                    None => st,
                };
                if self.lambdas == 0 {
                    self.check_complete(&st, e.span, "is not assigned when `initialize` returns");
                }
                None
            }
            ExprKind::Break(v) | ExprKind::Next(v) => {
                let st = match v {
                    Some(v) => self.expr(v, st),
                    None => st,
                };
                // Control continues at the loop's test or after it (or
                // after the block's call), with no less than the state
                // there: a do-while loop joins it (`exits`).
                if let Some(top) = self.exits.last_mut() {
                    *top = Self::join(top.take(), st);
                }
                None
            }
            ExprKind::Seq(es) => self.body(es, st),
            ExprKind::ConstAssign { value, .. } => self.expr(value, st),
        }
    }
}
