//! What a run-time type test sees (#536 step 7):
//! the one place that decides which part of a type a test checks at run
//! time, for the checker (what it may vouch for: `unverifiable`) and for
//! the lowering (the test it emits: `run_time_test`, recorded by the
//! checker per site in `Output::run_time_tests`).
//!
//! A test sees a value's class; the elements of the built-in collections
//! `Array`, `Set`, `Hash` and `Range` and of tuples, which values carry;
//! and, for a class value, its class. Nothing else: no other class's type
//! arguments, no procedure's parameters, no type parameter.
//!
//! (This is the only reason quarz-types depends on quarz-ir: to build an
//! `RtType`. It reads no runtime table, `RtWorld` or instruction.)

use quarz_ir::RtType;

use rustc_hash::FxHashMap as HashMap;

use crate::{ClassId, ClassInfo, ClassKind, Type, TypeParamId, View, World};

/// `World::untestable_against`'s memo entry.
pub(crate) type Untestable = Option<(ClassId, Vec<Type>)>;

/// The built-in collections whose elements a test checks.
fn elements_checked(world: &World, id: crate::ClassId) -> bool {
    let b = &world.builtin;
    [b.array, b.set, b.hash, b.range].contains(&id)
}

/// The run-time test of the class alone (no elements): for a type the
/// static type already decides, and for a union dispatch's members. It is
/// another test, not another encoding of `seen`'s: where the static type
/// decides the answer, the class is all a test needs to see.
pub fn rt_type(t: &Type) -> RtType {
    match t {
        Type::Nothing => RtType::Nothing,
        Type::Class(id, _) => RtType::Class(*id),
        Type::ClassObject(_, _) | Type::TypeOf(_) => RtType::ClassObject,
        Type::Union(ms) => RtType::Union(ms.iter().map(rt_type).collect()),
        Type::Tuple(ts) => RtType::Tuple(vec![RtType::Any; ts.len()]),
        Type::Proc(..) => RtType::Proc,
        Type::Param(_) | Type::Var(_) => RtType::Any,
        // Only a result (no value's type), so never tested.
        Type::Void => RtType::Any,
    }
}

/// What the run-time test of `t` checks, and whether that is all of `t`
/// (#536 step 7): one traversal, so that the checker vouches for exactly
/// what the test checks. Each arm emits the test of its part and says
/// whether that test sees the part whole:
/// - a built-in collection (`elements_checked`): its elements' tests when
///   one of them checks something (an `Object`, a type parameter or an
///   inference variable checks nothing), complete when every element is;
/// - another class: its class; complete when each argument is `Object`
///   where the parameter admits it (a value of the class is then one);
/// - a class value of a class without type parameters: the class or a
///   subclass (`Type[Model]`), complete; of a generic class, incomplete
///   (a class value carries no arguments); `Type[Object]`: any class value;
/// - a union or a tuple: its members', complete when each is;
/// - a procedure: a procedure, incomplete (its parameters are not seen);
/// - a type parameter, or a class value of one: anything, incomplete (not
///   known at run time);
/// - an inference variable or `Void`: anything, complete (nothing to see);
///   `Nothing`: nothing.
pub fn seen(world: &World, t: &Type) -> (RtType, bool) {
    match t {
        Type::Class(id, args) if elements_checked(world, *id) => {
            let elems: Vec<(RtType, bool)> = args.iter().map(|a| seen(world, a)).collect();
            let complete = elems.iter().all(|(_, c)| *c);
            let test = if args.iter().any(|a| !trivial(world, a)) {
                RtType::Elems(*id, elems.into_iter().map(|(t, _)| t).collect())
            } else {
                RtType::Class(*id)
            };
            (test, complete)
        }
        Type::Class(id, args) => {
            let object = |a: &Type| matches!(a, Type::Class(o, _) if *o == world.builtin.object);
            let complete = args
                .iter()
                .enumerate()
                .all(|(i, a)| object(a) && world.param_admits_object(*id, i));
            (RtType::Class(*id), complete)
        }
        Type::ClassObject(id, _) => {
            let test = if *id == world.builtin.object {
                RtType::ClassObject
            } else {
                RtType::ClassOf(*id)
            };
            (test, world.class(*id).type_params.is_empty())
        }
        Type::Union(ms) => {
            let parts: Vec<(RtType, bool)> = ms.iter().map(|m| seen(world, m)).collect();
            let complete = parts.iter().all(|(_, c)| *c);
            (
                RtType::Union(parts.into_iter().map(|(t, _)| t).collect()),
                complete,
            )
        }
        Type::Tuple(ts) => {
            let parts: Vec<(RtType, bool)> = ts.iter().map(|m| seen(world, m)).collect();
            let complete = parts.iter().all(|(_, c)| *c);
            (
                RtType::Tuple(parts.into_iter().map(|(t, _)| t).collect()),
                complete,
            )
        }
        Type::Proc(..) => (RtType::Proc, false),
        Type::Param(_) => (RtType::Any, false),
        Type::TypeOf(_) => (RtType::ClassObject, false),
        Type::Var(_) | Type::Void => (RtType::Any, true),
        Type::Nothing => (RtType::Nothing, true),
    }
}

/// The run-time test of `t` for `as`/`is_a?` where the static type does
/// not decide it (`seen`'s test).
pub fn run_time_test(world: &World, t: &Type) -> RtType {
    seen(world, t).0
}

/// Whether the run-time test of `t` leaves part of it unchecked (`seen`'s
/// completeness, negated): the checker refuses a test it cannot vouch for.
pub fn unverifiable(world: &World, t: &Type) -> bool {
    !seen(world, t).1
}

/// An element type that needs no check: anything (`Object`), or what the
/// run time does not know (a type parameter, an inference variable).
fn trivial(world: &World, t: &Type) -> bool {
    matches!(t, Type::Param(_) | Type::Var(_))
        || matches!(t, Type::Class(id, _) if *id == world.builtin.object)
}

/// Why a run-time test cannot tell exactly (`World::untestable`).
pub(crate) enum TestGap {
    /// Against a Shareable-promising module, a member Shareable by what it
    /// holds.
    Shareable { tm: Type, m: Type },
    /// A module a conditional extension brings, at a class whose answer
    /// the table does not give exactly (#515).
    Conditional {
        m: Type,
        c: ClassId,
        cargs: Vec<Type>,
    },
    /// A target whose type arguments the run time does not check, and a
    /// member that may be of its class without being of the type.
    Args { m: Type, tm: Type },
}

/// What a run-time test of a value of one type against another cannot
/// tell, on the world (#1601): `Checker::check_testable` reports from it,
/// and the rows of `World::compares_with` ask it for a subject typed
/// `Object`.
impl World {
    /// Whether a run-time test of a value of type `rt` against `target`
    /// cannot tell exactly, and why: the one relation `check_testable`
    /// reports from (#1344's evidence: it decides, and neither reports nor
    /// records). `x.as(T)`/`x.is_a?(T)` check at run time the class, and
    /// the elements of built-in collections and tuples; other type
    /// arguments (`Box[Int]`, a procedure's parameters) are not checked,
    /// so a value that may be of the class must already be of the type.
    ///
    /// `shareable`: the members of `rt` that are type parameters which
    /// `World::is_shareable` says are Shareable (asked by the caller, which
    /// holds the world mutably: `Checker::untestable`; none for a subject
    /// typed `Object`, `compares_with`'s).
    pub(crate) fn untestable(
        &self,
        rt: &Type,
        target: &Type,
        class_only: bool,
        shareable: &[Type],
    ) -> Option<TestGap> {
        // Against `Shareable` (or a module that promises it), the run-time
        // test sees the class only: of a value Shareable by its arguments
        // or elements (`[counter]` is an `Array`, which includes
        // `Shareable`), it would answer yes (docs/03).
        for tm in target.members() {
            let Type::Class(tid, _) = &tm else { continue };
            let tid = *tid;
            let promising = tid == self.builtin.shareable
                || (self.class(tid).kind == ClassKind::Module
                    && self.shareable_promise(tid).is_some());
            if !promising {
                continue;
            }
            for m in rt.members() {
                if self.is_subtype(&m, &tm)
                    || !self.may_be_of_class(&m, &tm)
                    || !self.shareable_by_args(&m, shareable)
                {
                    continue;
                }
                return Some(TestGap::Shareable { tm: tm.clone(), m });
            }
        }
        // A module a conditional extension brings: whether a value is one
        // may depend on its type arguments, which the run time does not
        // see; refused wherever the value may be of a class whose answer
        // the table does not give exactly (#515).
        if let Some((m, c, cargs)) = self.runtime_untestable(&rt, target) {
            return Some(TestGap::Conditional { m, c, cargs });
        }
        // (`class_only`: a test that sees the class alone, a class-tested
        // table's (#1344), whose arguments are never checked, the elements
        // of collections and tuples included.)
        for tm in target.members() {
            // (A target without type arguments is what every value of its
            // class is: a class test tells it exactly.)
            let exact = if class_only {
                matches!(&tm, Type::Class(_, args) if args.is_empty())
            } else {
                !unverifiable(self, &tm)
            };
            if exact {
                continue;
            }
            for m in rt.members() {
                if self.is_subtype(&m, &tm) || !self.may_be_of_class(&m, &tm) {
                    continue;
                }
                return Some(TestGap::Args { m, tm: tm.clone() });
            }
        }
        None
    }

    pub(crate) fn runtime_untestable(
        &self,
        rt: &Type,
        target: &Type,
    ) -> Option<(Type, ClassId, Vec<Type>)> {
        let b = self.builtin.clone();
        for tm in target.members() {
            match &tm {
                // (The elements a test checks: of the static type's when every
                // member of it is that collection, else of anything, #596.)
                Type::Class(k, targs) if [b.array, b.set, b.hash, b.range].contains(k) => {
                    let members = rt.members();
                    let all_same = members
                        .iter()
                        .all(|m| matches!(m, Type::Class(mk, _) if mk == k));
                    for (i, ta) in targs.iter().enumerate() {
                        let elems: Vec<Type> = members
                            .iter()
                            .filter_map(|m| match m {
                                Type::Class(_, ma) => ma.get(i).cloned(),
                                _ => None,
                            })
                            .collect();
                        let elem = if !all_same || elems.is_empty() {
                            self.object()
                        } else {
                            Type::union_of(elems)
                        };
                        if let Some(found) = self.runtime_untestable(&elem, ta) {
                            return Some(found);
                        }
                    }
                }
                Type::Tuple(ts) => {
                    let members = rt.members();
                    let all_same = members
                        .iter()
                        .all(|m| matches!(m, Type::Tuple(ms) if ms.len() == ts.len()));
                    for (i, ta) in ts.iter().enumerate() {
                        let elems: Vec<Type> = members
                            .iter()
                            .filter_map(|m| match m {
                                Type::Tuple(ms) => ms.get(i).cloned(),
                                _ => None,
                            })
                            .collect();
                        let elem = if !all_same || elems.is_empty() {
                            self.object()
                        } else {
                            Type::union_of(elems)
                        };
                        if let Some(found) = self.runtime_untestable(&elem, ta) {
                            return Some(found);
                        }
                    }
                }
                Type::Class(mid, _) => {
                    if let Some(found) = self.untestable_against(rt, *mid, false) {
                        return Some((tm.clone(), found.0, found.1));
                    }
                }
                Type::ClassObject(mid, _) => {
                    if let Some(found) = self.untestable_against(rt, *mid, true) {
                        return Some((Type::Class(*mid, vec![]), found.0, found.1));
                    }
                }
                _ => {}
            }
        }
        None
    }

    /// `runtime_untestable` for module `mid`: a class a value of `rt` may
    /// be of (`class_values`: a class value of `rt`, `Type[M]`'s test),
    /// whose membership the table does not answer exactly. Remembered per
    /// static type and module.
    pub(crate) fn untestable_against(
        &self,
        rt: &Type,
        mid: ClassId,
        class_values: bool,
    ) -> Option<(ClassId, Vec<Type>)> {
        if self.class(mid).kind != ClassKind::Module || !self.conditionally_included(mid) {
            return None;
        }
        // (With the declarations' count: the REPL adds classes and
        // extensions, which change the answer.)
        let key = (
            format!("{rt:?}/{}/{}", self.classes.len(), self.extensions.len()),
            mid,
            class_values,
        );
        if let Some(found) = self.untestable_memo.borrow().get(&key) {
            return found.clone();
        }
        let mut found = None;
        'members: for m in rt.members() {
            let held = if class_values {
                match &m {
                    Type::ClassObject(k, _) => {
                        let own: Vec<Type> = self
                            .class(*k)
                            .type_params
                            .iter()
                            .map(|tp| Type::Param(tp.id))
                            .collect();
                        self.classes_a_value_may_hold(&Type::Class(*k, own))
                    }
                    Type::TypeOf(t) => self.classes_a_value_may_hold(t),
                    Type::Class(k, _) if *k == self.builtin.object => {
                        self.classes_a_value_may_hold(&m)
                    }
                    Type::Param(_) | Type::Var(_) => self.classes_a_value_may_hold(&m),
                    _ => Vec::new(),
                }
            } else {
                self.classes_a_value_may_hold(&m)
            };
            // (Where the static member is the target module itself, every
            // value is one: the test is exact where the table says yes too.
            // No other shortcut, #596.)
            let always = !class_values && matches!(&m, Type::Class(k, _) if *k == mid);
            for (c, cargs) in held {
                if always {
                    let run = self
                        .resolution(c, &[], View::Runtime)
                        .iter()
                        .any(|(a, _)| *a == mid);
                    if !run {
                        found = Some((c, cargs));
                        break 'members;
                    }
                    continue;
                }
                // (A class value carries no arguments: its own parameters.)
                let cargs = if class_values {
                    self.class(c)
                        .type_params
                        .iter()
                        .map(|tp| Type::Param(tp.id))
                        .collect()
                } else {
                    cargs
                };
                if !self.runtime_test_exact(c, &cargs, mid) {
                    found = Some((c, cargs));
                    break 'members;
                }
            }
        }
        self.untestable_memo.borrow_mut().insert(key, found.clone());
        found
    }

    /// The classes a value of type `t` may be of, each with the type
    /// arguments `t` fixes (the others as the class's own parameters): the
    /// class itself, its subclasses, the classes including a module type
    /// (any extension's include, one with bounds included, their bounds
    /// assumed); every class for `Object`, a type parameter or an
    /// inference variable (#515). Not an abstract class, of which no value
    /// is. Complete for the program checked: its classes, every cog's, are
    /// declared before any body is checked. An approximation that
    /// over-refuses: a class counts whatever its arguments (`AS <
    /// AB[String]` for an `AB[Int]`), and an argument is fixed only for an
    /// invariant parameter given a plain type (not through variance or a
    /// union), #597 makes it exact; it never accepts more (#596).
    pub(crate) fn classes_a_value_may_hold(&self, t: &Type) -> Vec<(ClassId, Vec<Type>)> {
        let concrete = |c: &ClassInfo| {
            !matches!(c.kind, ClassKind::Module | ClassKind::Main) && !c.is_abstract
        };
        let params = |c: &ClassInfo| -> Vec<Type> {
            c.type_params.iter().map(|tp| Type::Param(tp.id)).collect()
        };
        let all = || {
            self.classes
                .iter()
                .filter(|c| concrete(c))
                .map(|c| (c.id, params(c)))
                .collect::<Vec<_>>()
        };
        match t {
            Type::Union(ms) => ms
                .iter()
                .flat_map(|m| self.classes_a_value_may_hold(m))
                .collect(),
            Type::Param(_) | Type::Var(_) => all(),
            Type::Class(k, _) if *k == self.builtin.object => all(),
            Type::Class(k, ka) => {
                let (k, ka) = (*k, ka.clone());
                self.classes
                    .iter()
                    .filter(|c| concrete(c))
                    .filter_map(|c| {
                        let own = params(c);
                        // (With bounds assumed: a class a module type comes
                        // to only through an extension with bounds holds
                        // values of that type too.)
                        let anc = self.resolution(c.id, &own, View::Override);
                        let (_, kargs) = anc.iter().find(|(a, _)| *a == k)?;
                        // (The arguments `t` fixes: a parameter of `c`
                        // standing where `t` has a type.)
                        // (An argument fixed from the static type only for an
                        // invariant parameter of `k` given a plain type there,
                        // a parameter of `c` standing in it: then every value
                        // of `c` that is of `t` has it. Else left as `c`'s own
                        // parameter, which can only refuse more.)
                        let kinfo = self.class(k);
                        let mut fixed: HashMap<TypeParamId, Type> = HashMap::default();
                        for (i, (x, y)) in kargs.iter().zip(&ka).enumerate() {
                            let invariant = kinfo.type_params.get(i).is_some_and(|tp| {
                                tp.variance == quarz_syntax::ast::Variance::Invariant
                            });
                            let plain = !matches!(y, Type::Union(_))
                                && !y.mentions_any_param()
                                && !y.has_vars();
                            if let Type::Param(p) = x {
                                if invariant && plain && c.type_params.iter().any(|tp| tp.id == *p)
                                {
                                    fixed.insert(*p, y.clone());
                                }
                            }
                        }
                        Some((c.id, own.iter().map(|a| a.subst(&fixed)).collect()))
                    })
                    .collect()
            }
            // A tuple or a procedure: as a run-time test sees it, its
            // `Array` or a `Proc` (`World::runtime_reading`, #1358).
            Type::Tuple(_) | Type::Proc(..) => {
                let seen = self.runtime_reading(t);
                self.classes_a_value_may_hold(&seen)
            }
            // A class value: told by `check_testable`'s class-object rules,
            // no instance class here. No value at all: no class.
            Type::ClassObject(..) | Type::TypeOf(_) | Type::Nothing | Type::Void => Vec::new(),
        }
    }

    /// Whether a value of type `t` may be one whose Shareability depends on
    /// its arguments or elements, which a run-time class test does not see:
    /// a collection, a tuple, a generic `data` type or enum, or what may
    /// hold one (`Object`, a module, a parameter not bounded Shareable).
    fn shareable_by_args(&self, t: &Type, shareable: &[Type]) -> bool {
        let b = self.builtin.clone();
        match t {
            Type::Class(id, args) => {
                let class = self.class(*id);
                *id == b.object
                    || class.kind == ClassKind::Module
                    || (!args.is_empty()
                        && (self.is_value_class(*id)
                            || matches!(
                                class.kind,
                                ClassKind::Data | ClassKind::Enum | ClassKind::Variant
                            )))
            }
            Type::Tuple(_) => true,
            Type::Param(_) => !shareable.contains(t),
            Type::Union(ms) => ms.iter().any(|m| self.shareable_by_args(m, shareable)),
            _ => false,
        }
    }

    /// Whether a value of type `m` may pass the class test of `t`.
    pub(crate) fn may_be_of_class(&self, m: &Type, t: &Type) -> bool {
        let class_of = |t: &Type| match t {
            Type::Class(id, _) => Some(*id),
            Type::Tuple(_) => Some(self.builtin.array),
            Type::Proc(..) => Some(self.builtin.proc_),
            _ => None,
        };
        match (m, t) {
            (Type::Param(_) | Type::Var(_), _) | (_, Type::Param(_)) => true,
            (Type::ClassObject(..) | Type::TypeOf(_), Type::ClassObject(..) | Type::TypeOf(_)) => {
                true
            }
            // `in Type`: a class value is an instance of `Type`; an
            // `Object` or a `Type` may hold one.
            (Type::ClassObject(..) | Type::TypeOf(_), Type::Class(id, _))
            | (Type::Class(id, _), Type::ClassObject(..) | Type::TypeOf(_)) => {
                // (A `Cog` is a `Type`: a class value too.)
                *id == self.builtin.object || self.class_is_a(*id, self.builtin.class_)
            }
            _ => match (class_of(m), class_of(t)) {
                (Some(mc), Some(tc)) => self.classes_may_meet(mc, tc),
                _ => false,
            },
        }
    }
}
