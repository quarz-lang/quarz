//! Which classes' values a program may see released (#1247): the classes
//! a release of whose last reference runs code the program can observe,
//! directly or through what such a value holds. What a copied block's
//! jump leaves the inliner releases and clears in every program,
//! whatever this table says (#2128: `jump_releases` reads the callee's
//! own `Release`s). By the table the inliner decides whether a copy's
//! registers are cleared at its end (`holds_own`, `given_observable`)
//! and, through `verify::watched`, whether a call stays a call
//! (`held_at_returns`), and the later passes decide what a handler
//! finds of a copy that raised under it (`scope::releasable`,
//! `handler_clear`, `regshare`; docs/03 §4: before the handler goes on,
//! in no order among the values, #2060).
//! Only where a base class below exists does the inliner also release a
//! callee's copy's registers at its end (`any_base`). (A copy's receiver
//! and arguments are the caller's registers' values and not looked at: a
//! temporary moved in is #1943's.)
//!
//! A class `c` is observable when some class `d` that is a `c` at run time
//! (`World::class_is_a_at_run_time`, so `Object` and a module are
//! whenever any class is):
//! - has a `deinitialize` (`may_deinitialize`), or
//! - is a cog's `native class`, whose objects' data the cog's code drops
//!   (docs/15): these two are the base facts, `any_base`'s;
//! - is built by the runtime (`RtClass::built_by_runtime`) and is not a
//!   scalar: an IO, `Proc` (a closure may capture anything: `erase` gives
//!   `Proc` for every procedure type), `Array`, `Hash` and the other
//!   collections, whose elements may be anything; or
//! - is an `Exception` at run time: its `cause` is the runtime's state,
//!   which may hold any exception, and so any value (#1247); or
//! - has a field whose classes (`RtField::classes`) are not known (a type
//!   parameter, a procedure, a class object: user generics land here) or
//!   hold an observable class.
//!
//! The least fixpoint, from false: a class reaching itself through its
//! fields is observable only if something along the way is.
//!
//! An approximation that says "observable" more often than the exact
//! rule (every class with a collection field, every subclass's base fact
//! counted for `Object`): it costs clears (a copy's at its return, a
//! handler's at its entry) and `sroa`, never a release. The exact rule
//! would need per-register types in QIR. The REPL runs no QIR passes (`Repl::load`), so it makes no
//! copies: the table is built only for a whole program
//! (`lower_checked_with`). Were the passes ever run on a REPL input, its
//! table would have to count every non-scalar class and take `any_base`
//! as true, since a later input may make a class a base class (a
//! `deinitialize`, a required cog's `native class`).
//!
//! The gap `any_base` leaves: in a program without a base class a std
//! handle (`File`, IO) a callee's copy still holds at its end is released
//! at its caller's end, later than the call would have (#1940); never
//! earlier.

use quarz_ir::{ClassId, RtWorld};
use quarz_types::World;

/// The classes whose instances run a `deinitialize` of their own lookup
/// (`World::deinitializer`).
fn deinitializing(world: &World) -> impl Iterator<Item = ClassId> + '_ {
    (0..world.classes.len() as ClassId).filter(|d| world.deinitializer(*d).is_some())
}

/// Whether a value of class `class` may run a `deinitialize` when
/// released: some class that is a `class` at run time has one. The first
/// clause of `observable_classes`; `FnBuilder::mark_usable` reads it.
pub(crate) fn may_deinitialize(world: &World, class: ClassId) -> bool {
    deinitializing(world).any(|d| world.class_is_a_at_run_time(d, class))
}

/// The table of the module's doc, by `ClassId`, and whether the program
/// has a base class at all (`any_base`: the inliner releases a callee's
/// copy's registers at its end only then, #1940).
pub struct Observable {
    pub classes: Vec<bool>,
    pub any_base: bool,
}

pub fn observable_classes(world: &World, rt: &RtWorld) -> Observable {
    let n = rt.classes.len();
    let mut base = vec![false; n];
    for d in deinitializing(world) {
        if let Some(b) = base.get_mut(d as usize) {
            *b = true;
        }
    }
    for cog in &rt.native_cogs {
        for (d, _, _) in &cog.classes {
            if let Some(b) = base.get_mut(*d as usize) {
                *b = true;
            }
        }
    }
    let any_base = base.iter().any(|b| *b);
    let mut classes = vec![false; n];
    let b = &rt.builtin;
    let scalars = [
        b.int, b.float, b.bool_, b.nil, b.string, b.symbol, b.integer,
    ];
    // `holds[d]`: one of the clauses holds of `d` itself; then every
    // class `d` is at run time is observable.
    let mut holds = vec![false; n];
    let mut changed = true;
    while changed {
        changed = false;
        for d in 0..n {
            if holds[d] {
                continue;
            }
            let c = &rt.classes[d];
            let own = base[d]
                || (c.built_by_runtime && !scalars.contains(&(d as ClassId)))
                || world.class_is_a_at_run_time(d as ClassId, world.builtin.exception)
                || c.fields.iter().any(|f| {
                    f.classes.is_empty() || f.classes.iter().any(|k| classes[*k as usize])
                });
            if !own {
                continue;
            }
            holds[d] = true;
            changed = true;
            for (sup, o) in classes.iter_mut().enumerate() {
                if !*o && world.class_is_a_at_run_time(d as ClassId, sup as ClassId) {
                    *o = true;
                }
            }
        }
    }
    Observable { classes, any_base }
}
