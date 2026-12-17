//! The checker's side of dispatch's walk (#1890): `World` as the tables
//! `quarz_ir::find_override_in` reads, each answer the one the lowering
//! ships into `RtWorld` (`quarz_lower::rtworld`), read from the same
//! `World` function, so that the checker asks the walk the runtime runs
//! instead of a picture of it.

use std::borrow::Cow;
use std::cell::RefCell;

use quarz_ir::DispatchTables;
use rustc_hash::FxHashMap as HashMap;

use crate::types::{ClassId, ExtensionId, MethodId, Type};
use crate::world::{ClassKind, World};

/// `World` as dispatch's tables, each field the one the lowering ships:
///
/// - the row: `World::shipped_row` (`rtworld::class_row`);
/// - the override table: `World::overrides`, one entry of
///   `override_table` (`rtworld::method_row`): the same function under
///   the owner's declaration view, which the REPL's kept tables fill by
///   `overrides` and `QUARZ_VERIFY_STATIC_TABLES` compares with a fresh
///   `override_table` (`quarz_lower::kept`);
/// - the include pairs: `World::include_overrides_of` of each class of
///   the row (`World::include_overrides`, flat over the classes);
/// - the extensions: `World::extensions` in `shipped_extension_order`,
///   each with the classes it includes (`rtworld::declared_rest`), and
///   the conditional ones that apply to a class,
///   `World::applied_conditional_extensions` (`RtClass::applied`).
///
/// Where the lowering does not copy: the prelude's rows, pairs and
/// override entries come from a snapshot (#551), made by these same
/// functions. The answers are kept per class and method: sound while the
/// adapter holds `&World` (no declaration in between) and every function
/// it calls fixes its own view (#1881). A checker reading it during
/// declaration makes one per question, or per pass with no declaration
/// in between, never kept across a `&mut World`.
pub struct DispatchWorld<'a> {
    world: &'a World,
    /// The extensions' indices in the shipped order.
    order: Vec<usize>,
    /// Each extension's included classes, by shipped index.
    includes: Vec<Vec<ClassId>>,
    rows: RefCell<HashMap<ClassId, Vec<ClassId>>>,
    pairs: RefCell<HashMap<ClassId, Vec<(MethodId, MethodId)>>>,
    overrides: RefCell<HashMap<MethodId, Vec<MethodId>>>,
    applied: RefCell<HashMap<ClassId, Vec<ExtensionId>>>,
}

impl<'a> DispatchWorld<'a> {
    pub fn new(world: &'a World) -> Self {
        let order: Vec<usize> = (world.shipped_extension_order().into_iter())
            .map(|e| e as usize)
            .collect();
        let includes = (order.iter())
            .map(|&i| {
                (world.extensions[i].includes.iter())
                    .filter_map(|t| match t {
                        Type::Class(id, _) => Some(*id),
                        _ => None,
                    })
                    .collect()
            })
            .collect();
        DispatchWorld {
            world,
            order,
            includes,
            rows: RefCell::default(),
            pairs: RefCell::default(),
            overrides: RefCell::default(),
            applied: RefCell::default(),
        }
    }

    /// The method a dynamic call of `mid` on an object of class `cid`
    /// runs, other than `mid` itself (`quarz_ir::find_override_in`).
    pub fn find_override(&self, cid: ClassId, mid: MethodId) -> Option<MethodId> {
        quarz_ir::find_override_in(self, cid, mid)
    }

    /// Whether the run time answers a call of `mid` on class `cid` by the
    /// witness record (a module's method of the class's row) rather than
    /// by the walk: `dispatch_target`'s split
    /// (`quarz_ir::in_witness_rows_in`).
    pub fn in_witness_rows(&self, cid: ClassId, mid: MethodId) -> bool {
        quarz_ir::in_witness_rows_in(self, cid, mid)
    }
}

impl DispatchTables for DispatchWorld<'_> {
    fn row(&self, c: ClassId) -> Cow<'_, [ClassId]> {
        let mut rows = self.rows.borrow_mut();
        Cow::Owned(
            rows.entry(c)
                .or_insert_with(|| self.world.shipped_row(c))
                .clone(),
        )
    }
    fn is_main(&self, c: ClassId) -> bool {
        self.world.class(c).kind == ClassKind::Main
    }
    fn is_module(&self, c: ClassId) -> bool {
        self.world.class(c).kind == ClassKind::Module
    }
    fn methods_named(&self, c: ClassId, name: &str) -> &[MethodId] {
        self.world
            .class(c)
            .methods
            .get(name)
            .map_or(&[], |v| v.as_slice())
    }
    fn method_name(&self, m: MethodId) -> &str {
        &self.world.method(m).name
    }
    fn method_owner(&self, m: MethodId) -> ClassId {
        self.world.method(m).owner
    }
    fn method_is_abstract(&self, m: MethodId) -> bool {
        self.world.method(m).is_abstract
    }
    fn method_singleton(&self, m: MethodId) -> bool {
        self.world.method(m).singleton
    }
    fn overrides(&self, by: MethodId, mid: MethodId) -> bool {
        let mut table = self.overrides.borrow_mut();
        table
            .entry(by)
            .or_insert_with(|| self.world.overrides(by))
            .contains(&mid)
    }
    fn include_paired(&self, row: &[ClassId], mid: MethodId, by: MethodId) -> bool {
        let mut pairs = self.pairs.borrow_mut();
        row.iter().any(|k| {
            pairs
                .entry(*k)
                .or_insert_with(|| {
                    (self.world.include_overrides_of(*k).into_iter())
                        .map(|o| (o.overridden, o.by))
                        .collect()
                })
                .contains(&(mid, by))
        })
    }
    fn extension_count(&self) -> usize {
        self.order.len()
    }
    fn extension_target(&self, e: usize) -> ClassId {
        self.world.extensions[self.order[e]].target
    }
    fn extension_always_active(&self, e: usize) -> bool {
        self.world.extensions[self.order[e]].always_active
    }
    fn extension_includes(&self, e: usize) -> Cow<'_, [ClassId]> {
        Cow::Borrowed(&self.includes[e])
    }
    fn extension_methods_named(&self, e: usize, name: &str) -> &[MethodId] {
        (self.world.extensions[self.order[e]].methods.get(name)).map_or(&[], |v| v.as_slice())
    }
    fn extension_applies(&self, e: usize, c: ClassId) -> bool {
        let info = &self.world.extensions[self.order[e]];
        if !info.is_conditional() {
            return true;
        }
        let mut applied = self.applied.borrow_mut();
        (applied.entry(c))
            .or_insert_with(|| self.world.applied_conditional_extensions(c))
            .contains(&info.id)
    }
}
