//! `World` (the checker's view) → `RtWorld` (what the runtime needs).

use quarz_ir::*;
use quarz_syntax::ast::ParamKind;
use quarz_types::testable::rt_type;
use quarz_types::{self as types, ClassKind, IntLiteralAs, Member, Synth, Type, World};

use crate::Lowerer;

fn param_kind(k: ParamKind) -> RtParamKind {
    match k {
        ParamKind::Positional => RtParamKind::Positional,
        ParamKind::Rest => RtParamKind::Rest,
        ParamKind::KeywordOnly => RtParamKind::KeywordOnly,
        ParamKind::KeywordRest => RtParamKind::KeywordRest,
        ParamKind::Block => RtParamKind::Block,
    }
}

/// What the lowering adds to `declared`'s tables: the classes' fields and
/// their defaults (the layouts), each method's function and whether it is
/// overridden, the constants' functions and the quoted blocks' trees, the
/// file names. Nothing `declared`'s rows read.
pub fn fill(rt: &mut RtWorld, world: &World, lw: &Lowerer, file_names: Vec<String>) {
    fill_classes(rt, world, lw, None);
    fill_rest(rt, world, lw, file_names);
}

/// `fill`'s part for the classes: their fields and defaults (the
/// layouts), for every class, or with `only` for those classes (the
/// static rounds' world, updated in place, #1057 PR 4: `Lowerer`'s
/// `static_world`).
pub(crate) fn fill_classes(
    rt: &mut RtWorld,
    world: &World,
    lw: &Lowerer,
    only: Option<&rustc_hash::FxHashSet<ClassId>>,
) {
    for (c, rc) in world.classes.iter().zip(rt.classes.iter_mut()) {
        if only.is_some_and(|o| !o.contains(&c.id)) {
            continue;
        }
        let layout = &lw.layouts[c.id as usize];
        // A type with a parameter in it has no name of its own: a
        // parameter prints as its name, which may be a class's
        // (`class Box[String]`).
        let ty_name = |t: &Type| {
            (!t.mentions_any_param() && !t.has_vars()).then(|| world.type_name(&world.devoid(t)))
        };
        // A declared field stored in one physical field keeps its
        // default there; a flattened one runs it through the
        // logical view. (The declared fields only for a class with
        // some: `all_fields` walks the superclass chain, and this runs
        // for every class at every round of a static phase, #1038.)
        let declared = if layout.ivars.is_empty() {
            Vec::new()
        } else {
            world.all_fields(c.id)
        };
        let ivars: Vec<RtIvar> = layout
            .ivars
            .iter()
            .enumerate()
            .map(|(i, iv)| {
                let default = lw.field_default(world, c.id, i);
                // (Only for a default the program wrote: see `RtIvar::literal`.)
                // (The layout's fields are the declared ones, in their order:
                // a literal shipped for another field would be placed in it
                // silently.)
                let field = declared.get(i).map(|(f, _)| f);
                assert!(
                    field.is_some_and(|f| f.name == iv.name),
                    "internal error: field {i} of `{}` is `{}` in the layout and {:?} declared",
                    c.name,
                    iv.name,
                    field.map(|f| &f.name)
                );
                let literal = default.and_then(|_| {
                    let e = field?.default.as_deref()?;
                    crate::func::default_at_call(e)
                        .then(|| literal_constant(e))
                        .flatten()
                });
                RtIvar {
                    name: iv.name.clone(),
                    ty: ty_name(&iv.ty),
                    slot: iv.slot,
                    flat: iv.flat,
                    default,
                    literal,
                }
            })
            .collect();
        let fields: Vec<RtField> = layout
            .slots
            .iter()
            .enumerate()
            .map(|(k, s)| RtField {
                name: s.name.clone(),
                default: ivars
                    .iter()
                    .find(|iv| iv.flat.is_none() && iv.slot as usize == k)
                    .and_then(|iv| iv.default),
                ty: ty_name(&s.ty),
                classes: match &s.ty {
                    Type::Class(..) => field_classes(&s.ty).unwrap_or_default(),
                    _ => Vec::new(),
                },
            })
            .collect();
        rc.ivars = ivars;
        rc.fields = fields;
    }
}

/// `fill`'s part for the rest, made for everything every time: each
/// method's function and whether it is overridden, the constants'
/// functions and the quoted blocks' trees, the deferred conformances and
/// the file names.
pub(crate) fn fill_rest(rt: &mut RtWorld, world: &World, lw: &Lowerer, file_names: Vec<String>) {
    // (Per round: the deferred check removes a class from the list during
    // a phase, and the program's final tables have none, every deferred
    // conformance having been checked by then, #801.)
    rt.deferred_conformance = if lw.static_mode {
        world.conformance_deferred.clone()
    } else {
        debug_assert!(
            world.conformance_deferred.is_empty(),
            "a conformance still deferred at the final lowering"
        );
        Vec::new()
    };
    for (m, rm) in world.methods.iter().zip(rt.methods.iter_mut()) {
        rm.overridden |= lw.overridden.contains(&m.id);
        assert!(!(rm.overridden && rm.is_extension), "an extension's method `{}` is never overridden: the checker refuses an abstract one (#534), the table has none (`RtMethod::dispatch`)", m.name);
        rm.func = lw.method_funcs.get(m.id as usize).copied().flatten();
    }
    rt.consts = world
        .consts
        .iter()
        .map(|c| RtConst {
            name: c.name.clone(),
            owner: c.owner,
            init: lw.const_funcs.get(c.id as usize).copied().flatten(),
            file: c.file,
        })
        .collect();
    // The quoted blocks' trees (docs/14 §6), after the world's.
    rt.consts.extend(lw.quoted_consts.iter().cloned());
    rt.file_names = file_names;
    // (Extend-only: a round's world, updated in place, has the earlier
    // rounds' symbols already, a fresh fill none.)
    let have = rt.symbols.len();
    for name in &lw.symbols[have..] {
        rt.symbols.push(name);
    }
}

/// The symbols of the program (#1129): the symbol literals its files and
/// the libraries it requires write, and the names they write that are
/// symbols at run time (`World::symbol_literals`, recorded by the parser,
/// so a name counts wherever it is written: in a method nothing calls, a
/// `static` statement, quoted code), and the names of its methods and
/// fields (generated ones too), each once, in the order found. Not a
/// symbol code computes (`to_sym`, baked into generated code too). What `JSON.decode` accepts as a `Symbol`; the runtime reads it
/// from `RtWorld::symbols` and never interns a decoded string otherwise.
///
/// Extend-only: it takes what the world added since the last call (its
/// lists only grow), so a compile-time round costs what is new.
pub fn declared_symbols(lw: &mut Lowerer, world: &World) {
    let (lits, methods, fields) = std::mem::take(&mut lw.symbol_marks);
    let mut fields = fields;
    let add = |lw: &mut Lowerer, name: &str| {
        if !lw.symbol_set.contains(name) {
            lw.symbol_set.insert(name.to_string());
            lw.symbols.push(name.to_string());
        }
    };
    for name in &world.symbol_literals[lits.min(world.symbol_literals.len())..] {
        add(lw, name);
    }
    for m in &world.methods[methods.min(world.methods.len())..] {
        add(lw, &m.name);
    }
    fields.resize(world.classes.len(), 0);
    for (c, seen) in world.classes.iter().zip(fields.iter_mut()) {
        for f in &c.fields[(*seen).min(c.fields.len())..] {
            add(lw, &f.name);
        }
        *seen = c.fields.len();
    }
    lw.symbol_marks = (world.symbol_literals.len(), world.methods.len(), fields);
}

/// The runtime's tables the declarations alone decide, with the rows over
/// them (`build_witness_rows`): the classes'
/// ancestors, lookup, class side and methods, the methods' signatures and
/// override table, the extensions and their witnesses. Built once per
/// program after its check (`Lowerer::declare`, where the safety net
/// reads the rows) and completed by the lowering (`fill`); the lowering's
/// fields are empty here.
pub fn declared(world: &World, out: &types::Output) -> RtWorld {
    declared_table(world, out).0
}

/// `declared` with the override table it built the method rows with: the
/// prelude's share from the snapshot made when `quarz` was built when the
/// program changes none of it (`crate::prelude`, #551), the rest made
/// here; otherwise everything made here (`declared_with`).
pub fn declared_table(world: &World, out: &types::Output) -> (RtWorld, Vec<Vec<MethodId>>) {
    let snap = match crate::prelude::usable(world) {
        Ok(snap) => snap,
        Err(why) => {
            crate::prelude::log(why);
            return declared_with(world, out, witness_record(world));
        }
    };
    let made = declared_over(world, out, snap);
    if crate::prelude::verify() {
        crate::prelude::compare(&made, &declared_with(world, out, witness_record(world)));
        crate::prelude::log("taken, compared");
    } else {
        crate::prelude::log("taken");
    }
    made
}

/// `declared_with` over the prelude's snapshot `snap`: its rows and
/// entries for the prelude's classes and methods, the same functions'
/// for the others.
fn declared_over(
    world: &World,
    out: &types::Output,
    snap: &crate::prelude::PreludeRt,
) -> (RtWorld, Vec<Vec<MethodId>>) {
    let (pc, pm) = (snap.classes.len(), snap.methods.len());
    let mut classes = snap.classes.clone();
    classes.extend(
        world.classes[pc..]
            .iter()
            .map(|c| class_row(world, out, c.id)),
    );
    let mut table = snap.table.clone();
    table.extend(world.override_table_from(pm as MethodId));
    let mut methods = snap.methods.clone();
    methods.extend(
        world.methods[pm..]
            .iter()
            .map(|m| method_row(world, m.id, &table[m.id as usize])),
    );
    let mut record = snap.record.clone();
    for c in pc..world.classes.len() {
        record.extend(witness_record_of(world, c as ClassId));
    }
    record.sort_unstable();
    record.dedup();
    let rt = declared_rest(world, classes, methods, &table, record, Some(snap));
    (rt, table)
}

/// The checker's witness record as the rows read it
/// (`RtWorld::witness_record`): (class, requirement, witness), sorted, one
/// entry per key (#536 step 3's S2).
pub fn witness_record(world: &World) -> Vec<(ClassId, MethodId, Option<MethodId>)> {
    let mut r: Vec<(ClassId, MethodId, Option<MethodId>)> = world
        .witness_record()
        .into_iter()
        .map(|(c, r, w, _)| (c, r, w))
        .collect();
    r.sort_unstable();
    r.dedup();
    r
}

/// Class `c`'s entries of `witness_record` (`World::witnesses_of`), sorted:
/// the record is their concatenation over the classes in order.
pub fn witness_record_of(world: &World, c: ClassId) -> Vec<(ClassId, MethodId, Option<MethodId>)> {
    let mut r: Vec<(ClassId, MethodId, Option<MethodId>)> = world
        .witnesses_of(c)
        .into_iter()
        .map(|(c, r, w, _)| (c, r, w))
        .collect();
    r.sort_unstable();
    r.dedup();
    r
}

/// `declared` with the witness record already made, and the override
/// table it built the method rows with (`World::override_table`).
pub fn declared_with(
    world: &World,
    out: &types::Output,
    record: Vec<(ClassId, MethodId, Option<MethodId>)>,
) -> (RtWorld, Vec<Vec<MethodId>>) {
    let classes: Vec<RtClass> = world
        .classes
        .iter()
        .map(|c| class_row(world, out, c.id))
        .collect();
    // (The override table, once, #536.)
    let table = world.override_table();
    let methods: Vec<RtMethod> = world
        .methods
        .iter()
        .map(|m| method_row(world, m.id, &table[m.id as usize]))
        .collect();
    let rt = declared_rest(world, classes, methods, &table, record, None);
    (rt, table)
}

/// Class `id`'s row of `RtWorld::classes`, as the declarations decide it
/// (`declared_with`; the lowering's fields are left empty for `fill`).
pub fn class_row(world: &World, out: &types::Output, id: ClassId) -> RtClass {
    let c = world.class(id);
    let members = c
        .members
        .iter()
        .filter_map(|(name, m)| match m {
            Member::Class(id) => Some((name.clone(), *id)),
            _ => None,
        })
        .collect();
    // (The conditional extensions that apply to the class, by their
    // place in `RtWorld::extensions`, #1870.)
    let order = extension_order(world);
    let mut applied: Vec<u32> = world
        .applied_conditional_extensions(id)
        .into_iter()
        .map(|e| order.iter().position(|x| *x == e).unwrap() as u32)
        .collect();
    applied.sort_unstable();
    RtClass {
        applied,
        name: c.name.clone(),
        kind: match c.kind {
            ClassKind::Class => RtClassKind::Class,
            ClassKind::Module => RtClassKind::Module,
            ClassKind::Data => RtClassKind::Data,
            ClassKind::Enum => RtClassKind::Enum,
            ClassKind::Variant => RtClassKind::Variant,
            ClassKind::Main => RtClassKind::Main,
        },
        superclass: match &c.superclass {
            Some(Type::Class(id, _)) => Some(*id),
            _ => None,
        },
        ancestors: world.shipped_row(c.id),
        // (Dispatch by name: without the modules of scoped and
        // conditional extensions, docs/01 §7; the marker as above.)
        lookup: {
            let mut l = world.lookup_ancestors(c.id);
            let marker = world.builtin.shareable;
            if c.type_params.is_empty()
                && !l.contains(&marker)
                && world.derived_shareable(c.id, &[])
            {
                l.push(marker);
            }
            l
        },
        fields: Vec::new(),
        ivars: Vec::new(),
        inherited_inits: out
            .inherited_inits
            .iter()
            .filter(|(sub, _, _)| *sub == c.id)
            .map(|(_, init, chosen)| (*init, *chosen))
            .collect(),
        with_init: world.with_initialize(c.id),
        methods: c
            .methods
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect(),
        singleton_methods: c
            .singleton_methods
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect(),
        // (The dispatch order: the top-level unconditional
        // extensions' modules with the own includes, #681.)
        class_side: world.class_dispatch_order(c.id),
        built_by_runtime: world.built_by_runtime(c.id),
        raisable_by_native: world.raisable_by_native(c.id),
        members,
        variants: c.variants.clone(),
        variant_of: c.variant_of,
        structural: matches!(c.kind, ClassKind::Data | ClassKind::Variant),
        key_methods: world.key_methods(c.id),
        is_exception: world.is_exception_class(c.id),
        is_abstract: c.is_abstract,
        generic: world.class_takes_type_args(c.id),
        objects: world.instances_are_objects(c.id),
        file: c.file,
        cog: c.cog.map(|i| {
            let info = &world.cogs[i as usize];
            (info.name.clone(), info.version.clone())
        }),
    }
}

/// The class a type shows as, at compile time and at run time: arguments
/// erased, `Object` for what is not one class (a union, `T?` included, a
/// type parameter). `Meta::MethodSig#result` and the other reflected
/// types, and `RtMethod::result` (`Meta::MethodRef#result`, #1011).
pub fn erase(world: &World, t: &Type) -> ClassId {
    match t {
        Type::Class(id, _) => *id,
        Type::ClassObject(..) | Type::TypeOf(_) => world.builtin.class_,
        Type::Tuple(_) => world.builtin.array,
        Type::Proc(..) => world.builtin.proc_,
        Type::Void => world.builtin.nil,
        _ => world.builtin.object,
    }
}

/// Method `id`'s row of `RtWorld::methods`, with its override table entry
/// `overrides` (`World::overrides`, a row of `override_table`); `func`
/// and the lowering's `overridden` are left for `fill`.
pub fn method_row(world: &World, id: MethodId, overrides: &[MethodId]) -> RtMethod {
    let m = world.method(id);
    let results = native_result_tests(world, m);
    let owner = world.class(m.owner);
    let overloaded = owner.methods.get(&m.name).is_some_and(|ids| ids.len() > 1);
    // An abstract method is always dispatched dynamically: its
    // implementation may be a class method of a class that
    // includes the module, which the class hierarchy walk does not see.
    // A class method is dispatched on the class it is called on
    // (`Circle.describe` runs `Circle.label` for an implicit
    // `label` in `Shape.describe`).
    // (`fill` adds the lowering's overridden methods.)
    let overridden = m.is_abstract;
    let synth = match &m.synth {
        Synth::None => RtSynth::None,
        Synth::FieldGet(name) => {
            RtSynth::FieldGet(world.field_index(m.owner, name).unwrap_or(0) as u32)
        }
        Synth::FieldSet(name) => {
            RtSynth::FieldSet(world.field_index(m.owner, name).unwrap_or(0) as u32)
        }
        Synth::DataInit => RtSynth::DataInit,
        Synth::DataWith => RtSynth::DataWith,
        Synth::DataToH => RtSynth::DataToH,
    };
    let fast_op = if m.is_native && (m.owner == world.builtin.int || m.owner == world.builtin.float)
    {
        FastOp::from_name(&m.name)
    } else {
        None
    };
    let mut row = RtMethod {
                shape: NO_SHAPE,
                name: m.name.clone(),
                owner: m.owner,
                singleton: m.singleton,
                params: m
                    .params
                    .iter()
                    .map(|p| RtParam {
                        name: p.name.clone(),
                        kind: param_kind(p.kind),
                        has_default: p.default.is_some(),
                        // (`Void` is `Nil` at run time.)
                        ty: rt_kind(world, &p.ty),
                        default: if m.is_native {
                            let d = p.default.as_deref().and_then(|e| {
                                Some(match (literal_constant(e)?, world.int_literal_as(&p.ty)) {
                                    (Constant::Int(i), IntLiteralAs::Float) => {
                                        Constant::Float(i as f64)
                                    }
                                    (Constant::Int(i), IntLiteralAs::Integer) => Constant::BigInt {
                                        digits: i.to_string(),
                                        base: 10,
                                    },
                                    (c, _) => c,
                                })
                            });
                            // (A call may skip it to name a later one by
                            // keyword: `Interp::native_positions` passes
                            // only a literal. Only a real native: a
                            // synthesized method binds its own, a data
                            // type's constructor in `Interp::bind_data_args`.)
                            debug_assert!(
                                p.default.is_none()
                                    || d.is_some()
                                    || !later_positional(m, &p.name)
                                    || m.synth != Synth::None,
                                "native `{}`: the default of `{}` is not a literal, though a positional parameter follows it",
                                m.name,
                                p.name
                            );
                            d
                        } else {
                            None
                        },
                    })
                    .collect(),
                has_block: m.block.is_some(),
                func: None,
                native_key: if m.is_native && m.synth == Synth::None {
                    Some(m.native_key(world))
                } else {
                    None
                },
                synth,
                is_abstract: m.is_abstract,
                is_extension: m.extension.is_some(),
                overloaded,
                overridden,
                fast_op,
                file: m.file,
                result: erase(world, &m.ret),
                ret: match &m.ret {
                    Type::Param(_) | Type::Var(_) => None,
                    t => Some(world.type_name(&world.devoid(t))),
                },
                overrides: overrides.to_vec(),
                makes: if m.is_native {
                    // A cog's native makes objects of its `native class`es
                    // only, which are final: `Self` in its declaration is
                    // the owner (`Counter.new -> Self`, docs/15). A
                    // standard native's `Self` (`dup`, `tap`) gives back
                    // the receiver's class, already live.
                    let own = world.native_cog(m.file).is_some().then_some(m.owner);
                    let mut out = Vec::new();
                    classes_in(&m.ret, own, &mut out);
                    if let Some((_, t)) = &m.block {
                        classes_in(t, own, &mut out);
                    }
                    out.sort_unstable();
                    out.dedup();
                    out
                } else {
                    Vec::new()
                },
                keyword_hash: m.generated.as_ref().is_some_and(|g| g.keywords),
                result_test: results.0,
                result_union: results.1,
                result_self: results.2,
                ext: m
                    .is_native
                    .then(|| world.native_cog(m.file))
                    .flatten()
                    .map(|cog| native_cog_index(world, cog)),
                positional_only: m.params.iter().all(|p| p.kind == ParamKind::Positional),
            };
    row.shape = RtMethod::shape_of(&row.params, row.has_block);
    row
}

/// The order of `RtWorld::extensions`, as the checker's extension ids:
/// the always-active ones (the prelude's) first, then the others, each in
/// declaration order. What `RtClass::applied` indexes.
fn extension_order(world: &World) -> Vec<types::ExtensionId> {
    world.shipped_extension_order()
}

/// The rest of `declared_with` over the class and method rows: the
/// extensions, the top-level names, the built-in ids, the file mains, the
/// include pairs and the rows over them (`class_override_rows`,
/// `RtWorld::build_witness_rows`).
fn declared_rest(
    world: &World,
    classes: Vec<RtClass>,
    methods: Vec<RtMethod>,
    table: &[Vec<MethodId>],
    record: Vec<(ClassId, MethodId, Option<MethodId>)>,
    snap: Option<&crate::prelude::PreludeRt>,
) -> RtWorld {
    // (The prelude's classes' entries from the snapshot, `snap`, #551.)
    let first = snap.map_or(0, |p| p.classes.len() as ClassId);
    // Every extension is listed: the always-active ones (the prelude's)
    // take part in dispatch by name and come first; any other only
    // through the modules it makes its target conform to (a module method
    // implemented for a class by an extension is found through it).
    let extensions: Vec<RtExtension> = extension_order(world)
        .into_iter()
        .map(|e| &world.extensions[e as usize])
        .map(|e| RtExtension {
            target: e.target,
            module: e.module,
            methods: e
                .methods
                .iter()
                .map(|(k, v)| (k.clone(), v.clone()))
                .collect(),
            always_active: e.always_active,
            includes: e
                .includes
                .iter()
                .filter_map(|t| match t {
                    Type::Class(id, _) => Some(*id),
                    _ => None,
                })
                .collect(),
            conditional: e.is_conditional(),
        })
        .collect();
    let top: quarz_ir::HashMap<String, ClassId> = world
        .top
        .iter()
        .filter_map(|(name, m)| match m {
            Member::Class(id) => Some((name.clone(), *id)),
            _ => None,
        })
        .collect();
    let b = &world.builtin;
    let standard_error = b.standard_error;
    let builtin = RtBuiltin {
        comparable: world.builtin.comparable,
        enumerable: world.builtin.enumerable,
        object: b.object,
        nil: b.nil,
        bool_: b.bool_,
        int: b.int,
        integer: b.integer,
        float: b.float,
        string: b.string,
        symbol: b.symbol,
        array: b.array,
        hash: b.hash,
        set: b.set,
        range: b.range,
        regexp: b.regexp,
        proc_: b.proc_,
        class_: b.class_,
        cog: b.cog,
        task: b.task,
        channel: b.channel,
        atom: b.atom,
        scope: b.scope,
        duration: b.duration,
        bytes: b.bytes,
        time: b.time,
        array_builder: b.array_builder,
        hash_builder: b.hash_builder,
        string_builder: b.string_builder,
        set_builder: b.set_builder,
        bytes_builder: b.bytes_builder,
        match_data: b.match_data,
        bytes_match_data: b.bytes_match_data,
        standard_error,
    };
    let _ = types::ClassId::default();
    let mut file_mains: Vec<Option<ClassId>> = Vec::new();
    for (id, c) in world.classes.iter().enumerate() {
        if c.kind == ClassKind::Main {
            if file_mains.len() <= c.file as usize {
                file_mains.resize(c.file as usize + 1, None);
            }
            file_mains[c.file as usize] = Some(id as ClassId);
        }
    }
    let mut rt = RtWorld {
        native_results: true,
        native_cogs: world
            .cogs
            .iter()
            .filter(|c| c.native)
            .map(|c| quarz_ir::RtNativeCog {
                name: c.name.clone(),
                methods: Vec::new(),
                classes: Vec::new(),
            })
            .collect(),
        classes,
        methods,
        consts: Vec::new(),
        extensions,
        // (The checker's witness record, which the abstract keys of the
        // rows read, #536 step 3's S2.)
        witness_record: record,
        override_rows: Vec::new(),
        witness_rows: Vec::new(),
        class_override_rows: Vec::new(),
        include_overrides: match snap {
            Some(p) => {
                let mut v = p.include_overrides.clone();
                v.extend(world.include_overrides_from(first));
                v
            }
            None => world.include_overrides(),
        },
        std_method_ids: std_method_ids(world),
        json_native_classes: json_native_classes(world),
        json_serializable: {
            let mut s = world.json_serializable_classes();
            s.sort_unstable();
            s
        },
        compares_with: world.compares_with(),
        top,
        builtin,
        file_names: Vec::new(),
        file_mains,
        // (Filled by the lowering: `declared_symbols`, `fill_rest`.)
        symbols: Default::default(),
        // (Per round, `fill`.)
        deferred_conformance: Vec::new(),
    };
    // Each native cog's classes (`native class`).
    for (id, c) in world.classes.iter().enumerate() {
        if !c.is_native {
            continue;
        }
        if let Some(cog) = world.native_cog(c.file) {
            let k = native_cog_index(world, cog) as usize;
            if let Some(nc) = rt.native_cogs.get_mut(k) {
                // (Whether some value of the class may be `Shareable`,
                // which the library's own mark must then assert: the
                // run-time view, which takes a conditional extension's
                // include for the bare class, #1849.)
                let shareable =
                    world.class_is_a_at_run_time(id as ClassId, world.builtin.shareable);
                nc.classes.push((id as ClassId, c.name.clone(), shareable));
            }
        }
    }
    // Each native cog's declarations (before any shake: ids stay).
    for (id, m) in rt.methods.iter().enumerate() {
        if let (Some(cog), Some(key)) = (m.ext, &m.native_key) {
            rt.native_cogs[cog as usize]
                .methods
                .push((id as quarz_ir::MethodId, key.clone()));
        }
    }
    rt.class_override_rows = class_override_rows(world, &rt, table, first, snap);
    match snap {
        Some(p) => {
            rt.build_witness_rows_from(first, p.override_rows.clone(), p.witness_rows.clone())
        }
        None => rt.build_witness_rows(),
    }
    // (About 0.035 s a program in a debug build; `QUARZ_VERIFY=0` turns
    // it off there, as the facts.)
    let verify = std::env::var_os("QUARZ_VERIFY");
    if verify.as_ref().map_or(cfg!(debug_assertions), |v| v != "0") {
        check_dispatch_walk(world, &rt);
        check_declared_answers(world, &rt);
    }
    rt
}

/// The answers the abstract-method check took from dispatch's walk while
/// the classes were declared (`World::dispatch_asked`, #1890), asked again
/// of the finished tables: the walk at declaration must be the walk the
/// run time takes. The latest answer for a key counts (a later pass checks
/// a class again when an extension changes its row). A difference is an
/// internal error: the check judged a world other than the one shipped
/// (a class not checked again after a later declaration changed its
/// row). A warm run's list holds only what was checked again.
fn check_declared_answers(world: &World, rt: &RtWorld) {
    let method = |id: quarz_ir::MethodId| &rt.methods[id as usize];
    let shipped = quarz_ir::RtTables {
        world: rt,
        method: &method,
    };
    let asked = std::mem::take(&mut *world.dispatch_asked.borrow_mut());
    let mut latest: HashMap<(ClassId, MethodId), Option<MethodId>> = HashMap::default();
    for (c, m, found) in asked {
        latest.insert((c, m), found);
    }
    for ((c, m), found) in latest {
        let now = quarz_ir::find_override_in(&shipped, c, m);
        let show = |x: Option<MethodId>| {
            x.map(|x| method(x).name.clone() + " of " + &rt.class(method(x).owner).name)
        };
        assert!(
            now == found,
            "internal error: the abstract-method check took {:?} for `{}`'s `{}`, dispatch's walk over the shipped tables gives {:?} (#1890)",
            show(found),
            rt.class(c).name,
            method(m).name,
            show(now),
        );
    }
}

/// The oracle of #1890's move: dispatch's walk (`find_override_in`) gives
/// the same answer over the `World` (`DispatchWorld`, what the checker
/// asks) as over the tables shipped from it (`RtTables`, what the runtime
/// asks), for every class with values and every question the lowering's
/// tables put to the walk, before `shake` (which prunes the tables and
/// builds the rows again, with no `World` to compare with): each instance
/// method of the class's row, a module's non-abstract one as
/// `witness_rows_of` asks it (an extension's own method among the
/// candidates, #1870). A module's abstract one needs no question of its
/// own: `recorded_witness` asks the walk on the record's entry, a method
/// whose owner is in the row (asserted here), so already a key. A
/// difference is an internal error: the adapters read something other
/// than what the lowering ships. Run in debug builds and under
/// `QUARZ_VERIFY`.
fn check_dispatch_walk(world: &World, rt: &RtWorld) {
    let method = |id: quarz_ir::MethodId| &rt.methods[id as usize];
    let shipped = quarz_ir::RtTables {
        world: rt,
        method: &method,
    };
    let declared = quarz_types::dispatch::DispatchWorld::new(world);
    for (cid, c) in rt.classes.iter().enumerate() {
        let cid = cid as ClassId;
        if matches!(c.kind, RtClassKind::Module | RtClassKind::Main) {
            continue;
        }
        for &anc in &c.ancestors {
            for &key in rt.class(anc).methods.values().flatten() {
                let m = method(key);
                if m.owner != anc || m.singleton || m.is_extension {
                    continue;
                }
                // (A module's abstract method: the walk is asked for the
                // record's entry, which `recorded_witness` resolves unless
                // it is none, an extension's or an abstract one; its owner
                // is in the row, so it is a key of this loop too.)
                if m.is_abstract && rt.in_witness_rows(&method, cid, key) {
                    let entry = rt.record_entry(&method, cid, key);
                    if let Some(w) =
                        entry.filter(|w| !method(*w).is_extension && !method(*w).is_abstract)
                    {
                        assert!(
                            c.ancestors.contains(&method(w).owner),
                            "internal error: the record's entry for `{}`'s `{}` is `{}` of `{}`, outside its row (#1890)",
                            c.name,
                            m.name,
                            method(w).name,
                            rt.class(method(w).owner).name,
                        );
                    }
                    continue;
                }
                let a = quarz_ir::find_override_in(&shipped, cid, key);
                let b = declared.find_override(cid, key);
                assert!(
                    a == b,
                    "internal error: dispatch's walk for `{}`'s `{}` of `{}` gives {:?} over the shipped tables, {:?} over the world (#1890)",
                    c.name,
                    m.name,
                    rt.class(anc).name,
                    a.map(|x| method(x).name.clone() + " of " + &rt.class(method(x).owner).name),
                    b.map(|x| method(x).name.clone() + " of " + &rt.class(method(x).owner).name),
                );
            }
        }
    }
}

/// `class_override_rows` for every class (the prelude's snapshot keeps
/// them before `build_witness_rows` filters them, `crate::prelude`).
pub(crate) fn class_override_rows_all(
    world: &World,
    rt: &RtWorld,
    table: &[Vec<MethodId>],
) -> Vec<(ClassId, MethodId, MethodId)> {
    class_override_rows(world, rt, table, 0, None)
}

/// The rows of `RtWorld::class_override_rows`: for every key
/// `RtWorld::in_class_override_rows` admits, what a call of the method on
/// the class object runs, by `World::class_method_target` over the
/// override table the methods ship (`table`). The candidates are the class
/// methods of each class object's ancestors and the instance methods of
/// `Type`'s classes named like a class method of its class side; the
/// predicate decides which are keys.
fn class_override_rows(
    world: &World,
    rt: &RtWorld,
    table: &[Vec<MethodId>],
    first: ClassId,
    snap: Option<&crate::prelude::PreludeRt>,
) -> Vec<(ClassId, MethodId, MethodId)> {
    let type_owners = rt.type_side_owners();
    // (The classes before `first`: the snapshot's rows, as this made them.)
    let mut rows: Vec<(ClassId, MethodId, MethodId)> =
        snap.map_or_else(Vec::new, |p| p.class_override_rows.clone());
    for cid in first..rt.classes.len() as ClassId {
        rows.extend(class_override_rows_of(world, rt, table, &type_owners, cid));
    }
    rows.sort_unstable();
    rows
}

/// The rows of `class_override_rows` whose class object is `cid`, with
/// `type_owners` (`RtWorld::type_side_owners`) computed once by the
/// caller. Sorted by method; none for a file's top level.
pub fn class_override_rows_of(
    world: &World,
    rt: &RtWorld,
    table: &[Vec<MethodId>],
    type_owners: &[ClassId],
    cid: ClassId,
) -> Vec<(ClassId, MethodId, MethodId)> {
    let method = |id: MethodId| &rt.methods[id as usize];
    let overrides = |m: MethodId| table[m as usize].clone();
    let mut rows: Vec<(ClassId, MethodId, MethodId)> = Vec::new();
    let c = rt.class(cid);
    if c.kind == RtClassKind::Main {
        return rows;
    }
    let mut cands: Vec<MethodId> = Vec::new();
    for &o in std::iter::once(&cid).chain(c.ancestors.iter()) {
        cands.extend(rt.class(o).singleton_methods.values().flatten().copied());
    }
    // (`Type`'s classes' instance methods named like a class method on
    // the class side: each name looked up in their tables.)
    for name in c
        .class_side
        .iter()
        .flat_map(|k| rt.class(*k).singleton_methods.keys())
    {
        for &t in type_owners {
            if let Some(ids) = rt.class(t).methods.get(name) {
                cands.extend(ids.iter().copied().filter(|&m| method(m).owner == t));
            }
        }
    }
    cands.sort_unstable();
    cands.dedup();
    for b in cands {
        if rt.in_class_override_rows_with(&method, Some(type_owners), cid, b) {
            rows.push((cid, b, world.class_method_target(&overrides, cid, b)));
        } else {
            // (Outside the set a call runs the method itself: the
            // function must agree, or the key set and the function
            // have drifted apart.)
            debug_assert_eq!(
                world.class_method_target(&overrides, cid, b),
                b,
                "internal error: `{}` on `{}` is outside the class override rows, \
                     but class_method_target replaces it",
                rt.methods[b as usize].name,
                c.name
            );
        }
    }
    rows.sort_unstable();
    rows
}

/// For a native, the run-time test of its declared result
/// (`testable::rt_type`, the class alone: `RtMethod::result_test`), and,
/// when overloads share its native, the union of theirs
/// (`RtMethod::result_union`). `Self` is tested as the owner (#1187: an
/// approximation that accepts more, and for a module's or `Object`'s
/// native anything the owner admits); for a native of one overload, the
/// result's members besides `Self` are also given apart
/// (`RtMethod::result_self`, #1190), for the entries that test `Self` as
/// the receiver's class.
fn native_result_tests(
    world: &World,
    m: &types::MethodInfo,
) -> (Option<RtType>, Option<RtType>, Option<RtType>) {
    if !m.is_native || m.synth != Synth::None {
        return (None, None, None);
    }
    let test = |m: &types::MethodInfo| self_as_owner(rt_type(&m.ret), &m.ret, m.owner);
    let own = test(m);
    let key = m.native_key(world);
    let mut shared: Vec<RtType> = Vec::new();
    // (A class method's overloads are the class's class methods: `Random.rand`.)
    let class = world.class(m.owner);
    let table = if m.singleton {
        &class.singleton_methods
    } else {
        &class.methods
    };
    if let Some(ids) = table.get(&m.name) {
        for &id in ids {
            let o = world.method(id);
            if o.is_native && o.synth == Synth::None && o.native_key(world) == key {
                let t = test(o);
                if !shared.contains(&t) {
                    shared.push(t);
                }
            }
        }
    }
    let union = (shared.len() > 1).then_some(RtType::Union(shared));
    let besides_self = if union.is_none() {
        besides_self(&m.ret)
    } else {
        None
    };
    (Some(own), union, besides_self)
}

/// The test of `ret`'s members other than `Self` when `Self` is `ret` or
/// one of its union's members (`Nothing` for `Self` alone), else `None`.
fn besides_self(ret: &Type) -> Option<RtType> {
    let is_self = |t: &Type| matches!(t, Type::Param(p) if *p == types::declare::SELF_PARAM);
    match ret {
        t if is_self(t) => Some(RtType::Nothing),
        Type::Union(ms) if ms.iter().any(is_self) => Some(RtType::Union(
            ms.iter().filter(|t| !is_self(t)).map(rt_type).collect(),
        )),
        _ => None,
    }
}

/// `test` (the run-time test of `ret`) with `Self`, which it tests as
/// anything, as the class `owner` (at the top or a union's member).
fn self_as_owner(test: RtType, ret: &Type, owner: ClassId) -> RtType {
    let is_self = |t: &Type| matches!(t, Type::Param(p) if *p == types::declare::SELF_PARAM);
    match ret {
        t if is_self(t) => RtType::Class(owner),
        Type::Union(ms) if ms.iter().any(is_self) => RtType::Union(
            ms.iter()
                .map(|t| {
                    if is_self(t) {
                        RtType::Class(owner)
                    } else {
                        rt_type(t)
                    }
                })
                .collect(),
        ),
        _ => test,
    }
}

/// Whether a positional parameter of `m` follows the one named `name`.
fn later_positional(m: &types::MethodInfo, name: &str) -> bool {
    m.params
        .iter()
        .skip_while(|p| p.name != name)
        .skip(1)
        .any(|p| p.kind == ParamKind::Positional)
}

/// A default written as a literal, as a constant: what a native's
/// skipped parameter takes (`RtParam::default`), and the first case of
/// what a `data` construction fills in for its omitted fields
/// (`func::default_at_call`, #921, #940).
pub(crate) fn literal_constant(e: &quarz_syntax::ast::Expr) -> Option<Constant> {
    use types::LiteralDefault as L;
    Some(match types::literal_default(e)? {
        L::Nil => Constant::Nil,
        L::Bool(b) => Constant::Bool(b),
        L::Int(i) => Constant::Int(i),
        L::Float(f) => Constant::Float(f),
        L::Symbol(s) => Constant::Symbol(s),
    })
}

/// Cog `cog`'s place in `RtWorld::native_cogs` (the world's cogs that
/// bring native code, in order).
fn native_cog_index(world: &World, cog: u32) -> u32 {
    world.cogs[..cog as usize]
        .iter()
        .filter(|c| c.native)
        .count() as u32
}

/// A parameter's machine kind (`RtParam::ty`), from the class id: `Int`,
/// `Float`, `Bool` or `Nil` for a parameter declared of that built-in
/// class with no type arguments, `None` for any other type. The set is
/// what the readers match, and no more:
/// - `verify` (an `Int`/`Float` `BinOp`'s right operand through
///   `has_type`, which answers for no other name; an `Arg`): `Int`,
///   `Float`;
/// - `quarz_ir::live::numeric_param_of`: `Int`, `Float`;
/// - the AOT's `unbox`: `bin_types` and `param_num` `Int`, `Float`;
///   `param_bool` `Bool`; `Mach::of` for `typed_sigs`' parameters `Int`,
///   `Float`, `Bool`, `Nil` (`Nil`, as `None`, is boxed there);
/// - `inline::scalar_param` (a parameter whose release no program sees,
///   #2070): any of the four.
fn rt_kind(world: &World, t: &Type) -> Option<String> {
    let b = &world.builtin;
    match t {
        Type::Class(c, args) if args.is_empty() => [
            (b.int, "Int"),
            (b.float, "Float"),
            (b.bool_, "Bool"),
            (b.nil, "Nil"),
        ]
        .iter()
        .find(|(k, _)| k == c)
        .map(|(_, name)| name.to_string()),
        _ => None,
    }
}

/// The classes a field's declared type is made of, itself first, when
/// every node of it is a class (`Type::Class`), through unions and tuples
/// (`Array[Int]?`, `Array[[Int, String]]`); `None` as soon as any node is
/// anything else: a procedure (whose release frees what it captured), a
/// class object, a type parameter, an inference variable, `Void`,
/// `Nothing`. Written to refuse, unlike `classes_in`: every variant is
/// named, so a new one is a compile error here (`RtField::classes`,
/// #704).
fn field_classes(t: &Type) -> Option<Vec<ClassId>> {
    fn walk(t: &Type, out: &mut Vec<ClassId>) -> Option<()> {
        match t {
            Type::Class(c, args) => {
                out.push(*c);
                for a in args {
                    walk(a, out)?;
                }
                Some(())
            }
            Type::Union(ts) | Type::Tuple(ts) => {
                for t in ts {
                    walk(t, out)?;
                }
                Some(())
            }
            Type::Proc(..)
            | Type::ClassObject(..)
            | Type::TypeOf(_)
            | Type::Param(_)
            | Type::Var(_)
            | Type::Void
            | Type::Nothing => None,
        }
    }
    let mut out = Vec::new();
    walk(t, &mut out)?;
    Some(out)
}

/// The classes `t` names (as instances or as class objects), and
/// `self_class` for `Self` when it is given.
fn classes_in(t: &Type, self_class: Option<ClassId>, out: &mut Vec<ClassId>) {
    match t {
        Type::Class(c, args) | Type::ClassObject(c, args) => {
            out.push(*c);
            for a in args {
                classes_in(a, self_class, out);
            }
        }
        Type::TypeOf(t) => classes_in(t, self_class, out),
        Type::Union(ts) | Type::Tuple(ts) => {
            for t in ts {
                classes_in(t, self_class, out);
            }
        }
        Type::Proc(recv, params, ret, _, kws) => {
            if let Some(r) = recv {
                classes_in(r, self_class, out);
            }
            for p in params.iter().chain(kws.iter().map(|k| &k.ty)) {
                classes_in(p, self_class, out);
            }
            classes_in(ret, self_class, out);
        }
        Type::Param(p) if *p == types::declare::SELF_PARAM => out.extend(self_class),
        Type::Nothing | Type::Void | Type::Param(_) | Type::Var(_) => {}
    }
}

/// `quarz_ir::STD_METHOD_IDS` resolved over the standard library's own
/// declarations (the prelude's and the std modules', not an extension's
/// or a program's): each key names exactly one method of its owner, of
/// the name, taking a block or not as it says, its owner a class of the
/// module's file (`World::std_module_file`). An entry of a std module
/// the program does not load is absent (`None`); in a loaded one, any
/// other count than one (a misnamed owner included) is an internal error
/// naming the key (#1333): the run time calls these by id, never by name.
pub fn std_method_ids(world: &World) -> Vec<Option<MethodId>> {
    let std = |file: u32| file == 0 || world.std_files.contains(&file);
    quarz_ir::STD_METHOD_IDS
        .iter()
        .map(|&(key, module, owner, name, block)| {
            let file = world.std_module_file(module)?;
            let owners: Vec<ClassId> = (world.std_classes(owner).into_iter())
                .filter(|&c| world.class(c).file == file)
                .collect();
            let found: Vec<MethodId> = (owners.iter())
                .flat_map(|&c| world.class(c).methods.get(name).into_iter().flatten().copied())
                .filter(|&m| {
                    let m = world.method(m);
                    !m.singleton && m.extension.is_none() && std(m.file) && m.block.is_some() == block
                })
                .collect();
            match found.as_slice() {
                [m] => Some(*m),
                _ => panic!(
                    "internal error: `{key}` stands for {} method(s) `{owner}#{name}`{} of the standard library (`{module}`), not one",
                    found.len(),
                    if block { " taking a block" } else { "" }
                ),
            }
        })
        .collect()
}

/// `quarz_ir::JSON_STD_CLASSES` resolved over the standard library's
/// own declarations: the one class of the name in its module's file
/// (`World::std_module_file`), `None` when the program does not load the
/// module; in a loaded one, any other count is an internal error naming it.
pub fn json_native_classes(world: &World) -> Vec<Option<ClassId>> {
    (quarz_ir::JSON_STD_CLASSES.iter())
        .map(|&(module, name, ..)| {
            let file = world.std_module_file(module)?;
            let found: Vec<ClassId> = (world.std_classes(name).into_iter())
                .filter(|&c| world.class(c).file == file)
                .collect();
            match found.as_slice() {
                [c] => Some(*c),
                _ => panic!(
                    "internal error: {} class(es) `{name}` in the std module `{module}`, not one (quarz_ir::JSON_STD_CLASSES)",
                    found.len()
                ),
            }
        })
        .collect()
}

#[cfg(test)]
mod std_table_tests {
    /// Every module the tables of std names give is the prelude or a std
    /// module (`quarz_types::load::STD_MODULES`): an entry naming no module
    /// would read as one the program never loads, and stay absent.
    #[test]
    fn the_tables_name_std_modules() {
        let known =
            |m: &str| m == "prelude" || quarz_types::load::STD_MODULES.iter().any(|(n, _)| *n == m);
        for (key, module, ..) in quarz_ir::STD_METHOD_IDS {
            assert!(
                known(module),
                "`{key}` names the std module `{module}`, which does not exist"
            );
        }
        for (module, name, ..) in quarz_ir::JSON_STD_CLASSES {
            assert!(
                known(module),
                "`{name}` names the std module `{module}`, which does not exist"
            );
        }
    }
}
