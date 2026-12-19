//! `quarz check --tree`: a checked program as JSON, for the differential
//! tests of the Lean model of the checker's core (`formal/quarz-core`).
//! Not for users: the format changes with the model, without notice.
//!
//! What it holds: each unit's syntax tree as parsed (the AST's own serde
//! form) and the definitions of the methods they define, the type the
//! checker gave each of their nodes (a variable read's
//! is the type it is narrowed to there; constants' initializers and field
//! defaults are there too), the nodes checked more than once with
//! different types, the type of an op-assignment's target's current
//! value (`op_targets`), the result type a block literal declares
//! (`block_results`, by its call's id), the expansion each `for` was checked as, what each call resolved to and
//! each constant read names, the table of a call on a union receiver
//! (`union_calls`: each tested member's type and its method, in the order
//! the run time tests them; `union_conflicts`: the calls that go by name
//! instead), every class (the
//! built-in ones included: types refer to classes by id, with the names
//! of their instance methods and their linearization), and the
//! methods the units define or call, with their type parameters (and the
//! parameters a class test made, `T & C`: `narrowed_params`; the
//! extensions' too, and the id `Self` goes by). Which
//! programs are in the model's range is for the Lean side to judge.

use serde_json::{json, Map, Value};

use quarz_types::check::{CallTarget, ConstTarget};
use quarz_types::declare::SELF_PARAM;
use quarz_types::types::{MethodId, Type};
use quarz_types::world::{ClassInfo, TypeParamInfo, View, World};
use quarz_types::Checked;

/// The version of the format, bumped when it changes. (15: a compound
/// assignment's node carries `reader_id` and `op_id`, its reader's and
/// its operator's own call nodes, whose records are in `calls`,
/// `union_calls` and `union_conflicts`, #1517.)
const FORMAT: u32 = 15;

/// An AST node as JSON, a block's implicit `it` (docs/01 §9) shown as the
/// parameter it is.
fn ast(node: Result<Value, serde_json::Error>) -> Value {
    fn strip(v: &mut Value) {
        match v {
            Value::Object(o) => {
                o.remove("implicit");
                o.values_mut().for_each(strip);
            }
            Value::Array(a) => a.iter_mut().for_each(strip),
            _ => {}
        }
    }
    let mut v = node.unwrap_or(Value::Null);
    strip(&mut v);
    v
}

/// `Key.f(...)` (or `cog.f(...)`), a cog's public function (docs/10 §6),
/// shown as the function call it is: `"function": true` and no receiver,
/// as `::f(...)` is (the module is not evaluated, nor passed).
fn functions_as_such(world: &World, out: &quarz_types::Output, mut v: Value) -> Value {
    fn walk(world: &World, out: &quarz_types::Output, v: &mut Value) {
        match v {
            Value::Object(o) => {
                let id = o.get("id").and_then(Value::as_u64);
                if let (Some(id), Some(Value::Object(kind))) = (id, o.get_mut("kind")) {
                    if let Some(Value::Object(call)) = kind.get_mut("Call") {
                        let by_name = call.get("safe_nav") == Some(&Value::Bool(false))
                            && call
                                .get("recv")
                                .and_then(|r| r.get("kind"))
                                .is_some_and(|k| k.get("Const").is_some());
                        let to_function = matches!(
                            out.calls.get(&(id as u32)),
                            Some(CallTarget::Method { method })
                                if world.class(world.method(*method).owner).kind
                                    == quarz_types::world::ClassKind::Main
                        );
                        if by_name && to_function {
                            call.insert("recv".to_string(), Value::Null);
                            call.insert("function".to_string(), Value::Bool(true));
                        }
                    }
                }
                for (_, x) in o.iter_mut() {
                    walk(world, out, x);
                }
            }
            Value::Array(a) => {
                for x in a {
                    walk(world, out, x);
                }
            }
            _ => {}
        }
    }
    walk(world, out, &mut v);
    v
}

pub fn tree(checked: &Checked) -> Value {
    let world = &checked.world;
    let out = &checked.output;
    let units: Vec<Value> = checked
        .units
        .iter()
        .map(|u| {
            json!({
                "file": u.file,
                "name": u.name,
                // (A standard library module's, #1813: what a unit's name
                // cannot tell. A unit is never the prelude, file 0, which
                // the world's other tests of a std file also count.)
                "std": world.std_files.contains(&u.file),
                "main_class": u.main_class,
                "body": functions_as_such(world, out, ast(serde_json::to_value(&u.body))),
            })
        })
        .collect();
    // The methods the units define (with their definitions: a unit's
    // body holds its top-level statements only).
    let files: Vec<u32> = checked.units.iter().map(|u| u.file).collect();
    let defined: Vec<MethodId> = world
        .methods
        .iter()
        .filter(|m| files.contains(&m.file))
        .map(|m| m.id)
        .collect();
    let defs: Vec<Value> = defined
        .iter()
        .map(|id| match &world.method(*id).body {
            Some(def) => functions_as_such(world, out, ast(serde_json::to_value(&**def))),
            None => Value::Null,
        })
        .collect();
    // Their constants' initializers and their classes' field defaults,
    // checked apart from the bodies too.
    let consts: Vec<Value> = world
        .consts
        .iter()
        .filter(|c| files.contains(&c.file))
        .map(|c| {
            json!({
                "id": c.id,
                "name": c.name,
                "owner": c.owner,
                "type": c.ty.as_ref().map(ty),
                "value": c.value.as_deref().map(|e| ast(serde_json::to_value(e))),
            })
        })
        .collect();
    let defaults: Vec<Value> = world
        .classes
        .iter()
        .filter(|c| files.contains(&c.file))
        .flat_map(|c| {
            c.fields.iter().filter_map(move |f| {
                let d = f.default.as_deref()?;
                Some(json!({
                    "class": c.id,
                    "field": f.name,
                    "value": ast(serde_json::to_value(d)),
                }))
            })
        })
        .collect();
    // The nodes of all of these: their types and calls.
    let mut ids = Vec::new();
    for u in &units {
        node_ids(&u["body"], &mut ids);
    }
    for d in defs.iter().chain(&consts).chain(&defaults) {
        node_ids(d, &mut ids);
    }
    ids.sort_unstable();
    ids.dedup();
    let mut node_types = Map::new();
    let mut op_targets = Map::new();
    let mut block_results = Map::new();
    let mut calls = Map::new();
    let mut union_calls = Map::new();
    let mut const_targets = Map::new();
    let mut methods: Vec<MethodId> = Vec::new();
    for &id in &ids {
        let id32 = id as u32;
        if let Some(t) = out.node_types.get(&id32) {
            node_types.insert(id.to_string(), ty(t));
        }
        if let Some(t) = out.op_targets.get(&id32) {
            op_targets.insert(id.to_string(), ty(t));
        }
        if let Some(t) = out.block_results.get(&id32) {
            block_results.insert(id.to_string(), ty(t));
        }
        if let Some(c) = out.calls.get(&id32) {
            let mut v = call(c, &mut methods);
            // A generic method's call: the type arguments it was resolved
            // with, in the method's order of its type parameters.
            if let (Some(args), Value::Object(o)) = (out.call_type_args.get(&id32), &mut v) {
                o.insert("type_args".to_string(), type_args(args));
            }
            calls.insert(id.to_string(), v);
        }
        // A call on a union receiver: the checker's table as it stands,
        // the order included (the lowering tests the entries in it).
        if let Some(table) = out.union_calls.get(&id32) {
            let entries: Vec<Value> = table
                .iter()
                .map(|(t, m)| {
                    methods.push(*m);
                    json!({ "type": ty(t), "method": m })
                })
                .collect();
            union_calls.insert(id.to_string(), Value::Array(entries));
        }
        if let Some(t) = out.const_targets.get(&id32) {
            let (kind, n) = match t {
                ConstTarget::Const(n) => ("const", *n),
                ConstTarget::Class(n) => ("class", *n),
                ConstTarget::VariantSingleton(n) => ("variant", *n),
            };
            const_targets.insert(id.to_string(), json!({ "t": kind, "id": n }));
        }
    }
    let among = |set: &dyn Fn(u32) -> bool| -> Vec<u64> {
        ids.iter().copied().filter(|id| set(*id as u32)).collect()
    };
    let varied = among(&|id| out.varied_types.contains(&id));
    // A `for` holds both its expansions; these were checked as `each`,
    // the others as `comprehension` (the other's nodes have no types).
    let for_each = among(&|id| out.for_loops.contains(&id));
    let union_conflicts = among(&|id| out.union_conflicts.contains(&id));
    // The `case … when` without `else` the checker took as covering
    // their subject (its record of its own verdict).
    let covering_cases = among(&|id| out.covering_cases.contains(&id));
    // A `rescue` clause's classes as the checker resolved them (a name
    // may be an alias, or a class of an enclosing module), by where the
    // clause starts; `StandardError` for a clause that names none.
    let rescue_classes: Map<String, Value> = out
        .rescue_classes
        .iter()
        .map(|(span, classes)| (span.start.to_string(), json!(classes)))
        .collect();
    let definitions: Vec<Value> = defined
        .iter()
        .zip(defs)
        .map(|(id, d)| json!({ "method": id, "def": d }))
        .collect();
    // The methods the units define, those they call, and those of every
    // included module (a class's own method of a module's name must
    // match the module's signature, which calls it).
    methods.extend(&defined);
    for c in &world.classes {
        for inc in &c.includes {
            if let Type::Class(mid, _) = inc {
                methods.extend(world.class(*mid).methods.values().flatten());
            }
        }
    }
    methods.sort_unstable();
    methods.dedup();
    json!({
        "format": FORMAT,
        "units": units,
        "node_types": node_types,
        "op_targets": op_targets,
        "block_results": block_results,
        "varied_types": varied,
        "for_each": for_each,
        "calls": calls,
        "union_calls": union_calls,
        "union_conflicts": union_conflicts,
        "covering_cases": covering_cases,
        "overrides": overrides(world, &files),
        "witnesses": witnesses(world, &files),
        "rescue_classes": rescue_classes,
        "const_targets": const_targets,
        "classes": classes(world),
        "methods": methods.iter().map(|m| method(world, *m)).collect::<Vec<_>>(),
        "definitions": definitions,
        "consts": consts,
        "field_defaults": defaults,
        "narrowed_params": narrowed_params(world),
        "extensions": extensions(world),
        // `Self` in a signature, a type parameter of its own.
        "self_param": SELF_PARAM,
    })
}

/// The pairs a dynamic dispatch can put one method in the place of
/// another by, for the methods the units define, as the checker's one
/// function gives them (`World::dispatch_pairs_over`, over the override
/// table and the include pairs of both sides, as the lowering ships
/// them): `by` in the place of `overridden`, in `class` where an include
/// or a class side's extension witness (`extension`) makes the pair, and
/// `null` for the override table's. Nothing is derived here. An abstract
/// method's dispatch is the other road, the witness record's.
fn overrides(world: &World, files: &[u32]) -> Vec<Value> {
    world
        .dispatch_pairs_over(
            &world.override_table(),
            &world.include_overrides(),
            &world.class_include_overrides(),
        )
        .into_iter()
        .filter(|p| files.contains(&world.method(p.by).file))
        .map(|p| {
            json!({
                "by": p.by,
                "overridden": p.replaced,
                "class": p.class,
                "extension": p.ext,
            })
        })
        .collect()
}

/// The witness record's rows (`World::witness_record`, which the lowering
/// ships to the run time) for the abstract methods the units declare in
/// their modules: for a class (an abstract one too) that conforms to the
/// module, the method that runs for the requirement on its values
/// (`null`: none),
/// and the extension whose conformance it is (`null`: the class's own).
fn witnesses(world: &World, files: &[u32]) -> Vec<Value> {
    world
        .witness_record()
        .into_iter()
        .filter(|(_, r, _, _)| files.contains(&world.method(*r).file))
        .map(|(c, r, w, e)| json!({ "class": c, "requirement": r, "witness": w, "extension": e }))
        .collect()
}

/// A call's type arguments: each type parameter's id and its type.
fn type_args(args: &quarz_types::check::TypeArgs) -> Value {
    Value::Array(
        args.iter()
            .map(|(p, t)| json!({"param": *p, "type": ty(t)}))
            .collect(),
    )
}

/// The extensions, with their type parameters (an extension's method
/// names them: `methods[].extension`), what they extend, the file that
/// declares each, the module whose body declares it (`null` at an
/// application's or script's top level; a library cog's root module for
/// its files' top level: an extension in a module's body is active only
/// under `using`, format 11), what each includes, and their method names.
fn extensions(world: &World) -> Vec<Value> {
    world
        .extensions
        .iter()
        .map(|e| {
            json!({
                "id": e.id,
                "target": e.target,
                "type_params": e.type_params.iter().map(type_param).collect::<Vec<_>>(),
                "target_args": e.target_args.iter().map(ty).collect::<Vec<_>>(),
                "file": e.file,
                "module": e.module,
                "includes": e.includes.iter().map(ty).collect::<Vec<_>>(),
                "method_names": method_names(&e.methods),
            })
        })
        .collect()
}

/// A type parameter: its id (what `Type::Param` names), name, variance
/// and bounds; a method's may have a lower bound (`U >: T`).
fn type_param(p: &TypeParamInfo) -> Value {
    json!({
        "id": p.id,
        "name": p.name,
        "variance": format!("{:?}", p.variance),
        "bounds": p.bounds.iter().map(ty).collect::<Vec<_>>(),
        "lower": p.lower.as_ref().map(ty),
    })
}

/// The type parameters a class test made (`x.is_a?(C)` on an `x: T`
/// gives `x` the type `T & C`): each with the parameter it narrows and
/// the bounds it adds.
fn narrowed_params(world: &World) -> Vec<Value> {
    let mut all: Vec<Value> = world
        .narrowed_params()
        .map(|(id, bounds)| {
            json!({
                "id": id,
                "name": world.type_param_name(id),
                "bounds": bounds.iter().map(ty).collect::<Vec<_>>(),
            })
        })
        .collect();
    all.sort_by_key(|v| v["id"].as_u64());
    all
}

/// The ids of the expressions in a serialized tree (objects with an
/// `id`, a `span` and a `kind`), and a compound assignment's reader's and
/// operator's call nodes (`reader_id`, `op_id`, #1517).
fn node_ids(v: &Value, ids: &mut Vec<u64>) {
    match v {
        Value::Object(o) => {
            if let (Some(Value::Number(n)), true, true) =
                (o.get("id"), o.contains_key("span"), o.contains_key("kind"))
            {
                if let Some(n) = n.as_u64() {
                    ids.push(n);
                }
            }
            if let (Some(r), Some(op)) = (o.get("reader_id"), o.get("op_id")) {
                ids.extend(r.as_u64());
                ids.extend(op.as_u64());
            }
            for x in o.values() {
                node_ids(x, ids);
            }
        }
        Value::Array(a) => {
            for x in a {
                node_ids(x, ids);
            }
        }
        _ => {}
    }
}

/// A type, structurally: classes by id (see `classes`).
fn ty(t: &Type) -> Value {
    let all = |ts: &[Type]| ts.iter().map(ty).collect::<Vec<_>>();
    match t {
        Type::Nothing => json!({ "t": "nothing" }),
        Type::Void => json!({ "t": "void" }),
        Type::Class(id, args) => json!({ "t": "class", "id": id, "args": all(args) }),
        Type::ClassObject(id, args) => {
            json!({ "t": "class_object", "id": id, "args": all(args) })
        }
        Type::TypeOf(inner) => json!({ "t": "type_of", "of": ty(inner) }),
        Type::Union(ms) => json!({ "t": "union", "members": all(ms) }),
        Type::Tuple(ms) => json!({ "t": "tuple", "members": all(ms) }),
        Type::Proc(recv, params, ret, shareable, kws) => {
            let mut j = json!({
                "t": "proc",
                "recv": recv.as_deref().map(ty),
                "params": all(params),
                "ret": ty(ret),
                "shareable": shareable,
            });
            // (Only where there are some, so that a type without keywords
            // reads as before.)
            if !kws.is_empty() {
                j["keywords"] = kws
                    .iter()
                    .map(|k| json!({ "name": k.name, "ty": ty(&k.ty), "required": k.required }))
                    .collect();
            }
            j
        }
        Type::Param(id) => json!({ "t": "param", "id": id }),
        Type::Var(v) => json!({ "t": "var", "id": format!("{v:?}") }),
    }
}

fn call(c: &CallTarget, methods: &mut Vec<MethodId>) -> Value {
    match c {
        CallTarget::Method { method } => {
            methods.push(*method);
            json!({ "t": "method", "method": method })
        }
        CallTarget::Super { method } => {
            methods.push(*method);
            json!({ "t": "super", "method": method })
        }
        CallTarget::Constructor { class, init } => {
            methods.extend(init);
            json!({ "t": "constructor", "class": class, "init": init })
        }
        CallTarget::ProcCall => json!({ "t": "proc_call" }),
        CallTarget::InstanceExec => json!({ "t": "instance_exec" }),
        CallTarget::IsA(t) => json!({ "t": "is_a", "type": ty(t) }),
        CallTarget::As { ty: t, optional } => {
            json!({ "t": "as", "type": ty(t), "optional": optional })
        }
        CallTarget::Raise { new } => {
            methods.extend(new.map(|(_, i, _)| i));
            json!({ "t": "raise" })
        }
    }
}

fn classes(world: &World) -> Vec<Value> {
    world
        .classes
        .iter()
        .map(|c| {
            json!({
                "id": c.id,
                "name": c.name,
                "kind": format!("{:?}", c.kind),
                "file": c.file,
                "type_params": c.type_params.iter().map(type_param).collect::<Vec<_>>(),
                "superclass": c.superclass.as_ref().map(ty),
                "includes": c.includes.iter().map(ty).collect::<Vec<_>>(),
                "method_names": method_names(&c.methods),
                "ancestors": ancestors(world, c),
                "fields": c.fields.iter().map(|f| json!({
                    "name": f.name,
                    "type": ty(&f.ty),
                    "var": f.mutable,
                    "default": f.has_default(),
                })).collect::<Vec<_>>(),
            })
        })
        .collect()
}

/// The order a class's methods are looked up in at run time (the class
/// first, then its modules and superclasses), each with the arguments it
/// is given in terms of the class's own parameters: dispatch by name
/// (`View::Lookup`), with its own includes and the modules of top-level
/// unconditional extensions, whichever extensions are active (the static
/// view reads the active set, which a file taken from the cache does not
/// set as a checked one does: format 11).
fn ancestors(world: &World, c: &ClassInfo) -> Vec<Value> {
    let own: Vec<Type> = c.type_params.iter().map(|p| Type::Param(p.id)).collect();
    world
        .resolution(c.id, &own, View::Lookup)
        .iter()
        .map(|(id, args)| json!({ "id": id, "args": args.iter().map(ty).collect::<Vec<_>>() }))
        .collect()
}

/// A class's method names, sorted (the map's order is not the program's).
fn method_names<V, S>(methods: &std::collections::HashMap<String, V, S>) -> Vec<&String> {
    let mut names: Vec<&String> = methods.keys().collect();
    names.sort_unstable();
    names
}

fn method(world: &World, id: MethodId) -> Value {
    let m = world.method(id);
    json!({
        "id": m.id,
        "name": m.name,
        "owner": m.owner,
        "singleton": m.singleton,
        // (An abstract method has no definition to read it from.)
        "visibility": format!("{:?}", m.visibility),
        "abstract": m.is_abstract,
        "file": m.file,
        "native": m.is_native,
        // Made by the checker (a data constructor, a field reader...):
        // no definition.
        "synth": format!("{:?}", m.synth),
        "type_params": m.type_params.iter().map(type_param).collect::<Vec<_>>(),
        "extension": m.extension,
        "params": m.params.iter().map(|p| json!({
            "name": p.name,
            "kind": format!("{:?}", p.kind),
            "type": ty(&p.ty),
            "default": p.default.is_some(),
            "assigns_ivar": p.assigns_ivar,
        })).collect::<Vec<_>>(),
        "block": m.block.as_ref().map(|(name, t)| json!({ "name": name, "type": ty(t) })),
        "block_optional": m.block_optional,
        "ret": ty(&m.ret),
        // Generated by a `static` statement (docs/14 §5): its body is a
        // block of the `static def` the statement called, not here.
        "generated": m.generated.is_some(),
    })
}
