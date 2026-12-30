//! Object, Nil, Bool, Class, Kernel, Comparable and Exception.

use crate::rc::{BytesBuf, Rc};
use std::hash::Hasher;

use crate::interp::{Args, EvalResult, Flow, Interp, NativeFn};
use crate::value::*;
use quarz_ir::ClassId;

use super::{int, string};

pub fn register(m: &mut super::Registry<NativeFn>) {
    native!(m, "Object#==", obj_eq);
    native!(m, "Object#!=", obj_ne);
    // `===` (docs/01 §11, #1075): `case/when`'s test, the arms of
    // `Interp::case_eq` (the one function), `==` for any other value.
    native!(m, "Object#===", |i, r, a| Ok(Value::Bool(
        i.values_equal(r, a.arg(0))?
    )));
    native!(m, "Type#===", |i, r, a| match r {
        Value::Class(cid) => Ok(Value::Bool(i.case_eq_class(*cid, a.arg(0)))),
        _ => Err(i.err_type("Type#=== on a value that is no class")),
    });
    native!(m, "Range#===", |i, r, a| match r {
        Value::Range(range) => Ok(Value::Bool(i.range_covers(range, a.arg(0))?)),
        _ => Err(i.err_type("Range#=== on a value that is no range")),
    });
    native!(m, "Regexp#===", |i, r, a| match r {
        Value::Regexp(re) => Ok(Value::Bool(i.case_eq_regexp(re, a.arg(0))?)),
        _ => Err(i.err_type("Regexp#=== on a value that is no regexp")),
    });
    native!(m, "Object#equal?", obj_equal);
    native!(m, "Object#hash", obj_hash);
    native!(m, "Object#to_s", obj_to_s);
    native!(m, "Object#inspect", obj_inspect);
    native!(m, "Object#nil?", obj_nil);
    native!(m, "Object#class", obj_class);
    native!(m, "Object#is_a?", |i, r, a| match a.arg(0) {
        Value::Class(cid) => Ok(Value::Bool(i.program.world.class_is_a(i.class_of(r), *cid))),
        _ => Err(i.err_type("is_a? takes a class")),
    });
    native!(m, "Object#frozen?", obj_frozen);
    native!(m, "Object#shareable?", |i, r, _| Ok(Value::Bool(
        crate::transfer::walk(i, r, crate::transfer::Rule::Shareable)
    )));
    native!(m, "Object#dup", obj_dup);
    native!(m, "Object#instance_exec", |i, r, a| {
        let b = super::block(i, &a)?;
        i.call_block_on(&b, Some(r.clone()), a.pos.into_owned())
    });
    native!(m, "Type#name", class_name);
    // A cog's root module (docs/10 §6): its manifest's name and version,
    // and the module's name.
    native!(m, "Cog#name", |i, r, _| Ok(Value::str(&cog_info(i, r).0)));
    native!(m, "Cog#version", |i, r, _| Ok(Value::str(
        &cog_info(i, r).1
    )));
    native!(m, "Cog#module_name", class_name);
    // Reflection, at compile time only (docs/14 §4): the natives read the
    // declarations the compiler hands the interpreter (`Interp::reflect`).
    native!(m, "Type#fields", |i, r, _| {
        let class = read_class(i, r)?;
        let fields = reflect_of(i)?.fields(class);
        let out: Result<Vec<Value>, Flow> = fields.iter().map(|f| meta_field(i, f)).collect();
        Ok(Value::array(out?))
    });
    native!(m, "Type#field", |i, r, a| {
        let class = read_class(i, r)?;
        let Value::Symbol(name) = a.arg(0) else {
            return Err(i.err_type("field takes a symbol"));
        };
        let name = i.symbol_name(*name);
        let fields = reflect_of(i)?.fields(class);
        match fields.iter().find(|f| f.name.as_str() == &*name) {
            Some(f) => meta_field(i, f),
            None => Ok(Value::Nil),
        }
    });
    native!(m, "Type#methods", |i, r, _| {
        let class = read_class(i, r)?;
        let methods = reflect_of(i)?.methods(class);
        let out: Result<Vec<Value>, Flow> = methods.iter().map(|m| meta_method(i, m)).collect();
        Ok(Value::array(out?))
    });
    native!(m, "Type#constructors", |i, r, _| {
        let class = read_class(i, r)?;
        let sigs = reflect_of(i)?.constructors(class);
        let out: Result<Vec<Value>, Flow> = sigs.iter().map(|m| meta_method(i, m)).collect();
        Ok(Value::array(out?))
    });
    // An enum's values (docs/14 §4, #1093): its variants', in declaration
    // order (`RtClass::variants`), when none has fields.
    native!(m, "Type#variants", |i, r, _| {
        let class = read_class(i, r)?;
        let why = variants_refusal(&i.program.world, class);
        if let Some(why) = why {
            return Err(i.err_arg(&why));
        }
        let vs = &i.program.world.class(class).variants;
        Ok(Value::array(
            vs.iter().map(|v| i.variant_singleton(*v)).collect(),
        ))
    });
    native!(m, "Type#method?", |i, r, a| {
        let class = read_class(i, r)?;
        let Value::Symbol(name) = a.arg(0) else {
            return Err(i.err_type("method? takes a symbol"));
        };
        let name = i.symbol_name(*name);
        Ok(Value::Bool(
            reflect_of(i)?
                .methods(class)
                .iter()
                .any(|m| m.name.as_str() == &*name),
        ))
    });
    native!(m, "Type#includes?", |i, r, a| {
        let class = read_class(i, r)?;
        let Value::Class(m) = a.arg(0) else {
            return Err(i.err_type("includes? takes a class"));
        };
        Ok(Value::Bool(i.program.world.class_is_a(class, *m)))
    });
    // `Type[T]#cast?` and `#cast` (#944): the value itself, typed `T`.
    native!(m, "Type#cast?", |i, r, a| type_cast(i, r, a.arg(0), true));
    native!(m, "Type#cast", |i, r, a| type_cast(i, r, a.arg(0), false));
    // Classes only: the values carry no type arguments.
    native!(m, "Type#<=", |i, r, a| match (r, a.arg(0)) {
        (Value::Class(c), Value::Class(d)) => Ok(Value::Bool(i.program.world.class_is_a(*c, *d))),
        _ => Err(i.err_type("Type#<= takes a class")),
    });
    // Generation (docs/14 §5), at compile time only: the block lifted to
    // a method of the class, recorded for the compiler.
    native!(m, "Meta::ClassDef#def_method", |i, r, a| def_method(
        i, r, &a, false
    ));
    native!(m, "Meta::ClassDef#def_class_method", |i, r, a| {
        def_method(i, r, &a, true)
    });
    native!(
        m,
        "Meta::ClassDef#def_initialize",
        |i, r, a| def_initialize(i, r, &a)
    );
    native!(m, "Meta::ClassDef#def_field", |i, r, a| {
        let class = reflected_class(i, r)?;
        let Value::Symbol(name) = a.arg(0) else {
            return Err(i.err_type("def_field takes the field's name as a symbol"));
        };
        let Value::Class(ty) = a.arg(1) else {
            return Err(i.err_type("def_field takes the field's type as a class"));
        };
        let default = a.arg(2).clone();
        if !default.is_nil() && !i.program.world.class_is_a(i.class_of(&default), *ty) {
            return Err(i.err_type(&format!(
                "the default of `@{}` is a {}, not a {}",
                i.symbol_name(*name),
                i.class_name(&default),
                i.program.world.class(*ty).name
            )));
        }
        let flag = |key: &str| -> Result<bool, Flow> {
            match a.kw(i, key) {
                None => Ok(false),
                Some(Value::Bool(b)) => Ok(*b),
                Some(_) => Err(i.err_type(&format!("{key}: takes a Bool"))),
            }
        };
        let (mutable, reader, writer) = (flag("var")?, flag("reader")?, flag("writer")?);
        let nullable = flag("nullable")?;
        if default.is_nil()
            && !nullable
            && !i.program.world.class_is_a(i.program.world.builtin.nil, *ty)
        {
            return Err(i.err_type(&format!(
                "the default of `@{}` is nil, which a {} field does not take: give `nullable: true`",
                i.symbol_name(*name),
                i.program.world.class(*ty).name
            )));
        }
        if writer && !mutable {
            return Err(i.err_arg("writer: needs var: true, an assignable field"));
        }
        let request = crate::reflect::FieldRequest {
            class,
            name: i.symbol_name(*name).to_string(),
            ty: *ty,
            default,
            mutable,
            reader,
            writer,
            nullable,
        };
        reflect_of(i)?
            .def_field(i, request)
            .map_err(|m| i.err_runtime(&m))?;
        // (Its reader and writer are generated methods, #967.)
        i.generated_any.set(true);
        // A block: the field's initializer (#890), a private method of no
        // parameter under a name no program can write.
        if a.block.is_some() {
            let field = i.symbol_name(*name).to_string();
            let mut init = gen_request(
                i,
                &a,
                "def_field",
                class,
                initializer_name(&field),
                a.pos.len(),
                false,
                false,
            )?;
            init.visibility = "private".to_string();
            init.initializes = Some(field);
            reflect_of(i)?
                .generate(i, init)
                .map_err(|m| i.err_runtime(&m))?;
            i.generated_any.set(true);
        }
        // (The call's node, which the lowering passes: where the checker
        // recorded `U`.)
        field_ref(i, class, *name, &a)
    });
    native!(m, "Meta::ClassDef#field_ref", |i, r, a| {
        let class = reflected_class(i, r)?;
        let Value::Symbol(name) = a.arg(0) else {
            return Err(i.err_type("field_ref takes the field's name as a symbol"));
        };
        // (Resolved when the statement has run: the field may be generated
        // after.)
        let handle = field_ref(i, class, *name, &a)?;
        reflect_of(i)?
            .made_handle(i, &handle)
            .map_err(|m| i.err_runtime(&m))?;
        Ok(handle)
    });
    native!(m, "Meta::MethodRef#result", |i, r, _a| method_ref_result(
        i, r
    ));
    native!(m, "Meta::ClassDef#method_ref", |i, r, a| method_ref(
        i, r, &a, false
    ));
    native!(m, "Meta::ClassDef#class_method_ref", |i, r, a| {
        method_ref(i, r, &a, true)
    });
    // Statement values and class-end hooks (docs/14 §5).
    native!(m, "Meta::ClassDef#statement_values", |i, r, a| {
        let class = reflected_class(i, r)?;
        let Value::Symbol(key) = a.arg(0) else {
            return Err(i.err_type("statement_values takes its key as a symbol"));
        };
        let Some(Value::Int(site)) = a.kw(i, quarz_ir::FIELD_REF_SITE) else {
            return Err(i.err_runtime("internal: statement values without their call"));
        };
        let key_name = i.symbol_name(*key).to_string();
        reflect_of(i)?
            .statement_values(class, &key_name, *site)
            .map_err(|m| i.err_runtime(&m))?;
        let sv = meta_class(i, "Meta::StatementValues")?;
        Ok(Value::Object(Object::new(
            sv,
            smallvec::SmallVec::from([Value::Class(class), Value::Symbol(*key), Value::Int(*site)]),
        )))
    });
    native!(m, "Meta::StatementValues#add", |i, r, a| {
        let (class, key) = statement_values_of(i, r)?;
        reflect_of(i)?
            .add_statement_value(class, &key, a.arg(0).clone())
            .map_err(|m| i.err_runtime(&m))?;
        Ok(Value::Nil)
    });
    native!(m, "Meta::StatementValues#values", |i, r, _| {
        let (class, key) = statement_values_of(i, r)?;
        Ok(Value::array(
            reflect_of(i)?.statement_value_list(class, &key),
        ))
    });
    native!(m, "Meta::StatementValues#size", |i, r, _| {
        let (class, key) = statement_values_of(i, r)?;
        Ok(Value::Int(
            reflect_of(i)?.statement_value_list(class, &key).len() as i64,
        ))
    });
    native!(m, "Meta::ClassDef#at_class_end", |i, r, a| {
        let class = reflected_class(i, r)?;
        let Value::Symbol(key) = a.arg(0) else {
            return Err(i.err_type("at_class_end takes its key as a symbol"));
        };
        let hook = super::block(i, &a)?;
        let key_name = i.symbol_name(*key).to_string();
        reflect_of(i)?
            .at_class_end(class, &key_name, hook)
            .map_err(|m| i.err_runtime(&m))?;
        Ok(Value::Nil)
    });
    native!(m, "Meta::Method#bind", |i, _, _| Err(i.err_runtime(
        "a `Meta::Method` is bound only in a block given to `def_method`, where it is baked"
    )));
    // A handle's field access is rewritten where it is baked (docs/14 §5):
    // these run only if a handle got elsewhere.
    native!(m, "Meta::FieldRef#get", |i, _, _| Err(i.err_runtime(
        "a `Meta::FieldRef` is read only in a block given to `def_method`, where it is baked"
    )));
    native!(m, "Meta::FieldRef#set", |i, _, _| Err(i.err_runtime(
        "a `Meta::FieldRef` is written only in a block given to `def_method`, where it is baked"
    )));
    native!(m, "Meta.__static_enter", |i, _, _| {
        reflect_of(i)?.static_scope(true);
        Ok(Value::Nil)
    });
    native!(m, "Meta.__static_leave", |i, _, _| {
        reflect_of(i)?.static_scope(false);
        Ok(Value::Nil)
    });
    native!(m, "Meta::ClassDef#doc", |i, _, a| {
        let Some(text) = a.arg(0).as_str() else {
            return Err(i.err_type("doc takes a string"));
        };
        reflect_of(i)?.doc(text.to_string());
        Ok(Value::Nil)
    });
    native!(m, "Nil#to_a", |_, _, _| Ok(Value::array(vec![])));
    native!(m, "Nil#&", |_, _, _| Ok(Value::Bool(false)));
    native!(m, "Nil#|", |_, _, a| Ok(Value::Bool(a.arg(0).is_truthy())));
    native!(m, "Bool#&", bool_and);
    native!(m, "Bool#|", bool_or);
    native!(m, "Bool#^", bool_xor);
    native!(m, "Proc#arity", proc_arity);
    native!(m, "Exception#backtrace", exc_backtrace);
    native!(m, "Exception#full_message", exc_full_message);
    native!(m, "Exception#cause", exc_cause);
    native!(m, "Exception#==", exc_eq);
    native!(m, "Exception#hash", exc_hash);
    native!(m, "Exception#inspect", obj_inspect);
    native!(m, "Kernel#puts", kernel_puts);
    native!(m, "Kernel#print", kernel_print);
    native!(m, "Kernel#p", kernel_p);
    native!(m, "Kernel#pp", kernel_p);
    native!(m, "Kernel#warn", kernel_warn);
    native!(m, "Kernel#exit", kernel_exit);
    native!(m, "Kernel#abort", kernel_abort);
    native!(m, "Kernel#exit!", kernel_exit_now);
    native!(m, "Kernel#at_exit", kernel_at_exit);
    native!(m, "Kernel#gets", kernel_gets);
    native!(m, "Kernel#gets?", kernel_gets_opt);
    native!(m, "Kernel#readline", kernel_gets);
    native!(m, "Kernel#readlines", |i, _, _| {
        let mut lines = Vec::new();
        loop {
            match super::core_gets(i, false)? {
                Value::Nil => break,
                line => lines.push(line),
            }
        }
        Ok(Value::array(lines))
    });
    native!(m, "Kernel#printf", |i, _, a| {
        let fmt = string(i, a.arg(0), "format string")?;
        let text = format_values(i, fmt, &a.pos[1..])?;
        i.write_out(&text);
        Ok(Value::Nil)
    });
    native!(m, "Kernel#format", kernel_format);
    native!(m, "Kernel#sprintf", kernel_format);
    native!(m, "Kernel#Integer", kernel_integer);
    native!(m, "Kernel#Float", kernel_float);
    native!(m, "Kernel#String", kernel_string);
}

/// The default `==`: run where no class's own applies, or by `super`
/// from one, so it does not look the receiver's up again (which would
/// find that very method).
fn obj_eq(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    Ok(Value::Bool(interp.values_equal_default(recv, args.arg(0))?))
}

fn obj_ne(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    Ok(Value::Bool(!interp.values_equal(recv, args.arg(0))?))
}

fn obj_equal(_: &Interp, recv: &Value, args: Args) -> EvalResult {
    Ok(Value::Bool(recv.identical(args.arg(0))))
}

/// `Object#hash`: by the default (`Value::default_hash`), not the
/// receiver's own `hash` again, which `super` from it would find (#396).
fn obj_hash(_: &Interp, recv: &Value, _: Args) -> EvalResult {
    let mut h = std::collections::hash_map::DefaultHasher::new();
    recv.default_hash(&mut h);
    // (A field's own `hash` may raise: `crate::keys`.)
    crate::keys::check()?;
    Ok(Value::Int((h.finish() >> 1) as i64))
}

fn obj_to_s(interp: &Interp, recv: &Value, _: Args) -> EvalResult {
    match recv {
        Value::Object(_) => Ok(Value::string(interp.object_to_s(recv)?)),
        _ => Ok(Value::str(&interp.to_s(recv)?)),
    }
}

/// The default `inspect` (of `Object` and `Exception`): the receiver
/// formatted, not looked up again, which would find this very method.
fn obj_inspect(interp: &Interp, recv: &Value, _: Args) -> EvalResult {
    Ok(Value::string(interp.format_value(recv, true)?))
}

fn obj_nil(_: &Interp, recv: &Value, _: Args) -> EvalResult {
    Ok(Value::Bool(recv.is_nil()))
}

fn obj_class(interp: &Interp, recv: &Value, _: Args) -> EvalResult {
    Ok(Value::Class(interp.class_of(recv)))
}

fn obj_frozen(_: &Interp, recv: &Value, _: Args) -> EvalResult {
    Ok(Value::Bool(!matches!(
        recv,
        Value::ArrayBuilder(_)
            | Value::HashBuilder(_)
            | Value::SetBuilder(_)
            | Value::StringBuilder(_)
            | Value::BytesBuilder(_)
    )))
}

fn obj_dup(interp: &Interp, recv: &Value, _: Args) -> EvalResult {
    if let Value::Object(o) = recv {
        if crate::deinit::has(o.class) {
            // What it owns is released once: a copy would release it again.
            return Err(interp.err_type(&format!(
                "cannot dup {}: its class defines `deinitialize`",
                interp.class_name(recv)
            )));
        }
    }
    if let Value::Native(_) = recv {
        // Its data is the cog's: there is no copy of it to make.
        return Err(interp.err_type(&format!(
            "cannot dup {}: a native class's data is its cog's, with no copy of it (docs/15)",
            interp.class_name(recv)
        )));
    }
    Ok(match recv {
        Value::ArrayBuilder(a) => Value::ArrayBuilder(Value::array_builder(a.borrow().clone())),
        Value::HashBuilder(h) => Value::HashBuilder(Value::hash_builder(
            super::collections::read(interp, h)?.clone(),
        )),
        Value::SetBuilder(s) => Value::SetBuilder(Value::set_builder(
            super::collections::read(interp, s)?.clone(),
        )),
        Value::StringBuilder(s) => {
            Value::StringBuilder(Rc::new(std::cell::RefCell::new(s.borrow().clone())))
        }
        Value::BytesBuilder(b) => Value::BytesBuilder(Rc::new(std::cell::RefCell::new(
            BytesBuf::from(&**b.borrow()),
        ))),
        Value::Object(o) => Value::Object(Object::new(o.class, o.fields())),
        other => other.clone(),
    })
}

fn reflected_class(interp: &Interp, recv: &Value) -> Result<ClassId, Flow> {
    match recv {
        Value::Class(c) => Ok(*c),
        _ => Err(interp.err_type("reflection takes a class")),
    }
}

/// The class a reflection native reads (`fields`, `methods`, ...), unless
/// a `static(...)` run may not read it (`Reflect::reflect_refusal`).
fn read_class(interp: &Interp, recv: &Value) -> Result<ClassId, Flow> {
    let class = reflected_class(interp, recv)?;
    if let Some(why) = reflect_of(interp)?.reflect_refusal(class) {
        return Err(interp.err_runtime(&why));
    }
    Ok(class)
}

/// `def_method(name, params?, *, visibility:) { }` and
/// `def_class_method`: the block's function and what it captured, handed
/// to the compiler (`Reflect::generate`).
fn def_method(interp: &Interp, recv: &Value, a: &Args, singleton: bool) -> EvalResult {
    let what = if singleton {
        "def_class_method"
    } else {
        "def_method"
    };
    let class = reflected_class(interp, recv)?;
    let Value::Symbol(symbol_name) = a.arg(0) else {
        return Err(interp.err_type(&format!("{what} takes the method's name as a symbol")));
    };
    let symbol_name = *symbol_name;
    let name = interp.symbol_name(symbol_name).to_string();
    let name_of_generated = name.clone();
    let request = gen_request(interp, a, what, class, name, 1, singleton, false)?;
    let keyword_form = request.keywords.is_some();
    let at = reflect_of(interp)?
        .generate(interp, request)
        .map_err(|m| interp.err_runtime(&m))?;
    interp.generated_any.set(true);
    interp.generated_key_method(class, singleton, &name_of_generated);
    // (The keyword form gives no handle: its signature is known only
    // when the statement runs, docs/14 §5.)
    if keyword_form {
        return Ok(Value::Nil);
    }
    // The method's handle, resolved to the method when the statement has
    // run (by its generation's position).
    method_handle(interp, class, symbol_name, 0, singleton, -(at as i64) - 1)
}

/// `def_initialize(params?, *, keywords:, visibility:) { }` (docs/14 §5):
/// an `initialize` overload whose body is the block. No handle.
fn def_initialize(interp: &Interp, recv: &Value, a: &Args) -> EvalResult {
    let class = reflected_class(interp, recv)?;
    let request = gen_request(
        interp,
        a,
        "def_initialize",
        class,
        "initialize".to_string(),
        0,
        false,
        true,
    )?;
    reflect_of(interp)?
        .generate(interp, request)
        .map_err(|m| interp.err_runtime(&m))?;
    interp.generated_any.set(true);
    Ok(Value::Nil)
}

/// What a generating call asks for: its parameter names (the positional
/// arguments from `first`), keywords, visibility and block.
#[allow(clippy::too_many_arguments)]
fn gen_request(
    interp: &Interp,
    a: &Args,
    what: &str,
    class: ClassId,
    name: String,
    first: usize,
    singleton: bool,
    initialize: bool,
) -> Result<crate::reflect::GenRequest, Flow> {
    let symbol = |v: &Value| -> Result<String, Flow> {
        match v {
            Value::Symbol(s) => Ok(interp.symbol_name(*s).to_string()),
            _ => Err(interp.err_type(&format!("{what} takes parameter names as symbols"))),
        }
    };
    let keywords = match a.kw(interp, "keywords") {
        None => None,
        Some(Value::Array(items)) => {
            let mut out: Vec<crate::reflect::KeywordRequest> = Vec::new();
            for v in items.iter() {
                let Value::Object(o) = &v else {
                    return Err(interp.err_type("keywords: takes `Meta::Keyword` values"));
                };
                let (
                    Value::Symbol(n),
                    Value::Class(ty),
                    Value::Bool(required),
                    Value::Bool(nullable),
                ) = (
                    interp.logical_get(o, 0),
                    interp.logical_get(o, 1),
                    interp.logical_get(o, 2),
                    interp.logical_get(o, 3),
                )
                else {
                    return Err(interp.err_type("keywords: takes `Meta::Keyword` values"));
                };
                let ty_ref = match interp.logical_get(o, 4) {
                    Value::Nil => None,
                    r => Some(type_ref_of(interp, &r)?),
                };
                let name = interp.symbol_name(n).to_string();
                if out.iter().any(|k| k.name == name) {
                    return Err(interp.err_arg(&format!("the keyword `{name}` is given twice")));
                }
                out.push(crate::reflect::KeywordRequest {
                    name,
                    ty,
                    required,
                    nullable,
                    ty_ref,
                });
            }
            // (A method of no keyword would be one of no parameter, whose
            // body still takes the hash: it has the other form.)
            if out.is_empty() {
                return Err(interp.err_arg(&format!(
                    "keywords: is empty: a method of no parameters is `{what}{}{{ ... }}`",
                    if initialize { " " } else { "(name) " }
                )));
            }
            Some(out)
        }
        Some(_) => return Err(interp.err_type("keywords: takes an array of `Meta::Keyword`")),
    };
    let params: Vec<String> = match a.pos.len().checked_sub(first) {
        Some(0) => Vec::new(),
        Some(1) => match a.arg(first) {
            Value::Array(items) => items.iter().map(|v| symbol(&v)).collect::<Result<_, _>>()?,
            v => vec![symbol(v)?],
        },
        _ => return Err(interp.err_arg(&format!("{what} takes a name and the parameter names"))),
    };
    let visibility = match a.kw(interp, "visibility") {
        None => "public".to_string(),
        Some(v) => {
            let s = symbol(v)?;
            if !["public", "private", "protected"].contains(&s.as_str()) {
                return Err(interp.err_arg(&format!(
                    "visibility must be :public, :private or :protected, not :{s}"
                )));
            }
            s
        }
    };
    let Some(Value::Proc(closure)) = &a.block else {
        return Err(interp.err_arg(&format!("{what} takes a block, the method's body")));
    };
    let ClosureBody::Func(func) = &closure.body else {
        return Err(interp.err_arg(&format!(
            "the block given to {what} must be written at the call: it becomes the method's body"
        )));
    };
    let mut captures = Vec::new();
    for (depth, slots) in super::concurrency::captured_slots(interp, *func)
        .iter()
        .enumerate()
    {
        for &slot in slots {
            let Some(frame) = &closure.frame else {
                return Err(interp.err_runtime("the block's frames are gone"));
            };
            captures.push((depth as u32, slot, frame.get(depth as u32, slot)));
        }
    }
    let type_args = carried_type_args(interp, a)?;
    let override_ = matches!(a.kw(interp, "override"), Some(Value::Bool(true)));
    Ok(crate::reflect::GenRequest {
        class,
        name,
        params,
        singleton,
        visibility,
        func: *func,
        captures,
        keywords,
        initialize,
        type_args,
        override_,
        initializes: None,
    })
}

/// The name of the initializer of field `@field` (#890): one no program
/// can write, so that only the class's generated `initialize`s call it.
fn initializer_name(field: &str) -> String {
    format!("__init_@{field}")
}

/// `Meta::MethodRef#result` (#1011): the declared result's class of the
/// method the reference names (`RtMethod::result`), found as the lowering
/// made the reference (`quote::method_ref_of`): the `index`-th method of
/// the name in the extension's table when it names one, else in the
/// owner's (instance or class side).
fn method_ref_result(interp: &Interp, recv: &Value) -> EvalResult {
    let Value::Object(o) = recv else {
        return Err(interp.err_type("result of a non-reference"));
    };
    let field = |k: usize| o.field(k).unwrap_or(Value::Nil);
    let (Value::Class(owner), Value::Symbol(name), Value::Bool(singleton), Value::Int(index)) =
        (field(0), field(1), field(2), field(3))
    else {
        return Err(interp.err_type("a malformed Meta::MethodRef"));
    };
    let ext = match field(4) {
        Value::Class(e) => Some(e),
        _ => None,
    };
    let name = interp.symbol_name(name);
    let world = &interp.program.world;
    let nth = |ids: Option<&Vec<quarz_ir::MethodId>>| -> Option<quarz_ir::MethodId> {
        usize::try_from(index)
            .ok()
            .and_then(|k| ids?.get(k).copied())
    };
    let found = match ext {
        Some(e) => world
            .extensions
            .iter()
            .filter(|x| x.module == Some(e) && x.target == owner)
            .find_map(|x| nth(x.methods.get(&*name))),
        None => {
            let c = world.class(owner);
            let table = if singleton {
                &c.singleton_methods
            } else {
                &c.methods
            };
            nth(table.get(&*name))
        }
    };
    match found {
        Some(mid) => Ok(Value::Class(interp.program.method(mid).result)),
        // A construction (`quote::method_ref`: `new` on the class side, the
        // `index`-th `initialize` of the class declaring it): what
        // `initialize` is declared to give, `Void`, shown as `Nil`.
        None if singleton && &*name == "new" && ext.is_none() => {
            Ok(Value::Class(interp.program.world.builtin.nil))
        }
        None => Err(interp.err_arg(&format!(
            "Meta::MethodRef names no method: {}{}{name} (index {index})",
            world.class(owner).name,
            if singleton { "." } else { "#" }
        ))),
    }
}

/// `Meta::ClassDef#method_ref`/`#class_method_ref` (docs/14 §5): resolved
/// when the statement has run (the method may be generated after).
fn method_ref(interp: &Interp, recv: &Value, a: &Args, singleton: bool) -> EvalResult {
    let class = reflected_class(interp, recv)?;
    let Value::Symbol(name) = a.arg(0) else {
        return Err(interp.err_type("a method handle takes the method's name as a symbol"));
    };
    // `initialize` runs only from `new` and from `super` in an
    // `initialize` (docs/01 §3): bound to a made object, it would assign
    // its immutable fields again.
    if !singleton && &*interp.symbol_name(*name) == "initialize" {
        return Err(interp.err_arg(
            "`initialize` has no handle: it runs only from `new` and from `super` in an `initialize`",
        ));
    }
    // Nor `deinitialize`, run by the runtime when the object is released
    // (docs/03 §4).
    if !singleton && &*interp.symbol_name(*name) == "deinitialize" {
        return Err(interp.err_arg(
            "`deinitialize` has no handle: it runs when the object is released; it cannot be called",
        ));
    }
    let Some(Value::Int(site)) = a.kw(interp, quarz_ir::FIELD_REF_SITE) else {
        return Err(interp.err_runtime("internal: a method handle without its call"));
    };
    let handle = method_handle(interp, class, *name, *site, singleton, 0)?;
    reflect_of(interp)?
        .made_handle(interp, &handle)
        .map_err(|m| interp.err_runtime(&m))?;
    Ok(handle)
}

/// A `Meta::Method` to the method `name` of `class` (docs/14 §5): made
/// at the call node `site` (where the checker recorded its `P`; 0 for
/// `def_method`'s), with `method` saying which (`-(i + 1)`: the
/// statement's generation `i`; 0: by name and `P`, once the statement has
/// run; `k + 1` when resolved, with the class whose method it is: its
/// `k`th method of that name, which a cached file keeps).
fn method_handle(
    interp: &Interp,
    class: ClassId,
    name: Symbol,
    site: i64,
    singleton: bool,
    method: i64,
) -> EvalResult {
    let handle = meta_class(interp, "Meta::Method")?;
    Ok(Value::Object(Object::new(
        handle,
        smallvec::SmallVec::from([
            Value::Class(class),
            Value::Symbol(name),
            Value::Int(site),
            Value::Bool(singleton),
            Value::Int(method),
            Value::Class(class),
        ]),
    )))
}

/// Why `Type#variants` gives nothing for `class`: no enum, or an enum
/// with a variant that has fields (#1093). The one place that decides
/// it: the call runs at compile time only, so a class written out
/// (`Order.variants`) is refused by its statement as a parameter's is.
fn variants_refusal(world: &quarz_ir::RtWorld, class: ClassId) -> Option<String> {
    let c = world.class(class);
    if c.kind != quarz_ir::RtClassKind::Enum {
        return Some(format!(
            "`variants` gives an enum's values: `{}` is not an enum",
            c.name
        ));
    }
    let v = c
        .variants
        .iter()
        .map(|v| world.class(*v))
        .find(|v| !v.fields.is_empty())?;
    let names: Vec<String> = v.fields.iter().map(|f| format!("`{}`", f.name)).collect();
    Some(format!(
        "`variants` gives the values of an enum whose variants have no fields: `{}` has fields ({}); list the variants by name",
        v.name,
        names.join(", ")
    ))
}

fn reflect_of(interp: &Interp) -> Result<std::rc::Rc<dyn crate::reflect::Reflect>, Flow> {
    interp
        .reflect
        .borrow()
        .clone()
        .ok_or_else(|| interp.err_runtime("reflection is available at compile time only"))
}

fn meta_class(interp: &Interp, name: &str) -> Result<ClassId, Flow> {
    interp
        .program
        .world
        .class_by_name(name)
        .ok_or_else(|| interp.err_runtime(&format!("the prelude has no `{name}`")))
}

/// The class and key of a `Meta::StatementValues`.
fn statement_values_of(interp: &Interp, recv: &Value) -> Result<(ClassId, String), Flow> {
    if let Value::Object(o) = recv {
        if let (Some(Value::Class(c)), Some(Value::Symbol(k))) = (o.field(0), o.field(1)) {
            return Ok((c, interp.symbol_name(k).to_string()));
        }
    }
    Err(interp.err_type("not a Meta::StatementValues"))
}

/// The classes the calling method's carried type parameters stand for,
/// which the lowering passes under `quarz_ir::TYPE_ARG_VALUES`
/// (`Lowerer::carried_type_params`): none when it passes none.
fn carried_type_args(interp: &Interp, a: &Args) -> Result<Vec<ClassId>, Flow> {
    match a.kw(interp, quarz_ir::TYPE_ARG_VALUES) {
        None => Ok(Vec::new()),
        Some(Value::Array(items)) => items
            .iter()
            .map(|v| match v {
                Value::Class(c) => Ok(c),
                _ => Err(interp.err_type("internal: a type argument that is not a class")),
            })
            .collect(),
        Some(_) => Err(interp.err_type("internal: type arguments that are not an array")),
    }
}

/// A `Meta::FieldRef` to the field `name` of `class`, made by the call
/// `a` at the node the lowering passes (where the checker recorded its
/// `U`, docs/14 §5), with the classes the carried type parameters of
/// the generic method making it stand for (`carried_type_args`, #918),
/// which `Runner::check_handles` gives its `U`.
fn field_ref(interp: &Interp, class: ClassId, name: Symbol, a: &Args) -> EvalResult {
    let Some(Value::Int(site)) = a.kw(interp, quarz_ir::FIELD_REF_SITE) else {
        return Err(interp.err_runtime("internal: a field handle without its call"));
    };
    let type_args = carried_type_args(interp, a)?
        .into_iter()
        .map(Value::Class)
        .collect();
    let handle = meta_class(interp, "Meta::FieldRef")?;
    Ok(Value::Object(Object::new(
        handle,
        smallvec::SmallVec::from([
            Value::Class(class),
            Value::Symbol(name),
            Value::Int(*site),
            Value::array(type_args),
        ]),
    )))
}

/// A `Meta::Field` value.
fn meta_field(interp: &Interp, f: &crate::reflect::ReflectField) -> EvalResult {
    let class = meta_class(interp, "Meta::Field")?;
    let name = Value::Symbol(interp.intern(&f.name));
    Ok(Value::Object(Object::new(
        class,
        smallvec::SmallVec::from([
            name,
            Value::Class(f.ty),
            Value::Bool(f.mutable),
            Value::Bool(f.default),
            type_ref_value(interp, &f.ty_ref)?,
        ]),
    )))
}

/// A `Meta::TypeRef` value for `t` (docs/14 §4).
fn type_ref_value(interp: &Interp, t: &crate::reflect::ReflectType) -> EvalResult {
    use crate::reflect::ReflectType;
    let (variant, fields): (&str, smallvec::SmallVec<Value, 4>) = match t {
        ReflectType::Of(c, args) => {
            let args: Result<Vec<Value>, Flow> =
                args.iter().map(|a| type_ref_value(interp, a)).collect();
            (
                "Meta::TypeRef::Of",
                smallvec::SmallVec::from([Value::Class(*c), Value::array(args?)]),
            )
        }
        ReflectType::Union(ms) => {
            let ms: Result<Vec<Value>, Flow> =
                ms.iter().map(|m| type_ref_value(interp, m)).collect();
            (
                "Meta::TypeRef::Union",
                smallvec::SmallVec::from([Value::array(ms?)]),
            )
        }
        ReflectType::Param(owner, name) => (
            "Meta::TypeRef::Param",
            smallvec::SmallVec::from([Value::Class(*owner), Value::Symbol(interp.intern(name))]),
        ),
        ReflectType::Other(text) => (
            "Meta::TypeRef::Other",
            smallvec::SmallVec::from([Value::str(text)]),
        ),
    };
    Ok(Value::Object(Object::new(
        meta_class(interp, variant)?,
        fields,
    )))
}

/// The type a `Meta::TypeRef` value says (`type_ref_value`'s converse).
fn type_ref_of(interp: &Interp, v: &Value) -> Result<crate::reflect::ReflectType, Flow> {
    use crate::reflect::ReflectType;
    let bad = || interp.err_type("type_ref: takes a `Meta::TypeRef`");
    let Value::Object(o) = v else {
        return Err(bad());
    };
    let class = &interp.program.world.class(o.class).name;
    let list = |v: Value| -> Result<Vec<ReflectType>, Flow> {
        let Value::Array(items) = v else {
            return Err(bad());
        };
        items.iter().map(|x| type_ref_of(interp, &x)).collect()
    };
    Ok(match class.as_str() {
        "Meta::TypeRef::Of" => {
            let Value::Class(c) = interp.logical_get(o, 0) else {
                return Err(bad());
            };
            ReflectType::Of(c, list(interp.logical_get(o, 1))?)
        }
        "Meta::TypeRef::Union" => ReflectType::Union(list(interp.logical_get(o, 0))?),
        "Meta::TypeRef::Param" => {
            let (Value::Class(owner), Value::Symbol(name)) =
                (interp.logical_get(o, 0), interp.logical_get(o, 1))
            else {
                return Err(bad());
            };
            ReflectType::Param(owner, interp.symbol_name(name).to_string())
        }
        "Meta::TypeRef::Other" => ReflectType::Other(
            interp
                .logical_get(o, 0)
                .as_str()
                .unwrap_or_default()
                .to_string(),
        ),
        _ => return Err(bad()),
    })
}

/// A `Meta::MethodSig` value, with its `Meta::Param`s.
fn meta_method(interp: &Interp, m: &crate::reflect::ReflectMethod) -> EvalResult {
    use crate::reflect::ReflectKind;
    let sig = meta_class(interp, "Meta::MethodSig")?;
    let param = meta_class(interp, "Meta::Param")?;
    let mut params = Vec::with_capacity(m.params.len());
    for p in &m.params {
        let kind = match p.kind {
            ReflectKind::Required => "Meta::ParamKind::Required",
            ReflectKind::Optional => "Meta::ParamKind::Optional",
            ReflectKind::Rest => "Meta::ParamKind::Rest",
            ReflectKind::Keyword => "Meta::ParamKind::Keyword",
            ReflectKind::Block => "Meta::ParamKind::Block",
        };
        let kind = interp.variant_singleton(meta_class(interp, kind)?);
        let name = Value::Symbol(interp.intern(&p.name));
        params.push(Value::Object(Object::new(
            param,
            smallvec::SmallVec::from([
                name,
                Value::Class(p.ty),
                kind,
                type_ref_value(interp, &p.ty_ref)?,
                Value::Bool(p.default),
            ]),
        )));
    }
    let name = Value::Symbol(interp.intern(&m.name));
    Ok(Value::Object(Object::new(
        sig,
        smallvec::SmallVec::from([
            name,
            Value::array(params),
            Value::Class(m.ret),
            Value::Bool(m.is_static),
            type_ref_value(interp, &m.ret_ref)?,
        ]),
    )))
}

/// The manifest's name and version of the cog whose root module `recv`
/// is (a `Cog` value is one: `Cog` has no instances of its own).
fn cog_info(interp: &Interp, recv: &Value) -> (String, String) {
    match recv {
        Value::Class(c) => interp
            .program
            .world
            .class(*c)
            .cog
            .clone()
            .unwrap_or_default(),
        _ => Default::default(),
    }
}

fn class_name(interp: &Interp, recv: &Value, _: Args) -> EvalResult {
    match recv {
        Value::Class(c) => Ok(Value::str(&interp.program.world.class(*c).name)),
        _ => Ok(Value::str(&interp.class_name(recv))),
    }
}

fn bool_and(_: &Interp, recv: &Value, args: Args) -> EvalResult {
    Ok(Value::Bool(recv.is_truthy() && args.arg(0).is_truthy()))
}

fn bool_or(_: &Interp, recv: &Value, args: Args) -> EvalResult {
    Ok(Value::Bool(recv.is_truthy() || args.arg(0).is_truthy()))
}

fn bool_xor(_: &Interp, recv: &Value, args: Args) -> EvalResult {
    Ok(Value::Bool(recv.is_truthy() != args.arg(0).is_truthy()))
}

fn proc_arity(interp: &Interp, recv: &Value, _: Args) -> EvalResult {
    let Value::Proc(c) = recv else {
        return Err(interp.err_type("expected a Proc"));
    };
    Ok(Value::Int(match &c.body {
        ClosureBody::Func(fid) => interp.func(*fid).arity as i64,
        ClosureBody::MethodName(..) => 1,
        ClosureBody::BoundMethod { .. } | ClosureBody::Native(_) => -1,
    }))
}

fn exc_backtrace(_: &Interp, recv: &Value, _: Args) -> EvalResult {
    match recv {
        Value::Object(o) => {
            let items: Vec<Value> = o
                .backtrace()
                .map(|b| b.iter().map(|s| Value::str(s)).collect())
                .unwrap_or_default();
            Ok(Value::array(items))
        }
        _ => Ok(Value::array(vec![])),
    }
}

fn exc_full_message(interp: &Interp, recv: &Value, _: Args) -> EvalResult {
    let mut s = format!(
        "{}: {}",
        interp.class_name(recv),
        interp.exception_message(recv)
    );
    if let Value::Object(o) = recv {
        if let Some(bt) = o.backtrace() {
            for frame in bt.iter() {
                s.push_str(&format!("\n    from {frame}"));
            }
        }
    }
    Ok(Value::string(s))
}

fn exc_cause(_: &Interp, recv: &Value, _: Args) -> EvalResult {
    match recv {
        Value::Object(o) => Ok(o.cause().unwrap_or(Value::Nil)),
        _ => Ok(Value::Nil),
    }
}

/// `Exception#==`: the same exception, or copies of one (`ExcInfo::id`).
/// One without an id was never copied, so it equals only itself.
fn exc_eq(_: &Interp, recv: &Value, args: Args) -> EvalResult {
    let (Value::Object(a), Value::Object(b)) = (recv, args.arg(0)) else {
        return Ok(Value::Bool(false));
    };
    if Rc::ptr_eq(a, b) {
        return Ok(Value::Bool(true));
    }
    let id = |o: &Rc<Object>| o.exc_info().map(|i| i.id);
    Ok(Value::Bool(id(a).is_some() && id(a) == id(b)))
}

/// `Exception#hash`: of its identity, recorded now if it has none yet
/// (as a copy records it, `raised`), so that it never changes.
fn exc_hash(_: &Interp, recv: &Value, _: Args) -> EvalResult {
    let Value::Object(o) = recv else {
        return Ok(Value::Int(0));
    };
    if o.exc_info().is_none() {
        o.init_exc(ExcInfo::new(None, None));
    }
    let id = o.exc_info().map_or(0, |i| i.id);
    // The id mixed, as an Int's hash is.
    Ok(Value::Int(
        (id.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 1) as i64,
    ))
}

/// Whether `c` may become the cause of `o`: not `o` itself, nor an
/// exception whose causes lead to it, a copy counting as its original.
fn may_cause(o: &Object, c: &Rc<Object>) -> bool {
    let id = o.exc_info().map(|i| i.id);
    let mut link = Some(c.clone());
    while let Some(l) = link {
        if std::ptr::eq(&*l, o) || (id.is_some() && l.exc_info().map(|i| i.id) == id) {
            return false;
        }
        link = match l.cause() {
            Some(Value::Object(n)) => Some(n),
            _ => None,
        };
    }
    true
}

/// The exception to raise for `o`, with what it lacks: the backtrace
/// `backtrace` makes, when it was never raised, and `cause`, when it has
/// none and may have it (`may_cause`). An exception is immutable, so
/// they go into `o` itself only when nothing else refers to it (`raise
/// Foo.new(..)`); otherwise into a copy, which is raised in its place:
/// the original keeps what it had, and only its identity (`ExcInfo::id`)
/// is recorded in it if it had none, for the copy to share (unseen, and
/// set once, safely also when shared). So an exception never refers back
/// to itself through its cause, nor through a copy of itself.
pub(crate) fn raised(
    o: Rc<Object>,
    backtrace: impl FnOnce() -> Vec<String>,
    cause: Option<Value>,
) -> Rc<Object> {
    let (has_backtrace, has_cause) = match o.exc_info() {
        Some(i) => (i.backtrace.get().is_some(), i.cause.get().is_some()),
        None => (false, false),
    };
    let cause = match cause {
        Some(Value::Object(c)) if !has_cause && may_cause(&o, &c) => Some(Value::Object(c)),
        _ => None,
    };
    if has_backtrace && cause.is_none() {
        return o;
    }
    let new_backtrace = (!has_backtrace).then(|| Rc::new(backtrace()));
    if !Rc::is_shared(&o) && Rc::strong_count(&o) == 1 {
        if o.exc_info().is_some() {
            o.complete_exc(new_backtrace, cause);
        } else {
            o.init_exc(ExcInfo::new(new_backtrace, cause));
        }
        return o;
    }
    if o.exc_info().is_none() {
        o.init_exc(ExcInfo::new(None, None));
    }
    let info = o.exc_info().expect("recorded above");
    let copy_info = ExcInfo::with_id(
        info.id,
        new_backtrace.or_else(|| info.backtrace.get().cloned()),
        cause.or_else(|| info.cause.get().cloned()),
    );
    let copy = Object::new(o.class, o.fields());
    copy.init_exc(copy_info);
    copy
}

// ----- Kernel ---------------------------------------------------------------------

pub fn puts_to(interp: &Interp, args: &[Value], out: &mut String) -> Result<(), Flow> {
    // (An array is printed element by element, nested ones in turn: one
    // nested too deeply for this stack raises, as `inspect` does, #923.)
    if crate::sched::stack_exhausted() {
        return Err(interp.too_deep("print"));
    }
    #[cfg(target_family = "wasm")]
    let Some(_depth) = crate::coro::Depth::enter() else {
        return Err(interp.too_deep("print"));
    };
    if args.is_empty() {
        out.push('\n');
        return Ok(());
    }
    for a in args {
        match a {
            Value::Array(items) => {
                if items.is_empty() {
                    out.push('\n');
                }
                for x in items.iter() {
                    puts_to(interp, std::slice::from_ref(&x), out)?;
                }
            }
            _ => {
                let s = interp.to_s(a)?;
                out.push_str(&s);
                if !s.ends_with('\n') {
                    out.push('\n');
                }
            }
        }
    }
    Ok(())
}

fn kernel_puts(interp: &Interp, _: &Value, args: Args) -> EvalResult {
    let mut out = String::new();
    puts_to(interp, &args.pos, &mut out)?;
    interp.write_out(&out);
    Ok(Value::Nil)
}

fn kernel_print(interp: &Interp, _: &Value, args: Args) -> EvalResult {
    let mut out = String::new();
    for a in &args.pos {
        out.push_str(&interp.to_s(a)?);
    }
    interp.write_out(&out);
    Ok(Value::Nil)
}

fn kernel_p(interp: &Interp, _: &Value, args: Args) -> EvalResult {
    let mut out = String::new();
    for a in &args.pos {
        out.push_str(&interp.inspect(a)?);
        out.push('\n');
    }
    interp.write_out(&out);
    Ok(match args.pos.len() {
        0 => Value::Nil,
        1 => args.pos[0].clone(),
        _ => Value::array(args.pos.into_vec()),
    })
}

fn kernel_warn(interp: &Interp, _: &Value, args: Args) -> EvalResult {
    let mut out = String::new();
    puts_to(interp, &args.pos, &mut out)?;
    interp.flush();
    eprint!("{out}");
    Ok(Value::Nil)
}

/// `exit`: raises `SystemExit`, as Ruby's, so that `ensure` clauses run
/// and `rescue SystemExit` sees it; one nothing rescues ends the program
/// with its status (`task_exit`).
fn kernel_exit(interp: &Interp, _: &Value, args: Args) -> EvalResult {
    let code = match args.arg(0) {
        Value::Int(i) => *i,
        _ => 0,
    };
    Err(Flow::Raise(system_exit(interp, code, "exit")))
}

/// `abort`: the message on standard error, then `SystemExit` with status 1.
fn kernel_abort(interp: &Interp, _: &Value, args: Args) -> EvalResult {
    interp.flush();
    let message = args.arg(0).as_str().unwrap_or("").to_string();
    eprintln!("{message}");
    Err(Flow::Raise(system_exit(interp, 1, &message)))
}

/// `exit!`: ends the program at once, running no `ensure` clause and no
/// `at_exit` block (the output written so far is flushed).
fn kernel_exit_now(interp: &Interp, _: &Value, args: Args) -> EvalResult {
    let code = match args.arg(0) {
        Value::Int(i) => *i as i32,
        _ => 1,
    };
    interp.flush();
    crate::transfer::write_worker_output();
    std::process::exit(code)
}

/// A raised `SystemExit` with `status`.
pub(crate) fn system_exit(interp: &Interp, status: i64, message: &str) -> Value {
    let class = interp.program.exc.system_exit;
    let e = interp.make_exception(class, message);
    if let (Value::Object(o), Some(i)) = (&e, interp.field_index(class, "status")) {
        o.set_field(i, Value::Int(status));
    }
    e
}

fn kernel_at_exit(interp: &Interp, _: &Value, args: Args) -> EvalResult {
    if let Some(b) = args.block {
        interp.add_at_exit(b);
    }
    Ok(Value::Nil)
}

fn read_line(interp: &Interp) -> Result<Option<String>, Flow> {
    super::io::stdin_line(interp)
}

fn kernel_gets(interp: &Interp, _: &Value, _: Args) -> EvalResult {
    match read_line(interp)? {
        Some(l) => Ok(Value::string(l)),
        None => Err(interp.raise(interp.program.exc.eof_error, "end of file reached")),
    }
}

fn kernel_gets_opt(interp: &Interp, _: &Value, _: Args) -> EvalResult {
    match read_line(interp)? {
        Some(l) => Ok(Value::string(l)),
        None => Ok(Value::Nil),
    }
}

fn kernel_format(interp: &Interp, _: &Value, args: Args) -> EvalResult {
    let fmt = string(interp, args.arg(0), "format string")?;
    let s = format_values(interp, fmt, &args.pos[1..])?;
    Ok(Value::string(s))
}

/// A subset of `sprintf`: `%d %i %s %f %e %g %x %o %b %c %%` with flags
/// `-`, `0`, `+`, space, width and precision.
pub fn format_values(interp: &Interp, fmt: &str, args: &[Value]) -> Result<String, Flow> {
    let mut out = String::new();
    let mut chars = fmt.chars().peekable();
    let mut next_arg = 0;
    while let Some(c) = chars.next() {
        if c != '%' {
            out.push(c);
            continue;
        }
        let mut left = false;
        let mut zero = false;
        let mut plus = false;
        let mut space = false;
        let mut width: Option<usize> = None;
        let mut precision: Option<usize> = None;
        loop {
            match chars.peek() {
                Some('-') => {
                    left = true;
                    chars.next();
                }
                Some('0') if width.is_none() => {
                    zero = true;
                    chars.next();
                }
                Some('+') => {
                    plus = true;
                    chars.next();
                }
                Some(' ') => {
                    space = true;
                    chars.next();
                }
                _ => break,
            }
        }
        while let Some(d) = chars.peek().and_then(|c| c.to_digit(10)) {
            width = Some(
                width
                    .unwrap_or(0)
                    .saturating_mul(10)
                    .saturating_add(d as usize),
            );
            chars.next();
        }
        if chars.peek() == Some(&'.') {
            chars.next();
            let mut p = 0;
            while let Some(d) = chars.peek().and_then(|c| c.to_digit(10)) {
                p = p * 10 + d as usize;
                chars.next();
            }
            precision = Some(p);
        }
        let Some(conv) = chars.next() else {
            return Err(interp.err_arg("incomplete format specifier"));
        };
        if conv == '%' {
            out.push('%');
            continue;
        }
        let arg = args.get(next_arg).cloned().unwrap_or(Value::Nil);
        next_arg += 1;
        let body = match conv {
            'd' | 'i' => {
                let v = match &arg {
                    Value::Float(f) => Value::Int(f.floor() as i64),
                    other => other.clone(),
                };
                let s = interp.to_s(&v)?.to_string();
                sign(s, plus, space)
            }
            's' => {
                let s = interp.to_s(&arg)?.to_string();
                match precision {
                    Some(p) => s.chars().take(p).collect(),
                    None => s,
                }
            }
            'f' => {
                let f = super::float(interp, &arg, "format argument")?;
                sign(format!("{:.*}", precision.unwrap_or(6), f), plus, space)
            }
            'e' => {
                let f = super::float(interp, &arg, "format argument")?;
                sign(format!("{:.*e}", precision.unwrap_or(6), f), plus, space)
            }
            'g' => {
                let f = super::float(interp, &arg, "format argument")?;
                sign(crate::interp::format_float(f), plus, space)
            }
            'x' => format!("{:x}", int(interp, &arg, "format argument")?),
            'X' => format!("{:X}", int(interp, &arg, "format argument")?),
            'o' => format!("{:o}", int(interp, &arg, "format argument")?),
            'b' => format!("{:b}", int(interp, &arg, "format argument")?),
            'c' => match &arg {
                Value::Int(i) => char::from_u32(*i as u32)
                    .map(|c| c.to_string())
                    .unwrap_or_default(),
                other => interp.to_s(other)?.chars().take(1).collect(),
            },
            other => return Err(interp.err_arg(&format!("unknown format specifier %{other}"))),
        };
        let padded = match width {
            Some(w) if body.chars().count() < w => {
                let pad = w - body.chars().count();
                super::sized(interp, &[pad])?;
                if left {
                    format!("{body}{}", " ".repeat(pad))
                } else if zero && matches!(conv, 'd' | 'i' | 'f' | 'e' | 'x' | 'X' | 'o' | 'b') {
                    let (sign_part, digits) = match body.strip_prefix(['-', '+', ' ']) {
                        Some(rest) => (body[..1].to_string(), rest.to_string()),
                        None => (String::new(), body.clone()),
                    };
                    format!("{sign_part}{}{digits}", "0".repeat(pad))
                } else {
                    format!("{}{body}", " ".repeat(pad))
                }
            }
            _ => body,
        };
        out.push_str(&padded);
    }
    Ok(out)
}

fn sign(s: String, plus: bool, space: bool) -> String {
    if s.starts_with('-') {
        s
    } else if plus {
        format!("+{s}")
    } else if space {
        format!(" {s}")
    } else {
        s
    }
}

/// `Integer(text)` and `Integer(text, base)`, as Ruby's: `String#to_i`'s
/// reading (a prefix naming the base, base 0 by default taking it from the
/// prefix, octal for a bare leading `0`), but the whole text must be the
/// number, with blanks around it only and single `_`s between digits.
fn kernel_integer(interp: &Interp, _: &Value, args: Args) -> EvalResult {
    let s = string(interp, args.arg(0), "Integer()")?;
    let base = match args.pos.get(1) {
        Some(b) => int(interp, b, "base")?,
        None => 0,
    };
    if base != 0 && !(2..=36).contains(&base) {
        return Err(interp.err_arg(&format!("invalid radix {base}")));
    }
    let (negative, digits, base, end) = super::string::int_digits(s, base as u32, 10);
    let rest = &s.as_bytes()[end..];
    if digits.is_empty() || !rest.iter().all(|b| b.is_ascii_whitespace() || *b == 0x0b) {
        return Err(interp.err_arg(&format!("invalid value for Integer(): {s:?}")));
    }
    let digits = if negative {
        format!("-{digits}")
    } else {
        digits
    };
    match i64::from_str_radix(&digits, base) {
        Ok(v) => Ok(Value::Int(v)),
        Err(_) => {
            use num_traits::Num;
            match num_bigint::BigInt::from_str_radix(&digits, base) {
                Ok(n) => interp.int_of_big(&n),
                Err(_) => Err(interp.err_arg(&format!("invalid value for Integer(): {s:?}"))),
            }
        }
    }
}

fn kernel_float(interp: &Interp, _: &Value, args: Args) -> EvalResult {
    let s = string(interp, args.arg(0), "Float()")?;
    match s.trim().replace('_', "").parse::<f64>() {
        Ok(f) => Ok(Value::Float(f)),
        Err(_) => Err(interp.err_arg(&format!("invalid value for Float(): {s:?}"))),
    }
}

fn kernel_string(interp: &Interp, _: &Value, args: Args) -> EvalResult {
    let v = args.arg(0);
    if v.is_str() {
        return Ok(v.clone());
    }
    Ok(Value::str(&interp.to_s(v)?))
}

/// `Type[T]#cast?(value)` (`optional`) and `#cast(value)` (#944): `value`
/// when its class is the receiver's class `C` or below it (`class_is_a`,
/// as `Type#<=` and `is_a?` decide it), else nil, or the `TypeError` that
/// `as` raises. Sound because a `Type[T]` value holds a class that is a
/// `T` (`Type` is covariant), so a value of `C` is a `T`.
///
/// An approximation that errs toward refusing: `C` with type parameters
/// (`RtClass::generic`) or a module raises `ArgumentError`. A class value
/// carries no type arguments, so `Box[Int].cast?(Box.new("a"))` would
/// pass; and a module's membership can depend on what a test by class
/// does not see (`Shareable`, which an array includes whatever its
/// elements; a module a conditional extension brings, #515). A plain
/// module a test by class would decide is refused too: quarz-lang/quarz#945
/// makes it exact, by the checker's own rule (`check_testable`).
fn type_cast(i: &Interp, recv: &Value, value: &Value, optional: bool) -> EvalResult {
    let Value::Class(c) = recv else {
        return Err(i.err_type("Type#cast? on a value that is not a class"));
    };
    let class = i.program.world.class(*c);
    let op = if optional { "cast?" } else { "cast" };
    if class.generic {
        return Err(i.err_arg(&format!(
            "{}.{op}: {} has type parameters, and a value's type arguments are not seen at run time",
            class.name, class.name
        )));
    }
    if class.kind == quarz_ir::RtClassKind::Module {
        return Err(i.err_arg(&format!(
            "{}.{op}: {} is a module, which a test by class does not decide for every value (for now, quarz-lang/quarz#945)",
            class.name, class.name
        )));
    }
    if i.program.world.class_is_a(i.class_of(value), *c) {
        return Ok(value.clone());
    }
    if optional {
        return Ok(Value::Nil);
    }
    // (`as`'s message: a class value by its class, `Type[Int]`.)
    let what = match value {
        Value::Class(v) => format!("Type[{}]", i.program.world.class(*v).name),
        v => i.class_name(v),
    };
    Err(i.err_type(&format!("cannot cast {what} to {}", class.name)))
}
