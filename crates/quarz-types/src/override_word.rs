//! What the word `override` is checked against (docs/01 §3, #552), shared
//! by a written `override def` (`Declarer::check_override_returns`) and
//! `def_method(..., override: true)` (the `static` runner): the inherited
//! methods of a name, and, for one a method does not replace, what keeps
//! it from taking that method's calls. Which method replaces which is
//! `World::overrides` alone; nothing here decides it.

use crate::types::{Type, TypeParamId};
use crate::world::{MethodInfo, World};
use quarz_ir::MethodId;
use quarz_syntax::ast::ParamKind;
use quarz_syntax::{Diagnostic, Span};
use rustc_hash::FxHashMap;

/// An inherited method, with its owner's type arguments as `m`'s class
/// sees them.
pub type Inherited = (MethodId, FxHashMap<TypeParamId, Type>);

impl World {
    /// The methods of `m`'s name and side that `m`'s owner inherits:
    /// those of the ancestry the override table takes
    /// (`World::own_ancestors`, the modules extensions include too), each
    /// with its owner's arguments there. Where the word replaces nothing
    /// in the declaration view only (`declaration_word_overrides`, #1873),
    /// the ancestry of that view: what the refusal is about.
    pub fn inherited_of_name(&self, m: MethodId) -> Vec<Inherited> {
        let info = self.method(m);
        let mut inherited = Vec::new();
        let ancs = if info.is_override
            && !self.word_overrides(m).is_empty()
            && self.declaration_word_overrides(m).is_empty()
        {
            self.with_active(self.declaration_view(info.owner), || {
                self.override_resolution(info.owner, &self.own_args(info.owner))
            })
        } else {
            self.own_ancestors(info.owner)
        };
        for (anc, args) in &ancs {
            if *anc == info.owner {
                continue;
            }
            let ac = self.class(*anc);
            let table = if info.singleton {
                &ac.singleton_methods
            } else {
                &ac.methods
            };
            for &o in table.get(&info.name).into_iter().flatten() {
                let subst = ac
                    .type_params
                    .iter()
                    .map(|tp| tp.id)
                    .zip(args.iter().cloned())
                    .collect();
                inherited.push((o, subst));
            }
        }
        // (A module's instance method stands before `Object`'s in every
        // class that includes it, `object_overrides`, #1533: `Object`'s
        // methods of the name are inherited for the word.)
        let object = self.builtin.object;
        if !info.singleton
            && !info.is_abstract
            && self.class(info.owner).kind == crate::world::ClassKind::Module
            && !inherited
                .iter()
                .any(|(o, _)| self.method(*o).owner == object)
        {
            for &o in self
                .class(object)
                .methods
                .get(&info.name)
                .into_iter()
                .flatten()
            {
                if self.method(o).extension.is_none() {
                    inherited.push((o, FxHashMap::default()));
                }
            }
        }
        inherited
    }

    /// Method `o`'s signature as a diagnostic shows it:
    /// `` `Owner#name(x: Int, *, k: String = ...) -> R` ``.
    pub fn shown_signature(&self, o: MethodId) -> String {
        let om = self.method(o);
        let side = if om.singleton { "." } else { "#" };
        format!(
            "`{}{side}{}({}) -> {}`",
            self.class(om.owner).name,
            om.name,
            self.shown_params(o),
            self.type_name(&om.ret)
        )
    }

    /// The methods with a body that generated method `m` replaces without
    /// `override: true` (#552, docs/14 §5): empty when it says it, for an
    /// `initialize`, and for one that replaces only methods generated from
    /// its own block (decided 2026-11-29, Q1 (a)): a block that generates a
    /// method per class (`inherited`, a macro called in each subclass)
    /// overrides only itself. The same block is the same `written_at` (the
    /// class or module of the `static def`, its file and position); a
    /// method without one is not exempt. Asked at the generating statement
    /// and again once the statements ran, against the final world
    /// (`flush_override_word_errors`): a body may be generated into an
    /// ancestor later, by another class's statement.
    pub fn generated_missing_override(&self, m: MethodId) -> Vec<MethodId> {
        let Some(g) = &self.method(m).generated else {
            return Vec::new();
        };
        if g.override_ || g.initialize {
            return Vec::new();
        }
        let bodies = self.replaced_bodies(m);
        let block = |id: MethodId| {
            self.method(id)
                .generated
                .as_ref()
                .and_then(|g| g.written_at)
        };
        if block(m).is_some() && bodies.iter().all(|&o| block(o) == block(m)) {
            return Vec::new();
        }
        bodies
    }

    /// `generated_missing_override`'s error, after the statement's
    /// `` `def_method(:f)`: ``.
    pub fn generated_missing_override_message(&self, m: MethodId, bodies: &[MethodId]) -> String {
        let shown = |id: MethodId| {
            let mi = self.method(id);
            let side = if mi.singleton { "." } else { "#" };
            format!("`{}{side}{}`", self.class(mi.owner).name, mi.name)
        };
        let list: Vec<String> = bodies.iter().map(|&o| shown(o)).collect();
        let (them, have) = if list.len() == 1 {
            (list[0].clone(), "has")
        } else {
            (
                format!(
                    "{} and {}",
                    list[..list.len() - 1].join(", "),
                    list[list.len() - 1]
                ),
                "have",
            )
        };
        format!(
            "{} replaces {them}, which {have} a body: pass `override: true`",
            shown(m)
        )
    }

    /// Whether generated method `mid` overrides an inherited method of its
    /// name (docs/01 §3: it takes every call of one, and its result is the
    /// other's or narrower), as `override: true` asks; else why not, naming
    /// the inherited signatures and what does not fit.
    /// `Err((true, _))` for a method that overrides nothing (no inherited
    /// method of its name, or only ones it would overload), which a
    /// statement run later may change (#1262): judged again once the
    /// statements ran (`flush_override_word_errors`).
    pub fn generated_override_error(&self, mid: MethodId) -> Result<(), (bool, String)> {
        let world = self;
        let m = world.method(mid);
        // (The ancestry the override table takes, `World::own_ancestors`: the
        // modules extensions include too, whose methods the class's own
        // override, checked, docs/01 §7.)
        let ancs = world.own_ancestors(m.owner);
        // (The override table, `World::overrides`, #536, its entries that
        // dispatch: not an extension's own method, `dispatched_overrides`.)
        // (With the `Object` methods a module's method replaces in every
        // includer, `word_overrides`, #1533.)
        let mut overridden = world.word_overrides(mid);
        // The inherited methods of the name, with their ancestors' arguments.
        let inherited = world.inherited_of_name(mid);
        // (Of those, the inherited methods of the name above; and for a class
        // method the class object's own classes' (`Type#name`, `Object#to_s`),
        // which a written `override def self.name` names too, #552.)
        overridden.retain(|o| {
            inherited.iter().any(|(i, _)| i == o) || (m.singleton && !world.method(*o).singleton)
        });
        // A class method: the class methods of the modules the class or an
        // ancestor includes (among the inherited ones above) are overridden
        // when it takes their every call and returns what their callers take
        // (the table's class-method entries are the class object's, not
        // these).
        if m.singleton {
            let no_subst = FxHashMap::default();
            for (mc, mcargs) in &ancs {
                let mcc = world.class(*mc);
                if mcc.kind != crate::world::ClassKind::Module {
                    continue;
                }
                for &o in mcc.singleton_methods.get(&m.name).into_iter().flatten() {
                    let om = world.method(o);
                    if om.owner != *mc {
                        continue;
                    }
                    let subst: FxHashMap<TypeParamId, Type> = mcc
                        .type_params
                        .iter()
                        .map(|tp| tp.id)
                        .zip(mcargs.iter().cloned())
                        .collect();
                    if world.takes_calls_of(m, &no_subst, om, &subst) && !overridden.contains(&o) {
                        overridden.push(o);
                    }
                }
            }
        }
        if inherited.is_empty() && overridden.is_empty() {
            return Err((
                true,
                format!(
                    "`override: true`, but `{}` inherits no method `{}` to override",
                    world.class(m.owner).name,
                    m.name
                ),
            ));
        }
        if overridden.is_empty() {
            let side = if m.singleton { "." } else { "#" };
            return Err((true, format!(
                "`override: true`, but `{}{side}{}` overrides no inherited method of its name, which would be overloaded instead: {}",
                world.class(m.owner).name,
                m.name,
                world.override_misfits(mid, &inherited).join("; ")
            )));
        }
        // (Its result must be one the callers of the overridden take.)
        for o in overridden {
            let om = world.method(o);
            let subst = inherited
                .iter()
                .find(|(i, _)| *i == o)
                .map(|(_, s)| s.clone())
                .unwrap_or_default();
            let theirs = om.ret.subst(&subst);
            if om.ret.mentions_param(crate::declare::SELF_PARAM) {
                return Err((false, format!(
                    "`override: true`, but {} returns `Self`, which a generated method cannot override (docs/14 §5): its result is a class, not each subclass's own",
                    world.shown_signature(o)
                )));
            }
            if !(m.ret == theirs || world.is_subtype(&m.ret, &theirs)) {
                return Err((
                    false,
                    format!(
                        "`override: true`, but its result {} is not a {}, the result of {}",
                        world.type_name(&m.ret),
                        world.type_name(&theirs),
                        world.shown_signature(o)
                    ),
                ));
            }
        }
        Ok(())
    }

    /// The error of a written `override` that replaces nothing (#552): no
    /// inherited method of the name, or only ones it would overload, each
    /// with why it does not fit. Built from the world as it is, so the
    /// kept errors' flush (`World::override_word_errors`, #1257) says what
    /// a statement generated meanwhile.
    pub fn replaces_nothing_message(&self, m: MethodId) -> String {
        let mi = self.method(m);
        let inherited = self.inherited_of_name(m);
        // (A module's abstract requirement replaces nothing, not even one
        // of `Object`'s methods, which meets it: the word is the mistake.)
        if inherited.is_empty()
            && mi.is_abstract
            && self.class(mi.owner).kind == crate::world::ClassKind::Module
        {
            // (Shown as written: `abstract override def ...`.)
            let shown = self.shown_override_def(m);
            return format!(
                "`abstract {}: an abstract requirement replaces nothing: write `abstract def {}`",
                &shown[1..],
                mi.name
            );
        }
        if inherited.is_empty() {
            return format!(
                "{}, but `{}` inherits no method `{}` to replace",
                self.shown_override_def(m),
                self.class(mi.owner).name,
                mi.name
            );
        }
        let misfits: Vec<String> = inherited
            .iter()
            .map(|(o, subst)| {
                format!(
                    "{} ({})",
                    self.shown_signature(*o),
                    self.override_misfit(mi, self.method(*o), subst)
                )
            })
            .collect();
        format!(
            "{} replaces no inherited method: it would overload {}",
            self.shown_override_def(m),
            misfits.join("; ")
        )
    }

    /// `replaces_nothing_message` at `span` as an error, with a note at each
    /// inherited method it would overload (#1354): not a prelude method's,
    /// whose place is in no file of the program.
    pub fn replaces_nothing_error(&self, m: MethodId, span: Span) -> Diagnostic {
        let mut d = Diagnostic::error(self.replaces_nothing_message(m), span);
        for (o, _) in self.inherited_of_name(m) {
            let om = self.method(o);
            if om.file == 0 {
                continue;
            }
            let sep = if om.singleton { "." } else { "#" };
            let name = format!("{}{sep}{}", self.class(om.owner).name, om.name);
            d = d.with_note(format!("`{name}` is declared here"), om.file, om.span);
        }
        d
    }

    /// How method `m` was written, as far as `override` is concerned:
    /// `` `override def self.name(x: Int)` ``.
    pub fn shown_override_def(&self, m: MethodId) -> String {
        let mi = self.method(m);
        let side = if mi.singleton { "self." } else { "" };
        let params = self.shown_params(m);
        if params.is_empty() {
            format!("`override def {side}{}`", mi.name)
        } else {
            format!("`override def {side}{}({params})`", mi.name)
        }
    }

    /// Method `o`'s parameters, block included, as a diagnostic shows them.
    fn shown_params(&self, o: MethodId) -> String {
        let om = self.method(o);
        let mut params: Vec<String> = Vec::new();
        let mut star = false;
        for p in &om.params {
            let default = if p.default.is_some() { " = ..." } else { "" };
            // (`*xs: T` held as `Array[T]`, `**opts: T` as `Hash[Symbol, T]`.)
            let elem = |i: usize| match &p.ty {
                Type::Class(_, args) if args.len() > i => self.type_name(&args[i]),
                t => self.type_name(t),
            };
            match p.kind {
                ParamKind::Rest => {
                    star = true;
                    params.push(format!("*{}: {}", p.name, elem(0)));
                }
                ParamKind::KeywordRest => params.push(format!("**{}: {}", p.name, elem(1))),
                ParamKind::KeywordOnly => {
                    if !star {
                        params.push("*".to_string());
                        star = true;
                    }
                    params.push(format!("{}: {}{default}", p.name, self.type_name(&p.ty)));
                }
                _ => params.push(format!("{}: {}{default}", p.name, self.type_name(&p.ty))),
            }
        }
        if let Some((name, t)) = &om.block {
            let name = if name == "&" { "" } else { name.as_str() };
            params.push(format!("&{name}: {}", self.type_name(t)));
        }
        params.join(", ")
    }

    /// Each inherited method `m` does not replace, shown with what keeps
    /// `m` from taking its every call: the reasons an `override` that
    /// replaces nothing gives.
    pub fn override_misfits(&self, m: MethodId, inherited: &[Inherited]) -> Vec<String> {
        let mi = self.method(m);
        inherited
            .iter()
            .map(|(o, subst)| {
                format!(
                    "{}: {}",
                    self.shown_signature(*o),
                    self.override_misfit(mi, self.method(*o), subst)
                )
            })
            .collect()
    }

    /// What keeps `m` from taking every call of `o` (`World::takes_calls_of`).
    pub fn override_misfit(
        &self,
        m: &MethodInfo,
        o: &MethodInfo,
        osubst: &FxHashMap<TypeParamId, Type>,
    ) -> String {
        let (ps, qs) = (o.positional_params(), m.positional_params());
        if ps.len() > qs.len() {
            return format!(
                "it takes {} positional parameter(s), not {}",
                qs.len(),
                ps.len()
            );
        }
        for (p, q) in ps.iter().zip(&qs) {
            if p.kind != q.kind {
                let what = |k: ParamKind| {
                    if k == ParamKind::Rest {
                        "a rest parameter"
                    } else {
                        "a positional parameter"
                    }
                };
                return format!(
                    "its parameter `{}` is {}, where the inherited one has {}",
                    q.name,
                    what(q.kind),
                    what(p.kind)
                );
            }
            let pt = p.ty.subst(osubst);
            if !(pt == q.ty || self.is_subtype(&pt, &q.ty)) {
                return format!(
                    "its parameter `{}` takes {}, not every {}",
                    q.name,
                    self.type_name(&q.ty),
                    self.type_name(&pt)
                );
            }
        }
        if let Some(q) = qs[ps.len()..]
            .iter()
            .find(|q| q.default.is_none() && q.kind != ParamKind::Rest)
        {
            return format!("its parameter `{}` has no default", q.name);
        }
        // (A parameter added by position may also be passed by keyword:
        // beside the inherited one's `**rest`, a call of the inherited one
        // passes that keyword into the rest, #1554.)
        if let (Some(q), Some(rest)) = (
            qs[ps.len()..].iter().find(|q| q.kind != ParamKind::Rest),
            o.params.iter().find(|p| p.kind == ParamKind::KeywordRest),
        ) {
            return format!(
                "it adds the parameter `{}`, which a call of the inherited one passes as `{}:` into `**{}`",
                q.name, q.name, rest.name
            );
        }
        for p in o.params.iter().filter(|p| p.kind == ParamKind::KeywordOnly) {
            match m
                .params
                .iter()
                .find(|q| q.kind == ParamKind::KeywordOnly && q.name == p.name)
            {
                None => return format!("it does not take the keyword `{}`", p.name),
                Some(q) => {
                    let pt = p.ty.subst(osubst);
                    if !(pt == q.ty || self.is_subtype(&pt, &q.ty)) {
                        return format!(
                            "its keyword `{}` takes {}, not every {}",
                            q.name,
                            self.type_name(&q.ty),
                            self.type_name(&pt)
                        );
                    }
                    if p.default.is_some() && q.default.is_none() {
                        return format!(
                            "its keyword `{}` is required, optional in the inherited one",
                            q.name
                        );
                    }
                }
            }
        }
        if let Some(q) = m.params.iter().find(|q| {
            q.kind == ParamKind::KeywordOnly
                && q.default.is_none()
                && !o
                    .params
                    .iter()
                    .any(|p| p.kind == ParamKind::KeywordOnly && p.name == q.name)
        }) {
            return format!(
                "it requires the keyword `{}`, which the inherited one does not take",
                q.name
            );
        }
        if o.params.iter().any(|p| p.kind == ParamKind::KeywordRest)
            && !m.params.iter().any(|q| q.kind == ParamKind::KeywordRest)
        {
            return "it takes no `**` keywords, which the inherited one takes".to_string();
        }
        match (&o.block, &m.block) {
            (Some(_), None) => "it takes no block".to_string(),
            (None, Some(_)) => "it takes a block".to_string(),
            _ => "its parameters do not take every call of the inherited one".to_string(),
        }
    }
}
