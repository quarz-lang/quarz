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
use rustc_hash::FxHashMap;

/// An inherited method, with its owner's type arguments as `m`'s class
/// sees them.
pub type Inherited = (MethodId, FxHashMap<TypeParamId, Type>);

impl World {
    /// The methods of `m`'s name and side that `m`'s owner inherits:
    /// those of the ancestry the override table takes
    /// (`World::own_ancestors`, the modules extensions include too), each
    /// with its owner's arguments there.
    pub fn inherited_of_name(&self, m: MethodId) -> Vec<Inherited> {
        let info = self.method(m);
        let mut inherited = Vec::new();
        for (anc, args) in &self.own_ancestors(info.owner) {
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
