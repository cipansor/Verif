//! Generic functions whose types are all known.
//!
//! A type parameter can stand for a type that nobody here has seen, and a call of a method of
//! its trait goes to a body that nobody has. Where code outside of the crate cannot name the
//! trait it is another matter. Every `impl` of it is in the crate, and what is true of the
//! function for each of them is true of it.
//!
//! Which `impl`s there are has to be certain. The dump says that: it has a body for every
//! function that an `impl` has to have. Where a trait asks for none, everything in the source
//! has to be understood.

use crate::mir::contract::{ByBound, Words};
use crate::mir::exec::callee::CalleeName;
use crate::mir::exec::induction::Facts;
use crate::mir::exec::layout::{Layouts, Named};
use crate::mir::link::{Bindings, Linked};
use crate::mir::parse::path::{tail, type_head};
use crate::mir::parse::{Int, MirFn, Ty};
use crate::mir::spec::bounds::Bound;
use crate::mir::spec::krate::{
    Generic, ImplDef, LoopDef, Owner, ScopeId, SourceFn, StructDef, TraitId,
};
use std::collections::BTreeSet;

/// What the type parameters of a function stand for, in one of the ways there are.
#[derive(Clone, Debug)]
pub(crate) struct Choice {
    pub(crate) bindings: Bindings,
    /// The parameters of the types themselves: the `N` of an `impl<const N: usize> Tr for S<N>`.
    pub(crate) own: Vec<Generic>,
    /// Which it is, for a report.
    pub(crate) label: String,
    /// Whether these types certainly are what the function asks for. Where they are not, a
    /// counterexample is none.
    pub(crate) sure: bool,
    /// Those of `own` of which something is asked, and for which no type was chosen yet.
    asked: Vec<Param>,
    /// All of `own` of which something was.
    with: Vec<Param>,
    /// Whether an `impl` that gives one of these types its trait asks something else.
    vague: bool,
}

/// A function that is verified, for every value of its const parameters and for whatever types
/// its type parameters are.
#[derive(Clone, Debug)]
pub(crate) struct Subject<'a> {
    pub(crate) f: &'a MirFn,
    /// Its const parameters.
    pub(crate) consts: Vec<(String, Ty)>,
    /// Its type parameters, with the const ones among them.
    pub(crate) params: BTreeSet<String>,
    /// What stands for a parameter in the body, and not yet in the contract.
    pub(crate) bindings: Bindings,
    /// Its source, where that was found.
    pub(crate) source: Option<&'a SourceFn>,
    /// The parameters of the types that stand for its own ones which its contract can name.
    pub(crate) named: BTreeSet<String>,
    /// What is asked of the parameters of these types.
    pub(super) asked: Vec<Param>,
    /// Whether something more is asked for them.
    pub(super) vague: bool,
    /// What is known of the functions that call themselves. `None` where each call is run.
    pub(super) facts: Option<Facts>,
}

impl<'a> Subject<'a> {
    /// A body as it is.
    pub(crate) fn of(env: &Linked<'a>, body: usize) -> Subject<'a> {
        let consts = env.const_params(body).into_iter();
        Subject {
            f: env.at(body),
            consts: consts.map(|(n, t)| (n.to_string(), t.clone())).collect(),
            params: env.params(body).into_iter().map(str::to_string).collect(),
            bindings: Bindings::new(),
            source: env.source(body),
            named: BTreeSet::new(),
            asked: Vec::new(),
            vague: false,
            facts: None,
        }
    }

    /// A body with these types.
    pub(crate) fn instance(env: &'a Linked<'a>, body: usize, bindings: Bindings) -> Subject<'a> {
        Subject { f: env.instance(body, bindings.clone()), bindings, ..Subject::of(env, body) }
    }

    /// A body for one choice of its types.
    pub(crate) fn with(env: &'a Linked<'a>, body: usize, c: &Choice) -> Subject<'a> {
        let mut out = Subject::of(env, body);
        out.f = env.instance(body, c.bindings.clone());
        let consts = c.own.iter().filter_map(|g| Some((g.name.clone(), g.constant.clone()?)));
        out.consts.extend(consts);
        out.params.extend(c.own.iter().map(|g| g.name.clone()));
        out.bindings = c.bindings.clone();
        (out.asked, out.vague) = (c.with.clone(), c.vague);
        out
    }
}

/// Where a contract is written, which is what its names and its methods depend on.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Written<'s> {
    pub(crate) scope: ScopeId,
    /// The parameters that are declared with it.
    pub(crate) generics: &'s [Generic],
    pub(crate) function: Option<&'s SourceFn>,
    /// What its names are, where that is the arguments of the function or the struct.
    of: Of<'s>,
}

/// What the names in a contract are.
#[derive(Clone, Copy, Debug)]
enum Of<'s> {
    Arguments,
    Struct(&'s StructDef),
    Variables,
}

impl<'s> Written<'s> {
    pub(crate) fn for_a_function(f: &'s SourceFn) -> Written<'s> {
        let (scope, generics) = (f.scope, f.generics.as_slice());
        Written { scope, generics, function: Some(f), of: Of::Arguments }
    }

    pub(crate) fn over_a_loop(f: &'s SourceFn, l: &LoopDef) -> Written<'s> {
        Written { scope: l.scope, generics: &[], function: Some(f), of: Of::Variables }
    }

    pub(crate) fn over_a_struct(s: &'s StructDef) -> Written<'s> {
        let (scope, generics) = (s.scope, s.params.as_slice());
        Written { scope, generics, function: None, of: Of::Struct(s) }
    }
}

/// How many ways one function is run in.
const MAX_CHOICES: usize = 64;
/// How many types in one another are chosen, as in `Box<Box<u8>>`, where the `impl` of the
/// outer one asks something of the inner one.
const MAX_NESTED: usize = 2;

/// One type that a parameter can stand for.
#[derive(Clone)]
struct Candidate {
    ty: Ty,
    own: Vec<Generic>,
    sure: bool,
    asked: Vec<Param>,
    vague: bool,
}

/// A type parameter, with what is asked of it.
#[derive(Clone, Debug)]
pub(crate) struct Param {
    pub(super) name: String,
    pub(crate) bounds: Vec<Bound>,
    /// Whether all that is asked is in `bounds`.
    whole: bool,
    /// Whether it can stand for a `dyn Tr`.
    pub(super) maybe_dyn: bool,
    /// Whether there is a trait that is asked and is not in `bounds`.
    pub(super) unnamed: bool,
}

/// What became of a type that a parameter might stand for.
enum Has {
    Yes,
    No,
    Unsure,
}

impl Linked<'_> {
    /// Every way to fill in the type parameters of a function that are of a trait of the crate
    /// alone. None where there is no such parameter. `Err` with a reason to report where there
    /// are too many.
    pub(crate) fn choices(
        &self,
        layouts: &Layouts<'_>,
        body: usize,
    ) -> Result<Vec<Choice>, String> {
        let Some(f) = self.source(body) else { return Ok(Vec::new()) };
        let params = self.params(body);
        let mut names: Vec<String> = params.iter().map(|p| p.to_string()).collect();
        let itself = |n: &str| (n.to_string(), Ty::Other(n.to_string()));
        let mut all = vec![Choice {
            bindings: params.iter().map(|p| itself(p)).collect(),
            own: Vec::new(),
            label: String::new(),
            sure: true,
            asked: Vec::new(),
            with: Vec::new(),
            vague: false,
        }];
        let mut some = false;
        for p in self.asked_of(f) {
            let Some(types) = self.candidates(layouts, Some(f), &p, &mut names) else { continue };
            some = true;
            if all.len() * types.len() > MAX_CHOICES {
                return Err(format!(
                    "there are more than {MAX_CHOICES} ways to choose the types of its \
                     parameters, and `{}` alone has {}",
                    p.name,
                    types.len()
                ));
            }
            all = all.iter().flat_map(|c| types.iter().map(|t| c.with(&p.name, t))).collect();
        }
        if !some {
            return Ok(Vec::new());
        }
        for _ in 0..MAX_NESTED {
            // Whoever has too many, or some that nobody knows, stays what it is: any type.
            let further = all.iter().map(|c| self.further(layouts, c, &mut names)).collect();
            let further: Vec<Vec<Choice>> = further;
            if further.iter().map(Vec::len).sum::<usize>() > MAX_CHOICES {
                break;
            }
            all = further.into_iter().flatten().collect();
        }
        for c in &mut all {
            // The type of one parameter can have another one in it.
            for _ in 0..params.len() {
                let now = c.bindings.clone();
                let own = |n: &str| now.get(n).filter(|t| **t != Ty::Other(n.into())).cloned();
                c.bindings.values_mut().for_each(|t| *t = t.substitute(&own));
            }
            let chosen = c.bindings.iter().filter(|(n, t)| **t != Ty::Other(n.to_string()));
            let chosen = chosen.map(|(n, t)| format!("`{n}` = `{}`", t.label()));
            c.label = chosen.collect::<Vec<_>>().join(" and ");
        }
        Ok(all)
    }

    /// A choice, for every type that the parameters of its types can have.
    fn further(&self, layouts: &Layouts<'_>, c: &Choice, names: &mut Vec<String>) -> Vec<Choice> {
        let mut out = vec![Choice { asked: Vec::new(), ..c.clone() }];
        for p in &c.asked {
            let Some(types) = self.candidates(layouts, None, p, names) else { continue };
            out = out.iter().flat_map(|c| types.iter().map(|t| c.filled(&p.name, t))).collect();
        }
        out
    }

    /// The type parameters of a function.
    pub(crate) fn asked_of(&self, f: &SourceFn) -> Vec<Param> {
        let krate = &self.specs.krate;
        let mut out = self.asked_in(f.scope, &f.generics);
        let of_self = krate.asked(&f.of_self, f.scope, &f.generics);
        if let Owner::Trait(t) = f.owner {
            // Whoever calls it on a `dyn Tr` gets the body for the type behind that.
            let args = krate.traits[t].params.iter().map(|p| Ty::Other(p.name.clone())).collect();
            let itself = Bound { id: TraitId::Local(t), args };
            out.push(Param {
                name: "Self".into(),
                bounds: [itself].into_iter().chain(of_self.written).collect(),
                whole: !of_self.more,
                maybe_dyn: false,
                unnamed: of_self.unnamed,
            });
        } else if of_self.more || !of_self.written.iter().all(Bound::implies_size) {
            out.iter_mut().for_each(|p| p.whole = false);
        }
        out
    }

    /// The type parameters in effect in a scope and those declared in it.
    pub(super) fn asked_in(&self, scope: ScopeId, own: &[Generic]) -> Vec<Param> {
        let krate = &self.specs.krate;
        let one = |g: &Generic, own: &[Generic]| {
            let asked = krate.asked(&g.bounds, scope, own);
            let (bounds, whole, maybe_dyn) = (asked.written, !asked.more, asked.maybe_unsized);
            Param { name: g.name.clone(), bounds, whole, maybe_dyn, unnamed: asked.unnamed }
        };
        let types = |g: &&Generic| g.constant.is_none();
        let outer = krate.generics(scope).into_iter().filter(types).map(|g| one(g, &[]));
        own.iter().filter(types).map(|g| one(g, own)).chain(outer).collect()
    }

    /// The type parameters of a function that are `Copy`, as is written there.
    pub(super) fn copied_params(&self, f: &SourceFn) -> BTreeSet<String> {
        let krate = &self.specs.krate;
        let is_one = |p: &Param| {
            let me = Ty::Other(p.name.clone());
            // A method can ask more of a parameter of its `impl`.
            let more = f.wheres.iter().filter(|w| w.ty == me);
            let more = more.flat_map(|w| krate.asked(&w.bounds, f.scope, &f.generics).written);
            let all: Vec<Bound> = p.bounds.iter().cloned().chain(more).collect();
            all.iter().flat_map(|b| krate.with_supers(b, &me)).any(|b| b.is_copy())
        };
        self.asked_of(f).into_iter().filter(is_one).map(|p| p.name).collect()
    }

    /// What is known of the types in a contract that calls these methods. `own` is what the
    /// parameters stand for, where that is known.
    pub(crate) fn typed(
        &self,
        by: &Written<'_>,
        called: &BTreeSet<&str>,
        own: Option<&Bindings>,
    ) -> Words {
        let krate = &self.specs.krate;
        let known = |n: &str| own?.get(n).cloned();
        let params = match by.function {
            Some(f) => self.asked_of(f),
            None => self.asked_in(by.scope, by.generics),
        };
        let mut out = Words::default();
        for p in &params {
            let me = Ty::Other(p.name.clone());
            let stands_for = known(&p.name).filter(|t| *t != me);
            out.params.insert(p.name.clone(), stands_for);
            for b in p.bounds.iter().flat_map(|b| krate.with_supers(b, &me)) {
                let TraitId::Local(t) = b.id else { continue };
                let args: Vec<Ty> = b.args.iter().map(|a| a.substitute(&known)).collect();
                let whole = args.len() == krate.traits[t].params.len()
                    && !args.iter().any(|a| a.label().contains('?'));
                let certain = args.is_empty() || own.is_some();
                let args = (whole && certain).then_some(args);
                let has = krate.fns_in(Owner::Trait(t)).iter().map(|&i| &krate.fns[i]);
                for f in has.filter(|f| called.contains(f.name.as_str())) {
                    let (param, method) = (p.name.clone(), f.name.clone());
                    let one = ByBound { param, method, of: t, args: args.clone() };
                    if !out.asked.contains(&one) {
                        out.asked.push(one);
                    }
                }
            }
        }
        match (by.of, by.function) {
            (Of::Arguments, Some(f)) => {
                let this = |n: &str| match f.owner {
                    Owner::Impl(i) if n == "Self" => Some(krate.impls[i].ty.clone()),
                    _ => None,
                };
                let all = f.params.iter().flatten();
                let all = all.filter_map(|p| Some((p.name.clone()?, p.ty.substitute(&this))));
                out.types.extend(all);
                out.types.insert("ret".into(), f.ret.substitute(&this));
            }
            (Of::Struct(s), _) => {
                let args: Vec<String> = s.params.iter().map(|p| p.name.clone()).collect();
                let args =
                    if args.is_empty() { String::new() } else { format!("<{}>", args.join(", ")) };
                out.types.insert("self".into(), Ty::Other(format!("{}{args}", s.path)));
            }
            _ => {}
        }
        out
    }

    /// What the parameters of a trait stand for in a method of an `impl` of it, for the contract
    /// that the trait has for the method.
    pub(crate) fn in_an_impl(&self, of: &SourceFn, f: &SourceFn) -> Bindings {
        let krate = &self.specs.krate;
        let (Owner::Trait(t), Owner::Impl(i)) = (of.owner, f.owner) else {
            return Bindings::new();
        };
        let b = &krate.impls[i];
        let args = b.of.as_ref().map_or(&[][..], |of| &of.args);
        let own: Vec<Ty> = f.generics.iter().map(|g| Ty::Other(g.name.clone())).collect();
        let mut out = Bindings::from([("Self".to_string(), b.ty.clone())]);
        for (params, args) in [(&krate.traits[t].params, args), (&of.generics, &own[..])] {
            for (n, p) in params.iter().enumerate().filter(|(_, p)| p.constant.is_none()) {
                // One with a default is not written.
                let arg = args.get(n).filter(|_| params.len() == args.len()).cloned();
                out.insert(p.name.clone(), arg.unwrap_or(Ty::Other(format!("?{}", p.name))));
            }
        }
        out
    }

    /// The only trait that is asked of a parameter and has a constant or a function of this name,
    /// with its arguments.
    pub(crate) fn trait_with(
        &self,
        f: &SourceFn,
        param: &str,
        name: &str,
    ) -> Option<(String, Vec<Ty>)> {
        let krate = &self.specs.krate;
        let me = Ty::Other(param.to_string());
        let p = self.asked_of(f).into_iter().find(|p| p.name == param)?;
        let mut all: Vec<Bound> = Vec::new();
        for b in p.bounds.iter().flat_map(|b| krate.with_supers(b, &me)) {
            if !all.contains(&b) {
                all.push(b);
            }
        }
        let mut found = None;
        for b in all {
            match b.id {
                TraitId::Local(t) => {
                    let own = Owner::Trait(t);
                    if krate.const_in(own, name).or(krate.fn_in(own, name)).is_some() {
                        let this = (krate.traits[t].path.clone(), b.args);
                        found.replace(this).is_none().then_some(())?;
                    }
                }
                // The library's traits have no constants, and hardly a function without a `self`.
                TraitId::External(path) if is_plain(&path) => {}
                _ => return None,
            }
        }
        found
    }

    /// Every type that a parameter can stand for, by the trait that has the fewest. `None`
    /// where they are not all known.
    fn candidates(
        &self,
        layouts: &Layouts<'_>,
        f: Option<&SourceFn>,
        p: &Param,
        names: &mut Vec<String>,
    ) -> Option<Vec<Candidate>> {
        let krate = &self.specs.krate;
        let me = Ty::Other(p.name.clone());
        let all: Vec<Bound> = p.bounds.iter().flat_map(|b| krate.with_supers(b, &me)).collect();
        let has_size = !p.maybe_dyn || all.iter().any(Bound::implies_size);
        let mut best: Option<(&Bound, Vec<Candidate>)> = None;
        for b in &all {
            let TraitId::Local(t) = b.id else { continue };
            let ways = krate.with_supers(b, &me);
            let dynamic =
                || ways.iter().all(|b| !matches!(b.id, TraitId::Local(t) if !krate.may_be_dyn(t)));
            if !self.is_closed(t) || !has_size && dynamic() {
                continue;
            }
            let mut mine = names.clone();
            let Some(types) = self.implementors(layouts, t, &b.args, &p.name, &mut mine) else {
                continue;
            };
            if best.as_ref().is_none_or(|(_, known)| types.len() < known.len()) {
                best = Some((b, types));
            }
        }
        let (by, mut types) = best?;
        let known = krate.with_supers(by, &me);
        types.retain_mut(|c| {
            let ty = c.ty.clone();
            c.sure &= p.whole;
            for b in p.bounds.iter().filter(|b| !known.contains(b)) {
                match self.has(layouts, &ty, b, &p.name) {
                    Has::Yes => {}
                    Has::No => return false,
                    Has::Unsure => c.sure = false,
                }
            }
            true
        });
        if let (Some(f), "Self") = (f, p.name.as_str()) {
            if let Owner::Trait(t) = f.owner {
                types.retain_mut(|c| self.runs_the_provided(layouts, t, f, c));
            }
        }
        names.extend(types.iter().flat_map(|c| &c.own).map(|g| g.name.clone()));
        (!types.is_empty()).then_some(types)
    }

    pub(super) fn is_closed(&self, t: usize) -> bool {
        self.closed_traits(|| {
            let outside = self.specs.krate.traits_named_outside();
            let all = (0..self.specs.krate.traits.len()).filter(|t| !outside.contains(t));
            all.filter(|t| self.has_every_impl(*t) && self.reads_every_impl(*t)).collect()
        })
        .contains(&t)
    }

    /// Whether there is no `impl` that was not read and that a path can go through: one for a
    /// method or a constant, of this trait or else of none.
    pub(crate) fn sees_every_impl(&self, of: Option<&Named<'_>>, name: &str) -> bool {
        let is_unread = |name: &str| {
            let ending = format!("::{name}");
            self.is_unread(name) || self.prog.unread.iter().any(|l| l.contains(&ending))
        };
        match of {
            None => !is_unread(name),
            Some(Named::Local(t)) => self.reads_every_impl(*t),
            Some(Named::External(path)) => match needed_by(path) {
                Some("") => !self.specs.krate.not_seen.can_be_anything(),
                Some(needed) => {
                    let is_text = needed == "write" && is_unread("write_str");
                    !is_unread(needed) && !is_unread(name) && !is_text
                }
                None => !is_unread(name),
            },
            Some(Named::Unclear) => false,
        }
    }

    /// Whether every `impl` of a trait whose trait is known by name is in the source that was read,
    /// if they are all in the crate.
    fn has_every_impl(&self, t: usize) -> bool {
        let krate = &self.specs.krate;
        // An `impl` whose trait is not known can be one of it.
        let name = tail(&krate.traits[t].path);
        let unknown = |b: &ImplDef| {
            let of = b.of.as_ref().filter(|_| !b.derived);
            of.is_some_and(|of| tail(&of.path) == name || krate.renames(name))
        };
        !krate.impls_of_unknown().iter().any(|&i| unknown(&krate.impls[i]))
    }

    /// Whether the dump has no `impl` of a trait of the crate that the source was not read to have,
    /// and there can be none that it does not show.
    fn reads_every_impl(&self, t: usize) -> bool {
        let krate = &self.specs.krate;
        let name = tail(&krate.traits[t].path);
        let own = Owner::Trait(t);
        let fns = krate.fns_in(own).iter().map(|&i| &krate.fns[i]);
        let fns = fns.filter(|f| !f.has_body && f.sure()).map(|f| f.name.as_str());
        let consts = krate.consts_in(own).iter().map(|&i| &krate.consts[i]);
        let consts = consts.filter(|c| c.init.is_none()).map(|c| tail(&c.path));
        let Some(needed) = fns.chain(consts).next() else {
            // The dump has nothing of an `impl` that is made by a macro nobody expanded.
            let left = &krate.not_seen;
            let may_name = left.words.contains(name) || krate.renames(name);
            return !(left.can_be_anything() || may_name);
        };
        let ending = format!("::{needed}");
        !self.is_unread(needed) && !self.prog.unread.iter().any(|l| l.contains(&ending))
    }

    /// The types that have a trait of the crate, with the parameters of each `impl` renamed to
    /// what nothing else is called. `None` when one of them can be any type.
    fn implementors(
        &self,
        layouts: &Layouts<'_>,
        t: usize,
        args: &[Ty],
        param: &str,
        names: &mut Vec<String>,
    ) -> Option<Vec<Candidate>> {
        let mut out = Vec::new();
        for b in self.specs.krate.impls_of(t) {
            let of = b.of.as_ref()?;
            if !b.sure() || is_blanket(b) || of.args.len() != args.len() {
                return None;
            }
            let mut bound = Bindings::new();
            if !layouts.unify_all(&of.args, &b.params, args, &mut bound) {
                match of.args.iter().zip(args).all(|(h, t)| layouts.may_be(h, t)) {
                    true => return None,
                    false => continue,
                }
            }
            let asks = |g: &Generic| g.bounds.iter().any(|b| b.path != "?Sized");
            let sure = !b.params.iter().any(|g| bound.contains_key(&g.name) && asks(g));
            let mut own = Vec::new();
            for g in b.params.iter().filter(|g| !bound.contains_key(&g.name)) {
                let mut name = g.name.clone();
                while names.contains(&name)
                    || layouts.is_ambiguous(&name)
                    || self.is_constant_too(&name)
                {
                    name = format!("{param}_{name}");
                }
                names.push(name.clone());
                own.push((g, name));
            }
            for (g, name) in &own {
                bound.insert(g.name.clone(), Ty::Other(name.clone()));
            }
            // What the `impl` asks of these, by their new names.
            let mut asked = self.asked_in(b.scope, &b.params);
            asked.retain(|p| {
                (!p.bounds.is_empty() || p.unnamed) && own.iter().any(|(g, _)| g.name == p.name)
            });
            for p in &mut asked {
                let new = |n: &str| bound.get(n).cloned();
                p.name = own.iter().find(|(g, _)| g.name == p.name).map(|o| o.1.clone())?;
                p.bounds.iter_mut().flat_map(|b| &mut b.args).for_each(|a| *a = a.substitute(&new));
            }
            let own = own.into_iter().map(|(g, name)| Generic { name, ..g.clone() }).collect();
            let ty = b.ty.substitute(&|n| bound.get(n).cloned());
            if ty.label().contains('?') {
                return None;
            }
            out.push(Candidate { ty, own, sure, asked, vague: !b.wheres.is_empty() });
        }
        Some(out)
    }

    /// Whether a type has a trait that is asked of the parameter it stands for.
    fn has(&self, layouts: &Layouts<'_>, ty: &Ty, b: &Bound, param: &str) -> Has {
        let krate = &self.specs.krate;
        let me = |n: &str| (n == param).then(|| ty.clone());
        let args: Vec<Ty> = b.args.iter().map(|a| a.substitute(&me)).collect();
        if layouts.surely_has(ty, &Bound { id: b.id.clone(), args: args.clone() }) {
            return Has::Yes;
        }
        let path = match &b.id {
            TraitId::Local(t) => krate.traits[*t].path.clone(),
            TraitId::External(p) => p.clone(),
            TraitId::Unknown => return Has::Unsure,
        };
        let path = through(ty, path, args);
        match (layouts.certain_blocks(&path), &b.id) {
            (Ok(blocks), TraitId::Local(t))
                if blocks.is_empty() && self.is_closed(*t) && !layouts.is_promised(&path) =>
            {
                Has::No
            }
            _ => Has::Unsure,
        }
    }

    /// Whether a type gets a method from its trait, and has none of its own.
    fn runs_the_provided(
        &self,
        layouts: &Layouts<'_>,
        t: usize,
        f: &SourceFn,
        c: &mut Candidate,
    ) -> bool {
        let def = &self.specs.krate.traits[t];
        let args = def.params.iter().map(|p| Ty::Other(p.name.clone())).collect();
        let blocks = layouts.blocks(&through(&c.ty, def.path.clone(), args));
        let own = |i: usize| self.specs.krate.fn_in(Owner::Impl(i), &f.name).is_some();
        match blocks.as_slice() {
            [(i, _)] if own(*i) => return false,
            [(_, _)] => {}
            _ => c.sure = false,
        }
        true
    }
}

impl Choice {
    fn with(&self, param: &str, c: &Candidate) -> Choice {
        let mut out = self.clone();
        out.bindings.insert(param.to_string(), c.ty.clone());
        out.own.extend(c.own.iter().cloned());
        out.asked.extend(c.asked.iter().cloned());
        out.with.extend(c.asked.iter().cloned());
        out.sure &= c.sure;
        out.vague |= c.vague;
        out
    }

    /// The same with a type in the place of one of `own`.
    fn filled(&self, param: &str, c: &Candidate) -> Choice {
        let mut out = self.clone();
        let new = |n: &str| (n == param).then(|| c.ty.clone());
        out.bindings.values_mut().for_each(|t| *t = t.substitute(&new));
        out.own.retain(|g| g.name != param);
        for b in out.asked.iter_mut().chain(&mut out.with).flat_map(|p| &mut p.bounds) {
            b.args.iter_mut().for_each(|a| *a = a.substitute(&new));
        }
        out.own.extend(c.own.iter().cloned());
        out.asked.extend(c.asked.iter().cloned());
        out.with.extend(c.asked.iter().cloned());
        out.sure &= c.sure;
        out.vague |= c.vague;
        out
    }
}

/// What is called through a trait of a type.
pub(crate) fn through(ty: &Ty, trait_path: String, trait_args: Vec<Ty>) -> CalleeName {
    CalleeName {
        self_ty: Some(ty.clone()),
        impl_in: None,
        trait_path: Some(trait_path),
        trait_args,
        method: String::new(),
        generics: Vec::new(),
        qualifier: String::new(),
    }
}

/// What an `impl` of a trait of the library has to have, where that says whether there is one for a
/// type of the crate: a method, or nothing. One that has nothing is not in the dump.
pub(super) fn needed_by(path: &str) -> Option<&'static str> {
    const NEEDED: [(&str, &str); 21] = [
        ("BufRead", "fill_buf"),
        ("Clone", "clone"),
        ("Copy", ""),
        ("Debug", "fmt"),
        ("Default", "default"),
        ("Deref", "deref"),
        ("Display", "fmt"),
        ("DoubleEndedIterator", "next_back"),
        ("Eq", ""),
        ("Error", ""),
        ("ExactSizeIterator", ""),
        ("Extend", "extend"),
        ("Hash", "hash"),
        ("Hasher", "finish"),
        ("Iterator", "next"),
        ("Ord", "cmp"),
        ("PartialEq", "eq"),
        ("PartialOrd", "partial_cmp"),
        ("Read", "read"),
        ("Seek", "seek"),
        ("Write", "write"),
    ];
    let of = tail(type_head(path));
    NEEDED.iter().find(|(t, _)| *t == of).map(|(_, needed)| *needed)
}

/// Whether a trait is one of the library's that have neither a constant nor a function that is
/// called without a value of the type.
fn is_plain(path: &str) -> bool {
    let std = path.split("::").next().is_some_and(|p| matches!(p, "std" | "core"));
    std && !matches!(
        tail(path),
        "Default"
            | "From"
            | "TryFrom"
            | "FromIterator"
            | "FromStr"
            | "Step"
            | "Sum"
            | "Product"
            | "Pointee"
            | "Error"
    )
}

/// Whether an `impl` is of its trait for every type that has some other one.
pub(crate) fn is_blanket(b: &ImplDef) -> bool {
    matches!(&b.ty, Ty::Other(n) if b.params.iter().any(|p| p.name == *n))
}

/// Whether a number, a `bool` or a `char` has a trait of the standard library that all of them
/// have.
pub(super) fn is_basic(ty: &Ty, path: &str) -> bool {
    let std = path.split("::").next().is_some_and(|p| matches!(p, "std" | "core"));
    let whole = Int::of(ty).is_some() || *ty == Ty::Bool;
    std && match tail(path) {
        "Clone" | "Copy" | "Debug" | "Default" | "Display" | "PartialEq" | "PartialOrd"
        | "Send" | "Sized" | "Sync" => whole || matches!(ty, Ty::F32 | Ty::F64),
        "Eq" | "Hash" | "Ord" => whole,
        _ => false,
    }
}
