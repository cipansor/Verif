//! Which body, model or contract a call goes to.
//!
//! A dump names a method by where its `impl` stands (`<impl at f.rs:4:1: 4:7>::m`)
//! and a call to it by type (`Foo::m`, `<Foo as Tr>::m`), so the two are matched
//! through the source: the `impl` at that location says whose method it is. A call
//! that fits two bodies is refused. Picking one would check the caller against code
//! it may not run.

use crate::mir::exec::blocks::Open;
use crate::mir::exec::closed::through;
use crate::mir::exec::layout::Layouts;
use crate::mir::link::nested::is_in_an_impl;
use crate::mir::link::{Bindings, Definition, Linked};
use crate::mir::parse::path::{
    impl_types, split_as, split_impl, split_last, tail, type_args, type_head, without_arguments,
};
use crate::mir::parse::{MirFn, Ty};
use crate::mir::spec::index::ImplOf;
use crate::mir::spec::krate::{ImplDef, Item, Owner, SourceFn, TraitId, TraitRef};
use crate::mir::spec::names::{Res, Space};

/// How far what an `impl` asks of its parameters is followed.
const MAX_ASKED: usize = 4;

/// What a pointer leads to, where a crate may have its own `impl`s for one to its types.
fn pointed_at(ty: &Ty) -> Option<Ty> {
    match ty {
        Ty::Ref { to, .. } => Some((**to).clone()),
        Ty::Other(name) if matches!(tail(type_head(name)), "Box" | "Pin") => {
            type_args(name).into_iter().next()
        }
        _ => None,
    }
}

fn behind_pointers(ty: &Ty) -> Ty {
    let mut ty = ty.clone();
    while let Some(to) = pointed_at(&ty) {
        ty = to;
    }
    ty
}

/// A printed callee, taken apart.
#[derive(Clone, Debug)]
pub(crate) struct CalleeName {
    /// The type the method belongs to: `Foo` in `Foo::m`, `<Foo as Tr>::m` and
    /// `core::num::<impl Foo>::m`. `None` for a free function.
    pub(crate) self_ty: Option<Ty>,
    /// The path before an `<impl …>`, which names the module that holds it.
    pub(crate) impl_in: Option<String>,
    pub(crate) trait_path: Option<String>,
    pub(crate) trait_args: Vec<Ty>,
    /// The last segment, without its generic arguments.
    pub(crate) method: String,
    /// The generic arguments of the last segment.
    pub(crate) generics: Vec<Ty>,
    /// Everything before the last segment, without generic arguments.
    pub(crate) qualifier: String,
}

impl CalleeName {
    pub(crate) fn parse(name: &str) -> CalleeName {
        let (qualifier, last) = split_last(name);
        let mut out = CalleeName {
            self_ty: None,
            impl_in: None,
            trait_path: None,
            trait_args: Vec::new(),
            method: type_head(last).to_string(),
            generics: type_args(last),
            qualifier: qualifier.to_string(),
        };
        if let Some(inner) = qualifier.strip_prefix('<').and_then(|q| q.strip_suffix('>')) {
            let (ty, tr) = split_as(inner);
            out.self_ty = Some(Ty::parse(ty));
            if let Some(tr) = tr {
                out.trait_path = Some(type_head(tr).to_string());
                out.trait_args = type_args(tr);
            }
            return out;
        }
        if let Some((module, ty)) = split_impl(qualifier) {
            out.self_ty = Some(Ty::parse(ty));
            out.impl_in = Some(module.to_string());
            return out;
        }
        if !qualifier.is_empty() {
            // `Vec::<u8>::new`: the turbofish is the type's argument list.
            out.self_ty = Some(Ty::parse(&qualifier.replace("::<", "<")));
            out.qualifier = type_head(qualifier).to_string();
        }
        out
    }

    /// The path of a method or a constant of a trait, as the MIR has it.
    fn through_a_trait(&self) -> Option<String> {
        let args: Vec<String> = self.trait_args.iter().map(Ty::label).collect();
        let args = if args.is_empty() { String::new() } else { format!("<{}>", args.join(", ")) };
        let (ty, of) = (self.self_ty.as_ref()?.label(), self.trait_path.as_ref()?);
        Some(format!("<{ty} as {of}{args}>::{}", self.method))
    }

    /// True when the call goes through a trait of the standard library named `name`.
    pub(crate) fn is_std_trait(&self, env: &Linked<'_>, name: &str) -> bool {
        let Some(path) = &self.trait_path else { return false };
        if tail(path) != name {
            return false;
        }
        let krate = &env.specs.krate;
        match path.split_once("::") {
            // A crate may have a module called `core`.
            Some((first, _)) => {
                let mut own = krate.traits_ending(path).iter();
                matches!(first, "std" | "core" | "alloc")
                    && own.all(|&t| krate.traits[t].path != *path)
            }
            // A bare name is the crate's own trait when it declares one.
            None => krate.traits_ending(name).is_empty() && !krate.is_of_another(name),
        }
    }
}

/// Where a call goes, when it goes to this crate's own code.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Resolved {
    Body(usize, Bindings),
    /// To this crate's code, and not certainly to which: why.
    Unsure(&'static str),
    /// No body of this crate fits the name.
    Elsewhere,
}

/// A body a call may run, with what its parameters are bound to, or why that is not known.
type Hit = (usize, Result<Bindings, &'static str>);

const NOT_TOLD_APART: &str = "has parameters whose arguments could not be told apart";
const AMBIGUOUS: &str = "has a type parameter with the name of a type, and the MIR does not say \
                         which of the two is meant";

pub(super) const ONE_OF_SEVERAL: &str = "may be of another `impl`: one that asks for something that is not \
                              known to hold, one for another name of the type, or one that a macro \
                              made";

impl Resolved {
    fn only(hits: Vec<Hit>) -> Option<Resolved> {
        let mut hits = hits.into_iter();
        Some(match (hits.next()?, hits.next()) {
            ((i, Ok(bound)), None) => Resolved::Body(i, bound),
            ((_, Err(why)), None) => Resolved::Unsure(why),
            _ => Resolved::Unsure("names more than one function of this crate"),
        })
    }
}

impl<'a> Linked<'a> {
    /// The body of a closure, whose parameters are those of the function it is written in.
    pub(crate) fn closure_body(&self, ty: &str) -> Result<&MirFn, String> {
        let (written, bound) = self.closure(ty);
        match self.by_first(written) {
            [body] => Ok(self.instance(*body, bound)),
            [] => Err(format!("the body of `{written}` is not in the dump")),
            _ => Err(format!("which of the closures at one place `{written}` is, is not known")),
        }
    }

    /// The body a call runs.
    pub(crate) fn resolve(&self, layouts: &Layouts<'_>, name: &str) -> Resolved {
        // A free function prints one name at its definition and at its uses. Two
        // functions declared in two blocks of one body can print the same one.
        let free = |name: &str, args: &[Ty]| -> Option<Resolved> {
            let hits = self.printed(name).iter().map(|&i| (i, self.generics(layouts, i, args)));
            Resolved::only(hits.collect())
        };
        if let Some(found) = free(name, &[]) {
            return found;
        }
        let call = CalleeName::parse(name);
        // A function in a method is printed there by its whole path.
        if is_in_an_impl(name) {
            if let Some(body) = self.body_at(&without_arguments(name)) {
                let bound = self.generics(layouts, body, &call.generics);
                return bound.map_or_else(Resolved::Unsure, |b| Resolved::Body(body, b));
            }
        }
        let elsewhere = || match self.is_of_another(&call) {
            true => Resolved::Unsure("is of another crate, whatever the standard library has"),
            false => Resolved::Elsewhere,
        };
        if call.self_ty.is_none() {
            // `f::<u8>` calls the generic body printed as `f`.
            return free(type_head(name), &call.generics).unwrap_or_else(elsewhere);
        }
        if let Some(found) = self.own_method(layouts, &call) {
            return found;
        }
        // `m::f::<u8>`: a free function in a module parses like a method of `m`.
        let bare = format!("{}::{}", call.qualifier, call.method);
        free(&bare, &call.generics)
            .or_else(|| self.default_body(layouts, &call))
            .unwrap_or_else(elsewhere)
    }

    /// Whether a call names a function, a type or a trait that has the name of one of the
    /// library, and is not that.
    fn is_of_another(&self, call: &CalleeName) -> bool {
        let krate = &self.specs.krate;
        let of = match (&call.trait_path, &call.self_ty) {
            (Some(of), _) => type_head(of),
            (None, Some(_)) => &call.qualifier,
            (None, None) => &call.method,
        };
        krate.is_of_another(of)
    }

    /// What a body's own parameters are bound to by a call's arguments for them.
    fn generics(
        &self,
        layouts: &Layouts<'_>,
        body: usize,
        args: &[Ty],
    ) -> Result<Bindings, &'static str> {
        let Some(f) = self.source(body) else {
            // Without the source there are no names to bind the arguments to.
            return match (args, self.hashed_by(body)) {
                ([], None) => Ok(Bindings::new()),
                ([by], Some(name)) => Ok(Bindings::from([(name.to_string(), by.clone())])),
                _ => Err(NOT_TOLD_APART),
            };
        };
        if self.params(body).iter().any(|p| layouts.is_ambiguous(p)) {
            return Err(AMBIGUOUS);
        }
        let mut bound: Bindings =
            f.generics.iter().map(|p| p.name.clone()).zip(args.iter().cloned()).collect();
        // An `impl Tr` argument is a parameter with no name, given after the named ones.
        // The body prints its type as written.
        let mir = &self.prog.fns[body];
        let types: Vec<String> =
            mir.arg_locals.iter().filter_map(|l| Some(mir.ty_of(*l)?.label())).collect();
        let unnamed: Vec<&str> = types.iter().flat_map(|t| impl_types(t)).collect();
        if args.len() != f.generics.len() + unnamed.len() {
            return Err(NOT_TOLD_APART);
        }
        for (name, ty) in unnamed.iter().zip(&args[f.generics.len()..]) {
            // Two arguments written alike are two types under one name.
            if bound.insert(name.to_string(), ty.clone()).is_some_and(|other| other != *ty) {
                return Err(NOT_TOLD_APART);
            }
        }
        Ok(bound)
    }

    /// The method an `impl` of this crate defines that the call names.
    pub(super) fn own_method(&self, layouts: &Layouts<'_>, call: &CalleeName) -> Option<Resolved> {
        let blocks = match layouts.certain_blocks(call) {
            Ok(blocks) => blocks,
            Err(Open::NotKnown) => return None,
            Err(Open::OneOfSeveral) => return Some(Resolved::Unsure(ONE_OF_SEVERAL)),
        };
        let mut out = Vec::new();
        for (block, bound) in blocks {
            for i in self.in_block(block, &call.method) {
                let own = self.generics(layouts, i, &call.generics);
                out.push((i, own.map(|own| bound.clone().into_iter().chain(own).collect())));
            }
        }
        Resolved::only(out)
    }

    /// The body a trait provides, when the type implements the trait and leaves the
    /// method out.
    ///
    /// Both halves matter. A type parameter's `<T as Tr>::m` runs whichever body the
    /// caller's type has, and the default is only one of them, so without an `impl`
    /// for that very type the call stays unresolved.
    fn default_body(&self, layouts: &Layouts<'_>, call: &CalleeName) -> Option<Resolved> {
        let t = self.implemented(layouts, call)?;
        let krate = &self.specs.krate;
        let mut hits = Vec::new();
        let provided = krate.fns_in(Owner::Trait(t)).iter();
        for &s in provided.filter(|s| krate.fns[**s].name == call.method) {
            if let Some(i) = self.body(s) {
                let own = self.generics(layouts, i, &call.generics);
                hits.push((
                    i,
                    own.map(|own| own.into_iter().chain(self.of_trait(t, call)).collect()),
                ));
            }
        }
        Resolved::only(hits)
    }

    /// The body a trait gives the method a path names, whatever the type is.
    pub(crate) fn provided(&self, layouts: &Layouts<'_>, name: &str) -> Option<usize> {
        let call = CalleeName::parse(name);
        let want = call.trait_path.as_ref()?;
        let fns = &self.specs.krate.fns;
        let of = self.specs.krate.fns_in(Owner::Trait(layouts.local_trait(want)?));
        let mut hits = of.iter().copied().filter(|&s| fns[s].name == call.method);
        let first = hits.next()?;
        hits.next().is_none().then(|| self.body(first))?
    }

    /// The trait of this crate a call goes through, if the call's type implements it.
    fn implemented(&self, layouts: &Layouts<'_>, call: &CalleeName) -> Option<usize> {
        call.trait_path.as_ref()?;
        match layouts.blocks(call).as_slice() {
            [(i, _)] => match self.specs.krate.impls[*i].of.as_ref()?.id {
                TraitId::Local(t) => Some(t),
                _ => None,
            },
            _ => None,
        }
    }

    /// What `Self` and a trait's own parameters are in one of its bodies.
    fn of_trait(&self, t: usize, call: &CalleeName) -> Bindings {
        let params = self.specs.krate.traits[t].params.iter().map(|p| p.name.clone());
        let mut bound: Bindings = params.zip(call.trait_args.iter().cloned()).collect();
        bound.extend(call.self_ty.clone().map(|ty| ("Self".to_string(), ty)));
        bound
    }

    /// The function a call names whose body is not in the dump, when it has a contract to
    /// answer the call from: an `extern` one, or a trait's method on a type that is not
    /// known.
    pub(crate) fn declared(&self, layouts: &Layouts<'_>, name: &str) -> Option<&'a SourceFn> {
        let krate = &self.specs.krate;
        let call = CalleeName::parse(name);
        let path = match call.self_ty {
            Some(_) => format!("{}::{}", call.qualifier, call.method),
            None => call.method.clone(),
        };
        let only = |of: &[usize], ok: &dyn Fn(&SourceFn) -> bool| {
            let of = of.iter().map(|&i| &krate.fns[i]);
            let mut hits = of.filter(|f| !f.has_body && f.sure() && ok(f));
            let first = hits.next()?;
            hits.next().is_none().then_some(first)
        };
        if let Some(want) = &call.trait_path {
            let of = krate.fns_in(Owner::Trait(layouts.local_trait(want)?));
            return only(of, &|f| f.name == call.method);
        }
        let named = krate.fns_named(tail(&call.method));
        only(named, &|f| f.owner == Owner::Free && f.path == path)
            .or_else(|| only(named, &|f| f.owner == Owner::Free && krate.prints(&f.path, &path)))
    }

    /// The destructor the crate writes for a type: `Ok(None)` when it writes none.
    ///
    /// The dump has the body of each one there is, and the source says of which trait it is.
    pub(crate) fn destructor(
        &self,
        layouts: &Layouts<'_>,
        ty: &Ty,
    ) -> Result<Option<(usize, Bindings)>, String> {
        let krate = &self.specs.krate;
        let unsure = || Err("its destructor could not be told from another's".to_string());
        let ty = layouts.normal(ty);
        let Ty::Other(name) = &ty else { return Ok(None) };
        let of = match krate.type_named(type_head(name)) {
            Ok(Some((path, _))) => self.drops(path),
            // Only the crate of a type can say what is run when a value of it is dropped.
            Ok(None) => return Ok(None),
            Err(()) => return unsure(),
        };
        let mut found = None;
        for body in of {
            let Some(block) = self.block(body) else { return unsure() };
            let b = &krate.impls[block];
            match &b.of {
                Some(of) if of.is_drop() => {}
                // Another method of that name.
                None | Some(TraitRef { id: TraitId::Local(_), .. }) => continue,
                _ => return unsure(),
            }
            let Some(bound) = layouts.bound_by(b, &ty) else { return unsure() };
            if found.replace((body, bound)).is_some() {
                return unsure();
            }
        }
        Ok(found)
    }

    /// The definition a printed constant refers to: `Err` when it could be one of several.
    pub(crate) fn constant(
        &self,
        layouts: &Layouts<'_>,
        name: &str,
    ) -> Result<Option<Definition<'a>>, ()> {
        let krate = &self.specs.krate;
        let path = name.replace("r#", "");
        let only = |ok: &dyn Fn(&str) -> bool| {
            let named = krate.consts_ending(&path).iter().copied();
            let mut hits = named.filter(|&i| ok(&krate.consts[i].path));
            match (hits.next(), hits.next()) {
                (first, None) => Ok(first),
                _ => Err(()),
            }
        };
        let hit = match only(&|p| p == path)? {
            Some(i) => Some(i),
            None => only(&|p| krate.prints(p, &path))?,
        };
        if let Some(i) = hit {
            // Known to the source, so what the dump defines under a like name is another.
            return self.definition(layouts, i, Bindings::new()).map(Some);
        }
        if let Some(item) = self.loose_const(name) {
            return Ok(Some(Definition { item, bindings: Bindings::new(), consts: Vec::new() }));
        }
        let call = CalleeName::parse(name);
        if call.self_ty.is_none() {
            return Ok(None);
        }
        self.associated(layouts, &call)
    }

    /// The dump's definition of a constant of the source. `Err` when it has none.
    fn definition(
        &self,
        layouts: &Layouts<'_>,
        id: usize,
        bindings: Bindings,
    ) -> Result<Definition<'a>, ()> {
        let krate = &self.specs.krate;
        if krate.params(krate.consts[id].scope).any(|p| layouts.is_ambiguous(p)) {
            return Err(());
        }
        let item = self.const_item(id).ok_or(())?;
        Ok(Definition { item, bindings, consts: krate.const_params(krate.consts[id].scope) })
    }

    /// An associated constant: `S::K`, or `<S as Tr>::K` from the `impl` or the trait.
    pub(crate) fn associated(
        &self,
        layouts: &Layouts<'_>,
        call: &CalleeName,
    ) -> Result<Option<Definition<'a>>, ()> {
        let krate = &self.specs.krate;
        let named = |owner: Owner| krate.const_in(owner, &call.method);
        let mut hits = Vec::new();
        let blocks = match layouts.certain_blocks(call) {
            Ok(blocks) => blocks,
            Err(Open::NotKnown) => Vec::new(),
            Err(Open::OneOfSeveral) => return Err(()),
        };
        for (block, bound) in blocks {
            if let Some(i) = named(Owner::Impl(block)) {
                hits.push((i, bound));
            }
        }
        if hits.is_empty() {
            if let Some(t) = self.implemented(layouts, call) {
                hits.extend(named(Owner::Trait(t)).map(|i| (i, self.of_trait(t, call))));
            }
        }
        match (hits.len(), hits.pop()) {
            (0, _) => Ok(None),
            (1, Some((i, bound))) => self.definition(layouts, i, bound).map(Some),
            _ => Err(()),
        }
    }

    /// The function a contract written in `scope` means by a path, as a call prints it. `of` is
    /// as for a constant.
    pub(crate) fn contract_fn(
        &self,
        layouts: &Layouts<'_>,
        scope: usize,
        path: &str,
        of: Option<(&SourceFn, &Bindings)>,
    ) -> Option<String> {
        let krate = &self.specs.krate;
        if let Res::Item(Item::Fn(i)) = krate.resolve(scope, path, Space::Values) {
            return Some(self.prog.fns[self.body(i)?].name.clone());
        }
        let (ty, method) = path.rsplit_once("::")?;
        let own = of.map_or(&[][..], |(f, _)| &f.generics);
        let ty = krate.ty(&Ty::parse(ty), scope, own);
        if let Some(call) = self.of_a_parameter(&ty, method, of) {
            return call?.through_a_trait();
        }
        let known = !matches!(&ty, Ty::Other(n) if n.starts_with('?'));
        let known = known && !self.is_passed_over(layouts, &ty, method, scope);
        known.then(|| format!("{}::{method}", ty.label()))
    }

    /// Whether an `impl` gives its type a method of this name by a trait.
    fn gives(&self, i: usize, method: &str) -> bool {
        let krate = &self.specs.krate;
        let has = |owner| krate.fn_in(owner, method).is_some();
        krate.impls[i].of.as_ref().is_some_and(|of| match of.id {
            TraitId::Local(t) => has(Owner::Trait(t)),
            _ => has(Owner::Impl(i)),
        })
    }

    /// Whether a type can have a method of this name by an `impl` of a trait.
    pub(crate) fn may_have(&self, layouts: &Layouts<'_>, ty: &Ty, method: &str) -> bool {
        let krate = &self.specs.krate;
        let mut all = krate.impls_for(ImplOf::Whatever, &layouts.normal(ty)).into_iter();
        all.any(|i| {
            self.gives(i, method) && self.may_be_for(layouts, &krate.impls[i], ty, MAX_ASKED)
        }) || self.is_unread(method)
    }

    /// Such an `impl` for a pointer, or for anything.
    pub(crate) fn any_pointer_with(&self, method: &str) -> Option<String> {
        let krate = &self.specs.krate;
        let word = || Box::new(Ty::Usize);
        let pointers = ["Box", "Rc", "Arc"].map(|p| Ty::Other(format!("{p}<usize>")));
        let lent = [Ty::Ref { to: word(), mutable: false }];
        let mut all =
            lent.iter().chain(&pointers).flat_map(|p| krate.impls_for(ImplOf::Whatever, p));
        let known = all.find(|&i| self.gives(i, method)).map(|i| krate.impls[i].ty.label());
        known.or_else(|| self.is_unread(method).then(|| "&_".to_string()))
    }

    /// Whether what a trait of the library does for a type of the crate can be code that
    /// somebody wrote. If not, `#[derive]` made it of the same for each part of the type, or
    /// there is none.
    pub(crate) fn does_itself(&self, layouts: &Layouts<'_>, ty: &Ty, of: (&str, &str)) -> bool {
        let (name, method) = of;
        let krate = &self.specs.krate;
        let known = krate.impls_for(ImplOf::Another(name), ty).into_iter();
        // One that gives back the value as it is does what `#[derive]` would do.
        let known = known.filter(|&i| of != ("Clone", "clone") || !self.only_copies(i));
        let known = known.map(|i| &krate.impls[i]);
        let is_it = |b: &ImplDef| match (&b.ty, ty) {
            (Ty::Other(a), Ty::Other(b)) => layouts.same_head(type_head(a), type_head(b)),
            _ => false,
        };
        if self.does_it_otherwise(layouts, ty, name) {
            return true;
        }
        if known.clone().any(|b| b.derived && is_it(b)) {
            return false;
        }
        let may_be_one = |b: &&ImplDef| {
            let of = b.of.as_ref().filter(|_| !b.derived);
            of.is_some_and(|of| tail(&of.path) == name || krate.renames(name))
        };
        let unknown = krate.impls_of_unknown().iter().map(|&i| &krate.impls[i]).filter(may_be_one);
        // Another crate can have a `pub use` of the library's trait, and give it any name.
        let others = krate.impls_of_others().iter();
        let others = others.filter(|&&i| krate.fn_in(Owner::Impl(i), method).is_some());
        let others = others.map(|&i| &krate.impls[i]).filter(|b| !b.derived);
        let mut all = known.filter(|b| !b.derived).chain(unknown).chain(others);
        // The type is given without its arguments.
        all.any(|b| layouts.may_be(&behind_pointers(&b.ty), ty)) || self.is_unread(method)
    }

    /// Whether a trait of the library does something for a pointer to a type of the crate, or for
    /// the type with other arguments, that somebody wrote. There can be an `impl` for a `Box<T>`
    /// where `T` has none, and one that compares a `Box<T>` with a `T` where it has. Who goes over
    /// the parts of a value sees the same type in all of them.
    pub(crate) fn does_it_otherwise(&self, layouts: &Layouts<'_>, ty: &Ty, name: &str) -> bool {
        let krate = &self.specs.krate;
        let to_a_number = ["Box<usize>", "Pin<usize>"].map(|p| Ty::Other(p.into()));
        let lent = Ty::Ref { to: Box::new(Ty::Usize), mutable: false };
        let mut all = [ty, &lent].into_iter().chain(&to_a_number).flat_map(|of| {
            let all = krate.impls_for(ImplOf::Another(name), of).into_iter();
            all.map(|i| &krate.impls[i]).filter(|b| !b.derived)
        });
        let can_be = |of: &Ty| layouts.may_be(&behind_pointers(of), ty);
        all.any(|b| {
            let with = b.of.as_ref().and_then(|of| of.args.first());
            let with = with.filter(|with| with.label() != "Self").unwrap_or(&b.ty);
            let is_of_itself = pointed_at(&b.ty).is_none() && with.label() == b.ty.label();
            !is_of_itself && can_be(&b.ty) && can_be(with)
        })
    }

    /// Whether an `impl` of `Clone` has nothing but `fn clone(&self) -> Self { *self }`.
    fn only_copies(&self, block: usize) -> bool {
        let krate = &self.specs.krate;
        let [only] = krate.fns_in(Owner::Impl(block)) else { return false };
        let source = &krate.fns[*only];
        let body = self.body(*only).map(|body| self.at(body));
        source.name == "clone"
            && source.contract.is_none()
            && body.is_some_and(MirFn::only_copies_what_it_is_given)
    }

    /// Whether the crate says that a type of it is `Copy`.
    pub(crate) fn copies_itself(&self, name: &str) -> bool {
        let krate = &self.specs.krate;
        let known = krate.impls_for(ImplOf::Another("Copy"), &Ty::Other(name.to_string()));
        !known.is_empty()
    }

    /// Whether an `impl` can be for a type, by what it asks of its parameters.
    fn may_be_for(&self, layouts: &Layouts<'_>, b: &ImplDef, ty: &Ty, more: usize) -> bool {
        let Some(bound) = layouts.bound_by(b, ty) else { return layouts.may_be_of(b, ty) };
        let krate = &self.specs.krate;
        // One of a trait that is not known can be of any.
        let has = |t: usize, ty: &Ty| {
            let known = krate.impls_for(ImplOf::Trait(t), &layouts.normal(ty)).into_iter();
            let mut all = known.chain(krate.impls_of_unknown().iter().copied());
            all.any(|i| self.may_be_for(layouts, &krate.impls[i], ty, more - 1))
        };
        more == 0
            || self.asked_in(b.scope, &b.params).iter().all(|p| match bound.get(&p.name) {
                Some(ty) if !layouts.is_open(ty) => p.bounds.iter().all(|asked| match asked.id {
                    TraitId::Local(t) => has(t, ty),
                    _ => true,
                }),
                _ => true,
            })
    }

    /// The method that a type has by a trait of the crate, for these arguments of the trait or
    /// else the only ones that there are for the type.
    pub(crate) fn trait_method(
        &self,
        layouts: &Layouts<'_>,
        ty: &Ty,
        t: usize,
        args: Option<&[Ty]>,
        method: &str,
    ) -> Resolved {
        let def = &self.specs.krate.traits[t];
        let args = args.map(<[Ty]>::to_vec).or_else(|| match def.params.is_empty() {
            true => Some(Vec::new()),
            // Which of several `impl`s a parameter picks is not for a contract to say.
            false => layouts.only_impl(t, ty),
        });
        let (false, Some(args)) = (def.path.is_empty(), args) else { return Resolved::Elsewhere };
        let call = CalleeName { method: method.into(), ..through(ty, def.path.clone(), args) };
        let own = self.own_method(layouts, &call);
        own.or_else(|| self.default_body(layouts, &call)).unwrap_or(Resolved::Elsewhere)
    }

    /// The path of the item of another crate that a contract written in `scope` means by a
    /// name.
    pub(crate) fn imported(&self, scope: usize, name: &str) -> Option<String> {
        match self.specs.krate.resolve(scope, name, Space::Values) {
            Res::External(path) => Some(path),
            _ => None,
        }
    }

    /// The constant a contract written in `scope` means by a path. Where it is that of a
    /// function which is run for one choice of its types, `of` is the function and the choice.
    pub(crate) fn contract_const(
        &self,
        layouts: &Layouts<'_>,
        scope: usize,
        path: &str,
        of: Option<(&SourceFn, &Bindings)>,
    ) -> Result<Option<Definition<'a>>, ()> {
        let krate = &self.specs.krate;
        match krate.resolve(scope, path, Space::Values) {
            Res::Item(Item::Const(i)) => {
                return self.definition(layouts, i, Bindings::new()).map(Some);
            }
            Res::Item(_) => return Ok(None),
            _ if krate.is_in_a_module(scope, path) => return Err(()),
            _ => {}
        }
        let Some((ty, item)) = path.rsplit_once("::") else { return Ok(None) };
        let own = of.map_or(&[][..], |(f, _)| &f.generics);
        let ty = krate.ty(&Ty::parse(ty), scope, own);
        if matches!(&ty, Ty::Other(n) if n.starts_with('?')) {
            return Ok(None);
        }
        let mut call = CalleeName::parse(item);
        match self.of_a_parameter(&ty, item, of) {
            Some(Some(of_the_trait)) => call = of_the_trait,
            Some(None) => return Ok(None),
            None if self.is_passed_over(layouts, &ty, item, scope) => return Err(()),
            None => call.self_ty = Some(ty),
        }
        self.associated(layouts, &call)
    }

    /// The type of a constant that a trait of the crate asks for, and the constant's name with
    /// the path that the trait has here. `None` where it is not certain which one it is.
    pub(crate) fn asked_constant(
        &self,
        layouts: &Layouts<'_>,
        call: &CalleeName,
    ) -> Option<(String, Ty)> {
        let krate = &self.specs.krate;
        let t = layouts.local_trait(call.trait_path.as_ref()?)?;
        let all = krate.consts_in(Owner::Trait(t)).iter().map(|&i| &krate.consts[i]);
        let mut alike = all.filter(|c| tail(&c.path) == call.method);
        let (Some(only), None) = (alike.next(), alike.next()) else { return None };
        let given = self.of_trait(t, call);
        let ty = only.ty.substitute(&|n| given.get(n).cloned());
        let of = CalleeName { trait_path: Some(krate.traits[t].path.clone()), ..call.clone() };
        Some((of.through_a_trait()?, ty))
    }

    /// The parameter of a function that `T::NAME` in its contract is of, and the name that the
    /// MIR has for this constant.
    pub(crate) fn asked_by_name(
        &self,
        scope: usize,
        path: &str,
        f: &SourceFn,
    ) -> Option<(Ty, String)> {
        let (ty, item) = path.rsplit_once("::")?;
        let me = self.specs.krate.ty(&Ty::parse(ty), scope, &f.generics);
        let Ty::Other(param) = &me else { return None };
        let (of, args) = self.trait_with(f, param, item)?;
        let call = CalleeName { method: item.to_string(), ..through(&me, of, args) };
        Some((me, call.through_a_trait()?))
    }

    /// What `T::name` is where `T` is a type parameter: that of a trait which is asked of it,
    /// though the type that stands there can have its own. `None` where it is no parameter.
    fn of_a_parameter(
        &self,
        ty: &Ty,
        name: &str,
        of: Option<(&SourceFn, &Bindings)>,
    ) -> Option<Option<CalleeName>> {
        let (Ty::Other(param), (f, bindings)) = (ty, of?) else { return None };
        let chosen = bindings.get(param)?;
        let given = |t: &Ty| t.substitute(&|n| bindings.get(n).cloned());
        Some(self.trait_with(f, param, name).map(|(path, args)| CalleeName {
            method: name.to_string(),
            ..through(chosen, path, args.iter().map(given).collect())
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_callee_name_comes_apart() {
        let c = CalleeName::parse("<u16 as std::convert::From<u8>>::from");
        assert_eq!(c.self_ty, Some(Ty::U16));
        assert_eq!(c.trait_path.as_deref(), Some("std::convert::From"));
        assert_eq!(c.trait_args, [Ty::U8]);
        assert_eq!(c.method, "from");

        let c = CalleeName::parse("core::num::<impl u8>::wrapping_add");
        assert_eq!((c.self_ty, c.impl_in.as_deref()), (Some(Ty::U8), Some("core::num")));
        assert_eq!((c.method.as_str(), c.trait_path), ("wrapping_add", None));

        let c = CalleeName::parse("Vec::<u8>::push");
        assert_eq!(c.self_ty, Some(Ty::Other("Vec<u8>".into())));
        assert_eq!((c.method.as_str(), c.qualifier.as_str()), ("push", "Vec"));

        let c = CalleeName::parse("<Wrap<Option<u8>> as Get<(u8, u8)>>::get::<u16>");
        assert_eq!(c.self_ty, Some(Ty::Other("Wrap<Option<u8>>".into())));
        assert_eq!(c.trait_args, [Ty::Tuple(vec![Ty::U8, Ty::U8])]);
        assert_eq!((c.method.as_str(), c.generics), ("get", vec![Ty::U16]));

        let c = CalleeName::parse("std::mem::drop::<Vec<u8>>");
        assert_eq!((c.qualifier.as_str(), c.method.as_str()), ("std::mem", "drop"));
        assert_eq!(c.generics, vec![Ty::Other("Vec<u8>".into())]);

        assert!(CalleeName::parse("free_function").self_ty.is_none());
    }
}
