//! Which body, model or contract a call goes to.
//!
//! A dump names a method by where its `impl` stands (`<impl at f.rs:4:1: 4:7>::m`)
//! and a call to it by type (`Foo::m`, `<Foo as Tr>::m`), so the two are matched
//! through the source: the `impl` at that location says whose method it is. A call
//! that fits two bodies is refused. Picking one would check the caller against code
//! it may not run.

use crate::mir::exec::layout::{Layouts, std_path, type_args, type_head};
use crate::mir::parse::{MirFn, MirProgram, Ty, split_top_level};
use crate::mir::spec::{FnContract, Specs, is_path_suffix};

/// A printed callee, taken apart.
#[derive(Clone, Debug)]
pub(crate) struct CalleeName {
    /// The type the method belongs to: `Foo` in `Foo::m`, `<Foo as Tr>::m` and
    /// `core::num::<impl Foo>::m`. `None` for a free function.
    pub(crate) self_ty: Option<Ty>,
    /// The path before an `<impl …>`, which names the module that holds it.
    pub(crate) impl_in: Option<String>,
    pub(crate) trait_path: Option<String>,
    /// The trait's own arguments, as printed.
    pub(crate) trait_args: Option<String>,
    /// The last segment, without its generic arguments.
    pub(crate) method: String,
    /// The generic arguments of the last segment.
    pub(crate) generics: Vec<Ty>,
    /// Everything before the last segment, without generic arguments.
    pub(crate) qualifier: String,
}

/// Split a path at the last `::` that is outside every bracket and does not start a
/// turbofish: `a::b::<T>` is `("a", "b::<T>")`.
fn split_last(path: &str) -> (&str, &str) {
    let b = path.as_bytes();
    let mut depth = 0i32;
    let mut at = None;
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b'<' | b'(' | b'[' | b'{' => depth += 1,
            b'>' if i > 0 && b[i - 1] == b'-' => {}
            b'>' | b')' | b']' | b'}' => depth -= 1,
            b':' if depth == 0 && path[i..].starts_with("::") => {
                if !path[i..].starts_with("::<") || path[i..].starts_with("::<impl ") {
                    at = Some(i);
                }
                i += 1;
            }
            _ => {}
        }
        i += 1;
    }
    match at {
        Some(i) => (&path[..i], &path[i + 2..]),
        None => ("", path),
    }
}

impl CalleeName {
    pub(crate) fn parse(name: &str) -> CalleeName {
        let (qualifier, last) = split_last(name);
        let mut out = CalleeName {
            self_ty: None,
            impl_in: None,
            trait_path: None,
            trait_args: None,
            method: type_head(last).to_string(),
            generics: type_args(last),
            qualifier: qualifier.to_string(),
        };
        if let Some(inner) = qualifier.strip_prefix('<').and_then(|q| q.strip_suffix('>')) {
            let (ty, tr) = split_as(inner);
            out.self_ty = Some(Ty::parse(ty));
            if let Some(tr) = tr {
                out.trait_path = Some(type_head(tr).to_string());
                out.trait_args =
                    crate::mir::spec::angle_inner(tr).filter(|a| !a.is_empty()).map(str::to_string);
            }
            return out;
        }
        let (module, imp) = split_last(qualifier);
        if let Some(ty) = imp.strip_prefix("<impl ").and_then(|t| t.strip_suffix('>')) {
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

    /// True when the call goes through a trait of the standard library named `name`.
    pub(crate) fn is_std_trait(&self, specs: &Specs, name: &str) -> bool {
        let Some(path) = &self.trait_path else { return false };
        if path.rsplit("::").next() != Some(name) {
            return false;
        }
        match path.split_once("::") {
            Some((krate, _)) => matches!(krate, "std" | "core" | "alloc"),
            // A bare name is the crate's own trait when it declares one.
            None => !specs.declared_traits.iter().any(|t| tail(t) == name),
        }
    }
}

/// Split `T as Trait` at the ` as ` outside every bracket.
fn split_as(s: &str) -> (&str, Option<&str>) {
    let mut depth = 0i32;
    let b = s.as_bytes();
    for i in 0..b.len() {
        match b[i] {
            b'<' | b'(' | b'[' | b'{' => depth += 1,
            b'>' if i > 0 && b[i - 1] == b'-' => {}
            b'>' | b')' | b']' | b'}' => depth -= 1,
            b' ' if depth == 0 && s[i..].starts_with(" as ") => {
                return (&s[..i], Some(&s[i + 4..]));
            }
            _ => {}
        }
    }
    (s, None)
}

/// The last segment of a path.
pub(crate) fn tail(path: &str) -> &str {
    path.rsplit("::").next().unwrap_or(path)
}

/// Where a call goes, when it goes to this crate's own code.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Resolved {
    Body(usize),
    /// Two bodies fit the printed name.
    Ambiguous,
    /// No body of this crate does.
    Elsewhere,
}

/// The crate's functions, and the source facts that name them.
pub struct CalleeEnv<'a> {
    pub(crate) prog: &'a MirProgram,
    pub(crate) specs: &'a Specs,
}

impl<'a> CalleeEnv<'a> {
    pub fn new(prog: &'a MirProgram, specs: &'a Specs) -> Self {
        CalleeEnv { prog, specs }
    }

    /// The contract to answer a call from when nothing in the dump runs it.
    pub(crate) fn contract(&self, name: &str) -> Option<&'a FnContract> {
        self.specs.resolve(name)
    }

    /// The body a call runs.
    pub(crate) fn resolve(&self, layouts: &Layouts<'_>, name: &str) -> Resolved {
        // A free function prints one name at its definition and at its uses. Two
        // functions declared in two blocks of one body can print the same one.
        let mut exact = self.prog.fns.iter().enumerate().filter(|(_, g)| g.name == name);
        match (exact.next(), exact.next()) {
            (Some((i, _)), None) => return Resolved::Body(i),
            (Some(_), Some(_)) => return Resolved::Ambiguous,
            _ => {}
        }
        let call = CalleeName::parse(name);
        if call.self_ty.is_none() {
            // `f::<u8>` calls the generic body printed as `f`.
            let bare = type_head(name);
            let mut hits = self.prog.fns.iter().enumerate().filter(|(_, g)| g.name == bare);
            return match (hits.next(), hits.next()) {
                (Some((i, _)), None) => Resolved::Body(i),
                (Some(_), Some(_)) => Resolved::Ambiguous,
                _ => Resolved::Elsewhere,
            };
        }
        let found = self.methods(layouts, &call);
        match found.as_slice() {
            [i] => return Resolved::Body(*i),
            [] => {}
            // A blanket `impl<T> Tr for T` and one written for this very type cannot
            // both apply, so two hits mean the name does not say enough.
            _ => return Resolved::Ambiguous,
        }
        // `m::f::<u8>`: a free function in a module parses like a method of `m`.
        let bare = format!("{}::{}", call.qualifier, call.method);
        let mut hits = self.prog.fns.iter().enumerate().filter(|(_, g)| g.name == bare);
        match (hits.next(), hits.next()) {
            (Some((i, _)), None) => return Resolved::Body(i),
            (Some(_), Some(_)) => return Resolved::Ambiguous,
            _ => {}
        }
        self.default_body(layouts, &call)
    }

    /// The methods an `impl` of this crate defines that the call may name.
    fn methods(&self, layouts: &Layouts<'_>, call: &CalleeName) -> Vec<usize> {
        let mut specific = Vec::new();
        let mut blanket = Vec::new();
        for (i, g) in self.prog.fns.iter().enumerate() {
            if tail(&g.name) != call.method {
                continue;
            }
            let Some(loc) = impl_of(g) else { continue };
            match self.impl_admits(layouts, loc, call, Some(&g.name)) {
                Some(true) => specific.push(i),
                Some(false) => blanket.push(i),
                None => {}
            }
        }
        if specific.is_empty() { blanket } else { specific }
    }

    /// Whether the `impl` at `loc` is one the call can go to: `Some(true)` when it is
    /// written for the call's own type, `Some(false)` when it covers it by a
    /// parameter, `None` when it is another type's or another trait's.
    fn impl_admits(
        &self,
        layouts: &Layouts<'_>,
        loc: (usize, usize),
        call: &CalleeName,
        def: Option<&str>,
    ) -> Option<bool> {
        let have_trait = self.specs.impl_traits.get(&loc).map(String::as_str);
        if let Some(module) = &call.impl_in {
            // `core::num::<impl u8>::m` is an inherent method, and the path says in
            // which module its `impl` stands.
            let def_module = def?.split("<impl ").next()?.trim_end_matches("::");
            if have_trait.is_some() || def_module != module {
                return None;
            }
        }
        if let Some(want) = &call.trait_path {
            let have = have_trait?;
            if !self.same_trait(want, have) {
                return None;
            }
            let have_args = self.specs.impl_trait_args.get(&loc).map(String::as_str);
            if !same_args(call.trait_args.as_deref(), have_args) {
                return None;
            }
        }
        layouts.covers(self.specs.impls.get(&loc)?, call.self_ty.as_ref()?)
    }

    /// Whether a printed trait path and an `impl` header's are one trait.
    ///
    /// rustc prints a path by its shortest crate-unique end, so a printed path is the
    /// one trait of the crate it is the end of. When it is the end of none it is the
    /// library's, which the header may spell differently.
    fn same_trait(&self, want: &str, have: &str) -> bool {
        let have = have.strip_prefix("crate::").unwrap_or(have);
        if want == have {
            return true;
        }
        let declared = &self.specs.declared_traits;
        let mut ends = declared.iter().filter(|t| *t == want || is_path_suffix(t, want));
        match (ends.next(), ends.next()) {
            (Some(only), None) => only == have,
            (Some(_), Some(_)) => false,
            (None, _) => {
                let ours = |p: &str| declared.contains(p);
                tail(want) == tail(have)
                    && !ours(have)
                    && (std_path(want).is_some() || !want.contains("::"))
            }
        }
    }

    /// The body a trait provides, when the type implements the trait and leaves the
    /// method out.
    ///
    /// Both halves matter. A type parameter's `<T as Tr>::m` runs whichever body the
    /// caller's type has, and the default is only one of them, so without an `impl`
    /// for that very type the call stays unresolved.
    fn default_body(&self, layouts: &Layouts<'_>, call: &CalleeName) -> Resolved {
        let Some(want) = &call.trait_path else { return Resolved::Elsewhere };
        let implemented = self
            .specs
            .impl_traits
            .keys()
            .any(|loc| self.impl_admits(layouts, *loc, call, None).is_some());
        if !implemented {
            return Resolved::Elsewhere;
        }
        let mut hits = self.prog.fns.iter().enumerate().filter(|(_, g)| {
            let (tr, m) = split_last(&g.name);
            g.impl_loc.is_none() && m == call.method && !tr.is_empty() && self.same_trait(want, tr)
        });
        match (hits.next(), hits.next()) {
            (Some((i, _)), None) => Resolved::Body(i),
            (Some(_), Some(_)) => Resolved::Ambiguous,
            _ => Resolved::Elsewhere,
        }
    }

    /// The destructor the crate writes for a type: `Ok(None)` when it writes none.
    pub(crate) fn destructor(
        &self,
        layouts: &Layouts<'_>,
        ty: &Ty,
    ) -> Result<Option<usize>, String> {
        let call = CalleeName {
            self_ty: Some(ty.clone()),
            impl_in: None,
            trait_path: Some("Drop".into()),
            trait_args: None,
            method: "drop".into(),
            generics: Vec::new(),
            qualifier: String::new(),
        };
        let locs: Vec<(usize, usize)> = self
            .specs
            .impl_traits
            .keys()
            .copied()
            .filter(|loc| self.impl_admits(layouts, *loc, &call, None).is_some())
            .collect();
        let bodies: Vec<usize> = (0..self.prog.fns.len())
            .filter(|&i| {
                let g = &self.prog.fns[i];
                tail(&g.name) == "drop" && impl_of(g).is_some_and(|l| locs.contains(&l))
            })
            .collect();
        match (locs.len(), bodies.as_slice()) {
            (0, _) => Ok(None),
            (_, [i]) => Ok(Some(*i)),
            // An `impl Drop` the source has and the dump does not is one a `#[cfg]`
            // removed, or one this reader could not place.
            _ => Err("its destructor could not be told from another's".into()),
        }
    }
}

/// The location of the `impl` a method's definition name carries.
fn impl_of(f: &MirFn) -> Option<(usize, usize)> {
    f.name.contains("<impl at").then_some(f.impl_snap).flatten()
}

/// The two spellings of a trait's arguments agree. A dump shortens a path that the
/// source wrote in full.
fn same_args(want: Option<&str>, have: Option<&str>) -> bool {
    let (Some(want), Some(have)) = (want, have) else { return want.is_none() && have.is_none() };
    let (want, have) = (split_top_level(want, ','), split_top_level(have, ','));
    want.len() == have.len()
        && want.iter().zip(&have).all(|(w, h)| {
            w == h || is_path_suffix(h, w) || is_path_suffix(h.trim_start_matches("crate::"), w)
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_callee_name_comes_apart() {
        let c = CalleeName::parse("<u16 as std::convert::From<u8>>::from");
        assert_eq!(c.self_ty, Some(Ty::U16));
        assert_eq!(c.trait_path.as_deref(), Some("std::convert::From"));
        assert_eq!(c.trait_args.as_deref(), Some("u8"));
        assert_eq!(c.method, "from");

        let c = CalleeName::parse("core::num::<impl u8>::wrapping_add");
        assert_eq!((c.self_ty, c.impl_in.as_deref()), (Some(Ty::U8), Some("core::num")));
        assert_eq!((c.method.as_str(), c.trait_path), ("wrapping_add", None));

        let c = CalleeName::parse("Vec::<u8>::push");
        assert_eq!(c.self_ty, Some(Ty::Other("Vec<u8>".into())));
        assert_eq!((c.method.as_str(), c.qualifier.as_str()), ("push", "Vec"));

        let c = CalleeName::parse("<Wrap<Option<u8>> as Get<(u8, u8)>>::get::<u16>");
        assert_eq!(c.self_ty, Some(Ty::Other("Wrap<Option<u8>>".into())));
        assert_eq!(c.trait_args.as_deref(), Some("(u8, u8)"));
        assert_eq!((c.method.as_str(), c.generics), ("get", vec![Ty::U16]));

        let c = CalleeName::parse("std::mem::drop::<Vec<u8>>");
        assert_eq!((c.qualifier.as_str(), c.method.as_str()), ("std::mem", "drop"));
        assert_eq!(c.generics, vec![Ty::Other("Vec<u8>".into())]);

        assert!(CalleeName::parse("free_function").self_ty.is_none());
    }

    #[test]
    fn a_shortened_argument_still_matches_its_source() {
        assert!(same_args(Some("Local"), Some("crate::m::Local")));
        assert!(same_args(Some("Option<u8>"), Some("Option<u8>")));
        assert!(!same_args(Some("u8"), Some("Local")));
        assert!(!same_args(Some("u8"), None));
    }
}
