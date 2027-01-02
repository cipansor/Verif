//! Which functions are to be checked, and what each is called in the report.

use crate::mir::exec::invariant::unreadable;
use crate::mir::link::Linked;
use crate::mir::link::nested::shown;
use crate::mir::parse;
use crate::mir::parse::path::{is_path_suffix, readable, split_last, std_path, tail};
use crate::mir::parse::{MirFn, Ty};
use crate::mir::spec::krate::{ImplDef, Item, Owner, TraitId, TraitRef};
use crate::mir::verify::report::{Site, Unchecked};
use crate::mir::verify::touches::{Bodies, Touches};
use crate::smt;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// One function to check.
#[derive(Clone, Debug)]
pub(super) struct Target {
    /// What the report calls it.
    pub(super) label: String,
    /// Its number in the dump.
    pub(super) body: usize,
}

/// Every contract of the crate, sorted by whether there is a body to check it on.
#[derive(Debug, Default)]
pub(super) struct Targets {
    pub(super) found: Vec<Target>,
    pub(super) missing: Vec<Unchecked>,
    pub(super) left_out: Vec<Unchecked>,
    /// Those of all that can break the `invariant:` of a struct, wherever they are.
    keepers: Vec<Target>,
}

impl Targets {
    /// Find the body of every function with a contract, its own or its trait's, or of every
    /// function there is.
    ///
    /// What ends up on no body is in `missing`: a contract nobody checks and nobody mentions
    /// would read as one that holds.
    pub(super) fn find(env: &Linked<'_>, all: bool) -> Targets {
        let krate = &env.specs.krate;
        let unchecked = |name: &str, why: String, at| Unchecked {
            name: name.to_string(),
            why,
            at: env.specs.locate(at),
        };
        let mut out = Targets::default();
        let mut kept: BTreeSet<usize> = BTreeSet::new();
        // Those of another crate are checked with that.
        for (s, f) in krate.fns.iter().enumerate().filter(|(_, f)| krate.is_own(f.at)) {
            let promise = env.declaration(f).filter(|d| d.contract.is_some());
            if let (Owner::Impl(i), Some(_)) = (f.owner, promise) {
                if let Some(TraitId::Local(t)) = krate.impls[i].of.as_ref().map(|t| &t.id) {
                    kept.insert(*t);
                }
            }
            let own = f.contract.is_some() || !f.loops.is_empty();
            if !f.has_body || !(all || own || promise.is_some()) {
                continue;
            }
            match env.body(s) {
                Some(body) => out.found.push(Target { label: String::new(), body }),
                None => out.missing.push(unchecked(&f.path, env.unpaired(s), f.at)),
            }
        }
        if all {
            out.found.extend(without_a_source(env));
        }
        for f in krate.fns.iter().filter(|f| f.contract.is_some() && !f.has_body) {
            // A declaration outside a trait is assumed wherever it is called.
            let Owner::Trait(t) = f.owner else { continue };
            if !kept.contains(&t) && krate.is_own(f.at) {
                let why = "a trait's promise, and no `impl` here keeps it";
                out.missing.push(unchecked(&f.path, why.into(), f.at));
            }
        }
        for i in krate.impls_of_unknown().iter().map(|&i| &krate.impls[i]) {
            // Its methods may owe a contract that is not known to be theirs.
            let Some(of) = i.of.as_ref().filter(|_| krate.is_own(i.at)) else { continue };
            let named = krate.traits_ending(tail(&of.path)).iter();
            let mut all = named.flat_map(|&t| krate.fns_in(Owner::Trait(t)));
            let owes = all.any(|&f| krate.fns[f].contract.is_some());
            if owes {
                let name = format!("<{} as {}>", i.label, of.path);
                let why = "which trait this implements could not be told, so neither could \
                           whether it owes a contract";
                out.missing.push(unchecked(&name, why.into(), i.at));
            }
        }
        out.owe_to_others(env);
        out.keep_invariants(env);
        for s in &krate.strays {
            out.missing.push(unchecked(&s.what, String::new(), s.at));
        }
        for s in &krate.left_out {
            let why = "not in this build: a `#[cfg]` leaves it out";
            out.left_out.push(unchecked(&s.what, why.into(), s.at));
        }
        out.name(env);
        let labels: BTreeMap<usize, &str> =
            out.found.iter().rev().map(|t| (t.body, t.label.as_str())).collect();
        for k in &mut out.keepers {
            k.label = labels.get(&k.body).copied().unwrap_or("").into();
        }
        out
    }

    /// Say which methods may owe something to a trait of a crate that is not read with this one.
    ///
    /// Where that one is checked, every `impl` of the trait is taken to keep it. The bodies are
    /// gone through and not the source, for a macro can make an `impl` that is not seen there.
    fn owe_to_others(&mut self, env: &Linked<'_>) {
        let krate = &env.specs.krate;
        let owed = &env.specs.owed_apart;
        let all =
            env.prog.fns.iter().enumerate().filter(|(i, _)| !owed.is_empty() && env.is_own(*i));
        for (body, f) in all {
            let (of, method) = split_last(&f.name);
            let is_of_a_block = of.ends_with('>') && of.contains("<impl at ");
            let Some(other) = owed.get(method).filter(|_| is_of_a_block) else { continue };
            let block = env.block(body).map(|i| &krate.impls[i]);
            let name = match block {
                // Of no trait, or of one that is known.
                Some(ImplDef {
                    of: None | Some(TraitRef { id: TraitId::Local(_), .. }), ..
                }) => {
                    continue;
                }
                Some(ImplDef {
                    of: Some(TraitRef { id: TraitId::External(path), .. }), ..
                }) if std_path(path).is_some() => {
                    continue;
                }
                Some(i) => {
                    let of = i.of.as_ref().map_or("", |of| &of.path);
                    format!("<{} as {of}>::{method}", i.label)
                }
                None => names(env, body).pop().unwrap_or_default(),
            };
            let why = format!(
                "it may owe what a trait of `{other}` says of a `{method}`, and that crate was not \
                 read with this one"
            );
            let at = site(env, body).unwrap_or_default();
            let one = Unchecked { name: shown(&name, krate), why, at };
            if !self.missing.contains(&one) {
                self.missing.push(one);
            }
        }
    }

    /// Add what can break the `invariant:` of a struct, and say which of those cannot be used.
    fn keep_invariants(&mut self, env: &Linked<'_>) {
        let krate = &env.specs.krate;
        for s in &krate.structs {
            let of_own = s.invariant.as_ref().filter(|(_, at)| krate.is_own(*at));
            let Some((_, at)) = of_own else { continue };
            let alike = krate.types_ending(&s.path);
            let alike = alike.filter(|(p, i)| *p == s.path && matches!(i, Item::Struct(_)));
            let why = match smt::with_fresh(|| unreadable(env, s)) {
                Some(why) => why,
                None if alike.count() > 1 => "the crate has two structs of that path".into(),
                None => continue,
            };
            let name = format!("the invariant of `{}`", tail(&s.path));
            let why = why.trim_start_matches(&format!("{name}: ")).to_string();
            self.missing.push(Unchecked { name, why, at: env.specs.locate(*at) });
        }
        if !krate.has_invariants() {
            return;
        }
        let bodies = Bodies::new(env);
        let touches = Touches::new(env, &bodies);
        let known: BTreeSet<usize> = self.found.iter().map(|t| t.body).collect();
        for body in touches.bodies().into_iter().filter(|b| env.is_own(*b)) {
            let one = Target { label: String::new(), body };
            if !known.contains(&body) {
                self.found.push(one.clone());
            }
            self.keepers.push(one);
        }
    }

    /// What can break an `invariant:` that the others rely on, and is not among these.
    pub(super) fn not_run(&self, selected: &[Target]) -> Vec<String> {
        let out = self.keepers.iter().filter(|k| !selected.iter().any(|t| t.body == k.body));
        out.map(|k| k.label.clone()).collect()
    }

    /// Leave out what is not in one of these files, unless there are none.
    ///
    /// The labels stay as they are, so a function goes by one name however it is asked for.
    pub(super) fn within(mut self, env: &Linked<'_>, files: &[PathBuf]) -> Targets {
        let real = |f: &Path| std::fs::canonicalize(f).unwrap_or_else(|_| f.to_path_buf());
        let files: Vec<PathBuf> = files.iter().map(|f| real(f)).collect();
        let inside = |file: Option<&Path>| {
            files.is_empty() || file.is_some_and(|f| files.contains(&real(f)))
        };
        self.found.retain(|t| {
            let at = site(env, t.body).and_then(|at| at.file);
            inside(at.as_deref())
        });
        self.missing.retain(|m| inside(m.at.file.as_deref()));
        self.left_out.retain(|m| inside(m.at.file.as_deref()));
        self
    }

    /// Give each target the shortest name that is its alone.
    ///
    /// A free function goes by its path. A method goes by its own name, then with its
    /// type, then with its trait too: two functions under one name would be one line of
    /// the report.
    fn name(&mut self, env: &Linked<'_>) {
        let all: Vec<Vec<String>> = self.found.iter().map(|t| names(env, t.body)).collect();
        let mut used: BTreeMap<&str, usize> = BTreeMap::new();
        for name in all.iter().flatten() {
            *used.entry(name).or_default() += 1;
        }
        for (t, names) in self.found.iter_mut().zip(&all) {
            let own = names.iter().find(|n| used[n.as_str()] == 1);
            t.label = shown(own.or(names.last()).map_or("", String::as_str), &env.specs.krate);
        }
    }

    /// The targets to check, all of them or those `only` names, and the names in `only`
    /// that nothing here has.
    ///
    /// A name with no contract behind it is looked up in the dump, so that asking for a
    /// function by name checks it for panics rather than answering nothing. What was not
    /// asked for is not reported unchecked either.
    pub(super) fn select(
        &mut self,
        env: &Linked<'_>,
        only: &[String],
    ) -> (Vec<Target>, Vec<String>) {
        if only.is_empty() {
            return (self.found.clone(), Vec::new());
        }
        let is = |name: &str, want: &str| {
            let (name, want) = (readable(name), readable(want));
            name == want
                || is_path_suffix(&name, &want)
                || without_modules(&name) == without_modules(&want)
        };
        let path = |body: usize| env.source(body).map_or("", |f| f.path.as_str());
        let mut out: Vec<Target> = Vec::new();
        let mut unknown = Vec::new();
        let hits = |of: &Targets, want: &str| -> Vec<Target> {
            let called = |t: &&Target| {
                let names = names(env, t.body);
                let mut names = names.iter().map(String::as_str).chain([path(t.body)]);
                names.any(|n| is(n, want))
            };
            of.found.iter().filter(called).cloned().collect()
        };
        for want in only {
            let mut chosen = hits(self, want);
            let mut unchecked = self.missing.iter().chain(&self.left_out);
            if chosen.is_empty() && !unchecked.any(|m| is(&m.name, want)) {
                chosen = hits(&Targets::find(env, true), want);
                if chosen.is_empty() {
                    let f = env.prog.get(want).and_then(|f| env.number(f));
                    let f = f.filter(|f| env.is_own(*f));
                    chosen.extend(f.map(|body| Target { label: want.clone(), body }));
                }
                if chosen.is_empty() {
                    unknown.push(want.clone());
                }
            }
            for t in chosen {
                if !out.iter().any(|o| o.body == t.body) {
                    out.push(t);
                }
            }
        }
        let asked = |m: &Unchecked| only.iter().any(|want| is(&m.name, want));
        self.missing.retain(asked);
        self.left_out.retain(asked);
        (out, unknown)
    }
}

/// The functions that nobody wrote as they are: what a `#[derive]` or a macro makes. One that a
/// macro of the library declares is none of the crate's: `panic!()` has one that always panics.
fn without_a_source(env: &Linked<'_>) -> Vec<Target> {
    let is_one = |f: &MirFn| {
        !f.name.contains("{closure") && !f.is_constructor() && !is_of_the_library(env, f)
    };
    let all = env.prog.fns.iter().enumerate();
    all.filter(|(i, f)| env.is_own(*i) && env.source(*i).is_none() && is_one(f))
        .map(|(body, _)| Target { label: String::new(), body })
        .collect()
}

/// Whether every line of a body that says where it is from is from the source of the library.
fn is_of_the_library(env: &Linked<'_>, f: &MirFn) -> bool {
    let lines = f.blocks.iter().flat_map(|b| &b.at).filter(|at| at.line > 0);
    let mut files = lines.filter_map(|at| env.prog.files.get(at.file as usize)).peekable();
    let is_one = |file: &String| {
        let file = file.replace('\\', "/");
        file.contains("/library/") && (file.starts_with("/rustc/") || file.contains("/rustlib/"))
    };
    files.peek().is_some() && files.all(is_one)
}

/// Where a body is: where the source has it, or else where the first line of it comes from.
pub(super) fn site(env: &Linked<'_>, body: usize) -> Option<Site> {
    let mut lines = env.at(body).blocks.iter().flat_map(|b| &b.at);
    let first = || lines.find_map(|at| env.place(*at));
    env.source(body).map(|f| f.at).or_else(first).map(|at| env.specs.locate(at))
}

/// What a function can be called, from the shortest name to the one in the dump.
fn names(env: &Linked<'_>, body: usize) -> Vec<String> {
    let Some(f) = env.source(body) else {
        // What a macro made has no name in the source.
        let printed = env.at(body).name.clone();
        let own = split_last(&printed).1.to_string();
        let of = env.block(body).map(|i| &env.specs.krate.impls[i].label);
        return match of {
            Some(of) => vec![own.clone(), format!("{of}::{own}"), printed],
            None => vec![printed],
        };
    };
    let krate = &env.specs.krate;
    let Owner::Impl(i) = f.owner else {
        return vec![shown(&f.path, krate), env.at(body).name.clone()];
    };
    let b = &krate.impls[i];
    let mut out = vec![f.name.clone(), format!("{}::{}", b.label, f.name)];
    // With the type as it is written, and the trait with its arguments: one impl of a trait
    // for `Vec<u8>` and another for `Vec<u16>`, or of `From<u8>` and `From<u16>`. Then with the
    // whole path of the trait: `u8` can have the `Tr` of two modules.
    if let Some(of) = &b.of {
        let whole = match of.id {
            TraitId::Local(t) => env.specs.krate.traits[t].path.as_str(),
            _ => of.path.as_str(),
        };
        let args: Vec<String> = of.args.iter().map(Ty::label).collect();
        let args = if args.is_empty() { String::new() } else { format!("<{}>", args.join(", ")) };
        for path in [&of.path, whole].into_iter().take(1 + usize::from(whole != of.path)) {
            out.push(format!("<{} as {path}{args}>::{}", shown(&b.ty.label(), krate), f.name));
        }
    } else {
        out.push(format!("<{}>::{}", shown(&b.ty.label(), krate), f.name));
    }
    out.push(env.at(body).name.clone());
    out
}

/// A name with the module of every type and trait in it left out: `<a::S as b::T>::f` is
/// `<S as T>::f`. A function's own path stays.
fn without_modules(name: &str) -> String {
    let mut out = String::new();
    let mut rest = name;
    while let Some(c) = rest.chars().next() {
        let word = rest.find(|c: char| !(c.is_alphanumeric() || c == '_')).unwrap_or(rest.len());
        if word == 0 {
            out.push(c);
            rest = &rest[c.len_utf8()..];
            continue;
        }
        let after = &rest[word..];
        // A module, or a type that a path goes on from: kept only at the very start, where
        // it is the function's own.
        let module = after.starts_with("::")
            && after[2..].starts_with(|c: char| c.is_alphabetic() || c == '_' || c == '<');
        if !(module && !out.is_empty()) {
            out.push_str(&rest[..word]);
        } else {
            rest = &after[2..];
            continue;
        }
        rest = after;
    }
    out
}

/// The names of the functions in a dump.
pub fn function_names(mir: &str) -> Vec<String> {
    parse::parse_program(mir).fns.iter().map(|f| f.name.clone()).collect()
}
