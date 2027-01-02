//! Code that somebody else brings along: the methods of a type parameter, a `dyn Tr` that a
//! function is given, and a function that it is given.
//!
//! Nobody here has it, and what is shown has to be true whatever it does. It can give back any
//! value of the type that it promises, and leave any behind each `&mut` that it is given. More it
//! cannot reach, as long as all that it gets is looked at and what could lead further is refused:
//! a raw pointer, or a function of the crate, which would run in there.
//!
//! It can also panic, and nothing can be shown of that. A proof names what was called, and is one
//! for whoever brings code that does not.
//!
//! What a trait promises of its methods is written for people. So where a value that one gave
//! matters for a counterexample, there may be no such value, and the question stays open. A
//! closure promises nothing.

use crate::mir::exec::call::{Call, Returns};
use crate::mir::exec::callee::CalleeName;
use crate::mir::exec::destructor::Runs;
use crate::mir::exec::layout::{Shape, ty_label};
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::state::State;
use crate::mir::exec::steps::number;
use crate::mir::exec::symbols::{GUESSED, Kind, Show, Symbols};
use crate::mir::exec::value::{self, Elements, Iter, Maker, Sink, Target, Value};
use crate::mir::parse::path::{said, split_as, split_last, tail, type_args, type_head};
use crate::mir::parse::{Int, Real, Ty};
use crate::mir::spec::krate::Owner;
use crate::smt::{self, Var};
use std::borrow::Cow;
use std::collections::BTreeSet;
use std::rc::Rc;

/// How many references and boxes deep what such code is given is looked at.
const MAX_DEPTH: u32 = 6;

/// Who made what such code leaves behind: it got each value with its invariant, and as every other
/// code it has to keep them.
const LEFT: Maker = Maker { outside: true, ..Maker::KEEPER };

/// The same, where a function in it can be one of the crate that they found somewhere.
fn left_by_others(cx: &Symbols<'_>, st: &State) -> Maker {
    Maker { outside: !st.mem.is_code_of_ours_out(), source: cx.source.get(), ..LEFT }
}

/// A call of it.
pub(super) struct Visit<'c> {
    /// How the report calls what is run.
    pub(super) name: &'c str,
    /// How a counterexample calls what it gave.
    pub(super) label: String,
    pub(super) args: &'c [Value],
    pub(super) tys: &'c [Ty],
    pub(super) ret: &'c Ty,
    pub(super) lasts: Lasts,
    /// Whether it is a function of the library, which does not panic. It is only not followed.
    pub(super) is_of_library: bool,
}

/// How many steps a call of it is.
#[derive(Clone, Copy)]
pub(super) enum Lasts {
    /// One, for it is one call of code that is not here.
    Once,
    /// The library makes any number of such calls, and with what it does itself takes so many.
    /// `None` where that is not known.
    Steps(Option<Var>),
}

/// Methods that a trait of the library leaves to whoever has the type, and those that it gives and
/// that call one of these a few times at most. It gives others as well, which go on until something
/// is done, as `count` does. Of a trait that is not here there are none.
const ONCE: [(&[&str], &[&str]); 6] = [
    (
        &["Iterator", "DoubleEndedIterator", "ExactSizeIterator"],
        &[
            "next",
            "next_back",
            "size_hint",
            "len",
            "by_ref",
            "map",
            "filter",
            "filter_map",
            "enumerate",
            "peekable",
            "skip_while",
            "take_while",
            "skip",
            "take",
            "step_by",
            "chain",
            "zip",
            "rev",
            "copied",
            "cloned",
            "cycle",
            "fuse",
            "inspect",
            "scan",
            "flat_map",
            "flatten",
        ],
    ),
    (&["Read"], &["read", "by_ref"]),
    (&["BufRead"], &["fill_buf", "consume"]),
    (&["Write"], &["write", "flush", "write_str", "write_char", "by_ref"]),
    (&["Hash"], &["hash"]),
    (&["BuildHasher"], &["build_hasher"]),
];

impl<'a> Machine<'_, 'a> {
    /// Whether a type is one that only whoever calls the function knows: a type parameter of
    /// it, or what such a one has in it by name, as `<T as Add>::Output`.
    pub(super) fn is_brought(&self, ty: &Ty) -> bool {
        let Ty::Other(name) = ty else { return false };
        if !name.starts_with('<') {
            return self.cx.type_params.contains(name);
        }
        let of = split_last(name).0.strip_prefix('<').and_then(|n| n.strip_suffix('>'));
        let (of, tr) = split_as(of.unwrap_or(""));
        tr.is_some() && self.is_brought(Ty::parse(of).referent())
    }

    /// Answer a call of a method that came with a type. `None` for any other.
    ///
    /// A method of a `&T` is one of the library as often as not, as `<&T as Clone>::clone` is.
    /// So whether it is `modelled` is asked first of such a one.
    pub(super) fn call_brought(
        &mut self,
        st: &State,
        c: &Call,
        modelled: bool,
    ) -> Option<Result<Returns, Stuck>> {
        if self.owed.is_some() {
            return None;
        }
        let path = CalleeName::parse(&c.name);
        let (of, _) = (path.self_ty.as_ref()?, path.trait_path.as_ref()?);
        let is = |traits: &[&str]| traits.iter().any(|t| path.is_std_trait(self.env, t));
        let code = |ty: &Ty| self.is_brought(ty.referent());
        if is(&["Fn", "FnMut", "FnOnce"]) {
            if !code(of) {
                return None;
            }
            // A tuple that was made here does not say of what types it is.
            let tys = match c.tys.get(1)? {
                Ty::Unit => Vec::new(),
                Ty::Tuple(tys) => tys.clone(),
                _ => return None,
            };
            let args = match self.cx.force(c.args.get(1)?) {
                Value::Record(_, args) if args.len() == tys.len() => args,
                _ => return None,
            };
            let name = self.param_of(of.referent());
            let mut st = st.clone();
            // It is given itself, and one that can be called once is gone then.
            self.passes_all(&st, &c.args[..1], &c.tys[..1]);
            st.mem.gives_away(self.cx, &c.args[0], c.tys.first());
            self.changes_inside(&mut st, Some((&c.args[..1], &c.tys[..1])));
            return Some(self.visit_function(st, &name, &args, &tys, &c.ret));
        }
        // `impl<T> From<T> for T` and the like are the library's.
        let same = ["From", "Into", "TryFrom", "TryInto", "Borrow", "BorrowMut"];
        if path.trait_args.first() == Some(of) && is(&same) {
            return None;
        }
        // The value in a `ManuallyDrop` is not asked where it is.
        if is(&["Deref", "DerefMut"]) && self.cx.layouts.wrapped(of).is_some() {
            return None;
        }
        let comes_with = match modelled {
            true => self.is_brought(of) || c.args.first().is_some_and(|v| self.is_code(st, v)),
            // `<f32 as Mul<T>>::mul` is where `T` is.
            false => {
                let is_number = Int::of(of).is_some() || Real::of(of).is_some();
                code(of) || is_number && path.trait_args.first().is_some_and(code)
            }
        };
        if !comes_with {
            return None;
        }
        let label = format!("{GUESSED}{}(..)", Self::short_name(&c.name));
        let name = format!("`{}`", said(&c.name));
        let is_one = self.is_one_call(&path) && !self.names_code_of_the_crate(&path);
        let lasts = match () {
            () if is_one => Lasts::Once,
            () if is(&["Write"]) && path.method == "write_fmt" && self.counting(st).is_some() => {
                Lasts::Steps(self.is_written_by_the_library(st, c))
            }
            () => Lasts::Steps(None),
        };
        let (args, tys, ret) = (&c.args, &c.tys, &c.ret);
        let visit = Visit { name: &name, label, args, tys, ret, lasts, is_of_library: false };
        let done = self.visit(st.clone(), &visit);
        self.notes_what_is_not_printed(&path, &done);
        Some(done)
    }

    /// Whether a method that somebody brought along is one thing to call, and all that it does is
    /// for them to answer for. One that has a body in its trait can be that.
    pub(super) fn is_one_call(&self, path: &CalleeName) -> bool {
        let Some(tr) = &path.trait_path else { return false };
        let method = path.method.as_str();
        let krate = &self.env.specs.krate;
        let own = krate.traits_ending(tr);
        if !own.is_empty() {
            let declared = |t: &usize| krate.fn_in(Owner::Trait(*t), method);
            return own.iter().all(|t| declared(t).is_some_and(|f| !krate.fns[f].has_body));
        }
        let mut of = ONCE.iter().filter(|(traits, _)| traits.contains(&tail(type_head(tr))));
        of.next().is_none_or(|(_, methods)| methods.contains(&method))
    }

    /// One step, for a call of code that is not here.
    pub(super) fn one_step(&self, name: &str) -> u64 {
        self.one_each.borrow_mut().insert(name.to_string());
        1
    }

    /// Call a function of another crate, of which nothing is said but that it is safe to call.
    /// That is enough where it is only asked what a function keeps: it may not come back, and
    /// what it is given it can only change as anybody can.
    pub(super) fn call_outside(&mut self, st: State, c: &Call) -> Result<Returns, Stuck> {
        let label = format!("{GUESSED}{}(..)", Self::short_name(&c.name));
        let name = format!("`{}`", said(&c.name));
        let (args, tys, ret) = (&c.args, &c.tys, &c.ret);
        let lasts = Lasts::Steps(None);
        self.visit(st, &Visit { name: &name, label, args, tys, ret, lasts, is_of_library: false })
    }

    /// A call with what is known of a value whose type came with the caller: that nothing got
    /// lost, so that a function in it is one that is not here.
    pub(super) fn with_code<'c>(&self, c: &'c Call) -> Cow<'c, Call> {
        let lost = |(v, ty): (&Value, &Ty)| {
            self.is_brought(ty.referent()) && self.cx.force(v) == Value::Unknown
        };
        if !c.args.iter().zip(&c.tys).any(lost) {
            return Cow::Borrowed(c);
        }
        let mut c = c.clone();
        for (v, ty) in c.args.iter_mut().zip(&c.tys) {
            if lost((v, ty)) {
                *v = Value::Brought(self.param_of(ty.referent()).into());
            }
        }
        Cow::Owned(c)
    }

    /// Call a function that this one is given. What it gives back can be anything.
    pub(super) fn visit_function(
        &mut self,
        st: State,
        name: &str,
        args: &[Value],
        tys: &[Ty],
        ret: &Ty,
    ) -> Result<Returns, Stuck> {
        let label = format!("{name}(..)");
        let name = format!("`{}`", name.replace(GUESSED, ""));
        let lasts = Lasts::Once;
        self.visit(st, &Visit { name: &name, label, args, tys, ret, lasts, is_of_library: false })
    }

    /// What a report calls a function that is a value of a type parameter: the name of the only
    /// parameter that has this type, or that of the type.
    pub(super) fn param_of(&self, ty: &Ty) -> String {
        let f = self.root.f;
        let locals = f.map(|f| f.arg_locals.iter().map(|l| f.ty_of(*l))).into_iter().flatten();
        let params = self.root.param_names.iter().zip(locals);
        let mut of = params.filter(|(_, t)| t.is_some_and(|t| t.referent() == ty));
        match (of.next(), of.next()) {
            (Some((name, _)), None) => name.clone(),
            _ => ty_label(ty),
        }
    }

    /// Whether a value is, or leads to, something that the function was given and whose code is
    /// not known.
    fn is_code(&self, st: &State, v: &Value) -> bool {
        self.given_code(st, v).is_some()
    }

    /// How it is called.
    pub(super) fn given_code(&self, st: &State, v: &Value) -> Option<String> {
        let mut v = self.cx.force(v);
        for _ in 0..MAX_DEPTH {
            v = self.cx.force(&match v {
                Value::Brought(label) => return Some(label.to_string()),
                Value::Ref(at) => st.mem.read_target(self.cx, &at),
                Value::Boxed(held) => Rc::unwrap_or_clone(held),
                _ => return None,
            });
        }
        None
    }

    /// Run code that nobody here has.
    pub(super) fn visit(&mut self, mut st: State, v: &Visit<'_>) -> Result<Returns, Stuck> {
        let name = v.name;
        if self.exact {
            return Err(format!("a constant is made of what {name} gives, which is not here"));
        }
        let mut args = v.args.to_vec();
        let around = self.cx.source.take();
        self.kept_none_loose(&st, None);
        self.begins_to_look_away(&mut st, &mut args, (v.tys, v.ret));
        self.may_be_kept(&mut st, &args, v.tys);
        let done = self.visited(st, &Visit { args: &args, label: v.label.clone(), ..*v });
        self.cx.source.set(around);
        done
    }

    fn visited(&mut self, mut st: State, v: &Visit<'_>) -> Result<Returns, Stuck> {
        let name = v.name;
        let mut open = Vec::new();
        for (i, arg) in v.args.iter().enumerate() {
            let ty = v.tys.get(i).ok_or_else(|| {
                format!("{name} is code that is not here, and what it is given is not known")
            })?;
            self.opens(&st, arg, ty, false, 0, &mut open).map_err(|what| {
                format!("{name} is code that is not here, and it is given {what}")
            })?;
        }
        let tys = v.tys.iter().map(|ty| (String::new(), ty.clone()));
        self.passes_invariants(&st, v.args, &tys.collect::<Vec<_>>())?;
        if !v.is_of_library {
            self.report.brought.insert(name.to_string());
            self.seen_after_a_panic(&st, st.path);
        }
        self.at_start = false;
        self.passes_all(&st, v.args, v.tys);
        for (arg, ty) in v.args.iter().zip(v.tys) {
            st.mem.gives_away(self.cx, arg, Some(ty));
        }
        self.changes_inside(&mut st, Some((v.args, v.tys)));
        // What a value of a type parameter leads to was there before, or was shown before.
        let known = v.args.iter().zip(v.tys).filter(|(_, ty)| !self.is_brought(ty.referent()));
        let known: Vec<Value> = known.map(|(v, _)| v.clone()).collect();
        self.others_run(&mut st, &known, !v.label.starts_with(GUESSED));
        if v.label.starts_with(GUESSED) {
            self.cx.begins_to_guess();
        }
        let left = format!("what {} leaves", v.label);
        self.leaves_any(&mut st, open, &left)
            .map_err(|()| format!("what {name} leaves behind could not be followed"))?;
        match v.lasts {
            _ if self.counting(&st).is_none() => {}
            // It can call what this function put where it is found.
            _ if st.mem.is_code_of_ours_out() => {
                let why = format!("{name} can call code of the crate, and how often is not known");
                self.takes_unknown(&mut st, why);
            }
            Lasts::Once => {
                let one = number(self.one_step(name));
                self.takes(&mut st, one);
            }
            Lasts::Steps(Some(n)) => self.takes(&mut st, n),
            Lasts::Steps(None) => {
                self.takes_unknown(&mut st, format!("how many steps {name} takes is not known"));
            }
        }
        if self.cx.layouts.has_no_value(v.ret) {
            // It does not come back.
            return Ok(Vec::new());
        }
        let ret = self.cx.any_at(v.ret, &v.label, None, left_by_others(self.cx, &st));
        self.cx.has_written(&st.mem);
        st.absorb(self.cx);
        Ok(vec![(st, ret)])
    }

    /// Whoever can write to these places leaves anything there, called `left`, that has the
    /// invariant of its type.
    fn leaves_any(&self, st: &mut State, open: Vec<(Target, Ty)>, left: &str) -> Result<(), ()> {
        let by = left_by_others(self.cx, st);
        for (at, ty) in open {
            let old = self.cx.force(&st.mem.read_target(self.cx, &at));
            let old = self.cx.as_seen_by(old, Some(&ty));
            let owned = st.mem.held_target(self.cx, &at);
            st.mem.free(self.cx, &owned, Some(&ty), smt::truth(true), false);
            let has_a_name = matches!(owned, Value::Owned(_, value::Owner::Own));
            let any = match old {
                // There is nothing known to begin with, but which one it is.
                Value::Brought(_) if !has_a_name => continue,
                Value::Unknown if !has_a_name && self.is_brought(&ty) => continue,
                // It is still the text that it was.
                Value::Sink(s) => Value::Sink(Rc::new(Sink { wrote: None, ..(*s).clone() })),
                // It can write its elements, and not how many there are.
                Value::Seq(s) if !s.growable => {
                    let kind = if s.is_text() { Kind::Str } else { Kind::Fixed };
                    self.cx.sequence(s.elem.clone(), s.len, kind, left, None, by)
                }
                _ => self.cx.any_at(&ty, left, None, by),
            };
            st.mem.write_target(self.cx, &at, any).map_err(|_| ())?;
        }
        Ok(())
    }

    /// Call functions that are given these values, or what is in them, any number of times and in
    /// any order: whoever does that is not here. An argument that is not known can be anything.
    /// Each is called once, on what any number of calls before can have left, and that is all
    /// there is to show. `Err` where that is not known, and else what they gave.
    pub(super) fn call_often(
        &mut self,
        st: &mut State,
        (given, tys): (&[Value], &[Ty]),
        calls: &[Call],
        by: &str,
    ) -> Result<Returns, Stuck> {
        let mut open = Vec::new();
        for (v, ty) in given.iter().zip(tys) {
            self.opens(st, v, ty, false, 0, &mut open)
                .map_err(|what| format!("{by} changes a value that has {what}"))?;
        }
        let has: Vec<(String, Ty)> = tys.iter().map(|ty| (String::new(), ty.clone())).collect();
        self.passes_invariants(st, given, &has)?;
        self.changes_inside(st, Some((given, tys)));
        self.others_run(st, given, false);
        self.cx.begins_to_guess();
        self.often.insert(by.to_string());
        let left = format!("{GUESSED}what {by} leaves");
        // Of what it is given to change, with what is in there.
        let changed = given.iter().zip(tys);
        let changed = changed.filter(|(_, ty)| matches!(ty, Ty::Ref { mutable: true, .. }));
        let changed: Vec<(&Value, Value)> = changed.map(|(v, _)| (v, self.follow(st, v))).collect();
        let lost = || format!("what {by} leaves is not known");
        self.leaves_any(st, open, &left).map_err(|()| lost())?;
        // A `&mut` in it is the same one, for each call is shown to leave it.
        for (v, before) in &changed {
            if let Value::Ref(at) = self.cx.force(v) {
                let now = self.cx.force(&st.mem.read_target(self.cx, &at));
                let now = self.with_refs_of(now, before);
                st.mem.write_target(self.cx, &at, now).map_err(|_| lost())?;
            }
        }
        st.absorb(self.cx);
        let mut gave = Vec::new();
        for c in calls {
            let mut st = st.clone();
            let called = self.cx.any_at(&Ty::Bool, &format!("{GUESSED}{by} calls it"), None, LEFT);
            let Value::Bool(called) = self.cx.force(&called) else { return Err(by.into()) };
            st.assume(called);
            let mut args = c.args.clone();
            for (v, ty) in args.iter_mut().zip(&c.tys).filter(|(v, _)| **v == Value::Unknown) {
                *v = self.cx.any_at(
                    ty,
                    &format!("{GUESSED}what {by} gives"),
                    None,
                    left_by_others(self.cx, &st),
                );
            }
            for (st, v) in self.dispatch(st, &Call { args, ..c.clone() })? {
                self.passes_invariants(&st, given, &has)?;
                for (v, before) in &changed {
                    let after = self.follow(&st, v);
                    if after != self.with_refs_of(after.clone(), before) {
                        let name = &c.name;
                        return Err(format!("`{name}` may put another reference in place of one"));
                    }
                }
                gave.push((st, v));
            }
        }
        self.takes_unknown(st, format!("how often {by} calls something is not known"));
        Ok(gave)
    }

    /// A value with the references of another one, where that has some in its fields.
    fn with_refs_of(&self, v: Value, other: &Value) -> Value {
        match (self.cx.force(&v), self.cx.force(other)) {
            (_, other @ Value::Ref(_)) => other,
            (Value::Record(def, parts), Value::Record(_, others))
                if parts.len() == others.len() =>
            {
                let all = parts.into_iter().zip(&others).map(|(v, o)| self.with_refs_of(v, o));
                Value::Record(def, all.collect())
            }
            _ => v,
        }
    }

    /// The places that can be written by who gets a value, with the types of what is there.
    /// `Err` with what it is that leads further than that.
    fn opens(
        &self,
        st: &State,
        v: &Value,
        ty: &Ty,
        shared: bool,
        depth: u32,
        out: &mut Vec<(Target, Ty)>,
    ) -> Result<(), &'static str> {
        const LOST: &str = "a value that leads to where is not known";
        const RAW: &str = "a raw pointer";
        if depth > MAX_DEPTH {
            return Err(LOST);
        }
        let mut each = |v: &Value, ty: &Ty, shared| self.opens(st, v, ty, shared, depth + 1, out);
        match (self.cx.layouts.shape(ty), self.cx.force(v)) {
            (_, Value::Brought(_) | Value::Owned(_, value::Owner::Own)) => Ok(()),
            (_, Value::Fn(_) | Value::Closure(..)) => Err("a function of the crate"),
            (_, Value::Message(m)) if m.is_plain() => Ok(()),
            (_, Value::Sink(_)) => Ok(()),
            (_, Value::Ptr(_) | Value::Owned(..)) => Err(RAW),
            (Shape::Pointer { raw: true, .. }, _) => Err(RAW),
            (Shape::Pointer { to, mutable, .. }, Value::Ref(at)) => {
                if at.casts() > 0 {
                    return Err("a reference to a value that is read as another type");
                }
                let shared = shared || !mutable;
                each(&st.mem.read_target(self.cx, &at), &to, shared)?;
                if !shared {
                    out.push((at, to));
                }
                Ok(())
            }
            (Shape::Record(def), Value::Record(_, parts)) => {
                let mut parts = parts.iter().zip(&def.fields);
                parts.try_for_each(|(v, f)| each(v, &f.ty, shared))
            }
            (Shape::Enum(def), Value::Enum(e)) => {
                let all = e.payload.iter().filter_map(|(k, parts)| {
                    Some((parts, &def.variants.get(*k as usize)?.payload.fields))
                });
                let mut all = all.flat_map(|(parts, fields)| parts.iter().zip(fields));
                all.try_for_each(|(v, f)| each(v, &f.ty, shared))
            }
            (Shape::Box(to), Value::Boxed(v)) => each(&v, &to, shared),
            // Going over it calls what is in it, and changes what it is of.
            (Shape::Iter { .. }, Value::Iter(it)) if !is_plain(&it) => {
                Err("a function of the crate")
            }
            (Shape::Iter { .. } | Shape::Chars, Value::Unknown) => Err(LOST),
            // The type is not that of the value.
            (_, Value::Ref(_) | Value::Record(..) | Value::Enum(_) | Value::Boxed(_)) => Err(LOST),
            // Whoever has a `&` to it can take out what is in it.
            (_, Value::Cell(at)) => at.cases().iter().try_for_each(|(_, loc)| {
                let has = self.cx.type_in(loc.slot).ok_or(LOST)?;
                each(&st.mem.held(self.cx, loc), &has, false)
            }),
            _ if self.is_harmless(ty, shared, depth) => Ok(()),
            _ => Err(LOST),
        }
    }

    /// Whether nothing known can be written through any value of a type, whatever it is.
    fn is_harmless(&self, ty: &Ty, shared: bool, depth: u32) -> bool {
        self.cx.layouts.atomic(ty).is_none()
            && depth <= MAX_DEPTH
            && self.cx.layouts.holds_only(ty, &mut BTreeSet::new(), &|s| match s {
                Shape::Pointer { raw: true, .. } => false,
                Shape::Pointer { to, mutable, .. } => {
                    (shared || !mutable) && self.is_harmless(to, true, depth + 1)
                }
                Shape::Iter { mutable, .. } => shared || !mutable,
                Shape::Opaque(name) => {
                    self.is_brought(&Ty::Other(name.clone())) || self.is_loose(name, shared, depth)
                }
                _ => true,
            })
    }

    /// Whether a type is one of the library that borrows nothing, as far as its name says, and
    /// neither do its arguments. What is in one that is not modelled is never known: not in a
    /// `HashMap`, and not in a cell.
    pub(super) fn is_loose(&self, name: &str, shared: bool, depth: u32) -> bool {
        let head = type_head(name);
        // `_` stands for one that is not known.
        let is_path = head.starts_with(char::is_alphabetic)
            && head.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | ':'));
        // What a `Formatter` writes to was brought along with it.
        let borrows = name.contains('\'') && tail(head) != "Formatter";
        // What is in a cell can be taken out through a `&` to it.
        let shared = shared && self.cx.layouts.cell(&Ty::Other(name.into())).is_none();
        let args = || type_args(name).iter().all(|t| self.is_harmless(t, shared, depth + 1));
        is_path && !borrows && !self.cx.layouts.declares(head) && args()
    }

    /// Drop a value when that runs nothing but code that came with a type.
    pub(super) fn drop_brought(&mut self, mut st: State, ty: &Ty) -> State {
        self.kept_none_loose(&st, None);
        self.runs_inside(&mut st, "drop", ty);
        st
    }

    /// The library runs code that came with a type, for the parts of a value of this one. How
    /// long that takes was counted with what it does there.
    fn runs_inside(&mut self, st: &mut State, what: &str, ty: &Ty) {
        if what == "drop" && self.counting(st).is_some() {
            // It takes no longer than what else there is to do for a value.
            self.cx.layouts.holds_only(ty, &mut BTreeSet::new(), &|s| {
                if let Shape::Opaque(name) = s {
                    if self.is_brought(&Ty::Other(name.clone())) {
                        self.one_step(&format!("`<{name} as Drop>::drop`"));
                    }
                }
                true
            });
        }
        let ty = without_modules(&ty_label(ty));
        self.report.brought.insert(format!("the {what} of `{ty}`"));
        // What it drops is its own, and of what else it looks at only the type is known here.
        self.changes_inside(st, (what == "drop").then_some((&[], &[])));
        // A `Clone` promises something.
        self.others_run(st, &[], what == "drop");
        self.seen_after_a_panic(st, st.path);
        self.at_start = false;
    }

    /// Whether a clone of a value of this type has the same in it here: when it certainly is the
    /// same value, or differs only in the parts that came with a type, of which nothing is known.
    pub(super) fn clones_with(&mut self, st: &mut State, ty: &Ty) -> bool {
        if self.copies(ty) {
            return true;
        }
        let has_a_place = self.frees(ty);
        let clones = !has_a_place && self.clones(ty, &|ty| self.is_brought(ty));
        if clones {
            self.runs_inside(st, "clone", ty);
        }
        clones
    }

    /// Whether values of a type can be thrown away here: when nothing runs for them, or nothing
    /// but code that came with a type, and none has something that a pointer can lead to.
    pub(super) fn throws_away(&mut self, st: &mut State, ty: &Ty) -> bool {
        !self.frees(ty) && self.drops_quietly(st, ty)
    }

    /// Whether dropping a value of this type frees what a raw pointer can lead to.
    pub(super) fn frees(&self, ty: &Ty) -> bool {
        self.cx.minds_owners() && self.cx.may_own(ty)
    }

    /// The same for one who frees what they have.
    pub(super) fn drops_quietly(&mut self, st: &mut State, ty: &Ty) -> bool {
        match self.dropped(ty) {
            Ok(Runs::Nothing) => true,
            Ok(Runs::Brought) => {
                *st = self.drop_brought(st.clone(), ty);
                true
            }
            Ok(Runs::Something) | Err(_) => false,
        }
    }

    /// `needs_drop::<T>()`.
    pub(super) fn has_to_be_dropped(&mut self, ty: &Ty) -> Option<Value> {
        match self.dropped(ty).ok()? {
            Runs::Nothing => Some(Value::Bool(smt::truth(false))),
            Runs::Something => Some(Value::Bool(smt::truth(true))),
            // It is one or the other, and always the same.
            Runs::Brought => {
                let name = format!("needs_drop::<{}>()", ty_label(ty));
                let known = self.constants.get(&name).cloned().flatten();
                let there = known
                    .unwrap_or_else(|| Value::Bool(self.cx.var(1, &name, Show::Bool).eq_val(1)));
                self.constants.insert(name, Some(there.clone()));
                Some(there)
            }
        }
    }
}

/// A type as it is written where all that it is made of is in scope.
fn without_modules(ty: &str) -> String {
    let is_path = |c: char| c.is_alphanumeric() || matches!(c, '_' | ':');
    let mut out = String::new();
    let mut rest = ty;
    while let Some(start) = rest.find(|c: char| c.is_alphabetic()) {
        let end = rest[start..].find(|c| !is_path(c)).map_or(rest.len(), |i| start + i);
        out.push_str(&rest[..start]);
        out.push_str(tail(&rest[start..end]));
        rest = &rest[end..];
    }
    out + rest
}

/// Whether going over an iterator runs nothing but the library, and changes nothing but it.
fn is_plain(it: &Iter) -> bool {
    match it {
        Iter::Elements { of, .. } => !matches!(of, Elements::Drained(..)),
        Iter::Range(_) | Iter::Chars(_) => true,
        Iter::Copied(i) | Iter::Enumerate(i, _) | Iter::Rev(i) | Iter::Skip(i, _) => is_plain(i),
        Iter::Take(i, _) | Iter::StepBy(i, ..) => is_plain(i),
        Iter::Zip(a, b, _) | Iter::Chain(a, b) => is_plain(a) && is_plain(b),
        _ => false,
    }
}
