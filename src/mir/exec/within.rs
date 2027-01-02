//! What the library does with each part of a value: it compares them, hashes them and prints them
//! with what their types have for that.
//!
//! None of it changes what it looks at or panics by itself, so it matters what of the parts is
//! run. Where that is only code that came with a type, it can do what such code does.

use crate::mir::exec::brought::{Lasts, Visit};
use crate::mir::exec::call::{Call, Returns};
use crate::mir::exec::callee::CalleeName;
use crate::mir::exec::destructor::{Runs, is_function};
use crate::mir::exec::layout::{RecordDef, Shape, ty_label};
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::state::State;
use crate::mir::exec::symbols::GUESSED;
use crate::mir::exec::value::{Loc, Printed, Step, Target, Value};
use crate::mir::parse::Ty;
use crate::mir::parse::path::{std_path, tail, type_args, type_head};
use crate::smt;
use std::cell::Cell;
use std::collections::BTreeSet;

/// The traits of the library that go over the parts, with the methods that every type has to
/// have, and then the others.
const OVER_PARTS: [(&str, &[&str]); 13] = [
    ("PartialEq", &["eq", "ne"]),
    ("PartialOrd", &["partial_cmp", "lt", "le", "gt", "ge"]),
    ("Ord", &["cmp"]),
    ("Hash", &["hash", "hash_slice"]),
    ("Debug", &["fmt"]),
    ("Display", &["fmt"]),
    ("Pointer", &["fmt"]),
    ("LowerHex", &["fmt"]),
    ("UpperHex", &["fmt"]),
    ("Octal", &["fmt"]),
    ("Binary", &["fmt"]),
    ("LowerExp", &["fmt"]),
    ("UpperExp", &["fmt"]),
];

/// The types of the library that nothing is known of but that they print themselves.
const PRINT_ALONE: [&str; 28] = [
    "alloc::Layout",
    "alloc::LayoutError",
    "any::TypeId",
    "arch::x86_64::__m128i",
    "arch::x86_64::__m256i",
    "arch::x86_64::__m512i",
    "array::TryFromSliceError",
    "cell::BorrowError",
    "cell::BorrowMutError",
    "char::CharTryFromError",
    "char::DecodeUtf16Error",
    "char::ParseCharError",
    "char::TryFromCharError",
    "fmt::Error",
    "net::AddrParseError",
    "num::ParseFloatError",
    "num::ParseIntError",
    "num::TryFromIntError",
    "str::ParseBoolError",
    "str::Utf8Error",
    "string::FromUtf16Error",
    "string::FromUtf8Error",
    "sync::atomic::AtomicBool",
    "thread::ThreadId",
    "time::Instant",
    "time::SystemTime",
    "time::SystemTimeError",
    "time::TryFromFloatSecsError",
];

/// Those that print themselves with as many of their arguments as are said here, which are the
/// first ones. The function of a `Filter` is not printed.
const PRINT_ARGUMENTS: [(&str, usize); 30] = [
    ("cell::Cell", 1),
    ("cell::OnceCell", 1),
    ("cell::RefCell", 1),
    ("collections::BTreeMap", 2),
    ("collections::BTreeSet", 1),
    ("collections::BinaryHeap", 1),
    ("collections::HashMap", 2),
    ("collections::HashSet", 1),
    ("collections::LinkedList", 1),
    ("collections::VecDeque", 1),
    ("iter::Chain", 2),
    ("iter::Cloned", 1),
    ("iter::Copied", 1),
    ("iter::Cycle", 1),
    ("iter::Enumerate", 1),
    ("iter::Filter", 1),
    ("iter::FilterMap", 1),
    ("iter::Fuse", 1),
    ("iter::Inspect", 1),
    ("iter::Map", 1),
    ("iter::Rev", 1),
    ("iter::Skip", 1),
    ("iter::SkipWhile", 1),
    ("iter::StepBy", 1),
    ("iter::Take", 1),
    ("iter::TakeWhile", 1),
    ("iter::Zip", 2),
    ("rc::Rc", 1),
    ("sync::Arc", 1),
    ("sync::Mutex", 1),
];

/// How many references deep a type is looked at.
const MAX_DEPTH: u32 = 6;

/// The type of what is compared in the end, behind references and in sequences.
fn part_of(ty: &Ty) -> &Ty {
    match ty {
        Ty::Ref { to, .. } | Ty::Slice(to) | Ty::Array(to, _) => part_of(to),
        _ => ty,
    }
}

impl<'a> Machine<'_, 'a> {
    /// What such a method of a type runs, besides the library.
    pub(super) fn parts_run(&self, ty: &Ty, of: (&str, &str), depth: u32) -> Runs {
        if depth > MAX_DEPTH {
            return Runs::Something;
        }
        let most = Cell::new(Runs::Nothing);
        let library = |s: &Shape| {
            // What `#[derive]` made goes over the parts as the library does.
            let written = |name: &str| match self.cx.does_itself(name, of) {
                true => Runs::Something,
                false => Runs::Nothing,
            };
            let runs = match s {
                Shape::Record(def) if !def.name.is_empty() && !def.is_std() => written(&def.name),
                Shape::Enum(def) if !def.is_std() => written(&def.name),
                Shape::Pointer { raw: true, .. } => Runs::Nothing,
                Shape::Pointer { .. } if of.0 == "Pointer" => Runs::Nothing,
                Shape::Pointer { to, .. } => match self.cx.layouts.shape(to) {
                    Shape::Record(def) if def.has_counts() => {
                        self.parts_run(&def.args[0], of, depth + 1)
                    }
                    _ => self.parts_run(to, of, depth + 1),
                },
                Shape::Opaque(name) if is_function(name) => Runs::Nothing,
                Shape::Opaque(name) if self.is_brought(&Ty::Other(name.clone())) => Runs::Brought,
                Shape::Opaque(name) if of.1 == "fmt" => match self.prints_with(name) {
                    Some(tys) => {
                        let runs = tys.iter().map(|ty| self.parts_run(ty, of, depth + 1));
                        runs.max().unwrap_or(Runs::Nothing)
                    }
                    None => Runs::Something,
                },
                Shape::Opaque(_) => Runs::Something,
                _ => Runs::Nothing,
            };
            most.set(most.get().max(runs));
            runs != Runs::Something
        };
        match self.cx.layouts.holds_only(ty, &mut BTreeSet::new(), &library) {
            true => most.get(),
            false => Runs::Something,
        }
    }

    /// The types that one of the library prints with what they have for that, besides printing
    /// itself. `None` for one of which that is not known.
    fn prints_with(&self, name: &str) -> Option<Vec<Ty>> {
        let head = type_head(name);
        let path = std_path(head).unwrap_or(head);
        if self.cx.layouts.declares(head) {
            return None;
        }
        // The module is left out where nothing else is called so.
        let is = |t: &str| t == path || tail(t) == path;
        if PRINT_ALONE.iter().any(|t| is(t)) {
            return Some(Vec::new());
        }
        let (_, n) = PRINT_ARGUMENTS.iter().find(|(t, _)| is(t))?;
        type_args(name).get(..*n).map(<[Ty]>::to_vec)
    }

    /// Whether a method of a type can be code of the crate, or of somebody who is not known. That
    /// of a type parameter is for whoever brings it.
    pub(super) fn has_code_of_the_crate(&self, ty: &Ty, depth: u32) -> bool {
        !self.is_brought(ty)
            && (depth > MAX_DEPTH
                || !self.cx.layouts.holds_only(ty, &mut BTreeSet::new(), &|s| match s {
                    Shape::Record(def) => def.name.is_empty() || def.is_std(),
                    Shape::Enum(def) => def.is_std(),
                    Shape::Pointer { to, .. } => !self.has_code_of_the_crate(to, depth + 1),
                    Shape::Opaque(name) => self.is_brought(&Ty::Other(name.clone())),
                    _ => true,
                }))
    }

    /// Whether there is a type of the crate in values of this one, or one that is not known.
    fn has_own(&self, ty: &Ty, depth: u32) -> bool {
        depth > MAX_DEPTH
            || !self.cx.layouts.holds_only(ty, &mut BTreeSet::new(), &|s| match s {
                Shape::Record(def) => def.name.is_empty() || def.is_std(),
                Shape::Enum(def) => def.is_std(),
                Shape::Pointer { to, .. } => !self.has_own(to, depth + 1),
                Shape::Opaque(name) => {
                    is_function(name) || self.is_brought(&Ty::Other(name.clone()))
                }
                _ => true,
            })
    }

    /// Answer a call of such a method where nothing is known of what comes out. `None` for any
    /// other, and where code of the crate would have to be run.
    pub(super) fn over_parts(&mut self, st: &State, c: &Call) -> Option<Result<Returns, Stuck>> {
        if self.owed.is_some() || self.exact {
            return None;
        }
        let path = CalleeName::parse(&c.name);
        let ty = path.self_ty.as_ref()?;
        let (tr, methods) = OVER_PARTS.iter().find(|(tr, _)| path.is_std_trait(self.env, tr))?;
        if !methods.contains(&path.method.as_str()) {
            return None;
        }
        let of = (*tr, methods[0]);
        if let Some(other) = path.trait_args.first() {
            // What compares the parts of one type with those of another is in an `impl` that
            // may be for either.
            let same = ty_label(part_of(ty)) == ty_label(part_of(other));
            if !same && (self.has_own(ty, 0) || self.has_own(other, 0)) {
                return None;
            }
        }
        let mut run = vec![(ty, self.parts_run(ty, of, 0))];
        run.extend(path.trait_args.iter().map(|ty| (ty, self.parts_run(ty, of, 0))));
        if *tr == "Hash" {
            // What a `Hasher` of the library makes of it is never known.
            let by = path.generics.first()?;
            let runs = match self.is_hasher_of_library(by) {
                true => Runs::Nothing,
                false => self.parts_run(by, ("Hasher", "write"), 0),
            };
            let is_plain = run.iter().all(|(_, runs)| *runs == Runs::Nothing);
            if runs == Runs::Something && is_plain && path.method == "hash" {
                return self.hashed_by_ours(st, c, (ty, by));
            }
            run.push((by, runs));
        }
        let mut most = run.iter().map(|(_, runs)| *runs).max()?;
        if let (Runs::Nothing, "fmt") = (most, of.1) {
            if let Some(to) = self.sink_of(st, c.args.get(1)?) {
                // What `#[derive]` made says what it writes, where that is still to be known.
                let is_asked = to.1.plain && to.1.wrote.is_some();
                if is_asked && self.prints_by_a_body(ty.referent(), tr) {
                    most = Runs::Something;
                } else {
                    let mut st = st.clone();
                    let takes = self.counting(&st).and_then(|_| self.parts_take(&st, c, &path));
                    self.takes_or_not_known(&mut st, takes, c);
                    return Some(self.library_to(st, c, tr, to));
                }
            }
        }
        let method = path.method.as_str();
        let to = match (ty, self.cx.layouts.shape(ty)) {
            (Ty::Ref { to, .. }, _) => Some((**to).clone()),
            (_, Shape::Box(to)) => Some(to),
            _ => None,
        };
        if let (Runs::Something, "fmt" | "hash", Some(to)) = (most, method, to) {
            // A reference does as what it points at, and so does a `Box`.
            let Value::Ref(at) = self.cx.force(c.args.first()?) else { return None };
            let (_, rest) = c.name.split_once(" as ").filter(|_| *tr != "Pointer")?;
            let mut c = Call { name: format!("<{} as {rest}", ty_label(&to)), ..c.clone() };
            (*c.args.first_mut()?, *c.tys.first_mut()?) = match ty {
                Ty::Ref { .. } => (st.mem.read_target(self.cx, &at), ty.clone()),
                _ => {
                    let to = Ty::Ref { to: Box::new(to), mutable: false };
                    (Value::Ref(at.step(Step::Unbox)), to)
                }
            };
            return Some(self.dispatch(st.clone(), &c));
        }
        if most == Runs::Something {
            if !matches!(method, "fmt" | "hash") {
                return None;
            }
            let by = run.pop().filter(|_| *tr == "Hash");
            return self.runs_for_any_part(st, c, (ty, of), by);
        }
        let label = format!("{GUESSED}{}(..)", Self::short_name(&c.name));
        let takes = match most {
            Runs::Something => None,
            _ => self.counting(st).and_then(|_| self.parts_take(st, c, &path)),
        };
        match most {
            Runs::Something => None,
            Runs::Nothing => {
                let mut st = st.clone();
                self.takes_or_not_known(&mut st, takes, c);
                self.cx.begins_to_guess();
                let ret = self.cx.given(&c.ret, &label);
                st.absorb(self.cx);
                Some(Ok(vec![(st, ret)]))
            }
            Runs::Brought => {
                let (ty, _) = run.iter().find(|(_, runs)| *runs == Runs::Brought)?;
                let tr = if Some(*ty) == path.generics.first() { "Hasher" } else { tr };
                let name = format!("the `{tr}` of `{}`", ty_label(ty));
                let (args, tys, ret, lasts) = (&c.args, &c.tys, &c.ret, Lasts::Steps(takes));
                let visit =
                    Visit { name: &name, label, args, tys, ret, lasts, is_of_library: false };
                let done = self.visit(st.clone(), &visit);
                self.notes_what_is_not_printed(&path, &done);
                Some(done)
            }
        }
    }

    /// The types of the crate whose own code such a method runs for a value of this one. `None`
    /// where it can be the code of somebody else, or that of a pointer to one.
    fn run_for_parts(&self, ty: &Ty, of: (&str, &str), seen: &mut Vec<String>) -> Option<Vec<Ty>> {
        let label = ty_label(ty);
        if seen.contains(&label) || self.parts_run(ty, of, 0) == Runs::Nothing {
            return Some(Vec::new());
        }
        seen.push(label);
        // A `ManuallyDrop` of it is seen as the type itself.
        let itself = |name: &str, ty| (!self.cx.does_otherwise(name, of.0)).then(|| vec![ty]);
        let is_written = |name: &str| !name.is_empty() && self.cx.does_itself(name, of);
        let fields = |def: &RecordDef| def.fields.iter().map(|f| f.ty.clone()).collect::<Vec<_>>();
        let parts = match self.cx.layouts.shape(ty) {
            Shape::Record(def) if is_written(&def.name) => return itself(&def.name, def.ty()),
            Shape::Enum(def) if is_written(&def.name) => return itself(&def.name, def.ty()),
            Shape::Record(def) => fields(&def),
            Shape::Enum(def) => def.variants.iter().flat_map(|v| fields(&v.payload)).collect(),
            Shape::Array(to, _) | Shape::Slice(to) | Shape::Vec(to) | Shape::Box(to) => vec![to],
            Shape::Iter { elem, .. } => vec![elem],
            Shape::Pointer { to, raw: false, .. } => match self.cx.layouts.shape(&to) {
                Shape::Record(def) if def.has_counts() => vec![def.args.first()?.clone()],
                _ => vec![to],
            },
            Shape::Opaque(name) if of.1 == "fmt" => self.prints_with(&name)?,
            _ => return None,
        };
        let mut all = Vec::new();
        for ty in parts {
            all.extend(self.run_for_parts(&ty, of, seen)?);
        }
        Some(all)
    }

    /// Print or hash a value of the library with what the crate has for its parts. Each of those
    /// is run for any value of its type, and as often as you like. A `Hasher` of the crate is
    /// called for the other parts too.
    fn runs_for_any_part(
        &mut self,
        st: &State,
        c: &Call,
        (ty, of): (&Ty, (&str, &str)),
        by: Option<(&Ty, Runs)>,
    ) -> Option<Result<Returns, Stuck>> {
        let ([_, to], [_, to_ty]) = (&c.args[..], &c.tys[..]) else { return None };
        let parts = self.run_for_parts(ty, of, &mut Vec::new())?;
        let (by_ours, by_brought) = match by {
            Some((by, Runs::Something)) => (Some(by), false),
            Some((_, runs)) => (None, runs == Runs::Brought),
            None => (None, false),
        };
        let sink = match of.1 {
            "fmt" => self.sink_of(st, to),
            _ => None,
        };
        // What they are given to write to. Nothing is known of a `Formatter` that is not for a
        // text, and of a `Hasher` only if it is of the crate.
        let out = match (&sink, by) {
            (_, Some(_)) => to.clone(),
            (Some(_), None) => Value::Ref(self.any_sink()),
            (None, None) => Value::Unknown,
        };
        let mut calls = match by_ours {
            Some(by) => self.writes_to_ours(c, (ty, by))?,
            None => Vec::new(),
        };
        let method = match by {
            Some((by, _)) => format!("std::hash::Hash>::hash::<{}>", ty_label(by)),
            None => format!("std::fmt::{}>::fmt", of.0),
        };
        calls.extend(parts.iter().map(|part| Call {
            name: format!("<{} as {method}", ty_label(part)),
            args: vec![Value::Unknown, out.clone()],
            tys: vec![Ty::Ref { to: Box::new(part.clone()), mutable: false }, to_ty.clone()],
            ret: c.ret.clone(),
            depth: c.depth,
        }));
        let mut st = st.clone();
        if let Some((at, _)) = &sink {
            if let Err(why) = self.writes(&mut st, at, None) {
                return Some(Err(why));
            }
        }
        let n = if by_ours.is_some() { 2 } else { 1 };
        let who = format!("the `{}` of `{}`", of.0, ty_label(ty));
        let gave = match self.call_often(&mut st, (&c.args[..n], &c.tys[..n]), &calls, &who) {
            Ok(gave) => gave,
            Err(why) => return Some(Err(why)),
        };
        if by_brought {
            // What the library writes itself goes to one that came with a type.
            let (by, _) = by?;
            let (name, label) = (format!("the `Hasher` of `{}`", ty_label(by)), GUESSED.into());
            let (args, tys, ret, lasts) = (&c.args, &c.tys, &c.ret, Lasts::Steps(None));
            let visit = Visit { name: &name, label, args, tys, ret, lasts, is_of_library: false };
            return Some(self.visit(st, &visit));
        }
        // To write to a text works always, so an error can only be one of a part.
        let works = |(st, v): &(State, Value)| match self.cx.force(v) {
            Value::Enum(e) => e.is(1).is_some_and(|fails| self.never(smt::and(st.path, fails))),
            _ => false,
        };
        let ret = match sink {
            Some(_) if gave.iter().all(works) => {
                self.construct("Ok", vec![Value::unit()], Some(&c.ret))?
            }
            _ => self.cx.given(&c.ret, &format!("{GUESSED}{}(..)", Self::short_name(&c.name))),
        };
        st.absorb(self.cx);
        Some(Ok(vec![(st, ret)]))
    }

    /// Print some values one after another, as long as there is no error, and give each state in
    /// which that ends.
    pub(super) fn print_all(
        &mut self,
        st: State,
        all: &[Printed],
        ret: &Ty,
        depth: u32,
    ) -> Result<Vec<State>, Stuck> {
        let to = Ty::Other("std::fmt::Formatter<'_>".into());
        // Nothing is known of what is written to.
        let out = Target::At(Loc::slot(self.cx.outside(Value::Unknown)));
        let (mut going, mut done) = (vec![st], Vec::new());
        for p in all {
            if self.parts_run(&p.ty, (&p.with, "fmt"), 0) == Runs::Nothing {
                continue;
            }
            let call = Call {
                name: format!("<{} as std::fmt::{}>::fmt", ty_label(&p.ty), p.with),
                args: vec![p.at.clone(), Value::Ref(out.clone())],
                ret: ret.clone(),
                depth,
                tys: vec![
                    Ty::Ref { to: Box::new(p.ty.clone()), mutable: false },
                    Ty::Ref { to: Box::new(to.clone()), mutable: true },
                ],
            };
            if p.after_text {
                let fails = self.cx.given(&Ty::Bool, "the writer fails");
                let Value::Bool(fails) = self.cx.force(&fails) else {
                    return Err(format!("whether `{}` is called is not known", call.name));
                };
                for st in &mut going {
                    let mut stops = st.clone();
                    stops.assume(fails);
                    st.assume(smt::not(fails));
                    done.push(stops);
                }
            }
            for st in std::mem::take(&mut going) {
                for (st, wrote) in self.dispatch(st, &call)? {
                    let Value::Enum(e) = self.cx.force(&wrote) else {
                        return Err(format!("`{}` gives a value that is not known", call.name));
                    };
                    let failed = e.is(1).ok_or("whether something was printed is not known")?;
                    let (mut stops, mut goes_on) = (st.clone(), st);
                    stops.assume(failed);
                    goes_on.assume(smt::not(failed));
                    done.extend(Some(stops).filter(|st| !self.never(st.path)));
                    going.extend(Some(goes_on).filter(|st| !self.never(st.path)));
                }
            }
        }
        done.append(&mut going);
        Ok(done)
    }
}
