//! What runs when a value is dropped.
//!
//! A dump prints `drop(_2)` whether dropping `_2` does nothing or runs a destructor
//! that panics. The type decides: its own `Drop` runs first, then each field's in
//! order. A type whose fields are not known is refused, since a no-op there would hide
//! whatever its destructor does.

use crate::mir::exec::layout::{Shape, ty_label};
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::state::{Frame, State};
use crate::mir::exec::value::{Index, Iter, Step, Target, Value, constant};
use crate::mir::link::Bindings;
use crate::mir::parse::path::{std_path, type_args, type_head};
use crate::mir::parse::{Place, Ty};
use crate::smt;

use std::collections::BTreeSet;

/// The most elements of a sequence that are dropped one by one.
const MAX_DROPPED: u64 = 16;

/// The standard library's types that own nothing but their arguments. Dropping one
/// drops those and does nothing else.
const TRANSPARENT: [&str; 61] = [
    "slice::Iter",
    "slice::IterMut",
    "slice::Chunks",
    "slice::ChunksMut",
    "slice::ChunksExact",
    "slice::ChunksExactMut",
    "slice::Windows",
    "array::IntoIter",
    "vec::IntoIter",
    // What it was made of is out of the `Vec` by then.
    "vec::Drain",
    "array::TryFromSliceError",
    "option::IntoIter",
    "result::IntoIter",
    "iter::Once",
    "iter::RepeatN",
    "iter::Copied",
    "iter::Cloned",
    "iter::Enumerate",
    "iter::Rev",
    "iter::Skip",
    "iter::Take",
    "iter::StepBy",
    "iter::Map",
    "iter::Filter",
    "iter::FilterMap",
    "iter::TakeWhile",
    "iter::SkipWhile",
    "iter::Zip",
    "iter::Chain",
    "ops::RangeFrom",
    "ops::RangeTo",
    "num::Wrapping",
    "marker::PhantomData",
    "hash::BuildHasherDefault",
    "hash::RandomState",
    "fmt::Arguments",
    "fmt::Error",
    "str::Utf8Error",
    "str::ParseBoolError",
    "str::Chars",
    "str::CharIndices",
    "str::Bytes",
    "str::Lines",
    "str::SplitWhitespace",
    "str::SplitAsciiWhitespace",
    "num::ParseIntError",
    "num::ParseFloatError",
    "num::TryFromIntError",
    "char::CharTryFromError",
    "char::ParseCharError",
    "char::TryFromCharError",
    "char::DecodeUtf16Error",
    "string::FromUtf16Error",
    "cell::BorrowError",
    "cell::BorrowMutError",
    "alloc::LayoutError",
    "net::AddrParseError",
    "time::SystemTime",
    "time::SystemTimeError",
    "time::TryFromFloatSecsError",
    "convert::Infallible",
];

/// More of them, that hold any number of what they are of or share it.
const HOLDERS: [&str; 19] = [
    "collections::BTreeMap",
    "collections::BTreeSet",
    "collections::BinaryHeap",
    "collections::HashMap",
    "collections::HashSet",
    "collections::LinkedList",
    "collections::VecDeque",
    "borrow::Cow",
    "cell::Cell",
    "cell::OnceCell",
    "cell::RefCell",
    "cell::UnsafeCell",
    "rc::Rc",
    "rc::Weak",
    "sync::Arc",
    "sync::Mutex",
    "sync::OnceLock",
    "sync::RwLock",
    "sync::Weak",
];

/// Those of the library that have no arguments and are nothing but what they are made of: two
/// are the same where that is, and one that is dropped only frees it.
const PLAIN: [&str; 17] = [
    "alloc::Layout",
    "any::TypeId",
    "ffi::CStr",
    "ffi::CString",
    "ffi::OsStr",
    "ffi::OsString",
    "io::ErrorKind",
    "net::IpAddr",
    "net::Ipv4Addr",
    "net::Ipv6Addr",
    "net::SocketAddr",
    "net::SocketAddrV4",
    "net::SocketAddrV6",
    "path::Path",
    "path::PathBuf",
    "thread::ThreadId",
    "time::Instant",
];

/// Whether a type that the crate does not declare is one of [`PLAIN`].
pub(super) fn is_plain(ty: &Ty) -> bool {
    matches!(ty, Ty::Other(name) if is_among(&PLAIN, name))
}

/// Whether a path is that of one of these. The dump leaves the module out when nothing shares
/// the name.
fn is_among(these: &[&str], path: &str) -> bool {
    let path = std_path(path).unwrap_or(path);
    these.iter().any(|t| *t == path || t.rsplit("::").next() == Some(path))
}

/// How the type of a closure prints.
pub(super) const CLOSURE: &str = "{closure@";

pub(crate) const FREED: &str = "what was freed is freed again";

/// What is run when a value is dropped.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Runs {
    Nothing,
    /// If anything, then what came with a type parameter.
    Brought,
    /// A destructor that is known, or what stands behind a `dyn`.
    Something,
}

impl<'a> Machine<'_, 'a> {
    /// Whether dropping a value of this type runs any code.
    pub(crate) fn needs_drop(&self, ty: &Ty) -> Result<bool, Stuck> {
        self.dropped(ty).map(|runs| runs != Runs::Nothing)
    }

    /// What dropping a value of this type runs.
    pub(super) fn dropped(&self, ty: &Ty) -> Result<Runs, Stuck> {
        self.glue_of(ty, &mut BTreeSet::new(), false)
    }

    /// Whether dropping a value of this type does more than to count the `Rc`s in it.
    pub(super) fn drops_more_than_counts(&self, ty: &Ty) -> Result<bool, Stuck> {
        self.glue_of(ty, &mut BTreeSet::new(), true).map(|runs| runs != Runs::Nothing)
    }

    /// `inside` is for what is in an `Rc`, and not for that it is one less then.
    fn glue_of(&self, ty: &Ty, seen: &mut BTreeSet<String>, inside: bool) -> Result<Runs, Stuck> {
        // What is in a `ManuallyDrop` or a `MaybeUninit` is not dropped with it.
        if self.cx.layouts.wrapped(ty).is_some() || self.cx.layouts.atomic(ty).is_some() {
            return Ok(Runs::Nothing);
        }
        // A recursive type owns nothing its first occurrence does not.
        if !seen.insert(ty_label(ty)) {
            return Ok(Runs::Nothing);
        }
        let any = |tys: Vec<Ty>, seen: &mut BTreeSet<String>| {
            let mut most = Runs::Nothing;
            for t in tys {
                most = most.max(self.glue_of(&t, seen, inside)?);
                if most == Runs::Something {
                    break;
                }
            }
            Ok(most)
        };
        match self.cx.layouts.counted(ty) {
            Some(_) if !inside => return Ok(Runs::Something),
            Some(of) if of.weak => return Ok(Runs::Nothing),
            Some(of) => return any(vec![of.of], seen),
            None => {}
        }
        if self.is_brought(ty) {
            return Ok(Runs::Brought);
        }
        let label = ty_label(ty);
        if label.starts_with(CLOSURE) {
            let held = self.captured(&label);
            return any(held.ok_or_else(|| format!("drop of `{label}` is not modelled"))?, seen);
        }
        if matches!(ty, Ty::Other(_)) && self.destructor(ty)?.is_some() {
            return Ok(Runs::Something);
        }
        match self.cx.layouts.shape(ty) {
            Shape::Int(_) | Shape::Float(_) | Shape::Bool | Shape::Str => Ok(Runs::Nothing),
            Shape::String | Shape::Pointer { .. } | Shape::Iter { .. } | Shape::Chars => {
                Ok(Runs::Nothing)
            }
            Shape::Record(def) => any(def.fields.iter().map(|f| f.ty.clone()).collect(), seen),
            Shape::Enum(def) => {
                let fields = def.variants.iter().flat_map(|v| &v.payload.fields);
                any(fields.map(|f| f.ty.clone()).collect(), seen)
            }
            Shape::Array(t, _) | Shape::Slice(t) | Shape::Vec(t) | Shape::Box(t) => {
                any(vec![t], seen)
            }
            // A function, or a pointer to one.
            Shape::Opaque(name) if is_function(&name) => Ok(Runs::Nothing),
            Shape::Opaque(_) if self.cx.layouts.guard(ty).is_some() => Ok(Runs::Something),
            // `<S<T> as Tr>::Item` where that is `T`.
            Shape::Opaque(name) if self.is_brought(&Ty::Other(name.clone())) => Ok(Runs::Brought),
            // The value has to say what is there. An `impl Tr` is an argument's type or that of
            // what a function of the crate returned.
            Shape::Opaque(name) if name.starts_with("dyn ") || name.starts_with("impl ") => {
                Ok(Runs::Something)
            }
            Shape::Opaque(name) => match self.owned_by_std(ty) {
                Some(args) => any(args, seen),
                None => match self.outside(&name) {
                    Some(args) if any(args.clone(), seen)? != Runs::Something => Ok(Runs::Brought),
                    _ => Err(format!("drop of `{name}` is not modelled")),
                },
            },
        }
    }

    /// The arguments of a [`TRANSPARENT`] type, or `None` for any other.
    pub(super) fn owned_by_std(&self, ty: &Ty) -> Option<Vec<Ty>> {
        match ty {
            Ty::U128 | Ty::I128 | Ty::Never => Some(Vec::new()),
            Ty::Other(name) => {
                let head = type_head(name);
                if self.cx.layouts.declares(head) {
                    return None;
                }
                let path = std_path(head).unwrap_or(head);
                // What `format!` is made of, which borrows what is printed.
                if path.starts_with("fmt::rt::") {
                    return Some(Vec::new());
                }
                let known = [&TRANSPARENT[..], &HOLDERS, &PLAIN].iter().any(|t| is_among(t, path));
                known.then(|| {
                    let mut args = type_args(name);
                    // `array::IntoIter<u8, 2>`: the length is not a type.
                    if path == "array::IntoIter" || path == "IntoIter" {
                        args.truncate(1);
                    }
                    args
                })
            }
            _ => None,
        }
    }

    /// The arguments of a type of another crate that borrows nothing, as far as it says. Dropping
    /// one can only do what is known to that crate, or to who made the value.
    fn outside(&self, name: &str) -> Option<Vec<Ty>> {
        self.is_loose(name, false, 0).then(|| type_args(name))
    }

    fn destructor(&self, ty: &Ty) -> Result<Option<(usize, Bindings)>, Stuck> {
        self.env
            .destructor(&self.cx.layouts, ty)
            .map_err(|why| format!("drop of `{}` is not modelled: {why}", ty_label(ty)))
    }

    /// Whether a type implements `Drop` itself.
    pub(crate) fn needs_drop_of_its_own(&self, name: &str) -> Result<bool, Stuck> {
        Ok(self.destructor(&Ty::Other(name.into()))?.is_some())
    }

    pub(crate) fn drop_place(
        &mut self,
        frame: &Frame<'a>,
        st: State,
        place: &Place,
    ) -> Result<Vec<State>, Stuck> {
        let ty = self
            .place_ty(frame, place)
            .ok_or_else(|| "drop of a value whose type is not known".to_string())?;
        if self.cx.minds_owners() {
            if let Some(at) = self.locate(frame, &st, place) {
                self.not_freed(&st, &st.mem.held_target(self.cx, &at), Some(&ty), FREED);
            }
        }
        if !ty_label(&ty).starts_with(CLOSURE) && !self.needs_drop(&ty)? {
            let mut st = st;
            if self.cx.drains.get() {
                if let Some(at) = self.locate(frame, &st, place) {
                    let v = st.mem.read_target(self.cx, &at);
                    self.end_drains(&mut st, &ty, &v)?;
                }
            }
            return Ok(vec![st]);
        }
        let at = self
            .locate(frame, &st, place)
            .ok_or_else(|| format!("drop of `{}` is not modelled", ty_label(&ty)))?;
        self.drop_value(st, &at, &ty, frame.depth)
    }

    /// Every `Vec` that something in this value was draining is what is left of it, now that
    /// the value is dropped. One that is not found here stays unknown.
    fn end_drains(&self, st: &mut State, ty: &Ty, v: &Value) -> Result<(), Stuck> {
        if !self.cx.drains.get() || self.cx.layouts.wrapped(ty).is_some() {
            return Ok(());
        }
        match (self.cx.force(v), self.cx.layouts.shape(ty)) {
            (Value::Iter(it), _) => self.end_drain(st, &it),
            (Value::Record(_, parts), Shape::Record(def)) => {
                let mut parts = parts.iter().zip(&def.fields);
                parts.try_for_each(|(v, f)| self.end_drains(st, &f.ty, v))
            }
            (Value::Enum(e), Shape::Enum(def)) => {
                let tag = e.tag.and_then(|t| constant(self.cx.settled(t)));
                let Some(tag) = tag.map(|t| t as u32) else { return Ok(()) };
                let (Some(parts), Some(variant)) =
                    (e.payload.get(&tag), def.variants.get(tag as usize))
                else {
                    return Ok(());
                };
                let mut parts = parts.iter().zip(&variant.payload.fields);
                parts.try_for_each(|(v, f)| self.end_drains(st, &f.ty, v))
            }
            (Value::Boxed(held), Shape::Box(to)) => self.end_drains(st, &to, &held),
            _ => Ok(()),
        }
    }

    /// The same for an iterator that is dropped, or that a consumer went through.
    pub(crate) fn end_drain(&self, st: &mut State, it: &Iter) -> Result<(), Stuck> {
        let mut all = Vec::new();
        it.each_drained(&mut |left| all.push(left.clone()));
        for left in all {
            let put = st.mem.write_target(self.cx, &left.at, left.rest.clone());
            put.map_err(|_| "`Vec::drain` on a receiver that could not be followed".to_string())?;
        }
        Ok(())
    }

    /// What a value that was dropped owned is not there any more.
    pub(crate) fn freed_by_drop(&self, frame: &Frame<'a>, st: &mut State, place: &Place) {
        if !self.cx.minds_owners() {
            return;
        }
        let ty = self.place_ty(frame, place);
        let certain = ty.as_ref().is_some_and(|t| !self.cx.layouts.keeps_some(t));
        let at = self.locate(frame, st, place);
        let v = at.map_or(Value::Unknown, |at| st.mem.held_target(self.cx, &at));
        st.mem.free(self.cx, &v, ty.as_ref(), smt::truth(true), certain);
    }

    /// Drop the value at a place, giving the state on every path through its
    /// destructors.
    pub(crate) fn drop_value(
        &mut self,
        st: State,
        at: &Target,
        ty: &Ty,
        depth: u32,
    ) -> Result<Vec<State>, Stuck> {
        if ty_label(ty).starts_with(CLOSURE) {
            return self.drop_closure(st, at, depth);
        }
        match self.dropped(ty)? {
            Runs::Nothing => return Ok(vec![st]),
            Runs::Brought => return Ok(vec![self.drop_brought(st, ty)]),
            Runs::Something => {}
        }
        if let Some(of) = self.cx.layouts.counted(ty) {
            return self.drop_shared(st, at, &of, depth);
        }
        let mut states = vec![st];
        if let Some((i, bound)) = self.destructor(ty)? {
            let f = self.env.instance(i, bound);
            let mut out = Vec::new();
            for st in states {
                let args = vec![Value::Ref(at.clone())];
                self.gives(&st, i, f, &args);
                let done = self.run_function(f, args, st, depth)?;
                out.extend(done.into_iter().map(|(st, _)| st));
            }
            states = out;
        }
        let parts =
            |fields: &[crate::mir::exec::layout::Field], at: &Target| -> Vec<(Target, Ty)> {
                let part = |(i, f): (usize, &crate::mir::exec::layout::Field)| {
                    (at.step(Step::Field(i as u32)), f.ty.clone())
                };
                fields.iter().enumerate().map(part).collect()
            };
        match self.cx.layouts.shape(ty) {
            Shape::Record(def) => self.drop_all(states, &parts(&def.fields, at), depth),
            Shape::Box(inner) => self.drop_all(states, &[(at.step(Step::Unbox), inner)], depth),
            Shape::Enum(def) => {
                let mut out = Vec::new();
                for st in states {
                    let Value::Enum(e) = st.mem.read_target(self.cx, at) else {
                        return Err(format!("drop of `{}` is not modelled", ty_label(ty)));
                    };
                    for (k, v) in def.variants.iter().enumerate() {
                        let k = k as u32;
                        if !e.admits(k) {
                            continue;
                        }
                        let is = e.is(k).ok_or("drop of an enum whose variant is not known")?;
                        let mut arm = st.clone();
                        arm.assume(is);
                        let fields = parts(&v.payload.fields, &at.step(Step::Payload(k)));
                        out.extend(self.drop_all(vec![arm], &fields, depth)?);
                    }
                }
                Ok(out)
            }
            Shape::Array(elem, _) | Shape::Vec(elem) | Shape::Slice(elem) => {
                let mut out = Vec::new();
                for st in states {
                    let len = self.length(&st, at).map(|l| self.cx.settled(l));
                    let Some(n) = len.and_then(constant).filter(|n| *n <= MAX_DROPPED) else {
                        if self.drops_more_than_counts(&elem)? {
                            let ty = ty_label(ty);
                            return Err(format!("drop of `{ty}` is not modelled at this length"));
                        }
                        let mut st = st;
                        let some = len.map_or(smt::truth(true), |n| smt::not(smt::eq_const(n, 0)));
                        self.counts_change(&mut st, &[Value::Ref(at.clone())], some);
                        out.push(st);
                        continue;
                    };
                    let each = (0..n).map(|k| (at.step(Step::Elem(Index::At(k))), elem.clone()));
                    out.extend(self.drop_all(vec![st], &each.collect::<Vec<_>>(), depth)?);
                }
                Ok(out)
            }
            Shape::Opaque(name) => {
                let mut out = Vec::new();
                for st in states {
                    match self.cx.force(&st.mem.read_target(self.cx, at)) {
                        Value::Brought(_) => out.push(self.drop_brought(st, ty)),
                        Value::Guard(g) => {
                            let mut st = st;
                            self.gives_back(&mut st, &g)?;
                            out.push(st);
                        }
                        Value::Cell(at) => {
                            let of = self.cx.layouts.cell(ty).map(|c| c.content());
                            let lost = || format!("drop of `{name}` is not modelled");
                            let (mut st, of) = (st, of.ok_or_else(lost)?);
                            self.look_in(&mut st, &at).ok_or_else(lost)?;
                            out.extend(self.drop_value(st, &at, &of, depth)?);
                        }
                        v if self.inert(&v) => out.push(st),
                        Value::Unknown if self.is_table(ty) => {
                            let mut st = st;
                            if !self.drops_unseen(&mut st, &Value::Ref(at.clone()), ty) {
                                return Err(format!("drop of `{name}` is not modelled"));
                            }
                            out.push(st);
                        }
                        Value::Closure(..) => out.extend(self.drop_closure(st, at, depth)?),
                        Value::Iter(it) => out.extend(self.drop_items(st, &it, &name, depth)?),
                        _ => return Err(format!("drop of `{name}` is not modelled")),
                    }
                }
                Ok(out)
            }
            _ => Ok(states),
        }
    }

    /// Drop the items that an iterator owns and did not give, the first one first.
    fn drop_items(
        &mut self,
        mut st: State,
        it: &Iter,
        name: &str,
        depth: u32,
    ) -> Result<Vec<State>, Stuck> {
        let unknown = || format!("drop of `{name}` is not modelled");
        if !it.functions().iter().all(|f| self.inert(f)) {
            return Err(unknown());
        }
        self.end_drain(&mut st, it)?;
        let mut states = vec![st];
        for (is, v, ty) in it.items_left(self.cx) {
            let (is, ty) = is.zip(ty).ok_or_else(unknown)?;
            let mut out = Vec::new();
            for st in states {
                let mut given = st.clone();
                given.assume(smt::not(is));
                let mut left = st;
                left.assume(is);
                out.extend(Some(given).filter(|st| smt::truth_of(st.path) != Some(false)));
                if smt::truth_of(left.path) != Some(false) {
                    out.extend(self.drop_loose(left, v.clone(), &ty, depth)?);
                }
            }
            states = out;
        }
        Ok(states)
    }

    /// Whether dropping a value is known to run nothing.
    pub(crate) fn inert(&self, v: &Value) -> bool {
        let undeclared = |name: &str| self.needs_drop_of_its_own(name) == Ok(false);
        match self.cx.force(v) {
            Value::Word(..) | Value::Float(_) | Value::Bool(_) => true,
            Value::Ref(_) | Value::Fn(_) => true,
            Value::Record(def, _) if def.is_shared() => false,
            Value::Record(def, vs) => undeclared(&def.name) && vs.iter().all(|v| self.inert(v)),
            Value::Enum(e) => {
                undeclared(&e.def.name) && e.payload.values().flatten().all(|v| self.inert(v))
            }
            Value::Seq(s) => self.needs_drop(&s.elem) == Ok(false),
            Value::Boxed(v) => self.inert(&v),
            // It is freed, and what it owned is not in sight.
            Value::Owned(..) => false,
            Value::Closure(ty, vs) => self.is_inert_closure(&ty, &vs),
            _ => false,
        }
    }

    pub(super) fn drop_all(
        &mut self,
        mut states: Vec<State>,
        parts: &[(Target, Ty)],
        depth: u32,
    ) -> Result<Vec<State>, Stuck> {
        for (at, ty) in parts {
            let mut out = Vec::new();
            for st in states {
                out.extend(self.drop_value(st, at, ty, depth)?);
            }
            states = out;
        }
        Ok(states)
    }

    /// Drop a value that is in no place of its own.
    pub(crate) fn drop_loose(
        &mut self,
        st: State,
        value: Value,
        ty: &Ty,
        depth: u32,
    ) -> Result<Vec<State>, Stuck> {
        if !self.needs_drop(ty)? {
            let mut st = st;
            self.end_drains(&mut st, ty, &value)?;
            return Ok(vec![st]);
        }
        let at = Target::At(crate::mir::exec::value::Loc::slot(self.cx.outside(value)));
        self.drop_value(st, &at, ty, depth)
    }
}

/// Whether a type is that of a function: `unsafe fn(u8) -> u8`, or `fn() -> T {T::new}`.
pub(super) fn is_function(name: &str) -> bool {
    // `for<'a> fn(&'a u8)`
    let name = match name.strip_prefix("for<") {
        Some(rest) => rest.split_once("> ").map_or("", |(_, rest)| rest),
        None => name,
    };
    let name = name.strip_prefix("unsafe ").unwrap_or(name);
    let name = match name.strip_prefix("extern \"") {
        Some(rest) => rest.split_once("\" ").map_or("", |(_, rest)| rest),
        None => name,
    };
    name.starts_with("fn(")
}
