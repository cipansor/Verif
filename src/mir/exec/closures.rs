//! What a closure took with it: where that lives between two calls, and who drops it.
//!
//! The MIR has a body for a closure, which gets the closure or a reference to it. What the
//! compiler adds around that is not in the dump: a closure that is called for the last time by
//! `call_once`, or was given to a function of the library, is dropped with all that it owns.

use crate::mir::exec::call::{Call, Returns};
use crate::mir::exec::callee::CalleeName;
use crate::mir::exec::destructor::Runs;
use crate::mir::exec::layout::ty_label;
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::state::State;
use crate::mir::exec::value::{Elements, EnumValue, Iter, Loc, Owner, Step, Target, Value};
use crate::mir::parse::Ty;
use crate::mir::parse::path::{split_last, std_path, tail, type_head};
use crate::smt::{self, Pred};
use std::borrow::Cow;

/// The functions that put a value somewhere or give it back as it is, by the type or module
/// they are in. Every other one that is given a closure calls it, and then drops it.
const STORES: [(&str, &[&str]); 13] = [
    ("Box", &["new"]),
    ("Vec", &["push", "insert"]),
    ("Option", &["insert", "replace", "get_or_insert"]),
    ("ManuallyDrop", &["new"]),
    ("MaybeUninit", &["new", "write"]),
    ("mem", &["drop", "forget", "replace"]),
    ("iter", &["once"]),
    ("ptr", &["write"]),
    ("Cell", &["new", "set", "replace"]),
    ("RefCell", &["new", "replace"]),
    ("UnsafeCell", &["new"]),
    ("Rc", &["new"]),
    ("Arc", &["new"]),
];

/// Those that do so with a value which is no closure, and those whose model drops what it does
/// not keep. Every other one that is given a value with a destructor is taken to drop it.
const KEEPS: [(&str, &[&str]); 18] = [
    ("Box", &["pin", "into_raw", "leak", "into_inner"]),
    ("Vec", &["into_boxed_slice", "leak"]),
    ("String", &["into_bytes", "into_boxed_str", "from_utf8", "from_utf8_unchecked"]),
    ("array", &["map"]),
    ("slice", &["into_vec"]),
    ("boxed", &["box_assume_init_into_vec_unsafe"]),
    ("ptr", &["write_unaligned", "write_volatile", "replace"]),
    ("NonNull", &["write", "write_unaligned", "write_volatile", "replace"]),
    ("mem", &["swap", "transmute"]),
    ("convert", &["identity"]),
    ("hint", &["black_box"]),
    ("Cell", &["into_inner"]),
    ("RefCell", &["into_inner"]),
    ("UnsafeCell", &["into_inner"]),
    ("Ref", &["map"]),
    ("RefMut", &["map"]),
    ("Rc", &["try_unwrap", "into_inner", "unwrap_or_clone"]),
    ("Arc", &["try_unwrap", "into_inner", "unwrap_or_clone"]),
];

/// The traits whose methods hand on what they get, or give it to an iterator, which says itself
/// what it drops.
const HANDS_ON: [&str; 15] = [
    "Iterator",
    "IntoIterator",
    "DoubleEndedIterator",
    "Extend",
    "FromIterator",
    "From",
    "Into",
    "TryFrom",
    "TryInto",
    "Try",
    "Add",
    "FromResidual",
    "FnOnce",
    "FnMut",
    "Fn",
];

/// The traits whose methods are answered for an iterator.
const ITERATES: [&str; 4] =
    ["Iterator", "IntoIterator", "DoubleEndedIterator", "ExactSizeIterator"];
/// How deep a function is looked for in what a call gives back.
const MAX_IN: u32 = 8;

/// Whether a type is that of a closure.
pub(super) fn is_closure(ty: &Ty) -> bool {
    ty_label(ty).starts_with("{closure@")
}

impl<'a> Machine<'_, 'a> {
    /// The type of a closure that is a value of its own, or is in a box, and what it holds.
    pub(super) fn closure_in(&self, v: &Value) -> Option<(String, Vec<Value>)> {
        match self.cx.force(v) {
            Value::Closure(ty, held) => Some((ty.to_string(), held)),
            Value::Boxed(v) => self.closure_in(&v),
            _ => None,
        }
    }

    /// Whether the body of a closure gets a `&mut` to it, and so can change what it holds.
    pub(super) fn can_change(&self, ty: &str) -> bool {
        let first = self.env.closure_body(ty).ok().and_then(|f| f.ty_of(f.arg_locals[0]).cloned());
        matches!(first, None | Some(Ty::Ref { mutable: true, .. }))
    }

    /// The same closure in a place of its own, where one call finds what the last one left. One
    /// that holds nothing but references writes through them.
    pub(super) fn in_a_place(&self, f: Value) -> Value {
        let is_ref = |v: &Value| matches!(self.cx.force(v), Value::Ref(_));
        match self.closure_in(&f) {
            Some((ty, held)) if !held.iter().all(is_ref) && self.can_change(&ty) => {
                Value::Ref(Target::At(Loc::slot(self.cx.outside(f))))
            }
            _ => f,
        }
    }

    /// A call with each closure that it is given in such a place.
    pub(super) fn with_places<'c>(&self, c: &'c Call) -> Cow<'c, Call> {
        let placed: Vec<Value> = c.args.iter().map(|v| self.in_a_place(v.clone())).collect();
        match placed == c.args {
            true => Cow::Borrowed(c),
            false => Cow::Owned(Call { args: placed, ..c.clone() }),
        }
    }

    /// Another iterator like this one, as `clone` makes it. `None` where something that it owns
    /// may have a `clone` of its own.
    pub(super) fn clone_iter(&self, st: &State, mut it: Iter) -> Option<Iter> {
        match &mut it {
            Iter::Elements { of: Elements::Owned(s), .. } if !self.copies(&s.elem) => return None,
            Iter::Queue(q) if !q.items.iter().all(|(_, v)| self.is_its_own_clone(v)) => {
                return None;
            }
            Iter::Elements { of: Elements::Drained(..), .. } | Iter::At(_) => return None,
            Iter::Pieces(p) => p.sought = self.clone_function(st, &p.sought)?,
            _ => {}
        }
        if let Some(f) = it.closure_mut() {
            *f = self.clone_function(st, f)?;
        }
        for i in it.asks_mut().into_iter().flatten() {
            *i = self.clone_iter(st, i.clone())?;
        }
        Some(it)
    }

    /// The same for what the library makes of an iterator that is run: each part is cloned.
    pub(super) fn clone_walker(&self, st: &State, v: &Value) -> Option<Value> {
        let each = |vs: &[Value]| vs.iter().map(|v| self.clone_walker(st, v)).collect();
        Some(match self.cx.force(v) {
            Value::Record(def, parts) if def.is_walker() => {
                let parts: Option<Vec<Value>> = each(&parts);
                Value::Record(def, parts?)
            }
            Value::Enum(e) if e.def.is_std() => {
                let there = e.payload.iter().filter(|(k, _)| e.admits(**k));
                let payload = there.map(|(k, held)| Some((*k, each(held)?)));
                Value::Enum(EnumValue { payload: payload.collect::<Option<_>>()?, ..e.clone() })
            }
            Value::Iter(it) => Value::Iter(Box::new(self.clone_iter(st, *it)?)),
            Value::Closure(ty, held) if self.clones_closure(&ty, &held) => Value::Closure(ty, held),
            v if self.is_its_own_clone(&v) => v,
            _ => return None,
        })
    }

    /// Whether a clone of a closure holds the same.
    fn clones_closure(&self, ty: &str, held: &[Value]) -> bool {
        match self.captured(ty) {
            Some(tys) => tys.iter().all(|ty| self.copies(ty)),
            None => held.iter().all(|v| self.is_its_own_clone(v)),
        }
    }

    /// The same for what an iterator calls. A closure goes on by itself from here.
    fn clone_function(&self, st: &State, f: &Value) -> Option<Value> {
        let is_ref = matches!(self.cx.force(f), Value::Ref(_));
        let of = self.follow(st, f);
        let Some((ty, held)) = self.closure_in(&of) else {
            return (is_ref || self.is_its_own_clone(&of)).then(|| f.clone());
        };
        // Nobody has a clone of a `&mut`, so one that leads to such a closure was made here.
        if is_ref && !self.can_change(&ty) {
            return Some(f.clone());
        }
        self.clones_closure(&ty, &held).then(|| self.in_a_place(of))
    }

    /// Whether a value says that a clone of it is the same.
    fn is_its_own_clone(&self, v: &Value) -> bool {
        match self.cx.force(v) {
            Value::Word(..) | Value::Bool(_) | Value::Float(_) | Value::Ref(_) => true,
            Value::Fn(_) => true,
            Value::Record(def, parts) if def.name.is_empty() => {
                parts.iter().all(|v| self.is_its_own_clone(v))
            }
            Value::Record(def, _) => self.copies(&def.ty()),
            Value::Enum(e) => self.copies(&e.def.ty()),
            _ => false,
        }
    }

    /// `f()` of an `F: FnOnce()`. A body that gets a reference leaves the closure to whoever
    /// called it, and here that is nobody else.
    pub(super) fn call_once(
        &mut self,
        st: State,
        f: Value,
        depth: u32,
        call: impl FnOnce(&mut Self, State, Value) -> Result<Returns, Stuck>,
    ) -> Result<Returns, Stuck> {
        let lent = self.closure_in(&f).is_some_and(|(ty, _)| {
            let body = self.env.closure_body(&ty);
            body.is_ok_and(|b| b.ty_of(b.arg_locals[0]).is_some_and(Ty::is_ref))
        });
        if !lent {
            return call(self, st, f);
        }
        let mut at = Target::At(Loc::slot(self.cx.outside(f)));
        let mut out = Vec::new();
        for (st, v) in call(self, st, Value::Ref(at.clone()))? {
            while let Value::Boxed(_) = st.mem.read_target(self.cx, &at) {
                at = at.step(Step::Unbox);
            }
            let mut st = st;
            let held = st.mem.read_target(self.cx, &at);
            self.takes_for_closure(&mut st, &held);
            for mut st in self.drop_closure(st, &at, depth)? {
                let held = st.mem.held_target(self.cx, &at);
                st.mem.free(self.cx, &held, None, smt::truth(true), true);
                out.push((st, v.clone()));
            }
        }
        Ok(out)
    }

    /// Keep the types of what a closure is made of.
    pub(super) fn takes_with_it(&self, name: &str, tys: impl FnOnce() -> Option<Vec<Ty>>) {
        if !name.starts_with("{closure@") {
            return;
        }
        let tys = tys();
        let mut all = self.cx.captured.borrow_mut();
        let known = all.entry(name.to_string()).or_insert_with(|| tys.clone());
        if *known != tys {
            *known = None;
        }
    }

    /// The types of what a closure holds, where it was made in sight.
    pub(super) fn captured(&self, ty: &str) -> Option<Vec<Ty>> {
        self.cx.captured.borrow().get(ty).cloned().flatten()
    }

    /// Whether nothing runs when a closure is dropped.
    pub(super) fn is_inert_closure(&self, ty: &str, held: &[Value]) -> bool {
        match self.captured(ty) {
            Some(tys) if tys.len() == held.len() => {
                let mut each = held.iter().zip(&tys);
                each.all(|(v, ty)| self.needs_drop(ty) == Ok(false) || self.inert(v))
            }
            _ => held.iter().all(|v| self.inert(v)),
        }
    }

    /// Drop what the closure at a place holds.
    pub(super) fn drop_closure(
        &mut self,
        st: State,
        at: &Target,
        depth: u32,
    ) -> Result<Vec<State>, Stuck> {
        let Value::Closure(ty, held) = self.cx.force(&st.mem.read_target(self.cx, at)) else {
            return Err("drop of a closure that is not known".into());
        };
        if self.is_inert_closure(&ty, &held) {
            return Ok(vec![st]);
        }
        let Some(tys) = self.captured(&ty).filter(|tys| tys.len() == held.len()) else {
            return Err(format!("drop of `{ty}` is not modelled"));
        };
        let parts = tys.into_iter().enumerate();
        let parts: Vec<_> = parts.map(|(i, of)| (at.step(Step::Field(i as u32)), of)).collect();
        self.drop_all(vec![st], &parts, depth)
    }

    /// What a function of the library returns, once it has let go of the closures that it was
    /// given. Dropping what is in one is not followed, but where it is code that came with a type.
    pub(super) fn lets_go(
        &mut self,
        c: &Call,
        mut done: Returns,
        spent: &[(String, Pred)],
    ) -> Result<Returns, Stuck> {
        self.throws_none_away(c, &mut done)?;
        // Each of these answers for the closure that it calls.
        if matches!(type_head(split_last(&c.name).1), "call" | "call_mut" | "call_once") {
            return Ok(done);
        }
        if self.stores(c) {
            return Ok(done);
        }
        self.frees_what_it_calls(c, &mut done, spent);
        let all: Vec<_> = c.args.iter().filter_map(|v| self.closure_in(v)).collect();
        if all.iter().all(|(ty, held)| self.is_inert_closure(ty, held)) {
            return Ok(done);
        }
        for (ty, held) in all {
            let tys = self.captured(&ty);
            for (i, v) in held.iter().enumerate() {
                let of = tys.as_ref().and_then(|tys| tys.get(i));
                let runs = of.map_or(Ok(Runs::Something), |of| self.dropped(of));
                match (runs, of) {
                    _ if self.inert(v) => {}
                    (Ok(Runs::Nothing), _) => {}
                    (Ok(Runs::Brought), Some(of)) => {
                        for (st, _) in &mut done {
                            *st = self.drop_brought(st.clone(), of);
                        }
                    }
                    _ => {
                        return Err(format!(
                            "`{}` drops `{ty}`, and what that has in it may have a destructor",
                            c.name
                        ));
                    }
                }
            }
        }
        Ok(done)
    }

    /// Free what is in the closures that a function of the library was given, and in those of an
    /// iterator that it was given.
    fn frees_what_it_calls(&mut self, c: &Call, done: &mut Returns, spent: &[(String, Pred)]) {
        let of = CalleeName::parse(&c.name).trait_path;
        let of = of.map(|tr| tail(type_head(&tr)).to_string());
        // An iterator does that itself.
        if !self.cx.minds_owners() || of.is_some_and(|tr| ITERATES.contains(&tr.as_str())) {
            return;
        }
        let functions = |v: &Value| match self.cx.force(v) {
            Value::Iter(it) => it.functions(),
            v => vec![v],
        };
        let functions: Vec<Value> = c.args.iter().flat_map(functions).collect();
        for (st, v) in done {
            self.frees_unless(st, &functions, &[Some(&*v), None], spent);
        }
    }

    /// Free what is in some closures, but for those that what is `left` of a call has.
    pub(super) fn frees_unless(
        &mut self,
        st: &mut State,
        functions: &[Value],
        left: &[Option<&Value>; 2],
        spent: &[(String, Pred)],
    ) {
        if !self.cx.minds_owners() {
            return;
        }
        let always = smt::truth(true);
        // One that is not found in an iterator can still be there, when its items are known.
        let certain = !left.iter().flatten().any(|v| matches!(self.cx.force(v), Value::Iter(_)));
        for f in functions {
            if left.iter().flatten().any(|v| self.has_function(v, f, 0)) {
                continue;
            }
            let Some((held, certain)) = st.mem.of_its_own(self.cx, f, certain) else { continue };
            let Some((ty, _)) = self.closure_in(&held) else { continue };
            let mut calls = spent.iter().filter(|(of, _)| *of == ty).map(|(_, when)| *when);
            match (self.takes_all(&ty), calls.next(), calls.next()) {
                (Some(false), ..) => st.mem.free(self.cx, &held, None, always, certain),
                // Its body has what it holds, and either drops that or gives it to somebody.
                (Some(true), Some(when), None) => {
                    st.mem.free(self.cx, &held, None, smt::not(when), certain);
                }
                _ => st.mem.free(self.cx, &held, None, always, false),
            }
        }
    }

    /// Whether a value has this function in it.
    fn has_function(&self, v: &Value, f: &Value, depth: u32) -> bool {
        let has = |v: &Value| depth < MAX_IN && self.has_function(v, f, depth + 1);
        match self.cx.force(v) {
            v if v == *f => true,
            Value::Record(_, parts) | Value::Closure(_, parts) => parts.iter().any(has),
            Value::Enum(e) => e.payload.values().flatten().any(has),
            Value::Boxed(held) => has(&held),
            Value::Iter(it) => it.functions().iter().any(has),
            _ => false,
        }
    }

    /// Whether the body of a closure gets all that it holds, and not a reference to it.
    pub(super) fn takes_all(&self, ty: &str) -> Option<bool> {
        let body = self.env.closure_body(ty).ok()?;
        Some(!body.ty_of(body.arg_locals[0])?.is_ref())
    }

    /// Note where such a closure is called.
    pub(super) fn spends(&mut self, st: &State, f: &Value, when: Pred) {
        if !self.cx.minds_owners() && self.counting(st).is_none() {
            return;
        }
        if let Some((ty, _)) = self.closure_in(f) {
            if self.takes_all(&ty) != Some(false) {
                self.spent.push((ty, when));
            }
        }
    }

    /// Whether a function only puts a value somewhere, or gives it back as it is.
    pub(super) fn stores(&self, c: &Call) -> bool {
        let (of, method) = split_last(&c.name);
        let (of, method) = (tail(type_head(of.trim_end_matches("::"))), type_head(method));
        is_among(&STORES, of, method)
    }

    /// Whether a function of the library keeps what it is given, or hands it on.
    pub(super) fn keeps_what_it_gets(&self, c: &Call) -> bool {
        let path = CalleeName::parse(&c.name);
        let of = whose(&path);
        let method = path.method.as_str();
        path.trait_path.is_some() && HANDS_ON.contains(&of.as_str())
            || path.trait_path.is_none()
                && (is_among(&STORES, &of, method) || is_among(&KEEPS, &of, method))
    }

    /// Refuse a function that may drop a value which it was given, where that would run a
    /// destructor. Code that came with a type is run.
    fn throws_none_away(&mut self, c: &Call, done: &mut Returns) -> Result<(), Stuck> {
        let path = CalleeName::parse(&c.name);
        let of = whose(&path);
        let method = path.method.as_str();
        let is_optional = matches!(of.as_str(), "Option" | "Result");
        if is_optional && path.trait_path.is_none() || self.keeps_what_it_gets(c) {
            return Ok(());
        }
        // `vec![x; n]` drops what it is given if there is none of it, and its model does that.
        let number = |v: &Value| self.cx.force(v).word().map(|n| self.fixed(n));
        if matches!(of.as_str(), "vec" | "")
            && matches!(method, "from_elem" | "from_elem_global")
            && matches!(c.args.get(1).and_then(number), Some(Some(_)))
        {
            return Ok(());
        }
        for (i, ty) in c.tys.iter().enumerate() {
            let v = c.args.get(i).map_or(Value::Unknown, |v| self.cx.force(v));
            let runs = match self.dropped(ty) {
                Ok(Runs::Nothing) => Runs::Nothing,
                _ if matches!(v, Value::Brought(_) | Value::Owned(_, Owner::Own)) => Runs::Brought,
                runs => runs.unwrap_or(Runs::Something),
            };
            let frees = self.frees(ty);
            let stays = self.cx.layouts.is_never_dropped(ty);
            if matches!(v, Value::Iter(_)) || is_closure(ty) || stays {
                continue;
            }
            for (st, _) in done.iter_mut().filter(|_| frees) {
                st.mem.free(self.cx, &v, Some(ty), smt::truth(true), false);
            }
            if runs == Runs::Nothing || self.inert(&v) {
                continue;
            }
            if runs == Runs::Something {
                let ty = ty_label(ty);
                return Err(format!("`{}` may drop a `{ty}`, and that is not modelled", c.name));
            }
            for (st, _) in done.iter_mut() {
                *st = self.drop_brought(st.clone(), ty);
            }
        }
        Ok(())
    }
}

/// Functions of the library that put values elsewhere, or say where they are, and run nothing that
/// came with a type.
const MOVES: [(&str, &[&str]); 5] = [
    (
        "ptr",
        &[
            "add",
            "addr_eq",
            "as_mut",
            "as_ref",
            "cast",
            "copy",
            "copy_from",
            "copy_from_nonoverlapping",
            "copy_nonoverlapping",
            "copy_to",
            "copy_to_nonoverlapping",
            "eq",
            "from_mut",
            "from_ref",
            "is_null",
            "offset",
            "offset_from",
            "read",
            "read_unaligned",
            "read_volatile",
            "replace",
            "sub",
            "swap",
            "wrapping_add",
            "wrapping_sub",
            "write",
            "write_unaligned",
            "write_volatile",
        ],
    ),
    (
        "NonNull",
        &[
            "add",
            "as_mut",
            "as_ptr",
            "as_ref",
            "cast",
            "new",
            "new_unchecked",
            "read",
            "sub",
            "write",
        ],
    ),
    ("mem", &["forget", "replace", "swap", "transmute_copy"]),
    ("ManuallyDrop", &["into_inner", "new", "take"]),
    (
        "MaybeUninit",
        &[
            "as_mut_ptr",
            "as_ptr",
            "assume_init",
            "assume_init_mut",
            "assume_init_read",
            "assume_init_ref",
            "new",
            "write",
        ],
    ),
];

/// Whether a function that is not in the crate only moves values, whatever they are.
pub(super) fn moves_only(name: &str) -> bool {
    let path = CalleeName::parse(name);
    let is_std = path.self_ty.is_some() || std_path(&path.qualifier).is_some();
    // Where the value in a `ManuallyDrop` is, nobody has to ask it.
    let of_a_wrapper =
        matches!(&path.self_ty, Some(Ty::Other(name)) if tail(type_head(name)) == "ManuallyDrop");
    match &path.trait_path {
        Some(_) => of_a_wrapper && matches!(&*path.method, "deref" | "deref_mut"),
        None => is_std && is_among(&MOVES, &whose(&path), &path.method),
    }
}

/// The last name of the trait of a function, or else of the type or the module that it is in.
fn whose(path: &CalleeName) -> String {
    let last = |path: &str| tail(type_head(path)).to_string();
    match (&path.trait_path, &path.self_ty) {
        (Some(tr), _) => last(tr),
        (None, Some(Ty::Array(..))) => "array".to_string(),
        (None, Some(Ty::Slice(_))) => "slice".to_string(),
        (None, Some(Ty::Ptr { .. })) => "ptr".to_string(),
        (None, Some(ty)) => last(&ty_label(ty)),
        _ => last(&path.qualifier),
    }
}

fn is_among(list: &[(&str, &[&str])], of: &str, method: &str) -> bool {
    list.iter().any(|(t, all)| *t == of && all.contains(&method))
}
