//! What a function of the library throws away of what it was given takes its time too.
//!
//! `cost` says how many elements such a function goes over. Here it is about those that it owns
//! at its end and gives nobody back: what a closure holds that it called for the last time, the
//! items that nobody asked an iterator for, the `v` of `Some(1).ok_or(v)`.

use crate::mir::exec::call::{Call, Returns};
use crate::mir::exec::callee::{CalleeName, Resolved};
use crate::mir::exec::cost::{Glue, MAX_DEPTH};
use crate::mir::exec::layout::Shape;
use crate::mir::exec::machine::Machine;
use crate::mir::exec::models::StdCall;
use crate::mir::exec::state::State;
use crate::mir::exec::steps::{narrow, number, plus};
use crate::mir::exec::value::{Elements, EnumValue, Iter, Value, constant};
use crate::mir::parse::path::type_args;
use crate::mir::parse::{
    Block, Callee, Const, Int, MirFn, Operand, Place, Proj, Rvalue, Stmt, Term, Ty,
};
use crate::smt::{self, Pred, Var};

/// The methods of an iterator that give another one with the same in it, or look at it.
pub(super) const ADAPTS: [&str; 19] = [
    "into_iter",
    "copied",
    "cloned",
    "enumerate",
    "rev",
    "map",
    "filter",
    "filter_map",
    "zip",
    "chain",
    "by_ref",
    "skip",
    "take",
    "step_by",
    "skip_while",
    "take_while",
    "len",
    "is_empty",
    "size_hint",
];

/// Those that keep or hand on each item that they get.
const HAND_ON: [&str; 13] = [
    "next",
    "next_back",
    "fold",
    "for_each",
    "all",
    "any",
    "position",
    "sum",
    "product",
    "collect",
    "extend",
    "from_iter",
    "nth",
];

impl<'a> Machine<'_, 'a> {
    /// Count what a function of the library threw away of what it was given. `spent` is which
    /// closures it called that take what they hold with them, and when.
    pub(super) fn takes_for_thrown(
        &mut self,
        before: &State,
        call: &Call,
        done: &mut Returns,
        spent: &[(String, Pred)],
    ) {
        if self.counting(before).is_none() {
            return;
        }
        let c = StdCall { call, path: CalleeName::parse(&call.name) };
        // The closure that it is called with is dropped where it is called.
        if self.is_trait_of(&c, &["Fn", "FnMut", "FnOnce"]) {
            return;
        }
        let iterates = self.is_trait_of(
            &c,
            &[
                "Iterator",
                "IntoIterator",
                "DoubleEndedIterator",
                "ExactSizeIterator",
                "Extend",
                "FromIterator",
            ],
        );
        if iterates && ADAPTS.contains(&c.method()) {
            return;
        }
        let calls_once = self.calls_once(&c);
        let keeps = self.keeps_what_it_gets(call);
        for (i, v) in call.args.iter().enumerate() {
            let ty = call.tys.get(i);
            if let Some((name, held)) = self.closure_in(v) {
                if calls_once || self.stores(call) {
                    continue;
                }
                let n = self.closure_thrown(before, &name, &held, spent);
                self.take_thrown(done, n, call);
            } else if iterates && i == usize::from(c.method() == "extend") {
                for (now, _) in done.iter_mut() {
                    let n = self.items_thrown(before, now, &c, v, ty);
                    self.takes_or_not_known(now, n, call);
                }
            } else if !keeps {
                let n = self.argument_thrown(before, &c, i, v, ty);
                self.take_thrown(done, n, call);
            }
        }
    }

    fn take_thrown(&mut self, done: &mut Returns, n: Option<Var>, call: &Call) {
        for (now, _) in done.iter_mut() {
            self.takes_or_not_known(now, n, call);
        }
    }

    fn is_trait_of(&self, c: &StdCall<'_>, traits: &[&str]) -> bool {
        c.path.trait_path.is_some() && traits.iter().any(|t| c.path.is_std_trait(self.env, t))
    }

    /// Whether the closure that a function gets is called by [`Machine::call_once`], which
    /// counts what is dropped with it.
    fn calls_once(&self, c: &StdCall<'_>) -> bool {
        let Some(ty) = &c.path.self_ty else { return false };
        match c.method() {
            "update" => self.cx.layouts.cell(ty).is_some(),
            "map" => self.cx.layouts.guard(ty).is_some(),
            _ => false,
        }
    }

    /// What it takes to drop a closure that was given to a function of the library, which only
    /// had to call it.
    fn closure_thrown(
        &self,
        st: &State,
        ty: &str,
        held: &[Value],
        spent: &[(String, Pred)],
    ) -> Option<Var> {
        // What it holds after it was called is not known here.
        if self.changes_what_is_long(ty) {
            return None;
        }
        let n = self.closure_drop(st, ty, held)?;
        if constant(n) == Some(0) {
            return Some(n);
        }
        let mut calls = spent.iter().filter(|(of, _)| of == ty).map(|(_, when)| *when);
        match (self.takes_all(ty)?, calls.next(), calls.next()) {
            (false, ..) => Some(n),
            // What its body gets it drops, and that is counted there.
            (true, Some(when), None) => Some(smt::ite(when, number(0), n)),
            _ => None,
        }
    }

    /// Whether the body of a closure can change something that it holds and that takes long to
    /// drop.
    fn changes_what_is_long(&self, ty: &str) -> bool {
        if !self.can_change(ty) {
            return false;
        }
        let (Ok(body), Some(tys)) = (self.env.closure_body(ty), self.captured(ty)) else {
            return true;
        };
        let this = body.arg_locals[0];
        let is_long = |p: &Place| {
            p.local == this
                && match p.proj[..] {
                    [Proj::Deref, Proj::Field(k), ..] => {
                        tys.get(k as usize).is_none_or(|ty| self.glue(ty, 0) == Glue::Long)
                    }
                    _ => true,
                }
        };
        let only_looks = |to: &Place| {
            let ty = body.ty_of(to.local).filter(|_| to.proj.is_empty());
            matches!(ty, Some(Ty::Ref { mutable: false, .. }))
        };
        let gets = |o: &Operand| o.place().is_some_and(is_long);
        let does = |s: &Stmt| match s {
            Stmt::Assign(to, _) if is_long(to) => true,
            Stmt::Assign(to, Rvalue::Ref(p)) => is_long(p) && !only_looks(to),
            Stmt::Assign(_, v) => match v {
                Rvalue::Use(o) | Rvalue::Unary(_, o) => gets(o),
                Rvalue::Cast(o, ..) | Rvalue::Repeat(o, _) => gets(o),
                Rvalue::Binary(_, a, b) | Rvalue::CheckedBinary(_, a, b) => gets(a) || gets(b),
                Rvalue::Array(all) | Rvalue::Tuple(all) | Rvalue::Adt(_, all) => {
                    all.iter().any(gets)
                }
                Rvalue::Len(_) | Rvalue::Discriminant(_) => false,
                Rvalue::Ref(_) | Rvalue::Unknown(_) => true,
            },
            Stmt::Unknown(_) => true,
            Stmt::Nop | Stmt::Dead(_) | Stmt::Assume(_) => false,
        };
        body.blocks.iter().any(|b| {
            b.stmts.iter().any(does)
                || match &b.term {
                    Term::Call { callee, args, dest, .. } => {
                        let calls = matches!(callee, Callee::Indirect(p) if is_long(p));
                        calls || is_long(dest) || args.iter().any(gets)
                    }
                    Term::Drop { place, .. } => is_long(place),
                    _ => false,
                }
        })
    }

    /// What it takes to drop all that a closure holds.
    pub(super) fn closure_drop(&self, st: &State, ty: &str, held: &[Value]) -> Option<Var> {
        if held.is_empty() {
            return Some(number(0));
        }
        let tys = self.captured(ty).filter(|tys| tys.len() == held.len())?;
        let mut sum = number(0);
        for (v, ty) in held.iter().zip(&tys) {
            sum = plus(sum, self.drop_work(st, v, ty, 1)?);
        }
        Some(sum)
    }

    /// The same for a function value that an iterator has for itself, or that was lent to it.
    fn function_drop(&self, st: &State, f: &Value) -> Option<Var> {
        let Some((of, _)) = st.mem.of_its_own(self.cx, f, true) else { return Some(number(0)) };
        let (ty, held) = self.closure_in(&of)?;
        self.closure_drop(st, &ty, &held)
    }

    /// What it takes to drop an iterator: the items that it owns and nobody asked for, and its
    /// closures.
    pub(super) fn iter_drop(&self, st: &State, it: &Iter) -> Option<Var> {
        let mut sum = self.items_owned(it)?;
        for f in it.functions() {
            sum = plus(sum, self.function_drop(st, &f)?);
        }
        Some(sum)
    }

    /// How many items it owns that take a step each to drop.
    fn items_owned(&self, it: &Iter) -> Option<Var> {
        match (it, self.owns(it)) {
            (Iter::Elements { .. }, Glue::Constant) => self.elements_left(it),
            (_, Glue::Nothing) => Some(number(0)),
            (_, Glue::Long) => None,
            (_, Glue::Constant) => {
                let mut sum = number(0);
                for i in it.clone().asks_mut().into_iter().flatten() {
                    sum = plus(sum, self.items_owned(i)?);
                }
                Some(sum)
            }
        }
    }

    fn elements_left(&self, it: &Iter) -> Option<Var> {
        let Iter::Elements { len, front, back, .. } = it else { return None };
        // One that was asked for more than it had is behind its end.
        let gone = smt::add(*front, *back);
        Some(smt::ite(smt::ult(*len, gone), number(0), smt::sub(*len, gone)))
    }

    /// What it takes at most to drop one of the elements that an iterator owns itself.
    pub(super) fn owns(&self, it: &Iter) -> Glue {
        match it {
            Iter::Elements { of: Elements::Owned(s) | Elements::Drained(s, _), .. } => {
                self.glue(&s.elem, 0)
            }
            Iter::Elements { .. } | Iter::At(_) => Glue::Nothing,
            Iter::Range(_) | Iter::Chars(_) | Iter::Pieces(_) => Glue::Nothing,
            // What they were made of is not here.
            Iter::Queue(_) | Iter::Lost => Glue::Long,
            _ => {
                let mut it = it.clone();
                let of = it.asks_mut().into_iter().flatten().map(|i| self.owns(i));
                of.fold(Glue::Nothing, Glue::max)
            }
        }
    }

    /// The same for one of its items, as far as that is known.
    fn item_glue(&self, st: &State, it: &Iter) -> Glue {
        match it {
            Iter::Elements { .. } => self.owns(it),
            Iter::Range(_) | Iter::Chars(_) | Iter::Pieces(_) => Glue::Nothing,
            Iter::At(at) => match self.follow(st, &Value::Ref(at.clone())) {
                Value::Iter(it) => self.item_glue(st, &it),
                v => match self.as_iter(v) {
                    Some(it) => self.item_glue(st, &it),
                    None => Glue::Long,
                },
            },
            Iter::Map(_, f) | Iter::FilterMap(_, f) => self.gives_glue(st, f),
            Iter::Queue(q) => {
                q.items.iter().map(|(_, v)| self.glue_in(v)).fold(Glue::Nothing, Glue::max)
            }
            Iter::Lost => Glue::Long,
            Iter::Zip(a, b, _) | Iter::Chain(a, b) => {
                self.item_glue(st, a).max(self.item_glue(st, b))
            }
            Iter::Copied(i)
            | Iter::Enumerate(i, _)
            | Iter::Rev(i)
            | Iter::Skip(i, _)
            | Iter::Take(i, _)
            | Iter::StepBy(i, ..)
            | Iter::Filter(i, _)
            | Iter::TakeWhile(i, ..)
            | Iter::SkipWhile(i, ..)
            | Iter::Front(i, _)
            | Iter::Past(i, _)
            | Iter::Kept(i, _) => self.item_glue(st, i),
        }
    }

    /// The same for what a function gives back.
    fn gives_glue(&self, st: &State, f: &Value) -> Glue {
        let ret = |f: &MirFn| self.glue(&f.ret_ty, 0);
        match self.follow(st, f) {
            Value::Closure(ty, _) => self.env.closure_body(&ty).map_or(Glue::Long, ret),
            Value::Fn(name) => match self.env.resolve(&self.cx.layouts, &name) {
                Resolved::Body(i, bound) => ret(self.env.instance(i, bound)),
                _ => Glue::Long,
            },
            _ => Glue::Long,
        }
    }

    /// The same for a value of which the type is not said.
    fn glue_in(&self, v: &Value) -> Glue {
        let parts =
            |vs: &[Value]| vs.iter().map(|v| self.glue_in(v)).fold(Glue::Nothing, Glue::max);
        let is_bare = |name: &str| self.needs_drop_of_its_own(name) == Ok(false);
        match self.cx.force(v) {
            Value::Word(..) | Value::Float(_) | Value::Bool(_) => Glue::Nothing,
            Value::Ref(_) | Value::Fn(_) => Glue::Nothing,
            Value::Seq(s) if self.glue(&s.elem, 0) == Glue::Nothing => Glue::Constant,
            Value::Record(def, vs) if !def.is_shared() && is_bare(&def.name) => parts(&vs),
            Value::Enum(e) if is_bare(&e.def.name) => {
                e.payload.values().map(|vs| parts(vs)).fold(Glue::Nothing, Glue::max)
            }
            _ => Glue::Long,
        }
    }

    /// Whether an iterator throws away items on the way to the next one which take long to drop.
    fn leaves_out_long(&self, st: &State, it: &Iter) -> bool {
        let is_long = |i: &Iter| self.item_glue(st, i) == Glue::Long;
        let here = match it {
            Iter::At(at) => match self.follow(st, &Value::Ref(at.clone())) {
                Value::Iter(it) => self.leaves_out_long(st, &it),
                _ => false,
            },
            Iter::Filter(i, _)
            | Iter::Skip(i, _)
            | Iter::SkipWhile(i, ..)
            | Iter::TakeWhile(i, ..)
            | Iter::StepBy(i, ..)
            | Iter::Front(i, _)
            | Iter::Past(i, _)
            | Iter::Kept(i, _) => is_long(i),
            Iter::Zip(a, b, false) => is_long(a) || is_long(b),
            Iter::Queue(_) | Iter::Lost => is_long(it),
            _ => false,
        };
        here || it.clone().asks_mut().into_iter().flatten().any(|i| self.leaves_out_long(st, i))
    }

    /// How many items an iterator owns that it never comes to when it is run to its end.
    fn never_reached(&self, st: &State, it: &Iter) -> Option<Var> {
        let beyond = |i: &Iter| match self.owns(i) {
            Glue::Nothing => Some(number(0)),
            Glue::Long => None,
            Glue::Constant => {
                let (all, some) = (self.positions_left(st, i)?, self.positions_left(st, it)?);
                let more = smt::ite(smt::ult(some, all), smt::sub(all, some), smt::word(0, 128));
                Some(narrow(more))
            }
        };
        let here = match it {
            Iter::Take(i, _) => beyond(i)?,
            Iter::Zip(a, b, false) => plus(beyond(a)?, beyond(b)?),
            Iter::Queue(_) | Iter::Lost => return None,
            _ => number(0),
        };
        let mut sum = here;
        for i in it.clone().asks_mut().into_iter().flatten() {
            sum = plus(sum, self.never_reached(st, i)?);
        }
        Some(sum)
    }

    /// Whether a type has a `&mut` in it that leads to something which takes long to drop.
    fn lends_long(&self, ty: &Ty, depth: u32) -> bool {
        let inside = |ty: &Ty| depth > MAX_DEPTH || self.lends_long(ty, depth + 1);
        match ty {
            Ty::Ref { to, .. } => self.glue(to, 0) == Glue::Long || inside(to),
            Ty::Other(name) => type_args(name).iter().any(inside),
            _ => false,
        }
    }

    /// How many of the items that nobody comes to are gone by now from the iterators that this
    /// one asks for theirs, and that somebody else has: `rev().next()` of a `take(n)` drops all
    /// that are behind those `n` first.
    fn cut_off(&self, before: &State, now: &State, it: &Iter, back: bool) -> Option<Var> {
        let mut sum = number(0);
        if let Iter::At(at) = it {
            let at = Value::Ref(at.clone());
            let was = self.as_iter(self.follow(before, &at))?;
            if self.may_cut_off(&was, back) {
                let is = self.as_iter(self.follow(now, &at))?;
                let (was, is) = (self.never_reached(before, &was)?, self.never_reached(now, &is)?);
                sum = smt::ite(smt::ult(is, was), smt::sub(was, is), number(0));
            }
            return Some(plus(sum, self.cut_off(before, now, &was, back)?));
        }
        for i in it.clone().asks_mut().into_iter().flatten() {
            sum = plus(sum, self.cut_off(before, now, i, back)?);
        }
        Some(sum)
    }

    /// Whether an iterator can drop such items before it is dropped itself, when it is asked from
    /// the front or the `back`.
    fn may_cut_off(&self, it: &Iter, back: bool) -> bool {
        let here = match it {
            Iter::Rev(i) => return self.may_cut_off(i, !back),
            Iter::Take(i, _) => back && self.owns(i) != Glue::Nothing,
            Iter::Zip(a, b, false) => self.owns(a).max(self.owns(b)) != Glue::Nothing,
            Iter::Queue(_) | Iter::Lost => true,
            _ => false,
        };
        here || it.clone().asks_mut().into_iter().flatten().any(|i| self.may_cut_off(i, back))
    }

    /// What a method of an iterator throws away, but for what takes the same for every item.
    fn items_thrown(
        &self,
        before: &State,
        now: &State,
        c: &StdCall<'_>,
        v: &Value,
        ty: Option<&Ty>,
    ) -> Option<Var> {
        // It is dropped by who has it.
        let is_lent = matches!(self.cx.force(v), Value::Ref(_));
        let it = match self.iter_over(before, self.cx.force(v)) {
            Some(Value::Ref(at)) => Iter::At(at),
            Some(v) => self.as_iter(v)?,
            None => return None,
        };
        if self.leaves_out_long(before, &it) || !self.gives_all_up(before, c, &it) {
            return None;
        }
        let mut sum = number(0);
        if ty.is_none_or(|ty| self.lends_long(ty, 0)) {
            let back = matches!(c.method(), "next_back" | "nth_back");
            sum = self.cut_off(before, now, &it, back)?;
        }
        if is_lent || ty.is_some_and(|ty| self.glue(ty, 0) != Glue::Long) {
            return Some(sum);
        }
        sum = plus(sum, self.never_reached(before, &it)?);
        for f in it.functions() {
            sum = plus(sum, self.function_drop(now, &f)?);
        }
        Some(sum)
    }

    /// Whether a method throws away no item that takes long to drop, of those it asks for.
    fn gives_all_up(&self, st: &State, c: &StdCall<'_>, it: &Iter) -> bool {
        let is_long = |ty: &Ty| self.glue(ty, 0) == Glue::Long;
        match c.method() {
            // One that meets a `None` drops what it has by then.
            "collect" | "from_iter" => {
                !matches!(self.cx.layouts.shape(&c.call.ret), Shape::Enum(_))
                    || !is_long(&c.call.ret)
            }
            "max_by_key" | "min_by_key" => {
                !is_long(&c.call.ret) && self.gives_glue(st, &c.arg(1)) != Glue::Long
            }
            "nth" | "last" | "max" | "min" | "max_by" | "min_by" | "find" => !is_long(&c.call.ret),
            m if HAND_ON.contains(&m) => true,
            _ => self.item_glue(st, it) != Glue::Long,
        }
    }

    /// What it takes to drop an argument that a function of the library does not keep.
    fn argument_thrown(
        &self,
        st: &State,
        c: &StdCall<'_>,
        i: usize,
        v: &Value,
        ty: Option<&Ty>,
    ) -> Option<Var> {
        let glue = ty.map_or_else(|| self.glue_in(v), |ty| self.glue(ty, 0));
        if glue != Glue::Long {
            return Some(number(0));
        }
        let when = match (self.cx.force(&c.arg(0)), c.method(), i) {
            // `Work` says what of the first one is dropped.
            (Value::Enum(e), _, 0) if e.def.is_std() && c.path.trait_path.is_none() => {
                return Some(number(0));
            }
            (Value::Enum(e), "ok_or" | "unwrap_or" | "map_or" | "or", 1) => has_one(&e, true)?,
            (Value::Enum(e), "and" | "zip", 1) => has_one(&e, false)?,
            (Value::Bool(b), "then_some", 1) => smt::not(b),
            // `vec![v; 0]`
            (_, "from_elem" | "from_elem_global", 0) => match self.cx.force(&c.arg(1)) {
                Value::Word(n, Int::Usize) => smt::eq_const(n, 0),
                _ => return None,
            },
            _ => return None,
        };
        Some(smt::ite(when, self.drop_work(st, v, ty?, 0)?, number(0)))
    }

    /// Whether a function of the library, of which only the name is known and what `tys` its
    /// arguments have, may drop one of them that takes long.
    pub(super) fn may_throw_long(&self, call: &Call, tys: Option<&[Option<Ty>]>) -> bool {
        let is_long = |ty: &Ty| self.glue(ty, 0) == Glue::Long;
        if self.keeps_what_it_gets(call) || self.stores(call) {
            return false;
        }
        match tys {
            Some(tys) => tys.iter().any(|ty| ty.as_ref().is_none_or(is_long)),
            None => CalleeName::parse(&call.name).generics.iter().any(is_long),
        }
    }

    /// The types of what a body calls a function with. A constant owns nothing.
    pub(super) fn types_given(&self, f: &MirFn, args: &[Operand]) -> Vec<Option<Ty>> {
        let of = |o: &Operand| match o {
            Operand::Const(_) => Some(Ty::Unit),
            _ => self.operand_ty_in(f, o),
        };
        args.iter().map(of).collect()
    }

    /// Keep what the closures that a body makes are made of, as if it was run.
    pub(super) fn closures_made(&self, f: &MirFn, b: &Block) {
        for s in &b.stmts {
            if let Stmt::Assign(_, Rvalue::Adt(name, ops)) = s {
                let tys = || ops.iter().map(|o| self.operand_ty_in(f, o)).collect();
                self.takes_with_it(name, tys);
            }
        }
        let Term::Call { args, .. } = &b.term else { return };
        for o in args {
            let Operand::Const(Const::Other(text)) = o else { continue };
            if let Some(name) = text.strip_prefix("ZeroSized: ") {
                self.takes_with_it(name, || Some(Vec::new()));
            }
        }
    }

    /// Count what it takes to drop a closure that was called for the last time.
    pub(super) fn takes_for_closure(&mut self, st: &mut State, f: &Value) {
        if self.counting(st).is_none() {
            return;
        }
        let Some((ty, held)) = self.closure_in(f) else { return };
        match self.closure_drop(st, &ty, &held) {
            Some(n) => self.takes(st, n),
            None => {
                self.takes_unknown(
                    st,
                    format!("how many steps the drop of `{ty}` takes is not known"),
                );
            }
        }
    }
}

/// When an `Option` or a `Result` has a value that is good, or has none.
fn has_one(e: &EnumValue, good: bool) -> Option<Pred> {
    let some = match e.def.name.as_str() {
        "std::option::Option" => 1,
        "std::result::Result" => 0,
        _ => return None,
    };
    e.is(if good { some } else { 1 - some })
}
