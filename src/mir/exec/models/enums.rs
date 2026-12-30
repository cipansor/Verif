//! `Option`, `Result` and the `?` operator.

use crate::mir::exec::call::{Call, Passed, Returns};
use crate::mir::exec::closures::is_closure;
use crate::mir::exec::layout::{EnumDef, Shape, ty_label};
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::models::numeric::{enum_def, one};
use crate::mir::exec::models::{Model, StdCall};
use crate::mir::exec::state::State;
use crate::mir::exec::value::{EnumValue, Loc, Step, Target, Value};
use crate::mir::parse::Ty;
use crate::smt::{self, Pred};
use std::collections::BTreeMap;
use std::rc::Rc;

/// The two sides of an `Option` or a `Result`, whichever way round they are numbered.
struct Sides {
    /// The variant that carries the value: `Some` or `Ok`.
    good: u32,
    bad: u32,
}

impl Sides {
    fn of(def: &EnumDef) -> Option<Sides> {
        match def.name.as_str() {
            "std::option::Option" => Some(Sides { good: 1, bad: 0 }),
            "std::result::Result" => Some(Sides { good: 0, bad: 1 }),
            _ => None,
        }
    }
}

impl EnumValue {
    /// What a variant holds first. Unknown for a variant the value is not.
    fn first(&self, k: u32) -> Value {
        self.payload.get(&k).and_then(|p| p.first()).cloned().unwrap_or(Value::Unknown)
    }
}

/// An enum of two variants, `good` where the condition holds.
fn either(def: Rc<EnumDef>, s: &Sides, is_good: Pred, good: Vec<Value>, bad: Vec<Value>) -> Value {
    let word = |k: u32| smt::word(k.into(), 1);
    let tag = Some(smt::ite(is_good, word(s.good), word(s.bad)));
    Value::Enum(EnumValue { def, tag, payload: BTreeMap::from([(s.good, good), (s.bad, bad)]) })
}

impl<'a> Machine<'_, 'a> {
    pub(crate) fn enum_method(&mut self, st: State, c: &StdCall<'_>) -> Model {
        let ty = c.path.self_ty.as_ref()?;
        let def = enum_def(self, ty)?;
        if def.name == EnumDef::ordering().name {
            return self.ordering_method(st, c);
        }
        if def.name == EnumDef::BOUND {
            return self.bound_method(st, c);
        }
        let sides = Sides::of(&def)?;
        self.sided(st, c, &sides, ty).transpose()
    }

    /// The methods of `Ordering`.
    fn ordering_method(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let unknown = || Some(Err(c.refuse("on an order that is not known")));
        let Value::Enum(this) = self.follow(&st, &c.arg(0)) else { return unknown() };
        let Some(equal) = this.is(1) else { return unknown() };
        let v = match c.method() {
            "then" | "then_with" => {
                let next = match c.method() {
                    "then" => Ok(c.arg(1)),
                    _ => {
                        let ret = c.call.ret.clone();
                        self.apply(&mut st, equal, &c.arg(1), Vec::new().into(), &ret, c.call.depth)
                    }
                };
                match next {
                    Ok(next) if next != Value::Unknown => {
                        self.cx.select(equal, &next, &Value::Enum(this))
                    }
                    // The closure was found not to be called, or never to return.
                    Ok(_) if self.is_dead(smt::and(st.path, equal)) => Value::Enum(this),
                    Ok(_) => return Some(Err(c.refuse("with an order that is not known"))),
                    Err(why) => return Some(Err(why)),
                }
            }
            method => this.asked_as_order(method)?,
        };
        Some(Ok(vec![(st, v)]))
    }

    /// `Ok(None)` for a method no arm answers.
    fn sided(
        &mut self,
        mut st: State,
        c: &StdCall<'_>,
        s: &Sides,
        ty: &Ty,
    ) -> Result<Option<Returns>, Stuck> {
        let this = self.cx.force(&c.arg(0));
        let place = match &this {
            Value::Ref(at) => Some(at.clone()),
            _ => None,
        };
        let Value::Enum(e) = self.follow(&st, &this) else {
            return Err(c.refuse("on a receiver whose variant is not known"));
        };
        let is_good =
            e.is(s.good).ok_or_else(|| c.refuse("on a receiver whose variant is not known"))?;
        st.absorb(self.cx);
        let is_bad = smt::not(is_good);
        let (good, bad) = (e.first(s.good), e.first(s.bad));
        let held = |v: &Value, k: u32| {
            let ty = e.def.variants.get(k as usize).and_then(|v| v.payload.fields.first());
            Passed { args: vec![v.clone()], tys: ty.map(|f| f.ty.clone()).into_iter().collect() }
        };
        let depth = c.call.depth;
        let ret = c.call.ret.clone();
        let result = enum_def(self, &ret);
        let result_ty = |k: usize| -> Ty {
            result
                .as_ref()
                .and_then(|d| d.variants.get(k)?.payload.fields.first().map(|f| f.ty.clone()))
                .unwrap_or(Ty::Other("?".into()))
        };
        let need = || c.refuse("returns a type that is not known");
        let other = |m: &Self, st: &State| match m.follow(st, &c.arg(1)) {
            Value::Enum(e) => Ok(e),
            _ => Err(c.refuse("with an argument whose variant is not known")),
        };
        let method = c.method();
        // What it neither hands back nor gives to a closure is dropped: the good value where the
        // first condition holds, the bad one where the second does, the argument where the third.
        let never = smt::truth(false);
        let (gone_good, gone_bad, gone_arg) = match method {
            "unwrap_or" | "map_or" | "or" => (never, is_bad, is_good),
            "ok_or" | "get_or_insert" => (never, never, is_good),
            "unwrap_or_default" | "ok" | "is_some_and" | "is_ok_and" => (never, is_bad, never),
            "err" | "is_err_and" | "insert" => (is_good, never, never),
            "and" => (is_good, never, is_bad),
            "xor" | "zip" => {
                let theirs = other(self, &st)?.is(1).ok_or_else(need)?;
                match method {
                    "xor" => (smt::and(is_good, theirs), never, is_good),
                    _ => (smt::and(is_good, smt::not(theirs)), never, is_bad),
                }
            }
            _ => (never, never, never),
        };
        // What `insert` throws away is still in its place, and owns something there.
        let there = match (method, &place) {
            ("insert", Some(at)) => match st.mem.moved(self.cx, at) {
                Value::Enum(e) => e.first(s.good),
                _ => return Err(c.refuse("on a receiver whose variant is not known")),
            },
            _ => good.clone(),
        };
        for (gone, v, k) in [(gone_good, &there, s.good), (gone_bad, &bad, s.bad)] {
            if let Some(ty) = held(v, k).tys.first() {
                self.discard(&mut st, gone, v, ty, c)?;
            }
        }
        // A closure is let go of when the call is over.
        if let Some(ty) = c.call.tys.get(1).filter(|ty| !is_closure(ty)) {
            self.discard(&mut st, gone_arg, &c.arg(1), ty, c)?;
        }
        let v = match method {
            "is_some" | "is_ok" => Value::Bool(is_good),
            "is_none" | "is_err" => Value::Bool(is_bad),
            "unwrap" | "expect" => {
                let on = if s.good == 0 { "an `Err`" } else { "a `None`" };
                self.panic_if(&mut st, is_bad, format!("`{}` on {on} value", c.name()));
                good
            }
            "unwrap_err" | "expect_err" => {
                self.panic_if(&mut st, is_good, format!("`{}` on an `Ok` value", c.name()));
                bad
            }
            "unwrap_unchecked" => {
                self.takes_as_true(&mut st, is_good);
                good
            }
            "unwrap_err_unchecked" => {
                self.takes_as_true(&mut st, is_bad);
                bad
            }
            "unwrap_or" => self.either_way(&st, is_good, &good, &c.arg(1)),
            "unwrap_or_default" => {
                let default = self
                    .default_of(&ret)
                    .ok_or_else(|| c.refuse("on a payload whose default value is not modelled"))?;
                self.either_way(&st, is_good, &good, &default)
            }
            "unwrap_or_else" => {
                let args = if s.good == 0 { held(&bad, s.bad) } else { Vec::new().into() };
                let other = self.apply(&mut st, is_bad, &c.arg(1), args, &ret, depth)?;
                self.either_way(&st, is_good, &good, &other)
            }
            "copied" | "cloned" => {
                let def = result.clone().ok_or_else(need)?;
                let held = result_ty(s.good as usize);
                let mut v = match smt::truth_of(is_good) {
                    Some(false) => Value::Unknown,
                    // It can be a reference itself.
                    _ => match self.cx.force(&good) {
                        Value::Ref(at) => st.mem.whole(self.cx, &st.mem.read_target(self.cx, &at)),
                        v => v,
                    },
                };
                // What is copied has no drop, whatever type it is.
                let is_none = smt::truth_of(is_good) == Some(false);
                if method == "cloned" && !is_none && !self.clones_with(&mut st, &held) {
                    match self.clone_counting(&mut st, &v, &held, is_good) {
                        Some(clone) => v = clone,
                        None => return Ok(None),
                    }
                }
                either(def, s, is_good, vec![v], if s.good == 0 { vec![bad] } else { vec![] })
            }
            "iter" | "iter_mut" => {
                let Some(it) = place.and_then(|at| self.held_in(&e, Some(&at))) else {
                    return Ok(None);
                };
                it
            }
            "as_ref" | "as_mut" | "as_deref" => {
                let (Some(at), Some(def)) = (place, result.clone()) else { return Ok(None) };
                let part = |k: u32| at.step(Step::Payload(k)).step(Step::Field(0));
                let good = match method {
                    "as_deref" => match self.cx.force(&good) {
                        Value::Boxed(_) => part(s.good).step(Step::Unbox),
                        Value::Seq(_) => part(s.good),
                        _ => return Ok(None),
                    },
                    _ => part(s.good),
                };
                let bad = if s.good == 0 { vec![Value::Ref(part(s.bad))] } else { vec![] };
                either(def, s, is_good, vec![Value::Ref(good)], bad)
            }
            "map" => {
                let def = result.clone().ok_or_else(need)?;
                let ty = result_ty(s.good as usize);
                let v = self.apply(&mut st, is_good, &c.arg(1), held(&good, s.good), &ty, depth)?;
                either(def, s, is_good, vec![v], if s.good == 0 { vec![bad] } else { vec![] })
            }
            "map_err" => {
                let def = result.clone().ok_or_else(need)?;
                let v = self.apply(
                    &mut st,
                    is_bad,
                    &c.arg(1),
                    held(&bad, s.bad),
                    &result_ty(1),
                    depth,
                )?;
                either(def, s, is_good, vec![good], vec![v])
            }
            "map_or" => {
                let v =
                    self.apply(&mut st, is_good, &c.arg(2), held(&good, s.good), &ret, depth)?;
                self.either_way(&st, is_good, &v, &c.arg(1))
            }
            "map_or_else" => {
                let args = if s.good == 0 { held(&bad, s.bad) } else { Vec::new().into() };
                let b = self.apply(&mut st, is_bad, &c.arg(1), args, &ret, depth)?;
                let a =
                    self.apply(&mut st, is_good, &c.arg(2), held(&good, s.good), &ret, depth)?;
                self.either_way(&st, is_good, &a, &b)
            }
            "is_some_and" | "is_ok_and" => {
                Value::Bool(self.test(&mut st, is_good, &c.arg(1), held(&good, s.good), depth)?)
            }
            "is_none_or" => {
                let holds = self.test(&mut st, is_good, &c.arg(1), held(&good, s.good), depth)?;
                Value::Bool(smt::or(is_bad, holds))
            }
            "is_err_and" => {
                Value::Bool(self.test(&mut st, is_bad, &c.arg(1), held(&bad, s.bad), depth)?)
            }
            "and_then" => {
                let v =
                    self.apply(&mut st, is_good, &c.arg(1), held(&good, s.good), &ret, depth)?;
                let def = result.clone().ok_or_else(need)?;
                let none = if s.good == 0 { vec![bad] } else { Vec::new() };
                let kept = Value::Enum(EnumValue::new(def, s.bad, none));
                self.either_way(&st, is_good, &v, &kept)
            }
            "or_else" => {
                let args = if s.good == 0 { held(&bad, s.bad) } else { Vec::new().into() };
                let v = self.apply(&mut st, is_bad, &c.arg(1), args, &ret, depth)?;
                let def = result.clone().ok_or_else(need)?;
                let kept = Value::Enum(EnumValue::new(def, s.good, vec![good]));
                self.either_way(&st, is_good, &kept, &v)
            }
            "filter" => {
                let def = result.clone().ok_or_else(need)?;
                let item = self.lent(&good);
                let keep = self.test(&mut st, is_good, &c.arg(1), item, depth)?;
                let not = smt::and(is_good, smt::not(keep));
                self.discard(&mut st, not, &good, &result_ty(1), c)?;
                either(def, s, keep, vec![good], vec![])
            }
            "inspect" | "inspect_err" => {
                let (is, v) = if method == "inspect" { (is_good, &good) } else { (is_bad, &bad) };
                let item = self.lent(v);
                self.apply(&mut st, is, &c.arg(1), item, &Ty::Unit, depth)?;
                Value::Enum(e)
            }
            "zip" => {
                let def = result.clone().ok_or_else(need)?;
                let o = other(self, &st)?;
                let both = smt::and(is_good, o.is(1).ok_or_else(need)?);
                let Shape::Record(pair) = self.cx.layouts.shape(&result_ty(1)) else {
                    return Ok(None);
                };
                either(def, s, both, vec![Value::Record(pair, vec![good, o.first(1)])], vec![])
            }
            "flatten" if s.good == 1 => {
                let def = result.clone().ok_or_else(need)?;
                let none = Value::Enum(EnumValue::new(def, 0, Vec::new()));
                self.either_way(&st, is_good, &good, &none)
            }
            "or" => {
                let def = result.clone().ok_or_else(need)?;
                let kept = Value::Enum(EnumValue::new(def, s.good, vec![good]));
                let o = other(self, &st)?;
                self.either_way(&st, is_good, &kept, &Value::Enum(o))
            }
            "and" => {
                let def = result.clone().ok_or_else(need)?;
                let none = if s.good == 0 { vec![bad] } else { Vec::new() };
                let kept = Value::Enum(EnumValue::new(def, s.bad, none));
                let o = other(self, &st)?;
                self.either_way(&st, is_good, &Value::Enum(o), &kept)
            }
            "xor" if s.good == 1 => {
                let def = result.clone().ok_or_else(need)?;
                let o = other(self, &st)?;
                let theirs = o.is(1).ok_or_else(need)?;
                let v = self.either_way(&st, is_good, &good, &o.first(1));
                either(def, s, smt::xor(is_good, theirs), vec![v], vec![])
            }
            "ok_or" => {
                let def = result.clone().ok_or_else(need)?;
                let r = Sides { good: 0, bad: 1 };
                either(def, &r, is_good, vec![good], vec![c.arg(1)])
            }
            "ok_or_else" => {
                let def = result.clone().ok_or_else(need)?;
                let ty = result_ty(1);
                let e = self.apply(&mut st, is_bad, &c.arg(1), Vec::new().into(), &ty, depth)?;
                either(def, &Sides { good: 0, bad: 1 }, is_good, vec![good], vec![e])
            }
            "ok" | "err" => {
                let def = result.clone().ok_or_else(need)?;
                let (is, v) = if method == "ok" { (is_good, good) } else { (is_bad, bad) };
                either(def, &Sides { good: 1, bad: 0 }, is, vec![v], vec![])
            }
            "insert" | "get_or_insert" | "get_or_insert_with" => {
                let (Some(at), Some(def)) = (place, enum_def(self, ty)) else { return Ok(None) };
                let (when, new) = match method {
                    "insert" => (smt::truth(true), c.arg(1)),
                    "get_or_insert" => (is_bad, c.arg(1)),
                    _ => {
                        let ty = def.variants[1].payload.fields[0].ty.clone();
                        let none = Vec::new().into();
                        (is_bad, self.apply(&mut st, is_bad, &c.arg(1), none, &ty, depth)?)
                    }
                };
                let new = Value::Enum(EnumValue::new(def, 1, vec![new]));
                self.placed_where(&mut st, when, &at, new, c)?;
                Value::Ref(at.step(Step::Payload(1)).step(Step::Field(0)))
            }
            "take_if" => {
                let (Some(at), Some(def)) = (place, enum_def(self, ty)) else { return Ok(None) };
                let part = Value::Ref(at.step(Step::Payload(1)).step(Step::Field(0)));
                let gone = self.test(&mut st, is_good, &c.arg(1), vec![part].into(), depth)?;
                // The closure may have changed it.
                let Value::Enum(now) = st.mem.moved(self.cx, &at) else { return Ok(None) };
                let none = Value::Enum(EnumValue::new(def.clone(), 0, Vec::new()));
                self.placed_where(&mut st, gone, &at, none, c)?;
                either(def, s, gone, vec![now.first(1)], vec![])
            }
            // `Ok(None)` is what a `None` becomes, and the other way round.
            "transpose" => {
                let def = result.clone().ok_or_else(need)?;
                let inner = match self.cx.force(&good) {
                    Value::Enum(e) => e,
                    _ if smt::truth_of(is_good) == Some(false) => {
                        let ty = held(&good, s.good).tys.first().cloned();
                        let def = ty.and_then(|ty| enum_def(self, &ty)).ok_or_else(need)?;
                        EnumValue::new(def, 0, Vec::new())
                    }
                    _ => return Err(c.refuse("on a payload whose variant is not known")),
                };
                let to_result = Sides { good: 0, bad: 1 };
                if s.good == 1 {
                    let option = enum_def(self, &result_ty(0)).ok_or_else(need)?;
                    let ok = inner.is(0).ok_or_else(need)?;
                    let some = smt::and(is_good, ok);
                    let held = Value::some(&option, some, inner.first(0));
                    let ok = smt::or(is_bad, ok);
                    either(def, &to_result, ok, vec![held], vec![inner.first(1)])
                } else {
                    let of = enum_def(self, &result_ty(1)).ok_or_else(need)?;
                    let some = smt::or(is_bad, inner.is(1).ok_or_else(need)?);
                    let held = either(of, &to_result, is_good, vec![inner.first(1)], vec![bad]);
                    Value::some(&def, some, held)
                }
            }
            "take" | "replace" => {
                let (Some(at), Some(def)) = (place, enum_def(self, ty)) else { return Ok(None) };
                let new = match method {
                    "take" => Value::Enum(EnumValue::new(def, 0, Vec::new())),
                    _ => Value::Enum(EnumValue::new(def, 1, vec![c.arg(1)])),
                };
                let old = st.mem.moved(self.cx, &at);
                if st.mem.put(self.cx, &at, new).is_err() {
                    return Err(c.refuse("of a place that could not be followed"));
                }
                old
            }
            _ => return Ok(None),
        };
        Ok(Some(vec![(st, v)]))
    }

    /// What a closure is given that gets a reference to a value which is in no place.
    fn lent(&self, v: &Value) -> Passed {
        let slot = self.cx.outside(v.clone());
        vec![Value::Ref(Target::At(Loc::slot(slot)))].into()
    }

    /// Put a value in a place where `when` holds. What was there is somebody else's by then.
    fn placed_where(
        &mut self,
        st: &mut State,
        when: Pred,
        at: &Target,
        new: Value,
        c: &StdCall<'_>,
    ) -> Result<(), Stuck> {
        let put = |m: &mut Self, mut st: State| match st.mem.put(m.cx, at, new) {
            Ok(()) => Ok(vec![(st, Value::unit())]),
            Err(_) => Err(c.refuse("of a place that could not be followed")),
        };
        self.guarded(st, when, put).map(|_| ())
    }

    /// Drop a value where `gone` holds. A destructor can panic, and change what it has a `&mut` to.
    fn discard(
        &mut self,
        st: &mut State,
        gone: Pred,
        v: &Value,
        ty: &Ty,
        c: &StdCall<'_>,
    ) -> Result<(), Stuck> {
        if smt::truth_of(gone) == Some(false) {
            return Ok(());
        }
        let owns = self.frees(ty);
        if !owns && (self.needs_drop(ty) == Ok(false) || self.inert(v)) {
            return Ok(());
        }
        let (v, ty, depth) = (v.clone(), ty.clone(), c.call.depth);
        let run = |m: &mut Self, st| {
            let done = m.drop_loose(st, v.clone(), &ty, depth)?;
            let freed = |mut st: State| {
                st.mem.free(m.cx, &v, Some(&ty), smt::truth(true), !m.cx.layouts.keeps_some(&ty));
                (st, Value::unit())
            };
            Ok(done.into_iter().map(freed).collect())
        };
        self.guarded(st, gone, run).map(|_| ())
    }

    /// `Try::branch`, the first half of `x?`: go on with the value or stop with the
    /// rest.
    pub(crate) fn branch(&mut self, st: State, c: &StdCall<'_>) -> Model {
        let def = enum_def(self, &c.call.ret)?;
        let Value::Enum(e) = self.cx.force(&c.arg(0)) else {
            return Some(Err(c.refuse("on a receiver whose variant is not known")));
        };
        let s = Sides::of(&e.def)?;
        let is_good = e.is(s.good)?;
        // The residual is the receiver with its value taken out: `Result<!, E>`.
        let residual = def.variants.get(1)?.payload.fields.first()?.ty.clone();
        let residual = enum_def(self, &residual)?;
        let held = e.payload.get(&s.bad).cloned().unwrap_or_default();
        let held = Value::Enum(EnumValue::new(residual, s.bad, held));
        let v = either(def, &Sides { good: 0, bad: 1 }, is_good, vec![e.first(s.good)], vec![held]);
        Some(one(st, v))
    }

    /// `FromResidual::from_residual`, the second half of `x?`: return what stopped it,
    /// with the error converted to the function's own type.
    pub(crate) fn take_residual(&mut self, st: State, c: &StdCall<'_>) -> Model {
        let def = enum_def(self, &c.call.ret)?;
        let s = Sides::of(&def)?;
        let Value::Enum(e) = self.cx.force(&c.arg(0)) else {
            return Some(Err(c.refuse("of a residual that is not known")));
        };
        if s.good == 1 {
            return Some(one(st, Value::Enum(EnumValue::new(def, 0, Vec::new()))));
        }
        let to = def.variants.get(1)?.payload.fields.first()?.ty.clone();
        let from = e.def.variants.get(1)?.payload.fields.first()?.ty.clone();
        let error = e.first(1);
        let done = if from == to {
            Ok(vec![(st, error)])
        } else {
            let name =
                format!("<{} as std::convert::From<{}>>::from", ty_label(&to), ty_label(&from));
            let tys = vec![from];
            let call = Call { name, args: vec![error], ret: to, depth: c.call.depth, tys };
            self.dispatch(st, &call)
        };
        let wrap = |v| Value::Enum(EnumValue::new(def.clone(), 1, vec![v]));
        Some(done.map(|rs| rs.into_iter().map(|(st, v)| (st, wrap(v))).collect()))
    }
}
