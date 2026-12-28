//! `core::iter`: ranges, slice iterators, adapters and what consumes them.
//!
//! An iterator is kept as the adapters it was built from, and pulled one item at a
//! time the way `next` does. A closure runs as its own MIR on the item it is given,
//! where there is one, so its panics and its writes count and its value is what it
//! returned.

use crate::mir::exec::arith::{compare, overflow_pred};
use crate::mir::exec::call::Passed;
use crate::mir::exec::callee::Resolved;
use crate::mir::exec::cost::Glue;
use crate::mir::exec::float::Float;
use crate::mir::exec::later::{is_full, is_plain, less};
use crate::mir::exec::layout::{EnumDef, FROM_FN, Field, RecordDef, Shape, ty_label};
use crate::mir::exec::machine::{Machine, Mark, Stuck};
use crate::mir::exec::memory::Memory;
use crate::mir::exec::models::numeric::{enum_def, one};
use crate::mir::exec::models::seq::needs_length;
use crate::mir::exec::models::{Model, StdCall};
use crate::mir::exec::over::Over;
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::state::State;
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::{
    Chars, Elements, EnumValue, Gone, Iter, Perhaps, Queue, Seq, Step, Target, Value, Went,
    constant,
};
use crate::mir::parse::path::std_path;
use crate::mir::parse::{BinOp, Int, Real, Ty};
use crate::smt::{self, Pred, Var};
use std::rc::Rc;

/// The most items one consumer pulls.
const MAX_ITEMS: usize = 64;

/// The most items pulled from an iterator whose length is not a constant. Each asks
/// the engine whether there can be another.
const MAX_OPEN: usize = 16;

/// An item, and the condition that there was one.
pub(super) struct Pulled {
    pub(super) some: Pred,
    pub(super) item: Value,
    /// How many positions are left behind it, where steps are counted and it is known.
    left: Option<Over>,
}

impl Pulled {
    pub(super) fn new(some: Pred, item: Value) -> Pulled {
        Pulled { some, item, left: None }
    }

    pub(super) fn none() -> Pulled {
        Pulled::new(smt::truth(false), Value::Unknown)
    }

    /// Whether there is an item, when that is the same for every input.
    pub(super) fn settled(&self) -> Option<bool> {
        smt::truth_of(self.some)
    }
}

/// The type of the items an iterator of this type gives, as far as a closure's result
/// needs one. A closure's own body knows its types; this only labels the call.
fn untyped() -> Ty {
    Ty::Other("_".into())
}

/// Whether an iterator can be in this value.
fn holds_iter(v: &Value) -> bool {
    match v {
        Value::Record(_, parts) | Value::Closure(_, parts) => parts.iter().any(holds_iter),
        Value::Enum(e) => e.payload.values().flatten().any(holds_iter),
        Value::Boxed(held) => holds_iter(held),
        Value::Word(..) | Value::Bool(_) | Value::Float(_) | Value::Seq(_) => false,
        // A reference to an item, and not to the iterator, which was moved.
        Value::Ref(_) => false,
        _ => true,
    }
}

impl Symbols<'_> {
    /// What an iterator shows of itself without giving an item.
    pub(crate) fn shown_by(&self, it: &Iter, method: &str) -> Option<Value> {
        Some(match (it, method) {
            (Iter::Chars(it), "as_str") => {
                let left = smt::sub(it.end(self), it.front);
                Value::Ref(it.at.step(Step::cut(it.front, left)))
            }
            // Behind the last one it is the length of the text.
            (Iter::Chars(it), "offset") => Value::usize(it.front),
            (Iter::Elements { of: Elements::Borrowed(at), len, front, back }, "as_slice") => {
                let left = less(*len, smt::add(*front, *back));
                Value::Ref(at.step(Step::window(*front, left)))
            }
            // What is too short to be one of them, whether they were all given or not.
            (
                Iter::Elements { of: Elements::Parts { of, all, size, step }, len, .. },
                "remainder" | "into_remainder",
            ) if size == step => {
                let given = smt::mul(*len, usize_word(*size));
                Value::Ref(of.step(Step::window(given, smt::sub(*all, given))))
            }
            _ => return None,
        })
    }
}

impl<'a> Machine<'_, 'a> {
    /// A `Range` or `RangeInclusive`, as an iterator over a type with a known step, or a
    /// `&mut` to an iterator, which is one itself.
    pub(crate) fn as_iter(&self, v: Value) -> Option<Iter> {
        match v {
            Value::Iter(it) => Some(*it),
            Value::Ref(place) => Some(Iter::At(place)),
            Value::Record(ref def, _)
                if matches!(def.name.as_str(), "std::ops::Range" | "std::ops::RangeInclusive") =>
            {
                // A `char` range steps over the surrogates.
                let int = Int::of(&def.fields[0].ty)?;
                (int != Int::Char).then_some(Iter::Range(v))
            }
            _ => None,
        }
    }

    pub(super) fn from_iter(it: Iter) -> Value {
        match it {
            Iter::Range(v) => v,
            it => Value::Iter(Box::new(it)),
        }
    }

    /// A method that one kind of iterator has besides those of its traits.
    pub(super) fn iterator_method(&self, st: &State, c: &StdCall<'_>) -> Model {
        let Value::Iter(it) = self.follow(st, &c.arg(0)) else { return None };
        Some(one(st.clone(), self.cx.shown_by(&it, c.method())?))
    }

    /// The functions of `std::iter`.
    pub(super) fn made_iterator(&self, st: &State, c: &StdCall<'_>) -> Option<Value> {
        if std_path(&c.path.qualifier) != Some("iter") {
            return None;
        }
        Some(match c.method() {
            "empty" => Self::from_iter(Iter::nothing()),
            "once" => {
                let Value::Seq(s) = Value::array(c.call.tys.first()?.clone(), vec![c.arg(0)])
                else {
                    return None;
                };
                Self::from_iter(Self::items_of(s, usize_word(1)))
            }
            "zip" => {
                let over = |i| self.iter_over(st, self.cx.force(&c.arg(i)));
                let (a, b) = (self.as_iter(over(0)?)?, self.as_iter(over(1)?)?);
                Self::from_iter(Iter::Zip(Box::new(a), Box::new(b), false))
            }
            "from_fn" => {
                let f = c.call.tys.first()?.clone();
                let fields = vec![Field { name: None, ty: f.clone() }];
                let def = RecordDef { name: FROM_FN.to_string(), args: vec![f], fields };
                Value::Record(Rc::new(def), vec![c.arg(0)])
            }
            _ => return None,
        })
    }

    /// `next` of what `iter::from_fn` made, which is at this place.
    fn next_from_fn(&mut self, st: State, c: &StdCall<'_>, at: &Target) -> Option<Model> {
        let Value::Record(def, _) = self.cx.force(&st.mem.read_target(self.cx, at)) else {
            return None;
        };
        if def.name != FROM_FN {
            return None;
        }
        let f = Value::Ref(at.step(Step::Field(0)));
        let nothing = Passed { args: Vec::new(), tys: Vec::new() };
        let ret = c.call.ret.clone();
        Some(match c.method() {
            "next" => Some(self.invoke(st, f, nothing, ret, c.call.depth)),
            "by_ref" => Some(one(st, Value::Ref(at.clone()))),
            _ => None,
        })
    }

    /// Whether this crate says how a type gives its items. Such a type goes `into_iter` as it is,
    /// and so does a `&mut` to it.
    fn is_an_iterator(&self, ty: &Ty) -> bool {
        let ty = match ty {
            Ty::Ref { mutable: true, to } => to,
            ty => ty,
        };
        let next = format!("<{} as std::iter::Iterator>::next", ty.label());
        matches!(self.env.resolve(&self.cx.layouts, &next), Resolved::Body(..))
    }

    /// How many items there are, for one that says so itself, and whether that is a `usize`.
    fn exactly(&self, st: &State, it: &Iter) -> Option<(Var, Pred)> {
        let of = |i: &Iter| self.exactly(st, i);
        let fits = smt::truth(true);
        Some(match it {
            Iter::Range(v) => {
                let (start, end, int, last) = self.cx.ends_of(v)?;
                if int.width() > 64 {
                    return None;
                }
                match last {
                    // One more than fits, where all numbers of 64 bits are in it.
                    Some(left) if int.width() == 64 => {
                        let some = compare(BinOp::Le, start, end, int.is_signed());
                        let more = smt::add(smt::sub(end, start), usize_word(1));
                        let some = smt::and(left, some);
                        let all = smt::and(some, smt::eq_const(more, 0));
                        (smt::ite(some, more, usize_word(0)), smt::not(all))
                    }
                    _ => (self.cx.positions(it, &st.mem)?, fits),
                }
            }
            Iter::Copied(i) | Iter::Enumerate(i, _) | Iter::Rev(i) | Iter::Map(i, _) => of(i)?,
            Iter::Zip(a, b, _) => {
                let ((a, x), (b, y)) = (of(a)?, of(b)?);
                if smt::truth_of(smt::and(x, y)) != Some(true) {
                    return None;
                }
                (smt::ite(smt::ult(a, b), a, b), fits)
            }
            Iter::Chain(a, b) => {
                let ((a, x), (b, y)) = (of(a)?, of(b)?);
                let sum = smt::add(a, b);
                (sum, smt::and(smt::and(x, y), smt::ule(a, sum)))
            }
            Iter::Skip(i, n) | Iter::Take(i, n) => {
                let (all, fits) = of(i)?;
                if smt::truth_of(fits) != Some(true) {
                    return None;
                }
                let left = less(all, *n);
                (if matches!(it, Iter::Skip(..)) { left } else { smt::sub(all, left) }, fits)
            }
            _ => (self.remaining(it)?, fits),
        })
    }

    /// What `size_hint` says: how many items there are at least, and at most where that is known,
    /// which the condition in the middle says.
    fn between(&self, st: &State, it: &Iter) -> Option<(Var, Pred, Var)> {
        if let Some((n, fits)) = self.exactly(st, it) {
            return Some((smt::ite(fits, n, usize_word(u64::MAX)), fits, n));
        }
        let of = |i: &Iter| self.between(st, i);
        let (none, yes) = (usize_word(0), smt::truth(true));
        let least = |a, b| smt::ite(smt::ult(a, b), a, b);
        Some(match it {
            Iter::Copied(i) | Iter::Enumerate(i, _) | Iter::Rev(i) | Iter::Map(i, _) => of(i)?,
            Iter::Filter(i, _) | Iter::FilterMap(i, _) | Iter::SkipWhile(i, ..) => {
                let (_, known, most) = of(i)?;
                (none, known, most)
            }
            Iter::TakeWhile(i, _, over) => {
                let (_, known, most) = of(i)?;
                (none, smt::or(*over, known), smt::ite(*over, none, most))
            }
            Iter::Skip(i, n) => {
                let (low, known, most) = of(i)?;
                (less(low, *n), known, less(most, *n))
            }
            Iter::Take(i, n) => {
                let (low, known, most) = of(i)?;
                (least(low, *n), yes, smt::ite(known, least(most, *n), *n))
            }
            Iter::Zip(a, b, _) => {
                let ((a, x, m), (b, y, n)) = (of(a)?, of(b)?);
                let most = smt::ite(smt::and(x, y), least(m, n), smt::ite(x, m, n));
                (least(a, b), smt::or(x, y), most)
            }
            Iter::Chain(a, b) => {
                let ((a, x, m), (b, y, n)) = (of(a)?, of(b)?);
                let (low, most) = (smt::add(a, b), smt::add(m, n));
                let low = smt::ite(smt::ult(low, a), usize_word(u64::MAX), low);
                (low, smt::all(&[x, y, smt::ule(m, most)]), most)
            }
            _ => return None,
        })
    }

    pub(crate) fn iterator(&mut self, st: State, c: &StdCall<'_>) -> Model {
        let c = &StdCall { call: &self.with_places(c.call), path: c.path.clone() };
        let this = self.cx.force(&c.arg(0));
        if c.method() == "into_iter" {
            let v = match self.is_an_iterator(c.path.self_ty.as_ref()?) {
                true => this,
                false => self.iter_over(&st, this)?,
            };
            return Some(one(st, v));
        }
        if c.path.self_ty.as_ref().is_some_and(|ty| self.is_an_iterator(ty)) {
            return match (c.method(), &c.path.self_ty) {
                ("by_ref", _) => Some(one(st, this)),
                // What a `&mut` does not leave to the methods that come with the trait.
                (
                    "next" | "size_hint" | "next_back" | "len",
                    Some(Ty::Ref { mutable: true, .. }),
                ) => self.redirected(st, c, ""),
                _ => None,
            };
        }
        if let Value::Ref(at) = &this {
            if let Some(done) = self.next_from_fn(st.clone(), c, at) {
                return done;
            }
        }
        // `next` and the short-circuiting consumers take the iterator by reference and
        // leave the rest of it behind.
        let (at, it) = match this {
            Value::Ref(mut at) => loop {
                match st.mem.read_target(self.cx, &at) {
                    Value::Ref(further) => at = further,
                    v => break (Some(at), self.as_iter(v)),
                }
            },
            v => (None, self.as_iter(v)),
        };
        let Some(it) = it else {
            return Some(Err(format!("`{}` on an iterator that is not known", c.name())));
        };
        let (mut again, all) = (st.clone(), it.clone());
        let dropped = at.is_none() && self.cx.drains.get();
        let done = self.attempt(|m| m.iterate(st, c, at.clone(), it)).or_else(|(why, found)| {
            // Not one by one, so all of them at once.
            match self.consume(&mut again, c, &all, true)? {
                Some((v, left)) => self.used_up(again, at.clone(), v, left).map(Some),
                None => {
                    self.report.obligations.extend(found);
                    Err(why)
                }
            }
        });
        let done = done.map(|done| match done {
            Some(mut ways) => {
                // Anything but another iterator over it means that it is gone.
                for (st, _) in ways.iter_mut().filter(|(_, v)| dropped && !holds_iter(v)) {
                    self.end_drain(st, &all)?;
                }
                let given = c.call.args.iter().skip(1).cloned();
                let functions: Vec<_> = all.functions().into_iter().chain(given).collect();
                for (st, v) in &mut ways {
                    let left = at.as_ref().map(|at| st.mem.read_target(self.cx, at));
                    let kept = [Some(&*v), left.as_ref()];
                    self.frees_unless(st, &functions, &kept, &[]);
                }
                Ok(Some(ways))
            }
            done => Ok(done),
        });
        done.and_then(|done| done).transpose()
    }

    /// What a consumer returns, and what it leaves of the iterator.
    fn used_up(
        &self,
        mut st: State,
        at: Option<Target>,
        v: Value,
        left: Iter,
    ) -> Result<Vec<(State, Value)>, Stuck> {
        if let Some(at) = at {
            self.leave(&mut st, &at, left)?;
        }
        Ok(vec![(st, v)])
    }

    pub(crate) fn iter_over(&self, st: &State, this: Value) -> Option<Value> {
        match this {
            Value::Iter(_) => Some(this),
            Value::Record(ref def, _) if def.name == FROM_FN => Some(this),
            Value::Record(..) => self.as_iter(this).map(Self::from_iter),
            Value::Ref(at) => match st.mem.read_target(self.cx, &at) {
                Value::Seq(s) => {
                    let len = self.cx.settled(s.len);
                    Some(Value::Iter(Box::new(Self::elements(at, len))))
                }
                Value::Ref(further) => self.iter_over(st, Value::Ref(further)),
                Value::Enum(e) => self.held_in(&e, Some(&at)),
                Value::Record(def, _) if def.name == FROM_FN => Some(Value::Ref(at)),
                v => self.as_iter(v).map(|_| Value::Ref(at)),
            },
            Value::Seq(s) => {
                let len = self.cx.settled(s.len);
                Some(Value::Iter(Box::new(Self::items_of(s, len))))
            }
            Value::Enum(e) => self.held_in(&e, None),
            _ => None,
        }
    }

    /// The items of an `Option` or a `Result`, of which there is one or none. A reference to
    /// it, for one that is `at` a place.
    pub(super) fn held_in(&self, e: &EnumValue, at: Option<&Target>) -> Option<Value> {
        let good = match e.def.name.as_str() {
            "std::option::Option" => 1,
            "std::result::Result" => 0,
            _ => return None,
        };
        let ty = e.def.variants[good as usize].payload.fields.first()?.ty.clone();
        let (elem, item) = match at {
            Some(at) => {
                let part = at.step(Step::Payload(good)).step(Step::Field(0));
                (Ty::Ref { mutable: false, to: Box::new(ty) }, Value::Ref(part))
            }
            None => (ty, e.payload.get(&good).and_then(|p| p.first()).cloned()?),
        };
        let len = smt::ite(e.is(good)?, usize_word(1), usize_word(0));
        let Value::Seq(s) = Value::array(elem, vec![item]) else { return None };
        Some(Self::from_iter(Self::items_of(Seq { len, ..s }, len)))
    }

    /// `Ok(None)` for a method no arm answers.
    fn iterate(
        &mut self,
        mut st: State,
        c: &StdCall<'_>,
        at: Option<Target>,
        whole: Iter,
    ) -> Result<Option<Vec<(State, Value)>>, Stuck> {
        let depth = c.call.depth;
        let boxed = |it: Iter| Value::Iter(Box::new(it));
        // The adapters only wrap what they are given. On a `&mut I` that is the `&mut`.
        let it = at.clone().map_or_else(|| whole.clone(), Iter::At);
        let adapted = match c.method() {
            "copied" | "cloned" => {
                // `cloned::<'_, T>` clones each when it is asked for.
                let copies = c.method() == "copied";
                match c.path.generics.last() {
                    _ if copies => Some(boxed(Iter::Copied(Box::new(it.clone())))),
                    Some(t) if self.clones_with(&mut st, t) => {
                        Some(boxed(Iter::Copied(Box::new(it.clone()))))
                    }
                    Some(t) if self.is_cloned_by_counting(t) => {
                        let clone = Value::Fn(format!("<{} as Clone>::clone", ty_label(t)).into());
                        Some(boxed(Iter::Map(Box::new(it.clone()), clone)))
                    }
                    _ => return Ok(None),
                }
            }
            "enumerate" => Some(boxed(Iter::Enumerate(Box::new(it.clone()), usize_word(0)))),
            "rev" => Some(boxed(Iter::Rev(Box::new(it.clone())))),
            "map" => Some(boxed(Iter::Map(Box::new(it.clone()), c.arg(1)))),
            "filter" => Some(boxed(Iter::Filter(Box::new(it.clone()), c.arg(1)))),
            "zip" | "chain" => {
                let other = self.iter_over(&st, self.cx.force(&c.arg(1)));
                let Some(other) = other.and_then(|v| self.as_iter(v)) else { return Ok(None) };
                let (a, b) = (Box::new(it.clone()), Box::new(other));
                Some(boxed(if c.method() == "zip" {
                    Iter::Zip(a, b, false)
                } else {
                    Iter::Chain(a, b)
                }))
            }
            "by_ref" => return Ok(at.map(|at| vec![(st, Value::Ref(at))])),
            "skip" | "take" | "step_by" => {
                let Value::Word(v, _) = self.cx.force(&c.arg(1)) else { return Ok(None) };
                let v = self.cx.settled(v);
                let inner = Box::new(it.clone());
                // Where nothing can tell the difference it is done at once. What it takes to
                // drop the others can.
                let is_free = self.counting(&st).is_none() || self.owns(&it) == Glue::Nothing;
                let left = self.remaining(&it).filter(|_| is_free);
                let left = left.filter(|_| self.discards_all(&it, "").is_ok());
                Some(boxed(match c.method() {
                    "skip" if left.is_some() => self.without(&it, v, false),
                    "take" if left.is_some() => {
                        self.without(&it, less(left.expect("just asked"), v), true)
                    }
                    "skip" => Iter::Skip(inner, v),
                    "take" => Iter::Take(inner, v),
                    _ => {
                        let zero = smt::eq_const(v, 0);
                        self.panic_if(&mut st, zero, "assertion failed: step != 0");
                        let n = constant(v).filter(|n| *n < 1 << 32);
                        Iter::StepBy(inner, n.ok_or_else(|| c.refuse(NOT_FIXED))?, smt::truth(true))
                    }
                }))
            }
            "filter_map" => Some(boxed(Iter::FilterMap(Box::new(it.clone()), c.arg(1)))),
            "skip_while" => {
                Some(boxed(Iter::SkipWhile(Box::new(it.clone()), c.arg(1), smt::truth(false))))
            }
            "take_while" => {
                Some(boxed(Iter::TakeWhile(Box::new(it.clone()), c.arg(1), smt::truth(false))))
            }
            _ => None,
        };
        if let Some(v) = adapted {
            return Ok(Some(vec![(st, v)]));
        }
        let mut it = whole;

        if let Some((v, left)) = self.consume(&mut st, c, &it, false)? {
            return self.used_up(st, at, v, left).map(Some);
        }
        let v = match c.method() {
            "next" | "next_back" | "nth" => {
                let Some(def) = enum_def(self, &c.call.ret) else { return Ok(None) };
                if c.method() == "nth" {
                    let n = c.arg(1).word().ok_or_else(|| c.refuse("at an unknown position"))?;
                    self.skip(&mut st, &mut it, self.cx.settled(n), depth, c.name())?;
                }
                let p = match c.method() {
                    "next_back" => self.pull_back(&mut st, &mut it, depth, c.name())?,
                    _ => self.pull(&mut st, &mut it, depth, c.name())?,
                };
                Value::some(&def, p.some, p.item)
            }
            "len" => match self.exactly(&st, &it) {
                Some((n, fits)) if smt::truth_of(fits) == Some(true) => Value::usize(n),
                _ => return Err(needs_length(c.name())),
            },
            "size_hint" => {
                let Some((least, known, most)) = self.between(&st, &it) else {
                    return Err(c.refuse("of an iterator that does not know how many there are"));
                };
                let most = Value::some(&EnumDef::option(Ty::Usize), known, Value::usize(most));
                Value::tuple(vec![Value::usize(least), most])
            }
            "count" if self.remaining(&it).is_some() => {
                let n = self.remaining(&it).expect("just asked");
                self.discards_all(&it, c.name())?;
                // Through a `&mut` it is not consumed, only emptied.
                it = Iter::nothing();
                Value::usize(n)
            }
            "count" => {
                let mut n = usize_word(0);
                self.each(&mut st, &mut it, depth, c.name(), |m, _, p| {
                    m.discards(&p, c.name())?;
                    n = smt::ite(p.some, smt::add(n, usize_word(1)), n);
                    Ok(smt::truth(false))
                })?;
                Value::usize(n)
            }
            "sum" | "product" if Real::of(&c.call.ret).is_some() => {
                let Some(real) = Real::of(&c.call.ret) else { return Ok(None) };
                // The sum of nothing is `-0.0`, which changes no number that it is added to.
                let (op, unit) = match c.method() {
                    "sum" => (BinOp::Add, "-0.0"),
                    _ => (BinOp::Mul, "1.0"),
                };
                let unit = real.literal(unit).expect("a number");
                let mut acc = Value::Float(Float::constant(unit, real));
                let name = c.name().to_string();
                self.each(&mut st, &mut it, depth, c.name(), |m, st, p| {
                    let next = m.cx.operate(op, &acc, &m.item(st, &p), m.chooses());
                    if next == Value::Unknown {
                        return Err(format!("`{name}` over items that are not known"));
                    }
                    acc = m.cx.select(p.some, &next, &acc);
                    Ok(smt::truth(false))
                })?;
                acc
            }
            "sum" | "product" => {
                let Some(int) = Int::of(&c.call.ret) else { return Ok(None) };
                let (op, unit) = match c.method() {
                    "sum" => (BinOp::Add, 0),
                    _ => (BinOp::Mul, 1),
                };
                let mut acc = smt::word(unit, int.width());
                let name = c.name().to_string();
                self.each(&mut st, &mut it, depth, c.name(), |m, st, p| {
                    let Value::Word(x, t) = m.item(st, &p) else {
                        return Err(format!("`{name}` over items that are not known"));
                    };
                    if t != int {
                        return Err(format!("`{name}` over items that are not known"));
                    }
                    if let Some(over) = overflow_pred(op, acc, x, int.is_signed()) {
                        let message = match op {
                            BinOp::Add => "attempt to add with overflow",
                            _ => "attempt to multiply with overflow",
                        };
                        m.overflow_if(st, smt::and(p.some, over), message);
                    }
                    let next = match op {
                        BinOp::Add => smt::add(acc, x),
                        _ => smt::mul(acc, x),
                    };
                    acc = match p.settled() {
                        Some(true) => next,
                        _ => smt::ite(p.some, next, acc),
                    };
                    Ok(smt::truth(false))
                })?;
                Value::Word(acc, int)
            }
            "fold" => {
                let mut acc = c.arg(1);
                let (f, ret) = (c.arg(2), c.call.ret.clone());
                self.each(&mut st, &mut it, depth, c.name(), |m, st, p| {
                    let args = vec![acc.clone(), p.item.clone()];
                    let next = m.apply(st, p.some, &f, args.into(), &ret, depth)?;
                    acc = m.cx.select(p.some, &next, &acc);
                    Ok(smt::truth(false))
                })?;
                acc
            }
            "for_each" => {
                let f = c.arg(1);
                self.each(&mut st, &mut it, depth, c.name(), |m, st, p| {
                    m.apply(st, p.some, &f, vec![p.item.clone()].into(), &Ty::Unit, depth)?;
                    Ok(smt::truth(false))
                })?;
                Value::unit()
            }
            "all" | "any" => {
                let all = c.method() == "all";
                let f = c.arg(1);
                let mut stop = smt::truth(false);
                self.each(&mut st, &mut it, depth, c.name(), |m, st, p| {
                    let live = smt::and(p.some, smt::not(stop));
                    let yes = m.test(st, live, &f, vec![p.item.clone()].into(), depth)?;
                    let ends = if all { smt::and(live, smt::not(yes)) } else { yes };
                    stop = smt::or(stop, ends);
                    Ok(stop)
                })?;
                Value::Bool(if all { smt::not(stop) } else { stop })
            }
            "find" | "position" => {
                let Some(def) = enum_def(self, &c.call.ret) else { return Ok(None) };
                let f = c.arg(1);
                let find = c.method() == "find";
                let mut found = smt::truth(false);
                let mut hit = Value::Unknown;
                let mut at_index = usize_word(0);
                self.each(&mut st, &mut it, depth, c.name(), |m, st, p| {
                    m.discards(&p, c.name())?;
                    let live = smt::and(p.some, smt::not(found));
                    let arg = if find { m.borrowed(&p.item) } else { p.item.clone() };
                    let yes = m.test(st, live, &f, vec![arg].into(), depth)?;
                    let item = if find { p.item.clone() } else { Value::usize(at_index) };
                    hit = m.replaced(found, yes, item, &hit);
                    found = smt::or(found, yes);
                    at_index = smt::add(at_index, usize_word(1));
                    Ok(found)
                })?;
                Value::some(&def, found, hit)
            }
            "last" if self.remaining(&it).is_some() => {
                let Some(def) = enum_def(self, &c.call.ret) else { return Ok(None) };
                self.discards_all(&it, c.name())?;
                let p = self.pull_back(&mut st, &mut it, depth, c.name())?;
                it = Iter::nothing();
                Value::some(&def, p.some, p.item)
            }
            "last" | "max" | "min" => {
                let Some(def) = enum_def(self, &c.call.ret) else { return Ok(None) };
                let mut some = smt::truth(false);
                let mut best = Value::Unknown;
                let name = c.name().to_string();
                let method = c.method().to_string();
                self.each(&mut st, &mut it, depth, c.name(), |m, st, p| {
                    m.discards(&p, c.name())?;
                    let next = if some == smt::truth(false) || method == "last" {
                        p.item.clone()
                    } else {
                        let v = m
                            .extreme(st, &best, &p.item, method == "max")
                            .ok_or_else(|| format!("`{name}` over items with no known order"))?;
                        m.cx.select(some, &v, &p.item)
                    };
                    best = m.replaced(some, p.some, next, &best);
                    some = smt::or(some, p.some);
                    Ok(smt::truth(false))
                })?;
                Value::some(&def, some, best)
            }
            "max_by" | "min_by" => {
                let Some(def) = enum_def(self, &c.call.ret) else { return Ok(None) };
                let mut some = smt::truth(false);
                let mut best = Value::Unknown;
                let (f, name) = (c.arg(1), c.name().to_string());
                let largest = c.method() == "max_by";
                self.each(&mut st, &mut it, depth, c.name(), |m, st, p| {
                    m.discards(&p, &name)?;
                    let both = smt::and(some, p.some);
                    let mut better = p.some;
                    if smt::truth_of(both) != Some(false) {
                        let args = vec![m.borrowed(&best), m.borrowed(&p.item)];
                        let asked = m.apply(st, both, &f, args.into(), &untyped(), depth)?;
                        let above = match m.cx.force(&asked) {
                            Value::Enum(order) => order.is(2),
                            _ => None,
                        };
                        let above = above.ok_or("a closure's result is not known")?;
                        // The last of equal ones is the largest, and the first the smallest.
                        let better_one = if largest { smt::not(above) } else { above };
                        better = smt::and(p.some, smt::or(smt::not(some), better_one));
                    }
                    best = m.replaced(some, better, p.item.clone(), &best);
                    some = smt::or(some, p.some);
                    Ok(smt::truth(false))
                })?;
                Value::some(&def, some, best)
            }
            "max_by_key" | "min_by_key" => {
                let Some(def) = enum_def(self, &c.call.ret) else { return Ok(None) };
                let mut some = smt::truth(false);
                let (mut best, mut top) = (Value::Unknown, Value::Unknown);
                let (f, name) = (c.arg(1), c.name().to_string());
                // The last of equal ones is the largest, and the first the smallest.
                let beats = if c.method() == "max_by_key" { BinOp::Ge } else { BinOp::Lt };
                self.each(&mut st, &mut it, depth, c.name(), |m, st, p| {
                    m.discards(&p, &name)?;
                    let arg = m.borrowed(&p.item);
                    let key = m.apply(st, p.some, &f, vec![arg].into(), &untyped(), depth)?;
                    let better = match smt::truth_of(some) {
                        Some(false) => p.some,
                        _ if p.settled() == Some(false) => p.some,
                        _ => {
                            let better = m.order(st, &key, &top, beats);
                            let better = better
                                .ok_or_else(|| format!("`{name}` over keys with no known order"))?;
                            smt::and(p.some, smt::or(smt::not(some), better))
                        }
                    };
                    best = m.replaced(some, better, p.item.clone(), &best);
                    top = m.replaced(some, better, key, &top);
                    some = smt::or(some, p.some);
                    Ok(smt::truth(false))
                })?;
                Value::some(&def, some, best)
            }
            "collect" => {
                let to = self.cx.layouts.shape(&c.call.ret);
                let all = std::mem::replace(&mut it, Iter::nothing());
                match to {
                    Shape::Vec(elem) => self.gathered(&mut st, all, elem, depth, c.name())?,
                    Shape::String => self.gathered_text(&mut st, all, c)?,
                    _ => return Ok(None),
                }
            }
            _ => return Ok(None),
        };
        if let Some(at) = at {
            self.leave(&mut st, &at, it)?;
        }
        Ok(Some(vec![(st, v)]))
    }

    /// A `Vec` of the items.
    pub(super) fn gathered(
        &mut self,
        st: &mut State,
        it: Iter,
        elem: Ty,
        depth: u32,
        name: &str,
    ) -> Result<Value, Stuck> {
        if it.is_counted() {
            // The buffer is made for as many as there will be at least.
            let seen = self.taken(&mut st.clone(), &it, true).unwrap_or_else(|_| it.clone());
            match self.cx.at_least(&seen, &st.mem) {
                Some(n) => self.has_to_fit(st, n, &elem),
                None => self.unknown("whether as many items as there are fit into memory"),
            }
        }
        self.all_of(st, it, elem, depth, name)
    }

    /// The items as a sequence, which there is room for.
    pub(super) fn all_of(
        &mut self,
        st: &mut State,
        mut it: Iter,
        elem: Ty,
        depth: u32,
        name: &str,
    ) -> Result<Value, Stuck> {
        if let Some(all) = self.collect_open(st, &it, &elem, name, false)? {
            return Ok(all);
        }
        let (mut after, whole) = (st.clone(), it.clone());
        let one_by_one = self.attempt(|m| {
            let Value::Seq(mut out) = m.empty(elem.clone()) else { unreachable!("a sequence") };
            m.each(&mut after, &mut it, depth, name, |m, _, p| {
                let len = out.len;
                out = m.pushed(out.clone(), len, p.some, p.item.clone());
                Ok(smt::truth(false))
            })?;
            Ok(Value::Seq(out))
        });
        match one_by_one {
            Ok(v) => {
                *st = after;
                Ok(v)
            }
            Err((why, found)) => match self.collect_open(st, &whole, &elem, name, true)? {
                Some(v) => Ok(v),
                None => {
                    self.report.obligations.extend(found);
                    Err(why)
                }
            },
        }
    }

    /// The elements of a sequence, by value.
    pub(super) fn items_of(s: Seq, len: Var) -> Iter {
        let (front, back) = (usize_word(0), usize_word(0));
        Iter::Elements { of: Elements::Owned(s), len, front, back }
    }

    /// A reference to a value that is in no place of its own.
    fn borrowed(&self, v: &Value) -> Value {
        self.literal(v.clone())
    }

    /// The number an item is, through a reference to it.
    fn item(&self, st: &State, p: &Pulled) -> Value {
        self.follow(st, &p.item)
    }

    /// Pull items until there are no more, or until `step` says it is done. From then on the
    /// iterator is not asked, and what is left of it is what there was.
    pub(super) fn each(
        &mut self,
        st: &mut State,
        it: &mut Iter,
        depth: u32,
        name: &str,
        step: impl FnMut(&mut Self, &mut State, Pulled) -> Result<Pred, Stuck>,
    ) -> Result<(), Stuck> {
        self.each_unless(smt::truth(false), st, it, depth, name, step)
    }

    /// The same where it can be `stopped` before the first of them.
    fn each_unless(
        &mut self,
        mut stopped: Pred,
        st: &mut State,
        it: &mut Iter,
        depth: u32,
        name: &str,
        mut step: impl FnMut(&mut Self, &mut State, Pulled) -> Result<Pred, Stuck>,
    ) -> Result<(), Stuck> {
        let mut open = 0;
        let mut next = it.clone();
        for _ in 0..=MAX_ITEMS {
            if self.out_of_budget() {
                return Err(format!("`{name}` ran out of time"));
            }
            let goes_on = smt::not(stopped);
            let mut p = match self.remaining(&next) {
                Some(_) => self.pull(st, &mut next, depth, name)?,
                None => self.ask_where(st, goes_on, &mut next, depth, name)?,
            };
            p.left = st.mem.steps().and_then(|_| self.asked(st, &next, false, None));
            *it = match smt::truth_of(goes_on) {
                Some(true) => next.clone(),
                _ => self.moved(goes_on, next.clone(), it),
            };
            match p.settled() {
                Some(false) => return Ok(()),
                Some(true) => {}
                None => {
                    open += 1;
                    let more = smt::and(p.some, goes_on);
                    if self.never(smt::and(st.path, more)) {
                        return Ok(());
                    }
                    if open > MAX_OPEN {
                        break;
                    }
                }
            }
            st.absorb(self.cx);
            stopped = step(self, st, p)?;
            st.absorb(self.cx);
            if smt::truth_of(stopped) == Some(true) {
                return Ok(());
            }
        }
        Err(needs_length(name))
    }

    /// The iterator at a place.
    pub(super) fn there(&self, st: &State, place: &Target) -> Option<Iter> {
        self.as_iter(st.mem.read_target(self.cx, place))
    }

    pub(super) fn leave(&self, st: &mut State, place: &Target, it: Iter) -> Result<(), Stuck> {
        let left = Self::from_iter(it);
        // `len` and `size_hint` only look at it, and may do so behind a `&`.
        if st.mem.read_target(self.cx, place) == left {
            return Ok(());
        }
        let left = st.mem.write_target(self.cx, place, left);
        left.map_err(|_| "an iterator that could not be followed".into())
    }

    /// The same iterator with nothing of it left where it is. What is behind it there is
    /// known where a consumer goes through the `whole` of it.
    pub(super) fn taken(&self, st: &mut State, it: &Iter, whole: bool) -> Result<Iter, Stuck> {
        // The first items of one, where they can be counted.
        if let (Iter::Take(i, n), true) = (it, whole) {
            if let Iter::At(place) = &**i {
                let there = self.there(st, place).ok_or("an iterator that is not known")?;
                if self.remaining(&there).is_some() && self.discards_all(&there, "").is_ok() {
                    self.leave(st, place, self.without(&there, *n, false))?;
                    return Ok(Iter::Take(Box::new(there), *n));
                }
            }
        }
        let mut inner = |i: &Iter, whole| self.taken(st, i, whole).map(Box::new);
        Ok(match it {
            Iter::At(place) => {
                let there = self.there(st, place).ok_or("an iterator that is not known")?;
                let there = self.taken(st, &there, whole)?;
                self.leave(st, place, if whole { Iter::nothing() } else { Iter::Lost })?;
                there
            }
            Iter::Elements { .. } | Iter::Range(_) => it.clone(),
            Iter::Chars(_) | Iter::Pieces(_) => it.clone(),
            Iter::Queue(_) | Iter::Lost => it.clone(),
            Iter::Copied(i) => Iter::Copied(inner(i, whole)?),
            Iter::Enumerate(i, n) => Iter::Enumerate(inner(i, whole)?, *n),
            Iter::Rev(i) => Iter::Rev(inner(i, whole)?),
            Iter::Map(i, f) => Iter::Map(inner(i, whole)?, f.clone()),
            Iter::Filter(i, f) => Iter::Filter(inner(i, whole)?, f.clone()),
            Iter::FilterMap(i, f) => Iter::FilterMap(inner(i, whole)?, f.clone()),
            Iter::SkipWhile(i, f, begun) => Iter::SkipWhile(inner(i, whole)?, f.clone(), *begun),
            Iter::Skip(i, n) => Iter::Skip(inner(i, whole)?, *n),
            Iter::Chain(a, b) => Iter::Chain(inner(a, whole)?, inner(b, whole)?),
            Iter::Take(i, n) => Iter::Take(inner(i, false)?, *n),
            Iter::StepBy(i, step, first) => Iter::StepBy(inner(i, false)?, *step, *first),
            Iter::TakeWhile(i, f, ended) => Iter::TakeWhile(inner(i, false)?, f.clone(), *ended),
            Iter::Zip(a, b, even) => Iter::Zip(inner(a, false)?, inner(b, false)?, *even),
            Iter::Front(..) | Iter::Past(..) | Iter::Kept(..) => {
                return Err("an iterator that is not known".into());
            }
        })
    }

    /// The next item, or the last one, of the iterator at a place.
    fn pull_there(
        &mut self,
        st: &mut State,
        place: &Target,
        back: bool,
        depth: u32,
        name: &str,
    ) -> Result<Pulled, Stuck> {
        let mut there = self.there(st, place).ok_or_else(|| stopped(name))?;
        let p = match back {
            true => self.pull_back(st, &mut there, depth, name)?,
            false => self.pull(st, &mut there, depth, name)?,
        };
        self.leave(st, place, there)?;
        Ok(p)
    }

    /// The next item.
    fn pull(
        &mut self,
        st: &mut State,
        it: &mut Iter,
        depth: u32,
        name: &str,
    ) -> Result<Pulled, Stuck> {
        Ok(match it {
            Iter::Elements { of, len, front, back } => {
                let some = smt::ult(smt::add(*front, *back), *len);
                let item = self.cx.element_at(of, *front);
                *front = smt::add(*front, usize_word(1));
                Pulled::new(some, item)
            }
            Iter::Range(v) => self.range_next(v, false).ok_or_else(|| unknown(name))?,
            Iter::Chars(c) => self.char_next(c, false).ok_or_else(|| no_text(name))?,
            Iter::Pieces(p) => self.next_piece(st, p, false, name)?,
            Iter::At(place) => self.pull_there(st, place, false, depth, name)?,
            Iter::Copied(inner) => {
                let p = self.pull(st, inner, depth, name)?;
                let item = self.behind(st, &p);
                Pulled { item, ..p }
            }
            Iter::Enumerate(inner, n) => {
                let p = self.pull(st, inner, depth, name)?;
                let item = Value::tuple(vec![Value::usize(*n), p.item]);
                *n = smt::add(*n, usize_word(1));
                Pulled { item, ..p }
            }
            Iter::Rev(inner) => self.pull_back(st, inner, depth, name)?,
            Iter::Skip(inner, n) if constant(*n) == Some(0) => self.pull(st, inner, depth, name)?,
            Iter::Skip(..) | Iter::Zip(..) => self.pull_to_end(st, it, depth, name)?,
            Iter::Take(inner, n) => match constant(*n) {
                Some(0) => Pulled::none(),
                Some(k) => {
                    *n = usize_word(k - 1);
                    self.pull(st, inner, depth, name)?
                }
                // With no more to take, the iterator inside is not asked.
                None => {
                    let left = smt::not(smt::eq_const(*n, 0));
                    *n = less(*n, usize_word(1));
                    self.pull_where(st, left, inner, depth, name)?
                }
            },
            Iter::TakeWhile(inner, f, ended) => {
                let f = f.clone();
                let p = self.pull_where(st, smt::not(*ended), inner, depth, name)?;
                self.discards(&p, name)?;
                let arg = self.borrowed(&p.item);
                let some = self.test(st, p.some, &f, vec![arg].into(), depth)?;
                *ended = smt::or(*ended, smt::and(p.some, smt::not(some)));
                Pulled::new(some, p.item)
            }
            Iter::StepBy(inner, step, first) => {
                let first = std::mem::replace(first, smt::truth(false));
                let between = smt::ite(first, usize_word(0), usize_word(*step - 1));
                self.skip(st, inner, between, depth, name)?;
                self.pull(st, inner, depth, name)?
            }
            Iter::Map(inner, f) => {
                let p = self.pull(st, inner, depth, name)?;
                let item = self.apply(st, p.some, f, vec![p.item].into(), &untyped(), depth)?;
                self.if_reached(st, p.some, item)
            }
            // The second is asked only when the first had none left.
            Iter::Chain(a, b) => {
                let (mut next, mark, before) = (a.clone(), self.mark(), st.mem.clone());
                let p = self.pull(st, &mut next, depth, name)?;
                if p.settled() == Some(true) {
                    *a = next;
                    return Ok(p);
                }
                **a = self.once_asked(st, a, *next, p.some, (&mark, &before));
                let q = self.pull_where(st, smt::not(p.some), b, depth, name)?;
                let item = self.replaced(q.some, p.some, p.item, &q.item);
                Pulled::new(smt::or(p.some, q.some), item)
            }
            Iter::SkipWhile(inner, _, begun) if smt::truth_of(*begun) == Some(true) => {
                self.pull(st, inner, depth, name)?
            }
            Iter::SkipWhile(inner, f, begun) if smt::truth_of(*begun).is_none() => {
                let begun = *begun;
                let one = |is| Iter::SkipWhile(inner.clone(), f.clone(), smt::truth(is));
                let (mut later, mut first) = (one(true), one(false));
                let p = self.pull_where(st, begun, &mut later, depth, name)?;
                let q = self.pull_where(st, smt::not(begun), &mut first, depth, name)?;
                *it = self.moved(begun, later, &first);
                let item = self.replaced(q.some, p.some, p.item, &q.item);
                Pulled::new(smt::or(p.some, q.some), item)
            }
            // Which item comes next depends on the input.
            Iter::Filter(..) | Iter::FilterMap(..) | Iter::SkipWhile(..) => {
                // The loop that a guess is about goes on with the same iterator.
                if self.mode.cuts {
                    if let Some(p) = self.next_kept(st, it, name) {
                        return Ok(p);
                    }
                }
                let (before, all) = (st.clone(), it.clone());
                match self.attempt(|m| m.queue(st, it, false, depth, name)) {
                    Ok(()) => self.pull(st, it, depth, name)?,
                    Err((why, _)) => {
                        (*st, *it) = (before, all);
                        self.next_kept(st, it, name).ok_or(why)?
                    }
                }
            }
            Iter::Queue(q) => self.take_first(q, false),
            Iter::Front(..) | Iter::Past(..) | Iter::Kept(..) | Iter::Lost => {
                return Err(stopped(name));
            }
        })
    }

    /// What a closure made of an item, or none where it was never run.
    fn if_reached(&self, st: &State, some: Pred, item: Value) -> Pulled {
        match item == Value::Unknown && self.is_dead(smt::and(st.path, some)) {
            true => Pulled::none(),
            false => Pulled::new(some, item),
        }
    }

    /// The next item of a `zip` or a `skip`.
    ///
    /// Whether one that has none left asks what is inside is not documented, and `std` does it
    /// with one version and one consumer and not with the next: where it knows how many there
    /// are, it stops there. So an iterator inside that still has an item, or one that drops some
    /// before it finds that there is none, has to make no difference.
    fn pull_to_end(
        &mut self,
        st: &mut State,
        it: &mut Iter,
        depth: u32,
        name: &str,
    ) -> Result<Pulled, Stuck> {
        let (mark, before, whole) = (self.mark(), st.clone(), it.clone());
        let pulled = self.ask(st, it, depth, name);
        if pulled.is_ok() && !self.is_noticed(&mark, &before.mem, st) {
            return pulled;
        }
        let after = self.mark();
        let has = self.ask(&mut before.clone(), &mut uncalled(&whole), depth, name);
        let has = has.map_or(smt::truth(false), |p| p.some);
        let mut ended = before.clone();
        ended.assume(smt::not(has));
        let is_asked = !self.is_dead(ended.path)
            && (self.ask(&mut ended, &mut whole.clone(), depth, name).is_err()
                || self.is_noticed(&after, &before.mem, &ended));
        self.forget(&after);
        if !is_asked {
            return pulled;
        }
        self.forget(&mark);
        // What it does as long as there is an item is certain.
        let mut inside = before;
        inside.assume(has);
        let sure = self.attempt(|m| m.ask(&mut inside, &mut whole.clone(), depth, name));
        sure.map_err(|(why, _)| why)?;
        Err(format!(
            "`{name}` where the end of a `zip` or a `skip` can be noticed: a closure inside can \
             panic or write for an item that nothing comes of"
        ))
    }

    /// Ask what is inside of a `zip` or a `skip`.
    fn ask(
        &mut self,
        st: &mut State,
        it: &mut Iter,
        depth: u32,
        name: &str,
    ) -> Result<Pulled, Stuck> {
        match it {
            Iter::Skip(inner, n) => {
                let k = std::mem::replace(n, usize_word(0));
                self.skip(st, inner, k, depth, name)?;
                self.pull(st, inner, depth, name)
            }
            // The second is asked only when the first had one.
            Iter::Zip(a, b, _) => {
                let p = self.pull(st, a, depth, name)?;
                let q = self.pull_where(st, p.some, b, depth, name)?;
                Ok(Pulled::new(q.some, Value::tuple(vec![p.item, q.item])))
            }
            it => self.pull(st, it, depth, name),
        }
    }

    /// The next item of an iterator that is asked for one only where `when` holds.
    fn pull_where(
        &mut self,
        st: &mut State,
        when: Pred,
        it: &mut Iter,
        depth: u32,
        name: &str,
    ) -> Result<Pulled, Stuck> {
        let mut next = it.clone();
        let p = self.ask_where(st, when, &mut next, depth, name)?;
        match smt::truth_of(when) {
            Some(true) => *it = next,
            Some(false) => {}
            None => *it = self.moved(when, next, it),
        }
        Ok(p)
    }

    /// The same, and the iterator is the one after it was asked.
    fn ask_where(
        &mut self,
        st: &mut State,
        when: Pred,
        it: &mut Iter,
        depth: u32,
        name: &str,
    ) -> Result<Pulled, Stuck> {
        if smt::truth_of(when) == Some(true) {
            return self.pull(st, it, depth, name);
        }
        let mut pulled = None;
        self.guarded(st, when, |m, mut st| {
            pulled = Some(m.pull(&mut st, it, depth, name)?);
            Ok(vec![(st, Value::unit())])
        })?;
        let Some(p) = pulled else { return Ok(Pulled::none()) };
        Ok(Pulled::new(smt::and(when, p.some), p.item))
    }

    /// What the part of a `chain` that is asked first is after that. The library never asks it
    /// again once it had none, and here it says so again. One that had none can stay as it was for
    /// that, unless a closure in it was run that can be noticed: `take_while` runs its closure for
    /// the item that it ends at, and would do so once more. Where steps are counted, those of a
    /// `filter` that finds none have to show as well.
    fn once_asked(
        &self,
        st: &State,
        was: &Iter,
        next: Iter,
        some: Pred,
        (mark, before): (&Mark, &Memory),
    ) -> Iter {
        let is_counted = st.mem.steps().is_some() && !ends_at_once(was);
        match is_counted || self.is_noticed(mark, before, st) {
            true => next,
            false => self.moved(some, next, was),
        }
    }

    /// An iterator that went on where the condition holds, and stayed where it does not.
    fn moved(&self, when: Pred, next: Iter, stayed: &Iter) -> Iter {
        let boxed = |it: Iter| Value::Iter(Box::new(it));
        match self.cx.select(when, &boxed(next), &boxed(stayed.clone())) {
            Value::Iter(it) => *it,
            _ => Iter::Lost,
        }
    }

    /// The last item.
    fn pull_back(
        &mut self,
        st: &mut State,
        it: &mut Iter,
        depth: u32,
        name: &str,
    ) -> Result<Pulled, Stuck> {
        Ok(match it {
            Iter::Elements { of, len, front, back } => {
                let some = smt::ult(smt::add(*front, *back), *len);
                *back = smt::add(*back, usize_word(1));
                let at = smt::sub(*len, *back);
                Pulled::new(some, self.cx.element_at(of, at))
            }
            Iter::Range(v) => self.range_next(v, true).ok_or_else(|| unknown(name))?,
            Iter::Chars(c) => self.char_next(c, true).ok_or_else(|| no_text(name))?,
            Iter::Pieces(p) => self.next_piece(st, p, true, name)?,
            Iter::At(place) => self.pull_there(st, place, true, depth, name)?,
            Iter::Copied(inner) => {
                let p = self.pull_back(st, inner, depth, name)?;
                let item = self.behind(st, &p);
                Pulled { item, ..p }
            }
            Iter::Enumerate(inner, n) => {
                let left = self.remaining(inner);
                let all = || self.cx.positions(inner, &st.mem).filter(|_| is_full(inner));
                let left = left.or_else(all).ok_or_else(|| needs_length(name))?;
                let at = smt::sub(smt::add(*n, left), usize_word(1));
                let p = self.pull_back(st, inner, depth, name)?;
                Pulled::new(p.some, Value::tuple(vec![Value::usize(at), p.item]))
            }
            Iter::Rev(inner) => self.pull(st, inner, depth, name)?,
            Iter::Queue(q) => self.take_first(q, true),
            Iter::Map(inner, f) => {
                let p = self.pull_back(st, inner, depth, name)?;
                let item = self.apply(st, p.some, f, vec![p.item].into(), &untyped(), depth)?;
                self.if_reached(st, p.some, item)
            }
            // It counts them, and asks as long as there are more than it skips.
            Iter::Skip(inner, n) if self.remaining(inner).is_none() && is_full(inner) => {
                let all = self.cx.positions(inner, &st.mem).ok_or_else(|| unknown(name))?;
                let mut behind = Iter::Rev(inner.clone());
                let p = self.pull_where(st, smt::ult(*n, all), &mut behind, depth, name)?;
                **inner = match behind {
                    Iter::Rev(i) => *i,
                    _ => Iter::Lost,
                };
                p
            }
            // Those that are skipped are not asked for from the back.
            Iter::Skip(inner, n) if self.remaining(inner).is_some() => {
                let k = std::mem::replace(n, usize_word(0));
                self.skip(st, inner, k, depth, name)?;
                self.pull_back(st, inner, depth, name)?
            }
            Iter::Take(inner, n) if self.remaining(inner).is_some() => {
                let left = self.remaining(inner).expect("just asked");
                let extra = less(left, *n);
                self.discards_all(inner, name)?;
                *it = self.without(inner, extra, true);
                self.pull_back(st, it, depth, name)?
            }
            // The longer one is made as short as the other one first.
            Iter::Zip(a, b, even) if self.remaining(a).is_some() && self.remaining(b).is_some() => {
                let left = |i: &Iter| self.remaining(i).expect("just asked");
                let (n, m) = (left(a), left(b));
                for (i, more) in [(&mut *a, less(n, m)), (&mut *b, less(m, n))] {
                    if !*even && constant(more) != Some(0) {
                        self.discards_all(i, name)?;
                        **i = self.without(i, more, true);
                    }
                }
                *even |= is_plain(a) && is_plain(b);
                let p = self.pull_back(st, a, depth, name)?;
                let q = self.pull_back(st, b, depth, name)?;
                Pulled::new(p.some, Value::tuple(vec![p.item, q.item]))
            }
            // The first is asked only when the second had none left.
            Iter::Chain(a, b) => {
                let (mut next, mark, before) = (b.clone(), self.mark(), st.mem.clone());
                let p = self.pull_back(st, &mut next, depth, name)?;
                if p.settled() == Some(true) {
                    *b = next;
                    return Ok(p);
                }
                **b = self.once_asked(st, b, *next, p.some, (&mark, &before));
                let mut behind = Iter::Rev(a.clone());
                let q = self.pull_where(st, smt::not(p.some), &mut behind, depth, name)?;
                **a = match behind {
                    Iter::Rev(i) => *i,
                    _ => Iter::Lost,
                };
                let item = self.replaced(q.some, p.some, p.item, &q.item);
                Pulled::new(smt::or(p.some, q.some), item)
            }
            Iter::Front(..) | Iter::Past(..) | Iter::Kept(..) | Iter::Lost => {
                return Err(stopped(name));
            }
            // Which item is last depends on all of them.
            it => {
                self.queue(st, it, true, depth, name)?;
                self.pull_back(st, it, depth, name)?
            }
        })
    }

    /// How far it is to the end, where steps are counted and it is known.
    fn goes_to(&self, st: &State, it: &Iter, back: bool) -> Option<Went> {
        st.mem.steps()?;
        Some(self.asked(st, it, back, None)?.went())
    }

    /// Work out every item now. That is only the same thing as working them out when
    /// they are asked for if doing it early cannot be noticed. From the `back`, items are
    /// thrown away that would never come from the front, so the closures run on all there are.
    fn queue(
        &mut self,
        st: &mut State,
        it: &mut Iter,
        back: bool,
        depth: u32,
        name: &str,
    ) -> Result<(), Stuck> {
        let asked = self.goes_to(st, it, back);
        if back {
            for inner in it.asks_mut().into_iter().flatten() {
                if self.remaining(inner).is_none() && !matches!(inner, Iter::Queue(_)) {
                    self.queue(st, inner, back, depth, name)?;
                }
            }
        }
        let (mark, before, all) = (self.mark(), st.clone(), it.clone());
        let one = self.closures_take(st, it).map(|each| each + 1);
        let one = one.filter(|_| self.goes_to(st, it, true) == self.goes_to(st, it, false));
        let all_of_it = self.goes_to(st, it, false).filter(|all| Some(*all) == asked);
        let kept = self.attempt(|m| m.items(st, it, false, depth, name));
        let (items, left) = kept.map_err(|(why, _)| why)?;
        if !self.is_noticed(&mark, &before.mem, st) {
            let gone = all_of_it.and_then(|all| {
                let with = left.into_iter().map(|left| Some(all.beyond(left?)));
                let (front, back) = (Went::nowhere(), Went::nowhere());
                Some(Gone { all, with: with.collect::<Option<_>>()?, front, back, one })
            });
            *it = Iter::Queue(Queue { items, gone });
            return Ok(());
        }
        self.forget(&mark);
        if !back {
            // Up to the first one that there is, they are asked for, so a panic is one.
            let (mut st, mut it) = (before, all);
            let sure = self.attempt(|m| m.items(&mut st, &mut it, true, depth, name));
            sure.map_err(|(why, _)| why)?;
        }
        Err(format!("`{name}` over a closure that can panic or write"))
    }

    /// Every item of an iterator that drops some, each with whether it is there, or those up
    /// to the `first` that is. Then how far it is to the end from behind each.
    fn items(
        &mut self,
        st: &mut State,
        it: &mut Iter,
        first: bool,
        depth: u32,
        name: &str,
    ) -> Result<(Vec<Perhaps>, Vec<Option<Went>>), Stuck> {
        let (mut kept, mut left) = (Vec::new(), Vec::new());
        let mut any = smt::truth(false);
        let own = match &*it {
            Iter::Filter(_, f) | Iter::FilterMap(_, f) | Iter::SkipWhile(_, f, _) => {
                self.one_call(st, f)
            }
            _ => Some(0),
        };
        let mut keep = |there: Pred, item: Value, behind: Option<Over>| {
            kept.push((there, item));
            left.push(behind.zip(own).map(|(mut o, own)| {
                o.calls(o.gives, own);
                o.went()
            }));
            any = smt::or(any, there);
            if first { any } else { smt::truth(false) }
        };
        match it {
            Iter::Filter(inner, f) => self.each(st, inner, depth, name, |m, st, p| {
                m.discards(&p, name)?;
                let arg = m.borrowed(&p.item);
                Ok(keep(m.test(st, p.some, f, vec![arg].into(), depth)?, p.item, p.left))
            })?,
            Iter::FilterMap(inner, f) => self.each(st, inner, depth, name, |m, st, p| {
                let made =
                    m.apply(st, p.some, f, vec![p.item.clone()].into(), &untyped(), depth)?;
                let made = m.cx.some_of(&made);
                let (some, item) = match p.settled() {
                    Some(false) => (smt::truth(false), Value::Unknown),
                    _ => made.ok_or_else(|| format!("`{name}` over items not known"))?,
                };
                Ok(keep(smt::and(p.some, some), item, p.left))
            })?,
            Iter::SkipWhile(inner, f, begun) => {
                let mut begun = *begun;
                self.each(st, inner, depth, name, |m, st, p| {
                    m.discards(&p, name)?;
                    let arg = m.borrowed(&p.item);
                    let asked = smt::and(p.some, smt::not(begun));
                    let still = m.test(st, asked, f, vec![arg].into(), depth)?;
                    begun = smt::or(begun, smt::and(asked, smt::not(still)));
                    Ok(keep(smt::and(p.some, begun), p.item, p.left))
                })?;
            }
            it => self.each(st, it, depth, name, |_, _, p| Ok(keep(p.some, p.item, p.left)))?,
        }
        Ok((kept, left))
    }

    /// Take the first item that is there; the others stay.
    fn take_first(&self, q: &mut Queue, back: bool) -> Pulled {
        let mut some = smt::truth(false);
        let mut item = Value::Unknown;
        let mut with = Went::nowhere();
        let n = q.items.len();
        for k in 0..n {
            let k = if back { n - 1 - k } else { k };
            let (is, v) = &mut q.items[k];
            item = self.cx.select(some, &item, v);
            if let Some(gone) = &q.gone {
                with = with.or_else(some, gone.with[k]);
            }
            let earlier = some;
            some = smt::or(some, *is);
            *is = smt::and(*is, earlier);
        }
        if back && q.gone.as_ref().is_some_and(|gone| gone.one.is_none()) {
            q.gone = None;
        }
        if let Some(gone) = &mut q.gone {
            // Where there is none they went over all that were left.
            if back {
                let from = gone.all.beyond(with);
                let steps = smt::add(from.steps, smt::word(gone.one.unwrap_or(0).into(), 128));
                let from = Went { steps, items: smt::add(from.items, smt::word(1, 128)) };
                let most = gone.all.beyond(gone.front);
                gone.back = from.or_else(smt::and(some, smt::ult(steps, most.steps)), most);
            } else {
                gone.front = with.or_else(some, gone.all.beyond(gone.back));
            }
        }
        Pulled::new(some, item)
    }

    /// Pull and forget `n` items.
    fn skip(
        &mut self,
        st: &mut State,
        it: &mut Iter,
        n: Var,
        depth: u32,
        name: &str,
    ) -> Result<(), Stuck> {
        match it {
            Iter::Elements { .. } => {
                self.discards_all(it, name)?;
                *it = self.without(it, n, false);
            }
            Iter::Copied(inner) => self.skip(st, inner, n, depth, name)?,
            Iter::Enumerate(inner, k) => {
                *k = smt::add(*k, n);
                self.skip(st, inner, n, depth, name)?;
            }
            Iter::Range(_) => {
                self.discards_all(it, name)?;
                *it = self.cx.past_items(it, n, &st.mem).ok_or_else(|| unknown(name))?;
            }
            it => {
                let Some(n) = constant(n) else {
                    let (none, mut gone) = (smt::eq_const(n, 0), 0);
                    return self.each_unless(none, st, it, depth, name, |m, _, p| {
                        m.discards(&p, name)?;
                        gone += 1;
                        Ok(smt::ule_const(n, gone))
                    });
                };
                if n > MAX_ITEMS as u64 {
                    return Err(format!("`{name}` past more items than are followed"));
                }
                for _ in 0..n {
                    let p = self.pull(st, it, depth, name)?;
                    self.discards(&p, name)?;
                    if p.settled() == Some(false) {
                        break;
                    }
                }
            }
        }
        Ok(())
    }

    /// What an item points at, where there is an item.
    fn behind(&self, st: &State, p: &Pulled) -> Value {
        if p.settled() == Some(false) {
            return Value::Unknown;
        }
        match self.cx.force(&p.item) {
            Value::Ref(at) => st.mem.read_target(self.cx, &at),
            _ => Value::Unknown,
        }
    }

    /// `Range::next` and `RangeInclusive::next`, or their `next_back`. An empty range
    /// stays as it is.
    fn range_next(&self, range: &mut Value, back: bool) -> Option<Pulled> {
        let Value::Record(def, parts) = range else { return None };
        let inclusive = def.name == "std::ops::RangeInclusive";
        let (Value::Word(start, int), Value::Word(end, _)) =
            (self.cx.force(&parts[0]), self.cx.force(&parts[1]))
        else {
            return None;
        };
        let (start, end) = (self.cx.settled(start), self.cx.settled(end));
        let one = smt::word(1, int.width());
        let signed = int.is_signed();
        let less = crate::mir::exec::arith::compare(BinOp::Lt, start, end, signed);
        let (some, moves) = if inclusive {
            let Value::Bool(done) = self.cx.force(&parts[2]) else { return None };
            let left = smt::not(done);
            let some = smt::and(left, smt::or(less, smt::eq(start, end)));
            // The last item is given without stepping past it, which might not fit.
            let last = smt::and(some, smt::eq(start, end));
            parts[2] = Value::Bool(smt::or(done, last));
            (some, smt::and(left, less))
        } else {
            (less, less)
        };
        let step = |v: Var, by: Var| match smt::truth_of(moves) {
            Some(true) => by,
            Some(false) => v,
            None => smt::ite(moves, by, v),
        };
        let item = if back {
            let before = smt::sub(end, one);
            parts[1] = Value::Word(step(end, before), int);
            if inclusive { end } else { before }
        } else {
            parts[0] = Value::Word(step(start, smt::add(start, one)), int);
            start
        };
        Some(Pulled::new(some, Value::Word(item, int)))
    }

    /// `Chars::next` or its `next_back`. One with nothing left stays as it is.
    fn char_next(&self, it: &mut Chars, back: bool) -> Option<Pulled> {
        let end = it.end(self.cx);
        let some = smt::ult(it.front, end);
        if smt::truth_of(some) == Some(false) {
            return Some(Pulled::none());
        }
        let c = match back {
            true => self.cx.char_before(&it.of, end)?,
            false => self.cx.char_at(&it.of, it.front)?,
        };
        // It is in what is left as a whole, since that ends between two characters.
        self.cx.assume(smt::implies(some, smt::ule(c.width, smt::sub(end, it.front))));
        let by = smt::ite(some, c.width, usize_word(0));
        match back {
            true => it.back = smt::add(it.back, by),
            false => it.front = smt::add(it.front, by),
        }
        Some(Pulled::new(some, it.item(c)))
    }

    /// How many items are left, where reaching them runs nothing.
    fn remaining(&self, it: &Iter) -> Option<Var> {
        match it {
            Iter::Elements { len, front, back, .. } => Some(less(*len, smt::add(*front, *back))),
            Iter::Copied(inner) | Iter::Enumerate(inner, _) | Iter::Rev(inner) => {
                self.remaining(inner)
            }
            Iter::Zip(a, _, true) => self.remaining(a),
            Iter::Zip(a, b, _) => {
                let (a, b) = (self.remaining(a)?, self.remaining(b)?);
                Some(smt::ite(smt::ult(a, b), a, b))
            }
            Iter::Chain(a, b) => Some(smt::add(self.remaining(a)?, self.remaining(b)?)),
            Iter::Skip(inner, n) => Some(less(self.remaining(inner)?, *n)),
            Iter::Take(inner, n) => {
                let left = self.remaining(inner)?;
                Some(smt::sub(left, less(left, *n)))
            }
            _ => None,
        }
    }

    /// What is left without `by` items at one end. Only for what [`Self::remaining`]
    /// counts.
    fn shortened(&self, it: &Iter, by: Var, at_back: bool) -> Iter {
        let inner = |i: &Iter, at_back| Box::new(self.shortened(i, by, at_back));
        match it.clone() {
            Iter::Elements { of, len, front, back } => match at_back {
                true => Iter::Elements { of, len, front, back: smt::add(back, by) },
                false => Iter::Elements { of, len, front: smt::add(front, by), back },
            },
            Iter::Copied(i) => Iter::Copied(inner(&i, at_back)),
            Iter::Rev(i) => Iter::Rev(inner(&i, !at_back)),
            Iter::Enumerate(i, k) => {
                let k = if at_back { k } else { smt::add(k, by) };
                Iter::Enumerate(inner(&i, at_back), k)
            }
            // Both end where the shorter does.
            Iter::Zip(a, b, false) if at_back => {
                let both = self.remaining(it).expect("only counted iterators are shortened");
                let cut = |i: &Iter| {
                    let left = self.remaining(i).expect("only counted iterators are shortened");
                    self.shortened(i, smt::add(less(left, both), by), true)
                };
                Iter::Zip(Box::new(cut(&a)), Box::new(cut(&b)), is_plain(&a) && is_plain(&b))
            }
            Iter::Zip(a, b, even) => Iter::Zip(inner(&a, at_back), inner(&b, at_back), even),
            Iter::Chain(a, b) => {
                let (near, far) = if at_back { (&b, &a) } else { (&a, &b) };
                let left = self.remaining(near).expect("only counted iterators are shortened");
                let taken = smt::ite(smt::ult(left, by), left, by);
                let near = Box::new(self.shortened(near, taken, at_back));
                let far = Box::new(self.shortened(far, smt::sub(by, taken), at_back));
                if at_back { Iter::Chain(far, near) } else { Iter::Chain(near, far) }
            }
            Iter::Skip(i, n) if at_back => Iter::Skip(inner(&i, true), n),
            Iter::Skip(i, n) => self.shortened(&self.without(&i, n, false), by, false),
            Iter::Take(i, n) => {
                let left = self.remaining(&i).expect("only counted iterators are shortened");
                self.shortened(&self.without(&i, less(left, n), true), by, at_back)
            }
            it => unreachable!("not counted: {it:?}"),
        }
    }

    /// The same for any number of items, all of them where there are not as many.
    fn without(&self, it: &Iter, by: Var, at_back: bool) -> Iter {
        let left = self.remaining(it).expect("only counted iterators are shortened");
        self.shortened(it, smt::ite(smt::ult(left, by), left, by), at_back)
    }

    /// `new` where `now` holds and `old` elsewhere, for the payload of an option that is
    /// `Some` once `had` or `now` holds. Before there was any, there is no old one to keep.
    fn replaced(&self, had: Pred, now: Pred, new: Value, old: &Value) -> Value {
        match smt::truth_of(had) {
            Some(false) => new,
            _ => self.cx.select(now, &new, old),
        }
    }

    /// Refuse to throw away items whose destructors would run.
    pub(super) fn discards_all(&self, it: &Iter, name: &str) -> Result<(), Stuck> {
        match it {
            Iter::Elements { of: Elements::Owned(s) | Elements::Drained(s, _), .. }
                if self.needs_drop(&s.elem)? || self.frees(&s.elem) =>
            {
                Err(destroys(name))
            }
            // What is there is not looked at here.
            Iter::At(_) => Err(destroys(name)),
            Iter::Copied(i) | Iter::Enumerate(i, _) | Iter::Rev(i) => self.discards_all(i, name),
            Iter::Filter(i, _) | Iter::TakeWhile(i, ..) | Iter::SkipWhile(i, ..) => {
                self.discards_all(i, name)
            }
            // The closure takes each item, and what it does not need is dropped in there.
            Iter::Zip(a, b, _) | Iter::Chain(a, b) => {
                self.discards_all(a, name)?;
                self.discards_all(b, name)
            }
            Iter::Skip(i, _) | Iter::Take(i, _) | Iter::StepBy(i, ..) => self.discards_all(i, name),
            _ => Ok(()),
        }
    }

    fn discards(&self, p: &Pulled, name: &str) -> Result<(), Stuck> {
        match p.settled() == Some(false) || self.inert(&p.item) {
            true => Ok(()),
            false => Err(destroys(name)),
        }
    }
}

const NOT_FIXED: &str = "by a number that is not a constant";

fn stopped(name: &str) -> Stuck {
    format!("`{name}` on an iterator that stopped at a place that depends on the input")
}

fn destroys(name: &str) -> Stuck {
    format!("`{name}` destroys items whose destructor is not modelled")
}

fn no_text(name: &str) -> Stuck {
    format!("`{name}` on a text that is not known")
}

fn unknown(name: &str) -> Stuck {
    format!("`{name}` on a range whose ends are not known")
}

/// An iterator with as many items, whatever they are, that calls no closure to make them.
fn uncalled(it: &Iter) -> Iter {
    let inner = |i: &Iter| Box::new(uncalled(i));
    match it {
        Iter::Map(i, _) | Iter::Copied(i) | Iter::Enumerate(i, _) => uncalled(i),
        Iter::Rev(i) => Iter::Rev(inner(i)),
        Iter::Skip(i, n) => Iter::Skip(inner(i), *n),
        Iter::Take(i, n) => Iter::Take(inner(i), *n),
        Iter::StepBy(i, step, first) => Iter::StepBy(inner(i), *step, *first),
        Iter::Zip(a, b, even) => Iter::Zip(inner(a), inner(b), *even),
        Iter::Chain(a, b) => Iter::Chain(inner(a), inner(b)),
        // How many these have depends on what they are.
        it => it.clone(),
    }
}

/// Whether finding that an iterator has nothing left takes no step: it goes over nothing on the
/// way there.
fn ends_at_once(it: &Iter) -> bool {
    match it {
        Iter::Elements { .. } | Iter::Range(_) | Iter::Chars(_) => true,
        Iter::Copied(i) | Iter::Enumerate(i, _) | Iter::Rev(i) => ends_at_once(i),
        Iter::Map(i, _) | Iter::Take(i, _) => ends_at_once(i),
        Iter::Chain(a, b) => ends_at_once(a) && ends_at_once(b),
        _ => false,
    }
}
