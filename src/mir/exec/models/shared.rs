//! `Rc`, `Arc`, and the `Weak`s of both.
//!
//! One is a `&` to a struct that the library keeps on the heap, with how many of either kind there
//! are of it and the value. The counts are two `Cell`s, or two atomics for an `Arc`, and so what
//! [`crate::mir::exec::cells`] and [`super::atomic`] say of those holds for them: who else can have
//! one, and what is known after other code ran.
//!
//! How many there are of one that the function was given is not known, only that there are as many
//! as it can see. Two of them can be one, and then there are two.
//!
//! What is in one stays there as long as there is one of them. Only the last one can change it, and
//! where that is one that the function was given, the value goes to a place that is new.

use crate::mir::exec::call::Call;
use crate::mir::exec::layout::{Counted, EnumDef, Layouts, RecordDef, Shape, ty_label};
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::memory::Memory;
use crate::mir::exec::models::numeric::{enum_def, one};
use crate::mir::exec::models::{Model, StdCall};
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::state::State;
use crate::mir::exec::symbols::{Symbols, counted_as};
use crate::mir::exec::value::{EnumValue, Index, Loc, Seq, Step, Target, Value, constant};
use crate::mir::parse::{BinOp, Ty};
use crate::smt::{self, Pred, Var};
use std::collections::BTreeMap;
use std::rc::Rc;

/// The parts of what is on the heap: how many `Rc`s there are, how many `Weak`s, with one for all
/// the `Rc`s together, and the value.
const STRONG: Step = Step::Field(0);
const WEAK: Step = Step::Field(1);
pub(crate) const VALUE: Step = Step::Field(2);

/// How deep the values are that one drops with the last of another.
const MAX_DEEP: u32 = 24;

/// How many elements of a sequence are cloned that have an `Rc` in them.
const MAX_CLONED: u64 = 32;

fn always() -> Pred {
    smt::truth(true)
}

fn never() -> Pred {
    smt::truth(false)
}

const LOST: &str = "of one of which it is not known which one it is";

impl Machine<'_, '_> {
    /// A function of an `Rc`, an `Arc` or a `Weak`.
    pub(super) fn shared_function(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let of = self.cx.layouts.counted(c.path.self_ty.as_ref()?)?;
        if self.cx.stays.get() {
            return Some(Err(c.refuse("is about how many there are, which changes")));
        }
        if of.weak {
            return self.weak_function(st, c, &of);
        }
        if c.method() == "new" {
            let v = self.new_shared(&mut st, &of, c.arg(0))?;
            return Some(one(st, v));
        }
        let lost = || Some(Err(c.refuse(LOST)));
        if c.method() == "ptr_eq" {
            let (Some(a), Some(b)) = (self.shared(&st, &c.arg(0)), self.shared(&st, &c.arg(1)))
            else {
                return lost();
            };
            let same = self.cx.compare_pointers(&st.mem, BinOp::Eq, &a, &b);
            return Some(one(st, Value::Bool(same)));
        }
        let Some(at) = self.shared(&st, &c.arg(0)) else { return lost() };
        Some(match c.method() {
            "strong_count" => {
                let n = self.how_many(&mut st, &of, &at, STRONG, always())?;
                one(st, Value::usize(n))
            }
            "weak_count" => {
                let n = self.how_many(&mut st, &of, &at, WEAK, always())?;
                one(st, Value::usize(smt::sub(n, usize_word(1))))
            }
            "downgrade" => {
                self.one_more(&mut st, &of, &at, WEAK, always())?;
                let Shape::Record(def) = self.cx.layouts.shape(&c.call.ret) else { return None };
                let some = option_of(&def.fields.first()?.ty, &self.cx.layouts)?;
                let to = Value::some(&some, smt::truth(true), Value::Ref(at));
                one(st, Value::Record(def, vec![to]))
            }
            "get_mut" => {
                if self.cx.layouts.owes_invariant(&of.of) {
                    return Some(Err(c.refuse("of what has an invariant")));
                }
                let strong = self.how_many(&mut st, &of, &at, STRONG, always())?;
                let weak = self.how_many(&mut st, &of, &at, WEAK, always())?;
                let alone = smt::and(smt::eq_const(strong, 1), smt::eq_const(weak, 1));
                let def = enum_def(self, &c.call.ret)?;
                let value = match smt::truth_of(alone) {
                    Some(false) => Value::Unknown,
                    _ => Value::Ref(self.for_itself(&mut st, &of, c, &at, alone)?),
                };
                one(st, Value::some(&def, alone, value))
            }
            "make_mut" => {
                if self.cx.layouts.owes_invariant(&of.of) {
                    return Some(Err(c.refuse("of what has an invariant")));
                }
                return self.made_its_own(st, c, &of, &at);
            }
            "try_unwrap" | "into_inner" => {
                let (last, v) = self.taken_out(&mut st, &of, &at)?;
                let Shape::Enum(def) = self.cx.layouts.shape(&c.call.ret) else { return None };
                if c.method() == "try_unwrap" {
                    let tag = smt::ite(last, smt::word(0, 1), smt::word(1, 1));
                    let payload = BTreeMap::from([(0, vec![v]), (1, vec![c.arg(0)])]);
                    return Some(one(st, Value::Enum(EnumValue { def, tag: Some(tag), payload })));
                }
                self.one_less(&mut st, &of, &at, smt::not(last))?;
                one(st, Value::some(&def, last, v))
            }
            "unwrap_or_clone" => {
                let (last, v) = self.taken_out(&mut st, &of, &at)?;
                let ways = self.cloned_unless(st, c, &of, &at, last, v)?;
                ways.and_then(|ways| {
                    let each = ways.into_iter().map(|(mut st, v)| {
                        self.one_less(&mut st, &of, &at, smt::not(last))
                            .ok_or_else(|| c.refuse(LOST))?;
                        Ok((st, v))
                    });
                    each.collect()
                })
            }
            _ => return None,
        })
    }

    fn weak_function(&mut self, mut st: State, c: &StdCall<'_>, of: &Counted) -> Model {
        if c.method() == "new" {
            return Some(one(st, self.no_weak(&c.call.ret)?));
        }
        let Some((some, at)) = self.weak(&st, &c.arg(0)) else {
            return Some(Err(c.refuse(LOST)));
        };
        let zero = usize_word(0);
        // Of one that leads nowhere there is nothing to be counted.
        let strong = match &at {
            Some(at) => {
                let n = self.how_many(&mut st, of, at, STRONG, never())?;
                smt::ite(some, n, zero)
            }
            None => zero,
        };
        let is_there = smt::not(smt::eq(strong, zero));
        Some(match c.method() {
            "strong_count" => one(st, Value::usize(strong)),
            "weak_count" => {
                let weak = match &at {
                    Some(at) => self.how_many(&mut st, of, at, WEAK, always())?,
                    None => zero,
                };
                let n = smt::ite(is_there, smt::sub(weak, usize_word(1)), zero);
                one(st, Value::usize(n))
            }
            "upgrade" => {
                let def = enum_def(self, &c.call.ret)?;
                let Some(at) = at else {
                    return Some(one(st, Value::some(&def, smt::truth(false), Value::Unknown)));
                };
                self.one_more(&mut st, of, &at, STRONG, is_there)?;
                let to = def.variants.get(1)?.payload.fields.first()?.ty.clone();
                let Shape::Record(shared) = self.cx.layouts.shape(&to) else { return None };
                let v = Value::Record(shared, vec![Value::Ref(at)]);
                one(st, Value::some(&def, is_there, v))
            }
            _ => return None,
        })
    }

    /// What a trait says of one of them: it is the value in nearly everything.
    pub(super) fn shared_trait(&mut self, mut st: State, c: &StdCall<'_>, name: &str) -> Model {
        let ty = c.path.self_ty.as_ref()?;
        let of = self.cx.layouts.counted(ty)?;
        let lost = || Some(Err(c.refuse(LOST)));
        match (name, c.method()) {
            ("Clone", "clone") if of.weak => {
                let Some((some, at)) = self.weak(&st, &c.arg(0)) else { return lost() };
                if let Some(at) = at {
                    self.one_more(&mut st, &of, &at, WEAK, some)?;
                }
                let v = self.follow(&st, &c.arg(0));
                Some(one(st, v))
            }
            ("Default", "default") if of.weak => Some(one(st, self.no_weak(ty)?)),
            _ if of.weak => None,
            ("Default", "default") => {
                let ways = self.default_by(st, &of.of, c.call.depth)?;
                ways.map(|ways| {
                    let each = |(mut st, v)| {
                        let v = self.new_shared(&mut st, &of, v)?;
                        Some((st, v))
                    };
                    ways.into_iter().map(each).collect()
                })
                .map_or_else(|why| Some(Err(why)), |ways: Option<Vec<_>>| ways.map(Ok))
            }
            ("From", "from") if c.path.trait_args.first() == Some(&of.of) => {
                let v = self.new_shared(&mut st, &of, c.arg(0))?;
                Some(one(st, v))
            }
            ("From", "from") => self.shared_from(st, c, &of),
            ("Clone", "clone") => {
                let Some(at) = self.shared(&st, &c.arg(0)) else { return lost() };
                self.one_more(&mut st, &of, &at, STRONG, always())?;
                let v = self.follow(&st, &c.arg(0));
                Some(one(st, v))
            }
            ("Deref", "deref") | ("AsRef", "as_ref") | ("Borrow", "borrow")
                if name == "Deref" || c.path.trait_args.first() == Some(&of.of) =>
            {
                let Some(at) = self.shared(&st, &c.arg(0)) else { return lost() };
                Some(one(st, Value::Ref(at.step(VALUE))))
            }
            ("PartialEq" | "PartialOrd" | "Ord", _) => {
                let (Some(a), Some(b)) = (self.shared(&st, &c.arg(0)), self.shared(&st, &c.arg(1)))
                else {
                    return lost();
                };
                let both = [c.arg(0), c.arg(1)];
                if name == "PartialEq" && self.cx.may_be_one_shared(&st.mem, &both[0], &both[1]) {
                    return Some(Err(c.refuse("of two that can be one, of what compares itself")));
                }
                let args = [a, b].iter().map(|at| Value::Ref(at.step(VALUE))).collect();
                self.for_the_value(st, c, &of, args)
            }
            ("Display" | "Debug" | "Hash", _) => {
                let Some(at) = self.shared(&st, &c.arg(0)) else { return lost() };
                let mut args = c.call.args.clone();
                *args.first_mut()? = Value::Ref(at.step(VALUE));
                self.for_the_value(st, c, &of, args)
            }
            _ => None,
        }
    }

    /// The same method of what is in one.
    fn for_the_value(
        &mut self,
        st: State,
        c: &StdCall<'_>,
        of: &Counted,
        args: Vec<Value>,
    ) -> Model {
        let all: Vec<String> = c.path.generics.iter().map(ty_label).collect();
        let generics =
            if all.is_empty() { String::new() } else { format!("::<{}>", all.join(", ")) };
        let name = format!(
            "<{} as {}>::{}{}",
            ty_label(&of.of),
            c.path.trait_path.as_deref()?,
            c.method(),
            generics,
        );
        let behind = || Ty::Ref { to: Box::new(of.of.clone()), mutable: false };
        let mut tys = c.call.tys.clone();
        for ty in tys.iter_mut().filter(|t| self.cx.layouts.counted(t.referent()).is_some()) {
            *ty = behind();
        }
        Some(self.dispatch(st, &Call { name, args, tys, ..c.call.clone() }))
    }

    /// `Rc::from` of a `Box`, a `Vec`, a `String` or a slice, whose elements it takes over.
    fn shared_from(&mut self, mut st: State, c: &StdCall<'_>, of: &Counted) -> Model {
        let from = c.path.trait_args.first()?.clone();
        let boxed = match self.cx.layouts.shape(&from) {
            Shape::Box(held) if held == of.of => vec![(st, c.arg(0))],
            _ => {
                let to = Ty::Other(format!("std::boxed::Box<{}>", ty_label(&of.of)));
                let name =
                    format!("<{} as std::convert::From<{}>>::from", ty_label(&to), ty_label(&from));
                match self.dispatch(st.clone(), &Call { name, ret: to, ..c.call.clone() }) {
                    Ok(ways) => ways,
                    Err(why) => return Some(Err(why)),
                }
            }
        };
        let mut out = Vec::new();
        for (state, v) in boxed {
            st = state;
            let at = Target::At(Loc::slot(self.cx.outside(v)));
            let held = st.mem.moved(self.cx, &at.step(Step::Unbox));
            let v = self.new_shared(&mut st, of, held)?;
            out.push((st, v));
        }
        Some(Ok(out))
    }

    /// The first one of a value.
    fn new_shared(&mut self, st: &mut State, of: &Counted, v: Value) -> Option<Value> {
        let def = RecordDef::counted(of);
        let Ty::Ref { to, .. } = &def.fields.first()?.ty else { return None };
        let Shape::Record(inner) = self.cx.layouts.shape(to) else { return None };
        let mut parts = Vec::new();
        for (k, f) in inner.fields[..2].iter().enumerate() {
            let count = Value::usize(usize_word(1));
            let cell = self.cx.a_cell(&self.cx.layouts.cell(&f.ty)?, count);
            self.cx.note_count(&cell, k == 1);
            parts.push(cell);
        }
        parts.push(v);
        let slot = st.mem.allocate(self.cx, Value::Record(inner, parts));
        self.cx.note_shared(slot);
        Some(Value::Record(Rc::new(def), vec![Value::Ref(Target::At(Loc::slot(slot)))]))
    }

    fn no_weak(&self, ty: &Ty) -> Option<Value> {
        let Shape::Record(def) = self.cx.layouts.shape(ty) else { return None };
        let some = option_of(&def.fields.first()?.ty, &self.cx.layouts)?;
        let none = Value::some(&some, smt::truth(false), Value::Unknown);
        Some(Value::Record(def, vec![none]))
    }

    /// What an `Rc` or an `Arc` leads to, or a reference to one.
    fn shared(&self, st: &State, v: &Value) -> Option<Target> {
        self.cx.led_to_by(&st.mem, v)
    }

    /// The same of a `Weak`, and when that leads anywhere.
    fn weak(&self, st: &State, v: &Value) -> Option<(Pred, Option<Target>)> {
        let Value::Record(def, parts) = self.follow(st, v) else { return None };
        if !def.is_shared() {
            return None;
        }
        let Value::Enum(e) = self.cx.force(parts.first()?) else { return None };
        let some = e.is(1)?;
        if smt::truth_of(some) == Some(false) {
            return Some((some, None));
        }
        match self.cx.force(e.payload.get(&1)?.first()?) {
            Value::Ref(at) => Some((some, Some(at))),
            _ => None,
        }
    }

    /// How many there are of one kind, of which there is at least one where `is_one` holds.
    fn how_many(
        &mut self,
        st: &mut State,
        of: &Counted,
        at: &Target,
        which: Step,
        is_one: Pred,
    ) -> Option<Var> {
        let cell = self.cell_of(st, &Value::Ref(at.step(which)))?;
        self.cx.asks_how_many(&cell);
        let n = if of.atomic && !self.is_all_ours(&cell) {
            // Another thread can have come by in between.
            let was = self.cx.force(&st.mem.held_target(self.cx, &cell)).word();
            let mut was = was.map(|n| (n, always()));
            for (_, loc) in cell.cases() {
                let one = st.mem.counted_before(self.cx, loc.slot);
                was = was.zip(one).map(|((n, all), (_, is_known))| (n, smt::and(all, is_known)));
            }
            let n = self.cx.any_count(counted_as(which == WEAK, true), "", was);
            n.word()?
        } else {
            self.look_in(st, &cell)?;
            self.cx.force(&st.mem.moved(self.cx, &cell)).word()?
        };
        st.absorb(self.cx);
        let is_none = smt::eq_const(n, 0);
        if smt::truth_of(smt::and(is_one, is_none)) == Some(true) {
            self.unknown("there is an `Rc` that was not counted");
        }
        if !self.cx.is_left_open(n) {
            st.assume(smt::implies(is_one, smt::not(is_none)));
            return Some(self.cx.settled(n));
        }
        // To assume the same would be about how many others there are, on a path where nobody may
        // ever ask that.
        let n = smt::ite(smt::and(is_one, is_none), usize_word(1), n);
        Some(self.cx.settled(n))
    }

    /// There is one more where `when` holds, of which there is one already.
    ///
    /// The program ends when there would be more than a `usize` can say.
    fn one_more(
        &mut self,
        st: &mut State,
        of: &Counted,
        at: &Target,
        which: Step,
        when: Pred,
    ) -> Option<()> {
        let n = self.how_many(st, of, at, which, when)?;
        let more = smt::add(n, usize_word(1));
        let is_full = smt::and(when, smt::eq_const(more, 0));
        if smt::truth_of(is_full) != Some(false) {
            st.assume(smt::not(is_full));
        }
        self.there_are(st, at, which, smt::ite(when, more, n))
    }

    /// Whether a clone of a value of this type is the same but for the `Rc`s in it, of which
    /// there is one more then. One in a cell would be another cell.
    pub(super) fn is_cloned_by_counting(&self, ty: &Ty) -> bool {
        self.clones(ty, &|ty: &Ty| self.cx.layouts.counted(ty).is_some())
    }

    /// The clone of such a value that is made where `when` holds. Of how many `Rc`s there is one
    /// more has to be known.
    pub(super) fn clone_counting(
        &mut self,
        st: &mut State,
        v: &Value,
        ty: &Ty,
        when: Pred,
    ) -> Option<Value> {
        if !self.is_cloned_by_counting(ty) {
            return None;
        }
        // What the value has on the heap the clone has elsewhere.
        let v = st.mem.whole(self.cx, v);
        self.one_more_each(st, &v, when, 0).map(|()| v)
    }

    /// There are so many of a value now, of which the last one is that value.
    pub(super) fn so_many_of(&mut self, st: &mut State, v: &Value, ty: &Ty, n: Var) -> Option<()> {
        let n = constant(self.cx.settled(n)).filter(|n| (1..=MAX_CLONED).contains(n))?;
        // A pointer can lead to what the last one has on the heap.
        if self.frees(ty) {
            return None;
        }
        (1..n).try_for_each(|_| self.clone_counting(st, v, ty, always()).map(|_| ()))
    }

    /// Drop a value, where there is one way in which that goes.
    pub(super) fn is_gone(&mut self, st: &mut State, v: Value, ty: &Ty, depth: u32) -> Option<()> {
        if self.frees(ty) {
            return None;
        }
        let [left] = &mut self.drop_loose(st.clone(), v, ty, depth).ok()?[..] else { return None };
        std::mem::swap(st, left);
        Some(())
    }

    /// The elements of a sequence, cloned.
    pub(super) fn cloned_all(&mut self, st: &mut State, s: Seq) -> Option<Seq> {
        if self.clones_with(st, &s.elem) {
            return Some(s);
        }
        let elem = s.elem.clone();
        match self.clone_counting(st, &Value::Seq(s), &elem, always())? {
            Value::Seq(s) => Some(s),
            _ => None,
        }
    }

    fn one_more_each(&mut self, st: &mut State, v: &Value, when: Pred, depth: u32) -> Option<()> {
        if depth > MAX_DEEP {
            return None;
        }
        match self.cx.force(v) {
            Value::Word(..) | Value::Bool(_) | Value::Float(_) | Value::Tag(..) => Some(()),
            Value::Ref(_) | Value::Fn(_) => Some(()),
            v @ Value::Record(..) => {
                let Value::Record(def, parts) = &v else { return None };
                let Some(of) = self.cx.layouts.counted(&def.ty()) else {
                    let mut parts = parts.iter();
                    return parts.try_for_each(|v| self.one_more_each(st, v, when, depth + 1));
                };
                if !of.weak {
                    let at = self.shared(st, &v)?;
                    return self.one_more(st, &of, &at, STRONG, when);
                }
                match self.weak(st, &v)? {
                    (some, Some(at)) => self.one_more(st, &of, &at, WEAK, smt::and(some, when)),
                    _ => Some(()),
                }
            }
            Value::Enum(e) => {
                for (k, variant) in (0..).zip(&e.def.variants) {
                    if variant.payload.fields.is_empty() || !e.admits(k) {
                        continue;
                    }
                    let when = smt::and(when, e.is(k)?);
                    for v in e.payload.get(&k)? {
                        self.one_more_each(st, v, when, depth + 1)?;
                    }
                }
                Some(())
            }
            Value::Boxed(v) => self.one_more_each(st, &v, when, depth + 1),
            Value::Seq(s) if self.clones(&s.elem, &|_| false) => Some(()),
            Value::Seq(s) => {
                let n = constant(self.cx.settled(s.len)).filter(|n| *n <= MAX_CLONED);
                let Some(n) = n else {
                    let when = smt::and(when, smt::not(smt::eq_const(s.len, 0)));
                    self.counts_change(st, &[Value::Seq(s)], when);
                    return Some(());
                };
                for k in 0..n {
                    let v = self.cx.element(&s, Index::At(k));
                    self.one_more_each(st, &v, when, depth + 1)?;
                }
                Some(())
            }
            _ => None,
        }
    }

    fn is_all_ours(&self, cell: &Target) -> bool {
        cell.cases().iter().all(|(_, loc)| self.cx.is_ours(loc.slot))
    }

    /// So many there are now.
    fn there_are(&mut self, st: &mut State, at: &Target, which: Step, n: Var) -> Option<()> {
        let cell = self.cell_of(st, &Value::Ref(at.step(which)))?;
        self.put_in(st, &cell, Value::usize(n)).ok()
    }

    /// One `Rc` is gone where `when` holds, and there is another one.
    fn one_less(&mut self, st: &mut State, of: &Counted, at: &Target, when: Pred) -> Option<()> {
        let n = self.how_many(st, of, at, STRONG, never())?;
        let less = smt::sub(n, usize_word(1));
        self.there_are(st, at, STRONG, smt::ite(when, less, n))
    }

    /// Take the value out where there is no other `Rc`, and say when that is.
    fn taken_out(&mut self, st: &mut State, of: &Counted, at: &Target) -> Option<(Pred, Value)> {
        let strong = self.how_many(st, of, at, STRONG, always())?;
        let last = smt::eq_const(strong, 1);
        self.there_are(st, at, STRONG, smt::ite(last, usize_word(0), strong))?;
        let weak = self.how_many(st, of, at, WEAK, always())?;
        let less = smt::sub(weak, usize_word(1));
        self.there_are(st, at, WEAK, smt::ite(last, less, weak))?;
        let v = match smt::truth_of(last) {
            Some(false) => Value::Unknown,
            _ => st.mem.moved(self.cx, &at.step(VALUE)),
        };
        Some((last, v))
    }

    /// The place of the value of an `Rc` that is the only one where `alone` holds, to be written.
    fn for_itself(
        &mut self,
        st: &mut State,
        of: &Counted,
        c: &StdCall<'_>,
        at: &Target,
        alone: Pred,
    ) -> Option<Target> {
        let cells = [STRONG, WEAK].map(|k| self.cell_of(st, &Value::Ref(at.step(k))));
        if cells.iter().all(|cell| cell.as_ref().is_some_and(|cell| self.is_all_ours(cell))) {
            return Some(at.step(VALUE));
        }
        // Nobody can tell that it is another place.
        let Value::Ref(var) = self.cx.force(&c.arg(0)) else { return None };
        let held = st.mem.moved(self.cx, &at.step(VALUE));
        let new = self.new_shared(st, of, held)?;
        let place = self.shared(st, &new)?.step(VALUE);
        let old = st.mem.held_target(self.cx, &var);
        st.mem.put(self.cx, &var, self.cx.select(alone, &new, &old)).ok()?;
        Some(place)
    }

    /// `make_mut`: what is in it goes to a new place, or a clone of it where there is another `Rc`.
    fn made_its_own(&mut self, mut st: State, c: &StdCall<'_>, of: &Counted, at: &Target) -> Model {
        let Value::Ref(var) = self.cx.force(&c.arg(0)) else { return None };
        let (last, v) = self.taken_out(&mut st, of, at)?;
        let ways = match self.cloned_unless(st, c, of, at, last, v)? {
            Ok(ways) => ways,
            Err(why) => return Some(Err(why)),
        };
        let mut out = Vec::new();
        for (mut st, v) in ways {
            self.one_less(&mut st, of, at, smt::not(last))?;
            let new = self.new_shared(&mut st, of, v)?;
            let place = self.shared(&st, &new)?.step(VALUE);
            st.mem.put(self.cx, &var, new).ok()?;
            out.push((st, Value::Ref(place)));
        }
        Some(Ok(out))
    }

    /// `v` where `last` holds, and a clone of what is at `at` where it does not.
    fn cloned_unless(
        &mut self,
        st: State,
        c: &StdCall<'_>,
        of: &Counted,
        at: &Target,
        last: Pred,
        v: Value,
    ) -> Option<Result<Vec<(State, Value)>, Stuck>> {
        if smt::truth_of(last) == Some(true) {
            return Some(one(st, v));
        }
        let mut out = Vec::new();
        let mut other = st.clone();
        other.assume(smt::not(last));
        if smt::truth_of(last).is_none() {
            let mut st = st;
            st.assume(last);
            if !self.is_dead(st.path) {
                out.push((st, v));
            }
        }
        if !self.is_dead(other.path) {
            let name = format!("<{} as std::clone::Clone>::clone", ty_label(&of.of));
            let args = vec![Value::Ref(at.step(VALUE))];
            let tys = vec![Ty::Ref { to: Box::new(of.of.clone()), mutable: false }];
            let call = Call { name, args, tys, ret: of.of.clone(), ..c.call.clone() };
            match self.dispatch(other, &call) {
                Ok(ways) => out.extend(ways),
                Err(why) => return Some(Err(why)),
            }
        }
        Some(Ok(out))
    }

    /// Drop an `Rc`, an `Arc` or a `Weak`, and what is in it with the last one.
    pub(in crate::mir::exec) fn drop_shared(
        &mut self,
        mut st: State,
        at: &Target,
        of: &Counted,
        depth: u32,
    ) -> Result<Vec<State>, Stuck> {
        let lost = || "drop of an `Rc` of which it is not known which one it is".to_string();
        let v = st.mem.held_target(self.cx, at);
        if of.weak {
            let (some, at) = self.weak(&st, &v).ok_or_else(lost)?;
            if let Some(at) = at {
                let n = self.how_many(&mut st, of, &at, WEAK, never()).ok_or_else(lost)?;
                let less = smt::ite(some, smt::sub(n, usize_word(1)), n);
                self.there_are(&mut st, &at, WEAK, less).ok_or_else(lost)?;
            }
            return Ok(vec![st]);
        }
        let at = self.shared(&st, &v).ok_or_else(lost)?;
        let strong = self.how_many(&mut st, of, &at, STRONG, always()).ok_or_else(lost)?;
        let less = smt::sub(strong, usize_word(1));
        self.there_are(&mut st, &at, STRONG, less).ok_or_else(lost)?;
        let last = smt::eq_const(strong, 1);
        // All the `Rc`s together are one `Weak`.
        let one_weak_less = |m: &mut Self, st: &mut State| {
            let n = m.how_many(st, of, &at, WEAK, never()).ok_or_else(lost)?;
            let less = smt::ite(last, smt::sub(n, usize_word(1)), n);
            m.there_are(st, &at, WEAK, less).ok_or_else(lost)
        };
        let owns = self.cx.layouts.may_own_heap(&of.of);
        let mut out = vec![st];
        if smt::truth_of(last) != Some(false) && (owns || self.needs_drop(&of.of)?) {
            let cell = self.cell_of(&out[0], &Value::Ref(at.step(STRONG)));
            let is_ours = cell.is_some_and(|cell| self.is_all_ours(&cell));
            // What is in there can go on without an end, and nobody but the counts is told of it.
            if !is_ours && !self.drops_more_than_counts(&of.of)? {
                let st = &mut out[0];
                one_weak_less(self, st)?;
                let held = st.mem.held_target(self.cx, &at.step(VALUE));
                self.counts_change(st, std::slice::from_ref(&held), last);
                st.mem.free(self.cx, &held, Some(&of.of), last, false);
                return Ok(out);
            }
            out = self.drop_the_value(out.remove(0), &at, of, last, depth)?;
        }
        out.iter_mut().try_for_each(|st| one_weak_less(self, st))?;
        Ok(out)
    }

    fn drop_the_value(
        &mut self,
        mut st: State,
        at: &Target,
        of: &Counted,
        last: Pred,
        depth: u32,
    ) -> Result<Vec<State>, Stuck> {
        if self.shared_depth >= MAX_DEEP {
            return Err("drop of an `Rc` in an `Rc`, and so on".into());
        }
        let mut out = Vec::new();
        if smt::truth_of(last).is_none() {
            let mut other = st.clone();
            other.assume(smt::not(last));
            if !self.is_dead(other.path) {
                out.push(other);
            }
            st.assume(last);
            if self.is_dead(st.path) {
                return Ok(out);
            }
        }
        let place = at.step(VALUE);
        self.shared_depth += 1;
        let done = self.drop_value(st, &place, &of.of, depth);
        self.shared_depth -= 1;
        let certain = !self.cx.layouts.keeps_some(&of.of);
        for mut st in done? {
            let v = st.mem.held_target(self.cx, &place);
            st.mem.free(self.cx, &v, Some(&of.of), smt::truth(true), certain);
            out.push(st);
        }
        Ok(out)
    }
}

/// What an `Option` of this type is.
fn option_of(ty: &Ty, layouts: &Layouts<'_>) -> Option<Rc<EnumDef>> {
    match layouts.shape(ty) {
        Shape::Enum(def) => Some(def),
        _ => None,
    }
}

impl Symbols<'_> {
    /// What an `Rc` or an `Arc` leads to, or a reference to one.
    pub(crate) fn led_to_by(&self, mem: &Memory, v: &Value) -> Option<Target> {
        let Value::Record(def, parts) = self.follow(mem, v) else { return None };
        if !def.is_shared() {
            return None;
        }
        match self.force(parts.first()?) {
            Value::Ref(at) => Some(at),
            _ => None,
        }
    }

    /// How many there are of what an `Rc` or an `Arc` leads to: `Rc`s, or `Weak`s that somebody
    /// has. `None` where that can change at any time.
    pub(crate) fn count_in(
        &self,
        mem: &Memory,
        at: &Target,
        atomic: bool,
        weak: bool,
    ) -> Option<Var> {
        let place = at.step(if weak { WEAK } else { STRONG });
        let Value::Cell(cell) = self.force(&mem.held_target(self, &place)) else { return None };
        let ours = || cell.cases().iter().all(|(_, loc)| self.is_ours(loc.slot));
        if mem.is_any_stale(self, &cell) || atomic && !ours() {
            return None;
        }
        self.asks_how_many(&cell);
        let n = self.force(&mem.held_target(self, &cell)).word()?;
        Some(if weak { smt::sub(n, usize_word(1)) } else { n })
    }
}
