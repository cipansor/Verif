//! What was never written, and where that can be.
//!
//! A value of any other type is one whatever the program does, but a `MaybeUninit` can have
//! nothing in it, or a part only. So a loop that changes one may leave it empty, where one that
//! changes a number leaves a number. And a pointer to anything can be made one to a
//! `MaybeUninit`: what is not written can then get into a place of which everybody else thinks
//! that there is a value.

use crate::mir::exec::layout::{Field, Layouts, RecordDef, Shape};
use crate::mir::exec::machine::Machine;
use crate::mir::exec::memory::Memory;
use crate::mir::exec::quantifier::Property;
use crate::mir::exec::state::State;
use crate::mir::exec::symbols::{Kind, Show, Symbols, covers};
use crate::mir::exec::value::{
    Contents, EnumValue, Grant, Index, Loc, Owner, Rest, Seq, Slot, Step, Target, Text, Value,
    Written, constant,
};
use crate::mir::parse::Ty;
use crate::smt::{self, Pred, Var};
use std::collections::BTreeSet;
use std::rc::Rc;

impl Layouts<'_> {
    /// Whether a value of this type need not have been written: a `MaybeUninit`, or a row of them.
    pub(crate) fn can_be_empty(&self, ty: &Ty) -> bool {
        let mut ty = ty.clone();
        loop {
            if self.is_uninit(&ty) {
                return true;
            }
            ty = match self.wrapped(&ty) {
                Some(held) => held,
                None => break,
            };
        }
        match self.shape(&ty) {
            Shape::Array(elem, _) | Shape::Slice(elem) => self.can_be_empty(&elem),
            _ => false,
        }
    }

    /// Whether some part of a value of this type need not have been written.
    pub(super) fn can_be_empty_in(&self, ty: &Ty) -> bool {
        let closed = |s: &Shape| !matches!(s, Shape::Opaque(name) if name.contains("MaybeUninit"));
        self.can_be_empty(ty) || !self.holds_only(ty, &mut BTreeSet::new(), &closed)
    }
}

/// The longest sequence of which each element is asked by itself whether it was written.
const MAX_LOOKED: u64 = 64;

impl<'a> Symbols<'a> {
    /// What is in a `MaybeUninit`. A struct and an array are their parts, and each is as far
    /// written as the whole is.
    pub(crate) fn held(&self, written: Written, v: Value) -> Value {
        match v {
            Value::Held(also, v) => Value::Held(written.and(also), v),
            Value::Record(def, vs) => {
                Value::Record(def, vs.into_iter().map(|v| self.held(written, v)).collect())
            }
            Value::Seq(s) if !s.growable => match written.is_certain() {
                true => Value::Seq(s),
                false => {
                    let empty =
                        Value::Held(Written::of(smt::truth(false)), Box::new(Value::Unknown));
                    let none = Rc::new(Contents::Base {
                        rest: Rest::Fill(Box::new(empty)),
                        writes: Vec::new(),
                    });
                    let lost = Rc::new(Contents::Base { rest: Rest::Unknown, writes: Vec::new() });
                    let other = Rc::new(Contents::Either(written.no, none, lost));
                    let contents = Rc::new(Contents::Either(written.yes, s.contents, other));
                    Value::Seq(Seq { contents, text: Text::No, ..s })
                }
            },
            v if written.is_certain() && v != Value::Unknown => v,
            v => Value::Held(written, Box::new(v)),
        }
    }

    /// Something that is written now, although it may not be known what it is.
    pub(crate) fn as_written(&self, v: Value) -> Value {
        match self.force(&v) {
            // So much is known of it, whatever it is.
            Value::Unknown => Value::Held(Written::of(smt::truth(true)), Box::new(v)),
            _ => v,
        }
    }

    /// What was written there, by a bit that nobody knows.
    pub(super) fn maybe_written(&self, label: &str) -> Written {
        Written::of(self.var(1, &format!("written({label})"), Show::Bool).eq_val(1))
    }

    /// What is in a `MaybeUninit::uninit()`.
    pub(crate) fn empty(&self, ty: &Ty) -> Value {
        let ty = self.layouts.bare(ty);
        match self.layouts.shape(&ty) {
            Shape::Record(def) => {
                let parts = def.fields.iter().map(|f| self.empty(&f.ty)).collect();
                Value::Record(def, parts)
            }
            Shape::Array(elem, n) => match self.array_len(&n) {
                Some(n) => {
                    let one = self.empty(&elem);
                    Value::Seq(Seq::filled(elem, n, one))
                }
                None => Value::Unknown,
            },
            _ => Value::Held(Written::of(smt::truth(false)), Box::new(Value::Unknown)),
        }
    }

    /// The first where the condition holds and the second where it does not, one of which need
    /// not have been written.
    pub(super) fn either_held(&self, c: Pred, a: &Value, b: &Value) -> Value {
        let parts = |v: &Value| match self.force(v) {
            Value::Held(written, v) => (written, *v),
            Value::Unknown if *v == Value::Unknown => (Written::unsure(), Value::Unknown),
            _ => (Written::of(smt::truth(true)), v.clone()),
        };
        let ((x, a), (y, b)) = (parts(a), parts(b));
        // One that gets a place of its own is as much written there as it was.
        let beside = |other: &Value, written: Written, v: Value| match (&v, other) {
            (Value::Unknown | Value::Brought(_), Value::Owned(_, Owner::Own)) => {
                Value::Owned(self.owned(Value::Held(written, Box::new(v))), Owner::Own)
            }
            _ => v,
        };
        let (a, b) = (beside(&b, x, a.clone()), beside(&a, y, b));
        let v = match (x.never(), y.never()) {
            (true, _) => b,
            (_, true) => a,
            _ => self.select(c, &a, &b),
        };
        self.held(Written::either(c, x, y), v)
    }

    /// A value that is there, of a place that was shown to be written.
    pub(crate) fn sure(&self, v: &Value) -> Value {
        // One of any other type is there.
        if matches!(v, Value::Lazy(l) if !self.layouts.can_be_empty_in(&l.ty)) {
            return v.clone();
        }
        let part = |ty: &Ty, v: &Value| match self.layouts.can_be_empty(ty) {
            true => v.clone(),
            false => self.sure(v),
        };
        match self.force(v) {
            Value::Held(_, v) => *v,
            Value::Record(def, vs) => {
                let vs = vs.iter().zip(&def.fields).map(|(v, f)| part(&f.ty, v)).collect();
                Value::Record(def, vs)
            }
            Value::Enum(mut e) => {
                for (k, vs) in &mut e.payload {
                    let fields = &e.def.variants[*k as usize].payload.fields;
                    vs.iter_mut().zip(fields).for_each(|(v, f)| *v = part(&f.ty, v));
                }
                Value::Enum(e)
            }
            Value::Boxed(v) => Value::Boxed(Rc::new(self.sure(&v))),
            Value::Seq(s) if !s.growable => {
                let elem = match self.layouts.is_uninit(&s.elem) {
                    true => self.layouts.wrapped(&s.elem).unwrap_or(s.elem),
                    false => s.elem,
                };
                let contents = match &*s.contents {
                    Contents::Sure(_) => s.contents,
                    _ => Rc::new(Contents::Sure(s.contents)),
                };
                Value::Seq(Seq { elem, contents, ..s })
            }
            v => v,
        }
    }

    /// When every part of a value of this type was written.
    pub(crate) fn whole_when(&self, v: &Value, ty: &Ty) -> Written {
        let always = Written::of(smt::truth(true));
        if self.layouts.can_be_empty(ty) {
            return always;
        }
        let ty = self.layouts.bare(ty);
        let all = |vs: &[Value], of: &[Field]| {
            let each = vs.iter().zip(of).map(|(v, f)| self.whole_when(v, &f.ty));
            each.fold(always, Written::and)
        };
        match v {
            Value::Lazy(l) if !self.layouts.can_be_empty_in(&l.ty) => always,
            Value::Lazy(_) => self.whole_when(&self.force(v), &ty),
            Value::Unknown => Written::unsure(),
            Value::Owned(at, Owner::Own) => {
                let is = |loc: &Loc| match self.at_entry(loc.slot) {
                    Some(Value::Brought(_)) => always,
                    Some(v @ Value::Held(..)) => self.whole_when(&v, &ty),
                    _ => Written::unsure(),
                };
                let each = at.cases().into_iter().map(|(case, loc)| is(loc).when(case));
                each.fold(always, Written::and)
            }
            Value::Held(written, v) => match **v {
                Value::Unknown => *written,
                _ => written.and(self.whole_when(v, &ty)),
            },
            Value::Record(def, vs) => all(vs, &def.fields),
            Value::Enum(e) if e.tag.is_none() => Written::unsure(),
            Value::Enum(e) => {
                let each = e.payload.iter().map(|(k, vs)| {
                    let is = e.is(*k).unwrap_or(smt::truth(true));
                    all(vs, &e.def.variants[*k as usize].payload.fields).when(is)
                });
                each.fold(always, Written::and)
            }
            Value::Boxed(v) => match self.layouts.shape(&ty) {
                Shape::Box(to) => self.whole_when(v, &to),
                _ => self.whole_when(v, &Ty::Other("_".into())),
            },
            Value::Seq(s) => {
                let elem = match self.layouts.shape(&ty) {
                    Shape::Array(t, _) | Shape::Slice(t) | Shape::Vec(t) => t,
                    _ => self.layouts.bare(&s.elem),
                };
                self.all_written(s, &elem)
            }
            _ => always,
        }
    }

    /// Whether what is in a `MaybeUninit` was written, or in each of a row of them. `None` for
    /// something else that has a `MaybeUninit` in it.
    pub(crate) fn says_written(&self, v: &Value) -> Option<Written> {
        let any = Ty::Other("_".into());
        let of_parts =
            |def: &RecordDef| def.fields.iter().any(|f| self.layouts.can_be_empty_in(&f.ty));
        match v {
            Value::Record(def, _) if of_parts(def) => None,
            Value::Seq(s) => match self.layouts.wrapped(&s.elem) {
                Some(elem) => Some(self.all_written(s, &elem)),
                None => Some(self.all_written(s, &s.elem)),
            },
            v => Some(self.whole_when(v, &any)),
        }
    }

    /// When every element of a sequence was written, as one of a type.
    fn all_written(&self, s: &Seq, elem: &Ty) -> Written {
        let always = Written::of(smt::truth(true));
        if self.layouts.can_be_empty(elem) || matches!(&*s.contents, Contents::Sure(_)) {
            return always;
        }
        let len = self.settled(s.len);
        if let Some(n) = constant(len).filter(|n| *n <= MAX_LOOKED) {
            let one = |k| self.whole_when(&self.element(s, Index::At(k)), elem);
            return (0..n).map(one).fold(always, Written::and);
        }
        let is_plain = !self.layouts.drops_uninit(&s.elem, elem);
        if is_plain && s.contents.is_known() && !self.has_gap_in(s, Some(elem)) {
            return always;
        }
        let ask = |of: fn(Written) -> Pred| {
            let (s, elem) = (s.clone(), elem.clone());
            let one: Property =
                Rc::new(move |cx, i| Ok(of(cx.whole_when(&cx.element(&s, Index::of(i)), &elem))));
            self.throughout(0, len, one).ok()
        };
        match (ask(|w| w.yes), ask(|w| smt::not(w.no))) {
            (Some(yes), Some(may)) => Written { yes, no: smt::not(may) },
            _ => Written::unsure(),
        }
    }

    /// Whether some element of a row need not have been written, whatever its type says.
    pub(super) fn need_not_be_full(&self, s: &Seq) -> bool {
        let elem = self.layouts.wrapped(&s.elem).unwrap_or_else(|| s.elem.clone());
        !s.growable && !self.layouts.can_be_empty(&elem) && self.has_gap_in(s, Some(&elem))
    }

    /// An arbitrary value where nothing need have been written.
    pub(super) fn opened_up(&self, v: &Value, label: &str) -> Value {
        match v {
            Value::Held(..) => v.clone(),
            Value::Record(def, vs) => {
                let parts = vs.iter().zip(&def.fields).enumerate().map(|(i, (v, f))| {
                    let name = f.name.clone().unwrap_or_else(|| i.to_string());
                    self.opened_up(v, &format!("{label}.{name}"))
                });
                Value::Record(def.clone(), parts.collect())
            }
            Value::Seq(s) if s.growable || self.layouts.can_be_empty(&s.elem) => v.clone(),
            Value::Seq(s) => {
                let elem = self.layouts.uninit_of(&s.elem);
                let any = self.sequence(elem, s.len, Kind::Fixed, label, None, self.anybody());
                match any {
                    Value::Seq(any) => Value::Seq(Seq { elem: s.elem.clone(), ..any }),
                    any => any,
                }
            }
            v => self.held(self.maybe_written(label), v.clone()),
        }
    }

    /// Whether something in a value need not have been written, by what is there and not by its
    /// type.
    pub(crate) fn is_held(&self, v: &Value, ty: &Ty) -> bool {
        let any = |vs: &[Value], of: &[Field]| {
            let mut parts = vs.iter().zip(of);
            parts.any(|(v, f)| !self.layouts.can_be_empty(&f.ty) && self.is_held(v, &f.ty))
        };
        match v {
            Value::Held(..) => true,
            Value::Record(def, vs) => any(vs, &def.fields),
            Value::Enum(e) => {
                let of = |k: u32| &e.def.variants[k as usize].payload.fields;
                e.payload.iter().any(|(k, vs)| any(vs, of(*k)))
            }
            Value::Boxed(v) => match self.layouts.shape(&self.layouts.bare(ty)) {
                Shape::Box(to) => self.is_held(v, &to),
                _ => false,
            },
            Value::Seq(s) => !s.growable && self.has_gap_in(s, Some(&s.elem)),
            _ => false,
        }
    }

    /// Whether a part of a value may never have been written, where its type says nothing about
    /// that. Without a type every such part counts.
    fn has_gap(&self, v: &Value, ty: Option<&Ty>) -> bool {
        if ty.is_some_and(|ty| self.layouts.can_be_empty(ty)) {
            return false;
        }
        let in_payload = |e: &EnumValue, k: u32| {
            let fields = &e.def.variants[k as usize].payload.fields;
            e.payload.get(&k).is_none_or(|vs| {
                vs.iter().zip(fields).any(|(v, f)| self.has_gap(v, ty.map(|_| &f.ty)))
            })
        };
        match v {
            Value::Unknown => true,
            Value::Lazy(l) => {
                self.layouts.can_be_empty(&l.ty)
                    || ty.is_none() && self.layouts.can_be_empty_in(&l.ty)
            }
            Value::Record(def, vs) => {
                vs.iter().zip(&def.fields).any(|(v, f)| self.has_gap(v, ty.map(|_| &f.ty)))
            }
            Value::Closure(_, vs) => vs.iter().any(|v| self.has_gap(v, None)),
            Value::Enum(e) => {
                let all = 0..e.def.variants.len() as u32;
                e.tag.is_none() || all.filter(|k| e.admits(*k)).any(|k| in_payload(e, k))
            }
            Value::Held(written, _) => !written.is_certain(),
            Value::Boxed(v) => self.has_gap(v, ty.and_then(|t| self.layouts.leads_to(t)).as_ref()),
            Value::Seq(s) => {
                let elem = ty.and_then(|ty| match self.layouts.shape(ty) {
                    Shape::Array(t, _) | Shape::Slice(t) | Shape::Vec(t) => Some(t),
                    _ => None,
                });
                self.has_gap_in(s, elem.as_ref())
            }
            _ => false,
        }
    }

    /// The same of the elements of a sequence, which are of this type.
    fn has_gap_in(&self, s: &Seq, elem: Option<&Ty>) -> bool {
        let n = constant(self.settled(s.len));
        let all_written =
            matches!(&*s.contents, Contents::Base { writes, .. } if covers(writes, n));
        n != Some(0) && self.has_gap_among(&s.contents, elem, all_written)
    }

    fn has_gap_among(&self, c: &Contents, elem: Option<&Ty>, all_written: bool) -> bool {
        // The writes of the first one can hide all that is behind them.
        let mut all_written = all_written;
        c.has(&mut |c| {
            let hidden = std::mem::take(&mut all_written);
            let Contents::Base { rest, writes } = c else {
                return matches!(c, Contents::Sure(_)).then_some(false);
            };
            let is_open = match rest {
                _ if hidden => false,
                Rest::Unknown => true,
                Rest::Nothing | Rest::Each(_) | Rest::Over(_) => false,
                Rest::Origin(o) => {
                    let of = self.elem_of(*o);
                    self.layouts.can_be_empty(&of)
                        || elem.is_none() && self.layouts.can_be_empty_in(&of)
                }
                Rest::Fill(v) => self.has_gap(v, elem),
                Rest::Seen(_, c) => self.has_gap_among(c, None, false),
            };
            if is_open || writes.iter().any(|(_, v)| self.has_gap(v, elem)) {
                return Some(true);
            }
            let goes_on = !hidden && matches!(rest, Rest::Over(_));
            (!goes_on).then_some(false)
        })
    }

    /// Whether something was never written in a value where an arbitrary one in its place has
    /// been.
    pub(super) fn is_emptier(&self, any: &Value, now: &Value) -> bool {
        let each = |xs: &[Value], ys: &[Value]| {
            xs.iter().zip(ys).any(|(any, now)| self.is_emptier(any, now))
        };
        match (self.force(any), self.force(now)) {
            (Value::Unknown | Value::Held(..), _) => false,
            (_, Value::Held(written, _)) => !written.is_certain(),
            (Value::Record(_, any), Value::Record(_, now)) if any.len() == now.len() => {
                each(&any, &now)
            }
            (Value::Record(_, any), Value::Unknown) => {
                any.iter().any(|any| self.is_emptier(any, &Value::Unknown))
            }
            (Value::Boxed(any), Value::Boxed(now)) => self.is_emptier(&any, &now),
            (Value::Enum(any), Value::Enum(now)) => {
                let same = |k: u32| match (any.payload.get(&k), now.payload.get(&k)) {
                    (Some(any), Some(now)) => each(any, now),
                    (None, _) => false,
                    (Some(any), None) => any.iter().any(|v| self.is_emptier(v, &Value::Unknown)),
                };
                let mut all = 0..now.def.variants.len() as u32;
                any.tag.is_some() && (now.tag.is_none() || all.any(|k| now.admits(k) && same(k)))
            }
            (Value::Enum(any), Value::Unknown) => any.tag.is_some(),
            // Nobody makes a `Vec` longer than what was written to it.
            (Value::Seq(any), Value::Seq(_)) if any.growable => false,
            (Value::Seq(any), Value::Seq(now)) => {
                let elem = Some(any.elem.clone()).filter(|ty| self.layouts.can_be_empty_in(ty));
                !self.has_gap_in(&any, elem.as_ref()) && self.has_gap_in(&now, elem.as_ref())
            }
            (Value::Seq(any), Value::Unknown) => !self.has_gap_in(&any, None),
            (_, now) => now == Value::Unknown,
        }
    }

    /// What is in a place, for somebody who has it as one of this type. The elements of a row
    /// need not be written any more once it was lent as one of `MaybeUninit`.
    pub(super) fn as_seen_by(&self, v: Value, ty: Option<&Ty>) -> Value {
        let elem = ty.and_then(|ty| match self.layouts.shape(ty) {
            Shape::Slice(elem) | Shape::Array(elem, _) => Some(elem),
            _ => None,
        });
        match (v, elem.filter(|elem| self.layouts.can_be_empty(elem))) {
            (Value::Seq(s), Some(elem)) => Value::Seq(Seq { elem, ..s }),
            (v, _) => v,
        }
    }

    /// Note that something is put in a place. Where a pointer to a `MaybeUninit` was made that
    /// leads to a value of another type, it has to be a value.
    pub(super) fn notes_gaps(&self, slot: Slot, v: &Value) {
        if self.lent_open.borrow().contains(&slot) && self.has_gap(v, None) {
            self.left_empty.set(true);
        }
    }

    /// Whether the type of a place says that nothing need have been written there. It is known
    /// from where the place is in others, so `of` is the type of what is in no other one.
    fn is_open_place(&self, mem: &Memory, loc: &Loc, of: Option<&Ty>) -> bool {
        // Somebody has a reference to a value there.
        if loc.path.contains(&Step::Written) {
            return false;
        }
        if of.is_some_and(|ty| self.layouts.can_be_empty(ty)) {
            return true;
        }
        let mut before = None;
        for (i, step) in loc.path.iter().enumerate() {
            let v = before.unwrap_or_else(|| mem.held(self, &loc.before(i)));
            let open = match (&v, step) {
                (Value::Record(def, _), Step::Field(k)) => {
                    def.fields.get(*k as usize).is_some_and(|f| self.layouts.can_be_empty(&f.ty))
                }
                (Value::Seq(s), Step::Elem(_) | Step::Window(..) | Step::Cursor(_)) => {
                    self.layouts.can_be_empty(&s.elem)
                }
                _ => false,
            };
            if open {
                return true;
            }
            before = Some(self.part(&v, *step)).filter(|v| *v != Value::Unknown);
        }
        // All the elements, by a pointer to the row.
        matches!(before.unwrap_or_else(|| mem.held(self, loc)), Value::Seq(s)
            if self.layouts.can_be_empty(&s.elem))
    }
}

impl Machine<'_, '_> {
    /// Note that a pointer to a `MaybeUninit` is made of one that leads there, or to a value of
    /// another type. Then nothing may be written through it that is no value.
    pub(super) fn lends_open(&self, mem: &Memory, at: &Target, to: &Ty) {
        if !self.cx.layouts.can_be_empty_in(to) {
            return;
        }
        at.each(&mut |loc| {
            let read_only = loc.grant == Grant::Read;
            if !read_only && !self.is_open_place(mem, loc) {
                self.cx.lent_open.borrow_mut().insert(loc.slot);
            }
        });
    }

    fn is_open_place(&self, mem: &Memory, loc: &Loc) -> bool {
        let of = match loc.slot {
            Slot::Local { call, local } => {
                self.frames.get(&call).and_then(|f| f.locals.get(&local)).cloned()
            }
            slot => match self.cx.at_entry(slot) {
                Some(Value::Lazy(l)) => Some(l.ty.clone()),
                _ => None,
            },
        };
        self.cx.is_open_place(mem, loc, of.as_ref())
    }

    /// Say that it is not known whether something is a value still, where a copy of bytes that
    /// need not have been written is put in the place of one.
    pub(super) fn copies_values(&mut self, st: &State, to: &Target, v: &Value, ty: &Ty) {
        if !self.cx.layouts.has_uninit() || !self.cx.has_gap(v, Some(ty)) {
            return;
        }
        let mut open = true;
        to.each(&mut |loc| open &= self.is_open_place(&st.mem, loc));
        if !open {
            self.unknown("whether something was written that is copied to where a value has to be");
        }
    }

    /// A part of a sequence as short as it can be said: of what was put in the middle of others
    /// only that, where it is known that nothing else is meant.
    pub(super) fn narrowed(&self, st: &State, s: &Seq) -> Seq {
        let mut contents = s.contents.clone();
        let mut from = smt::word(0, 64);
        loop {
            contents = match &*contents {
                Contents::From(by, c) => {
                    from = smt::add(from, *by);
                    c.clone()
                }
                Contents::Splice { from: start, len, inner, .. }
                    if self.is_within(st, (from, s.len), (*start, *len)) =>
                {
                    from = smt::sub(from, *start);
                    inner.clone()
                }
                _ => break,
            };
        }
        let contents = match constant(from) {
            Some(0) => contents,
            _ => Rc::new(Contents::From(from, contents)),
        };
        Seq { contents, ..s.clone() }
    }

    fn is_within(&self, st: &State, (at, n): (Var, Var), (from, len): (Var, Var)) -> bool {
        let there = smt::sub(at, from);
        let inside = smt::and(smt::ule(there, len), smt::ule(n, smt::sub(len, there)));
        self.always(st.path, smt::and(smt::ule(from, at), inside))
    }
}
