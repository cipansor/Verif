//! What was never written, and where that can be.
//!
//! A value of any other type is one whatever the program does, but a `MaybeUninit` can have
//! nothing in it, or a part only. So a loop that changes one may leave it empty, where one that
//! changes a number leaves a number. And a pointer to anything can be made one to a
//! `MaybeUninit`: what is not written can then get into a place of which everybody else thinks
//! that there is a value.

use crate::mir::exec::layout::{Layouts, Shape};
use crate::mir::exec::machine::Machine;
use crate::mir::exec::memory::Memory;
use crate::mir::exec::state::State;
use crate::mir::exec::symbols::{Symbols, covers};
use crate::mir::exec::value::{
    Contents, EnumValue, Grant, Loc, Rest, Seq, Slot, Step, Target, Text, Value, constant,
};
use crate::mir::parse::Ty;
use crate::smt::{self, Var};
use std::collections::{BTreeMap, BTreeSet};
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

impl Symbols<'_> {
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
        let again = |c: &Contents| self.has_gap_among(c, elem, false);
        match c {
            Contents::Base { rest, writes } => {
                let rest = match rest {
                    _ if all_written => false,
                    Rest::Unknown => true,
                    Rest::Nothing | Rest::Each(_) => false,
                    Rest::Origin(o) => {
                        let of = self.elem_of(*o);
                        self.layouts.can_be_empty(&of)
                            || elem.is_none() && self.layouts.can_be_empty_in(&of)
                    }
                    Rest::Fill(v) => self.has_gap(v, elem),
                    Rest::Seen(_, c) => self.has_gap_among(c, None, false),
                };
                rest || writes.iter().any(|(_, v)| self.has_gap(v, elem))
            }
            Contents::Either(_, a, b) => again(a) || again(b),
            Contents::From(_, c) | Contents::Back(_, c) => again(c),
            Contents::Splice { inner, outer, .. } => again(inner) || again(outer),
        }
    }

    /// Whether something was never written in a value where an arbitrary one in its place has
    /// been.
    pub(super) fn is_emptier(&self, any: &Value, now: &Value) -> bool {
        let each = |xs: &[Value], ys: &[Value]| {
            xs.iter().zip(ys).any(|(any, now)| self.is_emptier(any, now))
        };
        match (self.force(any), self.force(now)) {
            (Value::Unknown, _) => false,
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

    /// The same value with nothing written in it.
    pub(super) fn emptied(&self, v: &Value) -> Value {
        match self.force(v) {
            Value::Record(def, vs) => {
                Value::Record(def, vs.iter().map(|v| self.emptied(v)).collect())
            }
            Value::Boxed(v) => Value::Boxed(Box::new(self.emptied(&v))),
            Value::Enum(e) => {
                Value::Enum(EnumValue { def: e.def, tag: None, payload: BTreeMap::new() })
            }
            Value::Seq(s) if !s.growable => {
                let contents = Rc::new(Contents::Base { rest: Rest::Unknown, writes: Vec::new() });
                Value::Seq(Seq { contents, text: Text::No, ..s })
            }
            _ => Value::Unknown,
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
