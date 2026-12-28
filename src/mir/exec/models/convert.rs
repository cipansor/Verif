//! From a slice, an array, a `Vec`, a `String` or a `Box` of one to another, and what puts the
//! elements of one behind those of another.

use crate::mir::exec::call::Call;
use crate::mir::exec::layout::Shape;
use crate::mir::exec::machine::Machine;
use crate::mir::exec::models::numeric::{enum_def, one};
use crate::mir::exec::models::{Model, StdCall};
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::state::State;
use crate::mir::exec::value::{
    Contents, Elements, EnumValue, Index, Iter, Left, Rest, Seq, Step, Target, Text, Value,
    constant,
};
use crate::mir::parse::Ty;
use crate::smt::{self, Var};
use std::collections::BTreeMap;
use std::rc::Rc;

/// The most sequences that `concat` and `repeat` put one behind the other.
const MAX_JOINED: u64 = 16;

impl Machine<'_, '_> {
    /// `Vec::from(..)`, `s.try_into()` and the like, from a sequence.
    pub(super) fn sequence_conversion(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let arg = self.cx.force(&c.arg(0));
        let (at, s) = match &arg {
            Value::Ref(at) => (Some(at), st.mem.read_target(self.cx, at)),
            Value::Boxed(held) => (None, self.cx.force(held)),
            v => (None, v.clone()),
        };
        let Value::Seq(s) = s else { return None };
        let shape = |ty: &Ty| self.cx.layouts.shape(ty);
        let fixed = |s: Seq| Value::Seq(Seq { growable: false, room: None, ..s });
        match (c.method(), shape(&c.call.ret)) {
            ("from" | "into", _) if at.is_some() && !self.clones_with(&mut st, &s.elem) => None,
            ("from" | "into", to @ (Shape::Vec(_) | Shape::String)) => {
                let v = self.cx.vec(if to == Shape::String { s.into_text() } else { s });
                Some(one(st, v))
            }
            ("from" | "into", Shape::Box(to))
                if matches!(shape(&to), Shape::Slice(_) | Shape::Str) =>
            {
                let s = if shape(&to) == Shape::Str { s.into_text() } else { s };
                Some(one(st, Value::Boxed(Rc::new(fixed(s)))))
            }
            ("try_from" | "try_into", Shape::Enum(def)) if def.name == "std::result::Result" => {
                let len = self.cx.settled(s.len);
                let ok = &def.variants.first()?.payload.fields.first()?.ty;
                let (n, held) = match (shape(ok), at) {
                    // The library asks that the elements are `Copy` where it copies them.
                    (Shape::Array(_, n), _) => {
                        let n = self.cx.array_len(&n)?;
                        (n, fixed(Seq { len: n, text: Text::No, ..s }))
                    }
                    (Shape::Pointer { to, raw: false, .. }, Some(at)) => {
                        let Shape::Array(_, n) = shape(&to) else { return None };
                        let n = self.cx.array_len(&n)?;
                        (n, Value::Ref(at.step(Step::window(usize_word(0), n))))
                    }
                    _ => return None,
                };
                // A `Vec` of another length comes back.
                let other = if at.is_none() { arg.clone() } else { Value::Unknown };
                let fits = smt::eq(len, n);
                let tag = Some(smt::ite(fits, smt::word(0, 1), smt::word(1, 1)));
                let payload = BTreeMap::from([(0, vec![held]), (1, vec![other])]);
                Some(one(st, Value::Enum(EnumValue { def, tag, payload })))
            }
            _ => None,
        }
    }

    /// `as_ref`, `as_mut` and `borrow` of what is a sequence, as one.
    pub(super) fn as_sequence(&mut self, st: State, c: &StdCall<'_>) -> Model {
        let to = c.path.trait_args.first()?;
        let mut v = self.cx.force(&c.arg(0));
        while let Value::Ref(at) = v {
            v = match st.mem.read_target(self.cx, &at) {
                Value::Seq(s) => {
                    let same = match self.cx.layouts.shape(to) {
                        Shape::Slice(elem) | Shape::Vec(elem) => {
                            self.cx.layouts.is_one(&elem, &s.elem)
                        }
                        Shape::Str | Shape::String => s.elem == Ty::U8,
                        _ => false,
                    };
                    return same.then(|| one(st, Value::Ref(at)));
                }
                Value::Boxed(_) => Value::Ref(at.step(Step::Unbox)),
                v => v,
            };
        }
        None
    }

    /// `v.extend(it)` of a `Vec`.
    pub(super) fn extend(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let Shape::Vec(elem) = self.cx.layouts.shape(c.path.self_ty.as_ref()?) else { return None };
        let all = self.iter_over(&st, self.cx.force(&c.arg(1)))?;
        let mut it = self.as_iter(all)?;
        if matches!(c.path.trait_args.first()?, Ty::Ref { .. }) {
            it = Iter::Copied(Box::new(it));
        }
        let counted = it.is_counted();
        let asked = it.clone();
        let items = match self.all_of(&mut st, it, elem.clone(), c.call.depth, c.name()) {
            Ok(Value::Seq(items)) => items,
            Ok(_) => return None,
            Err(why) => return Some(Err(why)),
        };
        if let Err(why) = self.end_drain(&mut st, &asked) {
            return Some(Err(why));
        }
        let (at, s) = self.vec_at(&st, &c.arg(0))?;
        if counted {
            let len = self.cx.settled(s.len);
            self.room_for_more(&mut st, len, items.len, &elem);
        }
        self.put_behind(st, c, at, s, items)
    }

    /// Panic where a `Vec` of `len` elements cannot have so many more, since a number and not
    /// what is in memory says how many.
    pub(super) fn room_for_more(&mut self, st: &mut State, len: Var, more: Var, elem: &Ty) -> Var {
        // The sum of the two is not too large for a number where each fits.
        let all = smt::add(len, more);
        let all = smt::ite(smt::ult(all, len), smt::word(u64::MAX.into(), 64), all);
        // For as many again as there are, there is.
        let asked = smt::ite(smt::ult(len, more), all, usize_word(0));
        self.has_to_fit(st, asked, elem);
        st.assume(smt::ule(all, self.cx.most_of(elem)));
        all
    }

    pub(super) fn vec_at(&self, st: &State, v: &Value) -> Option<(Target, Seq)> {
        let Value::Ref(at) = self.cx.force(v) else { return None };
        match st.mem.read_target(self.cx, &at) {
            Value::Seq(s) if s.growable => Some((at, s)),
            _ => None,
        }
    }

    pub(super) fn put_behind(
        &mut self,
        st: State,
        c: &StdCall<'_>,
        at: Target,
        s: Seq,
        items: Seq,
    ) -> Model {
        let len = self.cx.settled(s.len);
        let args = vec![c.arg(0), self.literal(Value::Seq(items))];
        let call = Call { args, ..c.call.clone() };
        self.grow(st, &StdCall { call: &call, path: c.path.clone() }, at, s, len)
    }

    /// The methods of a `Vec` at a place that take several elements away or add them.
    pub(super) fn vec_method(
        &mut self,
        mut st: State,
        c: &StdCall<'_>,
        (at, s, len): (Target, Seq, Var),
    ) -> Model {
        let lost = || c.refuse("on a receiver that could not be followed");
        // Whether the elements stay where they are is followed only for `extend` and `push`.
        if matches!(st.mem.held_target(self.cx, &at), Value::Owned(..)) {
            return Some(Err(c.refuse("on a receiver that a raw pointer points into")));
        }
        let drops = self.needs_drop(&s.elem).unwrap_or(true);
        let refuse = || Some(Err(c.refuse("destroys values whose destructor is not modelled")));
        let from = |at: Var, s: &Seq| Rc::new(Contents::From(at, s.contents.clone()));
        match c.method() {
            "append" => {
                let (other, t) = self.vec_at(&st, &c.arg(1))?;
                if matches!(st.mem.held_target(self.cx, &other), Value::Owned(..)) {
                    return Some(Err(c.refuse("of what a raw pointer points into")));
                }
                let none = Seq { len: usize_word(0), text: Text::No, ..t.clone() };
                if st.mem.write_target(self.cx, &other, Value::Seq(none)).is_err() {
                    return Some(Err(lost()));
                }
                self.put_behind(st, c, at, s, t)
            }
            "split_off" => {
                let mid = self.word_of(&c.arg(1))?;
                self.panic_if(&mut st, smt::ult(len, mid), "`at` split index should be <= len");
                let rest = Seq { len: smt::sub(len, mid), contents: from(mid, &s), ..s.clone() };
                let rest = self.cx.vec(Seq { text: Text::No, ..rest });
                let kept = Value::Seq(Seq { len: mid, text: Text::No, ..s });
                Some(match st.mem.write_target(self.cx, &at, kept) {
                    Ok(()) => one(st, rest),
                    Err(_) => Err(lost()),
                })
            }
            "resize" if drops => refuse(),
            "resize" => {
                let (n, v) = (self.word_of(&c.arg(1))?, c.arg(2));
                if !self.clones_with(&mut st, &s.elem) {
                    return None;
                }
                let more = smt::ite(smt::ult(len, n), smt::sub(n, len), usize_word(0));
                self.room_for_more(&mut st, len, more, &s.elem);
                let rest = Rest::Fill(Box::new(v));
                let contents = Contents::Splice {
                    from: len,
                    len: more,
                    inner: Rc::new(Contents::Base { rest, writes: Vec::new() }),
                    outer: s.contents.clone(),
                };
                let all = Seq { len: n, contents: Rc::new(contents), text: Text::No, ..s };
                let all = self.cx.vec(all);
                Some(match st.mem.write_target(self.cx, &at, all) {
                    Ok(()) => one(st, Value::unit()),
                    Err(_) => Err(lost()),
                })
            }
            "drain" if !self.throws_away(&mut st, &s.elem) => refuse(),
            // What is not taken from the iterator is gone as well, once that is dropped. Until
            // then nothing is known of the `Vec`, and never if it is forgotten.
            "drain" => {
                let Value::Record(range, ends) = self.cx.force(&c.arg(1)) else { return None };
                let (a, b) = self.ends(&range, &ends, len)?;
                self.cut(&mut st, range.name.ends_with("Inclusive"), (a, b), len);
                let n = smt::sub(b, a);
                let taken = Seq { len: n, contents: from(a, &s), text: Text::No, ..s.clone() };
                let left = smt::sub(len, n);
                let contents = Contents::Splice {
                    from: a,
                    len: smt::sub(left, a),
                    inner: from(b, &s),
                    outer: s.contents.clone(),
                };
                let kept = Seq { len: left, contents: Rc::new(contents), text: Text::No, ..s };
                if st.mem.write_target(self.cx, &at, Value::Unknown).is_err() {
                    return Some(Err(lost()));
                }
                self.cx.drains.set(true);
                let of = Elements::Drained(taken, Rc::new(Left { at, rest: Value::Seq(kept) }));
                let (front, back) = (usize_word(0), usize_word(0));
                Some(one(st, Self::from_iter(Iter::Elements { of, len: n, front, back })))
            }
            _ => None,
        }
    }

    /// `concat`, `join` and `repeat`: a few sequences, one behind the other.
    pub(super) fn joined(&mut self, mut st: State, c: &StdCall<'_>, s: Seq, len: Var) -> Model {
        let few = |n: Var| constant(n).filter(|n| *n <= MAX_JOINED);
        let refuse = |why: &str| Some(Err(c.refuse(why)));
        let mut parts = Vec::new();
        let (elem, text) = match self.cx.layouts.shape(&c.call.ret) {
            Shape::Vec(elem) => (elem, false),
            Shape::String => (Ty::U8, true),
            _ => return None,
        };
        if c.method() == "repeat" {
            let Some(n) = few(self.word_of(&c.arg(1))?) else {
                return refuse("so often that it is not followed");
            };
            parts.resize(n as usize, s);
        } else {
            let Some(n) = few(len) else { return refuse("of more slices than are followed") };
            for k in 0..n {
                let Value::Seq(part) = self.follow(&st, &self.cx.element(&s, Index::At(k))) else {
                    return refuse("of a slice that is not known");
                };
                if k > 0 && c.method() == "join" {
                    parts.push(match self.follow(&st, &c.arg(1)) {
                        Value::Seq(between) => between,
                        one if elem != Ty::U8 || matches!(one, Value::Word(..)) => {
                            let Value::Seq(one) = Value::array(elem.clone(), vec![one]) else {
                                return None;
                            };
                            one
                        }
                        _ => return None,
                    });
                }
                parts.push(part);
            }
        }
        if !self.copies(&elem) || parts.iter().any(|p| !self.cx.layouts.is_one(&p.elem, &elem)) {
            return None;
        }
        let Value::Seq(mut all) = self.empty(elem.clone()) else { return None };
        // Where one is in memory there is room for it and another one.
        let checked = parts.len() > 2;
        for part in parts {
            let (from, n) = (all.len, self.cx.settled(part.len));
            if checked {
                let sum = smt::add(from, n);
                let too_many = smt::ult(sum, from);
                let sum = smt::ite(too_many, smt::word(u64::MAX.into(), 64), sum);
                self.has_to_fit(&mut st, sum, &elem);
            }
            all.contents = Rc::new(Contents::Splice {
                from,
                len: n,
                inner: part.contents,
                outer: all.contents,
            });
            all.len = smt::add(from, n);
        }
        let v = self.cx.vec(if text { all.into_text() } else { all });
        Some(one(st, v))
    }

    /// `Option<&[T]>` and its like out of `strip_prefix` and `strip_suffix`.
    pub(super) fn stripped(
        &mut self,
        st: State,
        c: &StdCall<'_>,
        (at, s, len): (Target, Seq, Var),
    ) -> Model {
        let def = enum_def(self, &c.call.ret)?;
        // A `[char]` is not a text, but any of the characters in it.
        let Value::Seq(part) = self.follow(&st, &c.arg(1)) else { return None };
        if !self.cx.layouts.is_one(&part.elem, &s.elem) {
            return None;
        }
        // Behind a text that it begins with, or in front of one that it ends with, there is
        // one again.
        let text = s.is_text() && part.is_text();
        let n = self.cx.settled(part.len);
        let rest = smt::sub(len, n);
        let (there, left) = match c.method() {
            "strip_prefix" => (usize_word(0), n),
            _ => (rest, usize_word(0)),
        };
        let window = self.cx.part(&Value::Seq(s), Step::window(there, n));
        let same = self.order(&st, &window, &Value::Seq(part), crate::mir::parse::BinOp::Eq)?;
        let rest = Value::Ref(at.step(Step::Window(left, rest, text)));
        Some(one(st, Value::some(&def, smt::and(smt::ule(n, len), same), rest)))
    }
}
