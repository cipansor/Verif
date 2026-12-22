//! Slices, strings, arrays, `Vec`, `String` and `Box`.

use crate::mir::exec::layout::Shape;
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::memory::set_element;
use crate::mir::exec::models::numeric::{enum_def, one};
use crate::mir::exec::models::{Model, StdCall};
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::state::State;
use crate::mir::exec::value::{
    Contents, Elements, Index, Iter, Rest, Seq, Step, Target, Value, constant,
};
use crate::mir::parse::Int;
use crate::smt::{self, Pred, Var};
use std::rc::Rc;

/// The longest appended text that is copied byte by byte.
const MAX_COPIED: u64 = 64;

impl<'a> Machine<'a> {
    pub(crate) fn seq_method(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let ty = c.path.self_ty.as_ref()?;
        let shape = self.cx.layouts.shape(ty);
        match (&shape, c.method()) {
            (Shape::Vec(elem), "new" | "with_capacity") => {
                return Some(one(st, Self::empty(elem.clone())));
            }
            (Shape::String, "new" | "with_capacity") => {
                return Some(one(st, Self::empty(crate::mir::parse::Ty::U8)));
            }
            _ => {}
        }
        let known = |m: &Self, st: &State| -> Option<(Target, Seq)> {
            let Value::Ref(at) = m.cx.force(&c.arg(0)) else { return None };
            match st.mem.read_target(&m.cx, &at) {
                Value::Seq(s) => Some((at, s)),
                _ => None,
            }
        };
        let Some((at, s)) = known(self, &st) else {
            return Some(Err(c.refuse("on a receiver that is not known")));
        };
        st.absorb(&self.cx);
        let len = self.cx.settled(s.len);
        let fail = |why: &str| Some(Err(c.refuse(why)));
        let done = |st: State, v: Value| Some(one(st, v));
        match c.method() {
            "len" => done(st, Value::usize(len)),
            "is_empty" => done(st, Value::Bool(smt::eq_const(len, 0))),
            "as_slice" | "as_mut_slice" | "as_str" | "as_bytes" | "as_ref" => {
                done(st, Value::Ref(at))
            }
            "iter" | "iter_mut" if !matches!(shape, Shape::Str | Shape::String) => {
                done(st, Value::Iter(Box::new(Self::elements(at, len))))
            }
            "first" | "first_mut" | "last" | "last_mut" | "get" | "get_mut"
                if !matches!(shape, Shape::Str | Shape::String) =>
            {
                let def = enum_def(self, &c.call.ret)?;
                let i = match c.method() {
                    "first" | "first_mut" => usize_word(0),
                    "last" | "last_mut" => smt::sub(len, usize_word(1)),
                    // A range gives a slice, which is not modelled here.
                    _ => match self.cx.force(&c.arg(1)) {
                        Value::Word(v, Int::Usize) => self.cx.settled(v),
                        _ => return None,
                    },
                };
                let inside = match c.method() {
                    "get" | "get_mut" => smt::ult(i, len),
                    _ => smt::not(smt::eq_const(len, 0)),
                };
                let item = Value::Ref(at.step(Step::Elem(Index::of(i))));
                done(st, Value::some(&def, inside, item))
            }
            "swap" if matches!(shape, Shape::Slice(_) | Shape::Array(..)) => {
                let (Value::Word(i, _), Value::Word(j, _)) =
                    (self.cx.force(&c.arg(1)), self.cx.force(&c.arg(2)))
                else {
                    return fail("at an index that is not known");
                };
                for k in [i, j] {
                    let out = smt::not(smt::ult(k, len));
                    self.panic_if(&mut st, out, "index out of bounds");
                }
                let (a, b) = (at.step(Step::Elem(Index::of(i))), at.step(Step::Elem(Index::of(j))));
                let x = st.mem.read_target(&self.cx, &a);
                let y = st.mem.read_target(&self.cx, &b);
                if st.mem.write_target(&self.cx, &a, y).is_err()
                    || st.mem.write_target(&self.cx, &b, x).is_err()
                {
                    return fail("of a place that could not be followed");
                }
                done(st, Value::unit())
            }
            "contains" if !matches!(shape, Shape::Str | Shape::String) => {
                let Some(n) = constant(len).filter(|n| *n <= MAX_COPIED) else {
                    return fail("needs a length the precondition fixes");
                };
                let mut any = smt::truth(false);
                for k in 0..n {
                    let e = self.cx.element(&s, Index::At(k));
                    let same = self.order(&st, &e, &c.arg(1), crate::mir::parse::BinOp::Eq)?;
                    any = smt::or(any, same);
                }
                done(st, Value::Bool(any))
            }
            "push" | "pop" | "clear" | "push_str" if s.growable => self.grow(st, c, at, s, len),
            _ => None,
        }
    }

    fn grow(&mut self, mut st: State, c: &StdCall<'_>, at: Target, s: Seq, len: Var) -> Model {
        let write = |m: &Self, st: &mut State, s: Seq| {
            st.mem
                .write_target(&m.cx, &at, Value::Seq(s))
                .map_err(|_| c.refuse("on a receiver that could not be followed"))
        };
        let v = match c.method() {
            "push" => {
                let s = self.pushed(s, len, smt::truth(true), c.arg(1));
                if let Err(e) = write(self, &mut st, s) {
                    return Some(Err(e));
                }
                Value::unit()
            }
            "pop" => {
                let def = enum_def(self, &c.call.ret)?;
                let some = smt::not(smt::eq_const(len, 0));
                let last = smt::sub(len, usize_word(1));
                let item = match constant(len) {
                    Some(0) => Value::Unknown,
                    _ => self.cx.element(&s, Index::of(last)),
                };
                let s = Seq { len: smt::ite(some, last, len), text: None, ..s };
                if let Err(e) = write(self, &mut st, s) {
                    return Some(Err(e));
                }
                Value::some(&def, some, item)
            }
            "clear" => {
                if self.needs_drop(&s.elem).unwrap_or(true) {
                    return Some(Err(c.refuse("destroys values whose destructor is not modelled")));
                }
                let empty = Self::empty(s.elem.clone());
                if st.mem.write_target(&self.cx, &at, empty).is_err() {
                    return Some(Err(c.refuse("on a receiver that could not be followed")));
                }
                Value::unit()
            }
            _ => {
                let Value::Seq(more) = self.follow(&st, &c.arg(1)) else {
                    return Some(Err(c.refuse("of a text that is not known")));
                };
                let extra = self.cx.settled(more.len);
                let mut s = s;
                match constant(extra).filter(|n| *n <= MAX_COPIED) {
                    Some(n) => {
                        for k in 0..n {
                            let b = self.cx.element(&more, Index::At(k));
                            let end = Index::of(smt::add(len, usize_word(k)));
                            set_element(Rc::make_mut(&mut s.contents), end, b);
                        }
                    }
                    // The bytes are not followed past here, only how many there are.
                    None => {
                        let rest = Rest::Unknown;
                        s.contents = Rc::new(Contents::Base { rest, writes: Vec::new() });
                    }
                }
                s.len = smt::add(len, extra);
                s.text = None;
                if let Err(e) = write(self, &mut st, s) {
                    return Some(Err(e));
                }
                Value::unit()
            }
        };
        Some(one(st, v))
    }

    /// A sequence with one more element at its end, where the condition holds.
    pub(crate) fn pushed(&self, mut s: Seq, len: Var, when: Pred, v: Value) -> Seq {
        let end = Index::of(len);
        let always = smt::evaluate_pred(when, |_| None) == Some(true);
        // Past the end nothing reads the element, so it can be written either way.
        set_element(Rc::make_mut(&mut s.contents), end, v);
        let more = smt::add(len, usize_word(1));
        s.len = if always { more } else { smt::ite(when, more, len) };
        s.text = None;
        s
    }

    pub(crate) fn elements(of: Target, len: Var) -> Iter {
        Iter::Elements {
            of: Elements::Borrowed(of),
            len,
            front: usize_word(0),
            back: usize_word(0),
        }
    }

    /// `v[i]` and `v[a..b]` on a type whose `Index` is the library's.
    pub(crate) fn index(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let Value::Ref(at) = self.cx.force(&c.arg(0)) else { return None };
        let Value::Seq(s) = st.mem.read_target(&self.cx, &at) else { return None };
        let len = self.cx.settled(s.len);
        let text =
            matches!(self.cx.layouts.shape(c.path.self_ty.as_ref()?), Shape::Str | Shape::String);
        match self.cx.force(&c.arg(1)) {
            Value::Word(i, Int::Usize) if !text => {
                let i = self.cx.settled(i);
                let label = match constant(i) {
                    Some(k) => format!("index out of bounds: the index is {k}"),
                    None => "index out of bounds".into(),
                };
                self.panic_if(&mut st, smt::not(smt::ult(i, len)), label);
                Some(one(st, Value::Ref(at.step(Step::Elem(Index::of(i))))))
            }
            // Cutting a `str` also panics inside a character, which the bytes alone
            // would have to be read to rule out.
            Value::Record(def, ends) if def.is_std() && !text => {
                let word = |k: usize| ends.get(k).and_then(|v| self.cx.force(v).word());
                let zero = usize_word(0);
                let (from, to) = match def.name.as_str() {
                    "std::ops::Range" => (word(0)?, word(1)?),
                    "std::ops::RangeFrom" => (word(0)?, len),
                    "std::ops::RangeTo" => (zero, word(0)?),
                    "std::ops::RangeFull" => (zero, len),
                    "std::ops::RangeInclusive" => (word(0)?, smt::add(word(1)?, usize_word(1))),
                    "std::ops::RangeToInclusive" => (zero, smt::add(word(0)?, usize_word(1))),
                    _ => return None,
                };
                let inclusive = def.name.ends_with("Inclusive");
                if inclusive {
                    let wraps = smt::eq_const(to, 0);
                    self.panic_if(&mut st, wraps, "attempt to index slice up to maximum usize");
                }
                let (from, to) = (self.cx.settled(from), self.cx.settled(to));
                let backwards = smt::ult(to, from);
                self.panic_if(&mut st, backwards, "slice index starts past where it ends");
                let past = smt::ult(len, to);
                self.panic_if(&mut st, past, "range end index out of range for slice");
                let window = Step::Window(from, smt::sub(to, from));
                Some(one(st, Value::Ref(at.step(window))))
            }
            _ => None,
        }
    }

    pub(crate) fn box_method(&mut self, st: State, c: &StdCall<'_>) -> Model {
        match c.method() {
            "new" => Some(one(st, Value::Boxed(Box::new(c.arg(0))))),
            _ => None,
        }
    }
}

/// What to say when a model needs a length and has none.
pub(crate) fn needs_length(name: &str) -> Stuck {
    format!(
        "`{name}` needs a length the precondition fixes: `requires: xs.len() == N` says how many \
         elements there are"
    )
}
