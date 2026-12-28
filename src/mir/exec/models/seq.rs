//! Slices, strings, arrays, `Vec`, `String` and `Box`.

use crate::mir::exec::layout::{RecordDef, Shape};
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::memory::set_element;
use crate::mir::exec::models::numeric::{enum_def, one};
use crate::mir::exec::models::{Model, StdCall};
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::state::State;
use crate::mir::exec::value::{
    Contents, Elements, Index, Iter, Rest, Seq, Step, Target, Text, Value, constant,
};
use crate::mir::parse::{BinOp, Int, Ty};
use crate::smt::{self, Pred, Var};
use std::rc::Rc;

/// The longest appended text that is copied byte by byte.
const MAX_COPIED: u64 = 64;

impl<'a> Machine<'_, 'a> {
    pub(crate) fn seq_method(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        let ty = c.path.self_ty.as_ref()?;
        let shape = self.cx.layouts.shape(ty);
        match (&shape, c.method()) {
            (Shape::Vec(_) | Shape::String, "new" | "with_capacity") => {
                let (elem, v) = match &shape {
                    Shape::Vec(elem) => (elem.clone(), self.empty(elem.clone())),
                    _ => (Ty::U8, self.empty_text()),
                };
                if c.method() == "new" {
                    return Some(one(st, v));
                }
                let n = self.cx.force(&c.arg(0)).word()?;
                self.has_to_fit(&mut st, n, &elem);
                let Value::Seq(s) = v else { return None };
                let room = s.room.map(|_| self.cx.room_from(n, &elem));
                return Some(one(st, Value::Seq(Seq { room, ..s })));
            }
            (Shape::Slice(_), "into_vec") => {
                let Value::Boxed(held) = self.cx.force(&c.arg(0)) else { return None };
                let Value::Seq(s) = self.cx.force(&held) else { return None };
                let v = self.cx.vec(s);
                return Some(one(st, v));
            }
            (Shape::Vec(_), "from_raw_parts") => return self.vec_of_parts(st, c),
            (Shape::Array(..), "map") => return self.made_array(st, c),
            (Shape::String, "from_utf8" | "from_utf8_unchecked") => return self.read_utf8(st, c),
            (Shape::Str, "from_utf8" | "from_utf8_unchecked") => return self.read_utf8(st, c),
            // A `String` is its bytes.
            (Shape::String, "into_bytes") => {
                let v @ Value::Seq(_) = self.cx.force(&c.arg(0)) else { return None };
                return Some(one(st, v));
            }
            (Shape::Vec(_), "into_boxed_slice") | (Shape::String, "into_boxed_str") => {
                let Value::Seq(s) = self.cx.force(&c.arg(0)) else { return None };
                let held = Value::Seq(Seq { growable: false, room: None, ..s });
                return Some(one(st, Value::Boxed(Rc::new(held))));
            }
            _ => {}
        }
        let known = |m: &Self, st: &State| -> Option<(Target, Seq)> {
            let Value::Ref(at) = m.cx.force(&c.arg(0)) else { return None };
            match st.mem.read_target(m.cx, &at) {
                Value::Seq(s) => Some((at, s)),
                _ => None,
            }
        };
        let Some((at, s)) = known(self, &st) else {
            return Some(Err(c.refuse("on a receiver that is not known")));
        };
        st.absorb(self.cx);
        let len = self.cx.settled(s.len);
        let fail = |why: &str| Some(Err(c.refuse(why)));
        let done = |st: State, v: Value| Some(one(st, v));
        if let Some(v) = self.raw_seq_method(&mut st, c, &at, &s) {
            return Some(v.map(|v| vec![(st, v)]));
        }
        if matches!(shape, Shape::Str | Shape::String) {
            match c.method() {
                "parse" => return self.parse(st, c),
                "to_uppercase" | "to_lowercase" => {
                    return Some(self.some_text(&st, c).map(|v| vec![(st, v)]));
                }
                _ => {}
            }
            if let Some(done) = self.text_method(st.clone(), c, (&at, &s, len)) {
                return done;
            }
        }
        match c.method() {
            "len" => done(st, Value::usize(len)),
            "is_empty" => done(st, Value::Bool(smt::eq_const(len, 0))),
            "as_slice" | "as_mut_slice" | "as_str" | "as_bytes" | "as_ref" => {
                done(st, Value::Ref(at))
            }
            "iter" | "iter_mut" if !matches!(shape, Shape::Str | Shape::String) => {
                done(st, Value::Iter(Box::new(Self::elements(at, len))))
            }
            "chunks" | "chunks_mut" | "chunks_exact" | "chunks_exact_mut" | "windows"
                if matches!(shape, Shape::Slice(_) | Shape::Array(..)) =>
            {
                let n = self.cx.settled(self.cx.force(&c.arg(1)).word()?);
                let zero = smt::eq_const(n, 0);
                let what = if c.method() == "windows" { "window" } else { "chunk" };
                self.panic_if(&mut st, zero, format!("{what} size must be non-zero"));
                let Some(size) = constant(n).filter(|n| (1..1 << 32).contains(n)) else {
                    return fail("of a size that is not a constant");
                };
                let whole = smt::udiv(len, usize_word(size));
                let (step, count) = match c.method() {
                    "windows" => {
                        let more = smt::sub(len, usize_word(size - 1));
                        (1, smt::ite(smt::ult(len, usize_word(size)), usize_word(0), more))
                    }
                    "chunks" | "chunks_mut" => {
                        // One more for what is left over.
                        let rest = smt::eq(smt::mul(whole, usize_word(size)), len);
                        (size, smt::ite(rest, whole, smt::add(whole, usize_word(1))))
                    }
                    _ => (size, whole),
                };
                let of = Elements::Parts { of: at, all: len, size, step };
                let (front, back) = (usize_word(0), usize_word(0));
                let it = Iter::Elements { of, len: count, front, back };
                done(st, Value::Iter(Box::new(it)))
            }
            m if m.starts_with("sort")
                && matches!(shape, Shape::Slice(_) | Shape::Array(..) | Shape::Vec(_)) =>
            {
                self.sort(st, c, (at, s))
            }
            "first" | "first_mut" | "last" | "last_mut" | "get" | "get_mut"
                if !matches!(shape, Shape::Str | Shape::String) =>
            {
                let def = enum_def(self, &c.call.ret)?;
                let i = match c.method() {
                    "first" | "first_mut" => usize_word(0),
                    "last" | "last_mut" => smt::sub(len, usize_word(1)),
                    _ => match self.cx.force(&c.arg(1)) {
                        Value::Word(v, Int::Usize) => self.cx.settled(v),
                        Value::Record(range, ends) => {
                            let (from, to) = self.ends(&range, &ends, len)?;
                            // The end of `..=usize::MAX` wraps to 0.
                            let wraps = match range.name.ends_with("Inclusive") {
                                true => smt::eq_const(to, 0),
                                false => smt::truth(false),
                            };
                            let inside = smt::and(smt::ule(from, to), smt::ule(to, len));
                            let window = at.step(Step::window(from, smt::sub(to, from)));
                            let some = smt::and(inside, smt::not(wraps));
                            return done(st, Value::some(&def, some, Value::Ref(window)));
                        }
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
            "split_at" | "split_at_mut" if shape != Shape::Str => {
                let Value::Word(mid, _) = self.cx.force(&c.arg(1)) else { return None };
                let mid = self.cx.settled(mid);
                self.panic_if(&mut st, smt::ult(len, mid), "mid > len");
                let left = at.step(Step::window(usize_word(0), mid));
                let right = at.step(Step::window(mid, smt::sub(len, mid)));
                done(st, Value::tuple(vec![Value::Ref(left), Value::Ref(right)]))
            }
            "split_first" | "split_first_mut" | "split_last" | "split_last_mut"
                if shape != Shape::Str =>
            {
                let def = enum_def(self, &c.call.ret)?;
                let less = smt::sub(len, usize_word(1));
                let (one, rest) = match c.method().contains("first") {
                    true => (usize_word(0), usize_word(1)),
                    false => (less, usize_word(0)),
                };
                let one = Value::Ref(at.step(Step::Elem(Index::of(one))));
                let rest = Value::Ref(at.step(Step::window(rest, less)));
                let some = smt::not(smt::eq_const(len, 0));
                done(st, Value::some(&def, some, Value::tuple(vec![one, rest])))
            }
            "to_vec" | "to_owned" | "to_string" => {
                let s = self.cloned_all(&mut st, s)?;
                let text = matches!(shape, Shape::Str | Shape::String);
                let v = self.cx.vec(if text { s.into_text() } else { s });
                done(st, v)
            }
            "bytes" if matches!(shape, Shape::Str | Shape::String) => {
                done(st, Value::Iter(Box::new(Iter::Copied(Box::new(Self::elements(at, len))))))
            }
            // Each takes the place of one that is dropped.
            "fill"
                if matches!(shape, Shape::Slice(_) | Shape::Array(..))
                    && self.clones_with(&mut st, &s.elem)
                    && self.throws_away(&mut st, &s.elem) =>
            {
                let rest = Rest::Fill(Box::new(c.arg(1)));
                let contents = Rc::new(Contents::Base { rest, writes: Vec::new() });
                match st.mem.refill(self.cx, &at, Seq { contents, text: Text::No, ..s }) {
                    Ok(()) => done(st, Value::unit()),
                    Err(_) => fail("of a place that could not be followed"),
                }
            }
            "copy_from_slice" | "clone_from_slice"
                if self.clones_with(&mut st, &s.elem) && self.throws_away(&mut st, &s.elem) =>
            {
                let Value::Seq(from) = self.follow(&st, &c.arg(1)) else {
                    return fail("from a slice that is not known");
                };
                let other = smt::not(smt::eq(len, self.cx.settled(from.len)));
                let message =
                    "copy_from_slice: source slice length does not match destination slice length";
                self.panic_if(&mut st, other, message);
                let same = Seq { contents: from.contents, text: Text::No, ..s };
                match st.mem.refill(self.cx, &at, same) {
                    Ok(()) => done(st, Value::unit()),
                    Err(_) => fail("to a place that could not be followed"),
                }
            }
            "starts_with" | "ends_with" => {
                let Value::Seq(part) = self.follow(&st, &c.arg(1)) else { return None };
                let n = self.cx.settled(part.len);
                let from = match c.method() {
                    "starts_with" => usize_word(0),
                    _ => smt::sub(len, n),
                };
                let window = self.cx.part(&Value::Seq(s), Step::window(from, n));
                let same = self.order(&st, &window, &Value::Seq(part), BinOp::Eq)?;
                done(st, Value::Bool(smt::and(smt::ule(n, len), same)))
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
                let x = st.mem.moved(self.cx, &a);
                let y = st.mem.moved(self.cx, &b);
                if st.mem.put(self.cx, &a, y).is_err() || st.mem.put(self.cx, &b, x).is_err() {
                    return fail("of a place that could not be followed");
                }
                done(st, Value::unit())
            }
            "contains" if !matches!(shape, Shape::Str | Shape::String) => {
                let found = self.cx.contains(&st.mem, &s, &c.arg(1))?;
                done(st, Value::Bool(found))
            }
            "is_sorted" if !matches!(shape, Shape::Str | Shape::String) => {
                let sorted = self.cx.sorted(&st.mem, &s)?;
                done(st, Value::Bool(sorted))
            }
            "push" | "pop" | "clear" | "push_str" | "extend_from_slice" | "truncate" | "insert"
            | "remove" | "taken_out" | "swap_remove" | "retain"
                if s.growable
                    && (shape != Shape::String || matches!(c.method(), "push_str" | "clear")) =>
            {
                self.grow(st, c, at, s, len)
            }
            "reserve" | "reserve_exact" | "shrink_to_fit" if s.growable => {
                self.reserve(st, c, at, s)
            }
            "append" | "split_off" | "resize" | "drain" if matches!(shape, Shape::Vec(_)) => {
                self.vec_method(st, c, (at, s, len))
            }
            "concat" | "join" | "repeat" if !matches!(shape, Shape::Vec(_) | Shape::String) => {
                self.joined(st, c, s, len)
            }
            "strip_prefix" | "strip_suffix" => self.stripped(st, c, (at, s, len)),
            "binary_search" | "binary_search_by" | "binary_search_by_key" | "partition_point"
                if !matches!(shape, Shape::Str | Shape::String) =>
            {
                self.search(st, c, s, len)
            }
            m if m.contains("ascii") => self.ascii_method(st, c, (&at, &s, len)),
            _ if matches!(shape, Shape::Slice(_) | Shape::Array(..)) => {
                self.slice_method(st, c, (at, s, len))
            }
            _ => None,
        }
    }

    /// Panic where there is no buffer for that many elements, however much memory there is.
    ///
    /// This is asked where a number says how many there will be. Elements that are there are
    /// in memory, and so there is room for as many again.
    pub(crate) fn has_to_fit(&mut self, st: &mut State, n: Var, elem: &Ty) {
        let too_many = smt::ult(self.cx.most_of(elem), n);
        st.absorb(self.cx);
        if self.cx.layouts.size(elem).is_some() {
            return self.panic_if(st, too_many, "capacity overflow");
        }
        if !self.never(smt::and(st.path, too_many)) {
            self.unknown(format!(
                "whether that many values of `{}` fit into memory, since its size is not known",
                elem.label()
            ));
        }
        st.assume(smt::not(too_many));
    }

    /// Whether the elements of a `Vec` stay where they are when it has to have room for some
    /// number of them, in each state that there can be, and what is known of it in that.
    ///
    /// A `Vec` moves its elements to a larger buffer when one more does not fit, and never to
    /// a smaller one by itself.
    pub(super) fn buffers(
        &mut self,
        st: State,
        at: &Target,
        s: Seq,
        need: Var,
    ) -> Vec<(State, Seq, bool)> {
        let Some(room) = s.room else { return vec![(st, s, false)] };
        let fits = smt::ule(need, room);
        let another = || Some(self.cx.room_from(need, &s.elem));
        if !matches!(st.mem.held_target(self.cx, at), Value::Owned(..)) {
            // Nothing points into it, so it is of no matter which one it is.
            let room = match smt::truth_of(fits) {
                Some(true) => Some(room),
                Some(false) => another(),
                None => another().map(|more| smt::ite(fits, room, more)),
            };
            return vec![(st, Seq { room, ..s }, false)];
        }
        let mut out = Vec::new();
        for stays in [true, false] {
            let when = if stays { fits } else { smt::not(fits) };
            if !self.is_dead(smt::and(st.path, when)) {
                let mut st = st.clone();
                st.assume(when);
                let room = if stays { Some(room) } else { another() };
                st.absorb(self.cx);
                out.push((st, Seq { room, ..s.clone() }, stays));
            }
        }
        out
    }

    fn reserve(&mut self, mut st: State, c: &StdCall<'_>, at: Target, s: Seq) -> Model {
        let lost = || c.refuse("on a receiver that could not be followed");
        let len = self.cx.settled(s.len);
        if c.method() == "shrink_to_fit" {
            let room = s.room.map(|had| {
                let room = self.cx.room_from(len, &s.elem);
                st.assume(smt::ule(room, had));
                room
            });
            let moved = st.mem.may_move(self.cx, &at, Seq { room, ..s });
            return Some(moved.map(|()| vec![(st, Value::unit())]).map_err(|_| lost()));
        }
        let more = self.cx.force(&c.arg(1)).word()?;
        let all = self.room_for_more(&mut st, len, more, &s.elem);
        let mut out = Vec::new();
        for (mut st, s, stays) in self.buffers(st, &at, s, all) {
            if !stays && st.mem.write_target(self.cx, &at, Value::Seq(s)).is_err() {
                return Some(Err(lost()));
            }
            out.push((st, Value::unit()));
        }
        Some(Ok(out))
    }

    /// A `Vec` gets shorter, and what it had there runs its destructor.
    fn drops_the_last(
        &mut self,
        st: State,
        c: &StdCall<'_>,
        at: Target,
        s: Seq,
        len: Var,
    ) -> Model {
        let kept = match c.method() {
            "clear" => usize_word(0),
            _ => {
                let n = self.cx.force(&c.arg(1)).word()?;
                self.cx.settled(smt::ite(smt::ult(n, len), n, len))
            }
        };
        let gone = at.step(Step::window(kept, self.cx.settled(smt::sub(len, kept))));
        let mut out = Vec::new();
        match self.drop_value(st, &gone, &Ty::Slice(Box::new(s.elem)), c.call.depth) {
            Err(e) => return Some(Err(e)),
            Ok(sts) => {
                for st in sts {
                    let (at, s) = self.vec_at(&st, &Value::Ref(at.clone()))?;
                    match self.changed(st, c, at, s, true)? {
                        Ok(sts) => out.extend(sts),
                        Err(e) => return Some(Err(e)),
                    }
                }
            }
        }
        Some(Ok(out))
    }

    pub(super) fn grow(
        &mut self,
        mut st: State,
        c: &StdCall<'_>,
        at: Target,
        s: Seq,
        len: Var,
    ) -> Model {
        let more = match c.method() {
            "push" | "insert" => usize_word(1),
            "push_str" | "extend_from_slice" | "extend" | "append" => {
                match self.follow(&st, &c.arg(1)) {
                    Value::Seq(more) => more.len,
                    _ => return Some(Err(c.refuse("of a text that is not known"))),
                }
            }
            "clear" | "truncate" if !self.drops_quietly(&mut st, &s.elem) => {
                return self.drops_the_last(st, c, at, s, len);
            }
            _ => return self.changed(st, c, at, s, true),
        };
        let mut out = Vec::new();
        for (st, s, stays) in self.buffers(st, &at, s, smt::add(len, more)) {
            match self.changed(st, c, at.clone(), s, stays)? {
                Ok(sts) => out.extend(sts),
                Err(e) => return Some(Err(e)),
            }
        }
        Some(Ok(out))
    }

    /// What a method leaves in a `Vec`, whose elements stay in the buffer that they are in or
    /// go to another one.
    fn changed(
        &mut self,
        mut st: State,
        c: &StdCall<'_>,
        at: Target,
        s: Seq,
        stays: bool,
    ) -> Model {
        let len = self.cx.settled(s.len);
        // What a method of `String` leaves is text again.
        let of = c.path.self_ty.as_ref().map(|t| self.cx.layouts.shape(t));
        let text = of == Some(Shape::String);
        if matches!(c.method(), "clear" | "truncate" | "retain") {
            st.mem.free(self.cx, &Value::Seq(s.clone()), None, smt::truth(true), false);
        }
        let write = |m: &Self, st: &mut State, s: Seq| {
            let s = if text { s.into_text() } else { s };
            let shorter = matches!(c.method(), "pop" | "clear" | "truncate");
            let written = match stays {
                true if shorter => st.mem.shorten(m.cx, &at, s),
                true => st.mem.refill(m.cx, &at, s),
                false => st.mem.write_target(m.cx, &at, Value::Seq(s)),
            };
            written.map_err(|_| c.refuse("on a receiver that could not be followed"))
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
                let s = Seq { len: smt::ite(some, last, len), text: Text::No, ..s };
                if let Err(e) = write(self, &mut st, s) {
                    return Some(Err(e));
                }
                Value::some(&def, some, item)
            }
            "clear" => {
                let s = Seq { len: usize_word(0), text: Text::No, ..s };
                if let Err(e) = write(self, &mut st, s) {
                    return Some(Err(e));
                }
                Value::unit()
            }
            "retain" => {
                if !self.drops_quietly(&mut st, &s.elem) {
                    return Some(Err(c.refuse("destroys values whose destructor is not modelled")));
                }
                let elem = s.elem.clone();
                let all = Self::items_of(s, len);
                let kept = Iter::Filter(Box::new(all), c.arg(1));
                match self.gathered(&mut st, kept, elem, c.call.depth, c.name()) {
                    Ok(Value::Seq(s)) => match write(self, &mut st, s) {
                        Ok(()) => Value::unit(),
                        Err(e) => return Some(Err(e)),
                    },
                    Ok(_) => return None,
                    Err(e) => return Some(Err(e)),
                }
            }
            "truncate" => {
                let n = self.cx.force(&c.arg(1)).word()?;
                let s = Seq { len: smt::ite(smt::ult(n, len), n, len), text: Text::No, ..s };
                if let Err(e) = write(self, &mut st, s) {
                    return Some(Err(e));
                }
                Value::unit()
            }
            "insert" | "remove" | "taken_out" | "swap_remove" => {
                let i = self.cx.settled(self.cx.force(&c.arg(1)).word()?);
                let (one, old) = (usize_word(1), s.contents.clone());
                let insert = c.method() == "insert";
                let outside = if insert { smt::ult(len, i) } else { smt::ule(len, i) };
                let message = match insert {
                    true => "insertion index should be <= len",
                    false => "removal index should be < len",
                };
                self.panic_if(&mut st, outside, message);
                let item = match insert {
                    true => Value::unit(),
                    false => self.cx.element(&s, Index::of(i)),
                };
                let last = smt::sub(len, one);
                let after = |from: Var, n: Var, at: Var| Contents::Splice {
                    from,
                    len: n,
                    inner: Rc::new(Contents::From(at, old.clone())),
                    outer: old.clone(),
                };
                let (contents, len) = match c.method() {
                    "insert" => {
                        let mut moved = after(smt::add(i, one), smt::sub(len, i), i);
                        set_element(&mut moved, Index::of(i), c.arg(2));
                        (moved, smt::add(len, one))
                    }
                    "remove" | "taken_out" => (after(i, smt::sub(last, i), smt::add(i, one)), last),
                    _ => {
                        let mut kept = (*old).clone();
                        set_element(&mut kept, Index::of(i), self.cx.element(&s, Index::of(last)));
                        (kept, last)
                    }
                };
                let s = Seq { len, contents: Rc::new(contents), text: Text::No, ..s };
                if let Err(e) = write(self, &mut st, s) {
                    return Some(Err(e));
                }
                item
            }
            _ => {
                let Value::Seq(mut more) = self.follow(&st, &c.arg(1)) else {
                    return Some(Err(c.refuse("of a text that is not known")));
                };
                // The other two get the elements themselves.
                if matches!(c.method(), "push_str" | "extend_from_slice") {
                    more = self.cloned_all(&mut st, more)?;
                }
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
                    None => {
                        let (outer, inner) = (s.contents.clone(), more.contents);
                        s.contents =
                            Rc::new(Contents::Splice { from: len, len: extra, inner, outer });
                    }
                }
                s.len = smt::add(len, extra);
                s.text = Text::No;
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
        let always = smt::truth_of(when) == Some(true);
        // Past the end nothing reads the element, so it can be written either way.
        set_element(Rc::make_mut(&mut s.contents), end, v);
        let more = smt::add(len, usize_word(1));
        s.len = if always { more } else { smt::ite(when, more, len) };
        s.text = Text::No;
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
        let Value::Seq(s) = st.mem.read_target(self.cx, &at) else { return None };
        let len = self.cx.settled(s.len);
        if self.is_text_type(c) {
            return self.cut_text(st, c, (&at, &s, len));
        }
        match self.cx.force(&c.arg(1)) {
            Value::Word(i, Int::Usize) => {
                let i = self.cx.settled(i);
                let label = match constant(i) {
                    Some(k) => format!("index out of bounds: the index is {k}"),
                    None => "index out of bounds".into(),
                };
                self.panic_if(&mut st, smt::not(smt::ult(i, len)), label);
                Some(one(st, Value::Ref(at.step(Step::Elem(Index::of(i))))))
            }
            Value::Record(def, ends) if def.is_std() => {
                let (from, to) = self.ends(&def, &ends, len)?;
                self.cut(&mut st, def.name.ends_with("Inclusive"), (from, to), len);
                let window = Step::window(from, smt::sub(to, from));
                Some(one(st, Value::Ref(at.step(window))))
            }
            _ => None,
        }
    }

    /// Where a range of a sequence of `len` elements starts and where it stops. What
    /// follows the last `usize` is 0.
    pub(crate) fn ends(&self, range: &RecordDef, ends: &[Value], len: Var) -> Option<(Var, Var)> {
        let word = |k: usize| {
            let end = self.cx.force(ends.get(k)?).word()?;
            Some(self.cx.settled(end))
        };
        let after = |k: usize| Some(smt::add(word(k)?, usize_word(1)));
        Some(match range.name.as_str() {
            "std::ops::Range" => (word(0)?, word(1)?),
            "std::ops::RangeFrom" => (word(0)?, len),
            "std::ops::RangeTo" => (usize_word(0), word(0)?),
            "std::ops::RangeFull" => (usize_word(0), len),
            "std::ops::RangeInclusive" => (word(0)?, after(1)?),
            "std::ops::RangeToInclusive" => (usize_word(0), after(0)?),
            _ => return None,
        })
    }

    pub(crate) fn box_method(&mut self, st: State, c: &StdCall<'_>) -> Model {
        match c.method() {
            "new" => Some(one(st, Value::Boxed(Rc::new(c.arg(0))))),
            m => {
                let Shape::Box(held) = self.cx.layouts.shape(c.path.self_ty.as_ref()?) else {
                    return None;
                };
                if m == "new_uninit" {
                    return Some(one(st, Value::Boxed(Rc::new(self.cx.empty(&held)))));
                }
                self.box_and_raw(st, c, &held)
            }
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
