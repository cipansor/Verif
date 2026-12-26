//! `split`, `lines`, `split_whitespace`, `matches` and the others that go through the parts of a
//! text.
//!
//! What such an iterator gives next depends on where the next match is, so the items are only
//! pulled one by one, or counted. Each pull is a search in what is left.

use crate::mir::exec::later::less;
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::models::StdCall;
use crate::mir::exec::models::iter::Pulled;
use crate::mir::exec::models::text::Hit;
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::state::State;
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::{Cutter, Iter, Pieces, Seq, Step, Target, Value};
use crate::mir::parse::Int;
use crate::smt::{self, Pred, Var};
use std::rc::Rc;

const WHITE: &str = "char::methods::<impl char>::is_whitespace";
const ASCII_WHITE: &str = "char::methods::<impl char>::is_ascii_whitespace";

impl Pieces {
    /// What is left of the text.
    fn rest(&self, cx: &Symbols<'_>) -> Option<Seq> {
        let len = smt::sub(self.end(cx), self.front);
        match cx.part(&Value::Seq(self.of.clone()), Step::cut(self.front, len)) {
            Value::Seq(s) => Some(s),
            _ => None,
        }
    }

    pub(crate) fn end(&self, cx: &Symbols<'_>) -> Var {
        smt::sub(cx.settled(self.of.len), self.back)
    }

    /// Whether there can be another one.
    fn goes_on(&self) -> Pred {
        let none = self.left.map_or(smt::truth(false), |n| smt::eq_const(n, 0));
        smt::and(smt::not(self.done), smt::not(none))
    }

    /// The text from one index of what is left to another one.
    fn part(&self, from: Var, to: Var) -> Value {
        Value::Ref(self.at.step(Step::cut(smt::add(self.front, from), smt::sub(to, from))))
    }

    /// A match, with where it is in all of the text if that is asked for.
    fn found(&self, from: Var, to: Var, placed: bool) -> Value {
        let part = self.part(from, to);
        match placed {
            true => Value::tuple(vec![Value::usize(smt::add(self.front, from)), part]),
            false => part,
        }
    }
}

impl Machine<'_, '_> {
    /// The iterator that a method of `str` gives, over the parts of it.
    pub(super) fn parts_of(
        &self,
        c: &StdCall<'_>,
        at: &Target,
        s: &Seq,
    ) -> Option<Result<Value, String>> {
        let newline = || Value::Word(smt::word(b'\n'.into(), 32), Int::Char);
        let (by, sought, back) = match c.method() {
            "split" => (Cutter::At { last: true }, c.arg(1), false),
            "rsplit" => (Cutter::At { last: true }, c.arg(1), true),
            "splitn" => (Cutter::At { last: true }, c.arg(2), false),
            "rsplitn" => (Cutter::At { last: true }, c.arg(2), true),
            "split_terminator" => (Cutter::At { last: false }, c.arg(1), false),
            "split_inclusive" => (Cutter::After, c.arg(1), false),
            "lines" => (Cutter::Line, newline(), false),
            "split_whitespace" => (Cutter::Word, Value::Fn(WHITE.into()), false),
            "split_ascii_whitespace" => (Cutter::Word, Value::Fn(ASCII_WHITE.into()), false),
            "matches" => (Cutter::Match { placed: false }, c.arg(1), false),
            "match_indices" => (Cutter::Match { placed: true }, c.arg(1), false),
            _ => return None,
        };
        let left = match c.method() {
            "splitn" | "rsplitn" => Some(self.word_of(&c.arg(1))?),
            _ => None,
        };
        let zero = usize_word(0);
        let it = Iter::Pieces(Pieces {
            at: at.clone(),
            of: s.clone(),
            by,
            sought,
            front: zero,
            back: zero,
            done: smt::truth(false),
            left,
        });
        let it = if back { Iter::Rev(Box::new(it)) } else { it };
        Some(Ok(Value::Iter(Box::new(it))))
    }

    /// The next part, or the last one.
    pub(super) fn next_piece(
        &mut self,
        st: &mut State,
        it: &mut Pieces,
        back: bool,
        name: &str,
    ) -> Result<Pulled, Stuck> {
        let going = it.goes_on();
        if smt::truth_of(going) == Some(false) {
            return Ok(Pulled::none());
        }
        // Where there is no more, nothing is searched.
        let mut inside = st.clone();
        inside.assume(going);
        let found = self.piece(&mut inside, it, back);
        let (some, item, (front, from_back), done) =
            found.map_err(|why| format!("`{name}` on parts of a text that goes {why}"))?;
        match smt::truth_of(going) {
            Some(true) => *st = inside,
            _ => st.assume(smt::implies(going, inside.path)),
        }
        let some = smt::and(going, some);
        // What is behind the last match was looked at by then, and is one where it is empty.
        if back && it.by == (Cutter::At { last: false }) {
            it.by = Cutter::At { last: true };
        }
        it.front = smt::ite(going, front, it.front);
        it.back = smt::ite(going, from_back, it.back);
        it.done = smt::or(it.done, smt::and(going, done));
        it.left = it.left.map(|n| less(n, usize_word(1)));
        Ok(Pulled::new(some, item))
    }

    /// Whether there is a part, which one, where what is left of the text begins and how far from
    /// its end it ends, and whether that was the last.
    fn piece(
        &mut self,
        st: &mut State,
        it: &Pieces,
        back: bool,
    ) -> Result<(Pred, Value, (Var, Var), Pred), String> {
        let unknown = "by a text that is not known";
        let s = it.rest(self.cx).ok_or(unknown)?;
        let (zero, len) = (usize_word(0), s.len);
        let some = smt::not(smt::eq_const(len, 0));
        let by = self.pattern(st, &it.sought)?;
        if by.is_empty() {
            return Err("by a text with nothing in it".into());
        }
        let within = |cx: &Symbols<'_>, from: Var, to: Var| match cx
            .part(&Value::Seq(s.clone()), Step::cut(from, smt::sub(to, from)))
        {
            Value::Seq(s) => Ok(s),
            _ => Err(unknown),
        };
        // What is left where it goes on behind a place of what is left, or ends in front of one.
        let (goes_on, ends) = (
            |to: Var| (smt::add(it.front, to), it.back),
            |at: Var| (it.front, smt::add(it.back, smt::sub(len, at))),
        );
        if it.by == Cutter::Word {
            let (from, to) = match back {
                false => {
                    let from = self.first_other(st, &s, &by)?;
                    let hit = self.sought(st, &within(self.cx, from, len)?, &by, false)?;
                    (from, smt::ite(hit.found, smt::add(from, hit.at), len))
                }
                true => {
                    let to = self.last_other(st, &s, &by, zero)?;
                    let hit = self.sought(st, &within(self.cx, zero, to)?, &by, true)?;
                    (smt::ite(hit.found, smt::add(hit.at, hit.width), zero), to)
                }
            };
            let there = smt::ult(from, to);
            let left = if back { ends(from) } else { goes_on(to) };
            return Ok((there, it.part(from, to), left, smt::not(there)));
        }
        // Where the line ends whose end is at one place and which begins at another.
        let line = |cx: &Symbols<'_>, from: Var, at: Var| {
            let before = smt::sub(at, usize_word(1));
            let is_return = smt::eq_const(cx.byte_in(&s, before).ok_or(unknown)?, b'\r'.into());
            Ok::<Var, String>(smt::ite(smt::and(smt::ult(from, at), is_return), before, at))
        };
        // The last one of so many is all that is left.
        let last = it.left.map_or(smt::truth(false), |n| smt::eq_const(n, 1));
        if !back {
            let Hit { found, at, width } = self.sought(st, &s, &by, false)?;
            let found = smt::and(found, smt::not(last));
            let next = smt::add(at, width);
            let to = |end: Var| smt::ite(found, end, len);
            let (there, item) = match it.by {
                Cutter::At { last: true } => (smt::truth(true), it.part(zero, to(at))),
                Cutter::At { last: false } => (some, it.part(zero, to(at))),
                Cutter::After => (some, it.part(zero, to(next))),
                Cutter::Line => (some, it.part(zero, to(line(self.cx, zero, at)?))),
                Cutter::Match { placed } => (found, it.found(at, next, placed)),
                Cutter::Word => unreachable!("done above"),
            };
            return Ok((there, item, goes_on(to(next)), smt::not(found)));
        }
        // One at the end is the end of the last part, and there is none behind it.
        let closed = match it.by {
            Cutter::At { last: true } | Cutter::Match { .. } => None,
            _ => Some(by.before(self.cx, &s, len)?),
        };
        let mut body = len;
        if let Some(found) = &closed {
            for (panics, message) in &found.panics {
                self.panic_if(st, smt::and(some, *panics), message.clone());
            }
            let is = smt::and(some, found.here);
            body = smt::ite(is, smt::sub(len, found.width), len);
        }
        let Hit { found, at, width } = self.sought(st, &within(self.cx, zero, body)?, &by, true)?;
        let found = smt::and(found, smt::not(last));
        let next = smt::add(at, width);
        let from = smt::ite(found, next, zero);
        let (there, item, left) = match it.by {
            Cutter::At { last } => {
                let there = if last { smt::truth(true) } else { some };
                (there, it.part(from, body), ends(smt::ite(found, at, zero)))
            }
            Cutter::After => (some, it.part(from, len), ends(from)),
            Cutter::Line => {
                let is_closed = smt::not(smt::eq(body, len));
                let to = smt::ite(is_closed, line(self.cx, from, body)?, len);
                (some, it.part(from, to), ends(from))
            }
            Cutter::Match { placed } => {
                (found, it.found(at, next, placed), ends(smt::ite(found, at, zero)))
            }
            Cutter::Word => unreachable!("done above"),
        };
        Ok((there, item, left, smt::not(found)))
    }

    /// The last part, or the first one when it does not go to the `back`, where that is the one
    /// that comes first from there.
    pub(super) fn last_piece(
        &mut self,
        st: &mut State,
        it: &Pieces,
        back: bool,
        name: &str,
    ) -> Result<Pulled, Stuck> {
        let unknown = "a text that is not known";
        let s = it.rest(self.cx).ok_or(unknown)?;
        let by = self.pattern(st, &it.sought)?;
        if by.is_empty() || by.overlaps(self.cx) || it.left.is_some() {
            return Err("parts whose last is not followed".into());
        }
        self.runs_through(st, s.len, &by.test(&s), false)?;
        self.next_piece(st, &mut it.clone(), back, name)
    }

    /// How many parts there are, where each match is one that a formula finds.
    pub(super) fn count_pieces(&mut self, st: &mut State, it: &Pieces) -> Result<Var, Stuck> {
        let unknown = "a text that is not known";
        let s = it.rest(self.cx).ok_or(unknown)?;
        let by = self.pattern(st, &it.sought)?;
        if by.is_empty() || by.overlaps(self.cx) || it.left.is_some() {
            return Err("parts whose number is not followed".into());
        }
        let test = by.test(&s);
        self.runs_through(st, s.len, &test, false)?;
        let counts = test.clone();
        let matches = self.cx.count(s.len, Rc::new(move |cx, i| Ok((counts)(cx, i)?.ends)))?;
        // Every character that it has takes one byte or more.
        st.assume(smt::ule(matches, s.len));
        let one = |is: Pred| smt::ite(is, usize_word(1), usize_word(0));
        let some = smt::not(smt::eq_const(s.len, 0));
        let ends = |m: &Self| -> Result<Pred, String> {
            let last = by.before(m.cx, &s, s.len)?.here;
            Ok(smt::and(some, smt::not(last)))
        };
        let n = match it.by {
            Cutter::Match { .. } => matches,
            Cutter::At { last: true } => smt::add(matches, usize_word(1)),
            Cutter::At { last: false } | Cutter::After | Cutter::Line => {
                smt::add(matches, one(ends(self)?))
            }
            Cutter::Word => {
                // One begins at each character that is not white and has none in front of it
                // that is not.
                let (other, of) = (by.other(&s)?, s.clone());
                let by = by.clone();
                let begins = move |cx: &Symbols<'_>, i: Var| {
                    let here = (other)(cx, i)?.ends;
                    let first = smt::eq_const(i, 0);
                    if smt::truth_of(first) == Some(true) {
                        return Ok(here);
                    }
                    let after = by.before(cx, &of, i)?.here;
                    Ok(smt::and(here, smt::or(first, after)))
                };
                self.cx.count(s.len, Rc::new(begins))?
            }
        };
        Ok(smt::ite(it.done, usize_word(0), n))
    }
}
