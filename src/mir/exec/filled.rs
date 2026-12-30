//! How far a loop has written a row of `MaybeUninit`, guessed.
//!
//! Such a row is written from one end to the other nearly always, and read when all of it is
//! there. So the guess is that every element in front of a number that the loop changes was
//! written, or every one from there on. A row that was full at first may stay so.
//!
//! What a raw pointer puts behind the last element of a `Vec` is in no row, so that is guessed
//! by itself: everything from where the number was at first up to where it is.

use crate::mir::exec::infer::{Fact, Number, Of};
use crate::mir::exec::layout::Shape;
use crate::mir::exec::machine::Machine;
use crate::mir::exec::quantifier::Property;
use crate::mir::exec::state::State;
use crate::mir::exec::value::{Elements, Index, Iter, Loc, Slot, Step, Target, Value};
use crate::mir::parse::Int;
use crate::smt::{self, Pred, Var};
use std::rc::Rc;

/// How deep in a struct a row is looked for.
const MAX_DEPTH: usize = 3;
/// How many rows are looked at in one loop.
const MAX_ROWS: usize = 4;

/// Which elements of a row were written.
#[derive(Clone, Debug, PartialEq)]
pub(super) enum Part {
    All,
    Before(Number),
    From(Number),
}

impl Machine<'_, '_> {
    /// The rows that a loop changes and that something may never have been written in, with the
    /// numbers which may say how far they are.
    pub(super) fn guess_filled(
        &self,
        head: &State,
        changed: &[Loc],
        numbers: &[Number],
    ) -> Vec<Fact> {
        if !self.cx.layouts.has_uninit() {
            return Vec::new();
        }
        let mut rows = Vec::new();
        for at in changed.iter().filter(|l| l.slot != Slot::Steps) {
            self.rows_at(head, at, MAX_DEPTH, &mut rows);
        }
        if rows.is_empty() {
            return Vec::new();
        }
        let all = self.places(head, changed, numbers);
        let mut out = Vec::new();
        for row in rows.into_iter().take(MAX_ROWS) {
            out.push(Fact::Written(row.clone(), Part::All));
            for n in &all {
                out.push(Fact::Written(row.clone(), Part::Before(n.clone())));
                out.push(Fact::Written(row.clone(), Part::From(n.clone())));
            }
        }
        out
    }

    /// The numbers that can say where a loop is in a row: those that it changes, and how far the
    /// iterators are that it goes through.
    fn places(&self, st: &State, changed: &[Loc], numbers: &[Number]) -> Vec<Number> {
        let is_iter =
            |at: &&Loc| matches!(self.cx.force(&st.mem.read(self.cx, at)), Value::Iter(_));
        let changed = changed.iter().filter(|l| l.slot != Slot::Steps);
        let iters = changed.filter(is_iter).map(|at| Number { at: at.clone(), of: Of::Front });
        let iters = iters.filter(|n| self.number_in(st, n).is_some());
        let words = numbers.iter().filter(|n| n.int() == Some(Int::Usize));
        words.cloned().chain(iters).collect()
    }

    fn rows_at(&self, st: &State, at: &Loc, depth: usize, out: &mut Vec<Loc>) {
        match self.cx.force(&st.mem.read(self.cx, at)) {
            Value::Seq(s) if self.cx.need_not_be_full(&s) && !out.contains(at) => {
                out.push(at.clone());
            }
            Value::Record(def, _) if depth > 0 => {
                for (i, f) in (0..).zip(&def.fields) {
                    let shape = self.cx.layouts.shape(&self.cx.layouts.bare(&f.ty));
                    if matches!(shape, Shape::Array(..) | Shape::Record(_)) {
                        self.rows_at(st, &at.step(Step::Field(i)), depth - 1, out);
                    }
                }
            }
            _ => {}
        }
    }

    /// When a part of a row was written.
    pub(super) fn is_filled_to(&self, st: &State, at: &Loc, part: &Part) -> Option<Pred> {
        let Value::Seq(s) = self.cx.force(&st.mem.read(self.cx, at)) else { return None };
        let len = self.cx.settled(s.len);
        let place = |n: &Number| {
            let n = self.number_in(st, n)?;
            let beyond = smt::ule(smt::truncate(len, 128), n);
            Some(smt::ite(beyond, len, smt::truncate(n, 64)))
        };
        let (from, to) = match part {
            Part::All => (smt::word(0, 64), len),
            Part::Before(n) => (smt::word(0, 64), place(n)?),
            Part::From(n) => (place(n)?, len),
        };
        let elem = self.cx.layouts.wrapped(&s.elem).unwrap_or_else(|| s.elem.clone());
        let written: Property =
            Rc::new(move |cx, i| Ok(cx.whole_when(&cx.element(&s, Index::of(i)), &elem).yes));
        self.cx.all_in(from, to, written).ok()
    }

    /// How far the room behind a `Vec` may be filled, for each that the loop writes to.
    pub(super) fn guess_spare(
        &self,
        before: &State,
        changed: &[Loc],
        numbers: &[Number],
    ) -> Vec<Fact> {
        let mut out = Vec::new();
        let numbers = self.places(before, changed, numbers);
        for slot in changed.iter().filter(|l| l.path.is_empty()).map(|l| l.slot) {
            let Value::Seq(s) = before.mem.held(self.cx, &Loc::slot(slot)) else { continue };
            if before.mem.room(slot).is_none() {
                continue;
            }
            let start = smt::word(0, 64);
            for n in &numbers {
                let at = self.cx.force(&before.mem.read(self.cx, &n.at));
                let ends = if s.len == start { vec![start] } else { vec![start, s.len] };
                match at {
                    Value::Ptr(Target::At(to)) if to.slot != slot => {}
                    Value::Ptr(_) => out.push(Fact::Spare(slot, start, n.clone())),
                    Value::Word(..) | Value::Iter(_) => {
                        out.extend(ends.into_iter().map(|b| Fact::Spare(slot, b, n.clone())));
                    }
                    _ => {}
                }
            }
        }
        out
    }

    /// The part of the room of a `Vec` that such a guess is about: where it begins, where it
    /// ends, and when it is one.
    fn spare_part(
        &self,
        (first, now): (&State, &State),
        slot: Slot,
        base: Var,
        n: &Number,
    ) -> Option<(Var, Var, Pred)> {
        let room = now.mem.room(slot)?;
        let place = |st| Some(smt::add(smt::truncate(base, 128), self.number_in(st, n)?));
        let (from, to) = (place(first)?, place(now)?);
        let there = smt::and(smt::ule(from, to), smt::ule(to, smt::truncate(room, 128)));
        Some((smt::truncate(from, 64), smt::truncate(to, 64), there))
    }

    /// Whether that much was written.
    pub(super) fn is_spare_filled(
        &self,
        states: (&State, &State),
        (slot, base, n): (Slot, Var, &Number),
    ) -> bool {
        let Some((from, to, there)) = self.spare_part(states, slot, base, n) else { return false };
        let now = states.1;
        self.always(now.path, there) && (from == to || self.is_filled(now, slot, from, to))
    }

    /// Take it to have been, at the head of the loop.
    pub(super) fn fill_spare(&self, facts: &[Fact], first: &State, head: &mut State) {
        for fact in facts {
            let Fact::Spare(slot, base, n) = fact else { continue };
            let Some((from, to, there)) = self.spare_part((first, head), *slot, *base, n) else {
                continue;
            };
            head.assume(there);
            head.mem.note_spare(*slot, from, smt::sub(to, from));
        }
    }

    /// The element that an iterator comes to next, by how many there are in front of it.
    pub(super) fn place_of(&self, st: &State, it: &Iter, reversed: bool) -> Option<Var> {
        match it {
            Iter::Elements { of: Elements::Borrowed(Target::At(to)), len, front, back } => {
                let first = self.cx.span(&st.mem, to)?.from;
                Some(smt::add(first, if reversed { smt::sub(*len, *back) } else { *front }))
            }
            Iter::Elements {
                of: Elements::Parts { of: Target::At(to), all, step, .. },
                front,
                ..
            } if !reversed => {
                let gone = smt::mul(*front, smt::word((*step).into(), 64));
                // The last part can be a shorter one.
                let gone = smt::ite(smt::ult(*all, gone), *all, gone);
                Some(smt::add(self.cx.span(&st.mem, to)?.from, gone))
            }
            Iter::Range(Value::Record(def, vs)) if def.name == "std::ops::Range" => {
                match vs.get(usize::from(reversed)) {
                    Some(Value::Word(n, Int::Usize)) => Some(*n),
                    _ => None,
                }
            }
            // The last number is given without a step past it.
            Iter::Range(Value::Record(_, vs)) => match (vs.get(usize::from(reversed)), vs.get(2)) {
                (Some(Value::Word(n, Int::Usize)), Some(Value::Bool(gone))) => {
                    let by = smt::ite(*gone, smt::word(1, 64), smt::word(0, 64));
                    Some(if reversed { smt::sub(*n, by) } else { smt::add(*n, by) })
                }
                _ => None,
            },
            Iter::Rev(it) => self.place_of(st, it, !reversed),
            Iter::Enumerate(it, n) => self.place_of(st, it, reversed).or(Some(*n)),
            Iter::Filter(it, _) | Iter::FilterMap(it, _) => self.place_of(st, it, reversed),
            Iter::TakeWhile(it, ..) | Iter::SkipWhile(it, ..) => self.place_of(st, it, reversed),
            Iter::Copied(it) | Iter::Map(it, _) | Iter::Take(it, _) => {
                self.place_of(st, it, reversed)
            }
            Iter::Zip(a, b, _) => {
                self.place_of(st, a, reversed).or_else(|| self.place_of(st, b, reversed))
            }
            _ => None,
        }
    }
}
