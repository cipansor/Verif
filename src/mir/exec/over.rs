//! What it takes to ask an iterator for items.
//!
//! It is the closures in it that take time, and what it goes over on the way to an item: those that
//! a `filter` or a `skip` leaves out, and those that are thrown away first where `take(n)` and `zip`
//! are asked from behind. `x.iter().map(f).zip(y).rev()` calls `f` for all of `x`, however short `y`
//! is, for the longer one is made as short as the other one from its end.
//!
//! What hangs on the items themselves is taken as it is when it takes longest.

use crate::mir::exec::cost::Glue;
use crate::mir::exec::machine::Machine;
use crate::mir::exec::state::State;
use crate::mir::exec::steps::{narrow, number, plus, times};
use crate::mir::exec::value::{Iter, Target, Value, Went};
use crate::smt::{self, Pred, Var};

/// How the next item is asked for.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Asked {
    Next,
    Back,
    /// So many are left out before.
    Nth(Var),
}

/// What it takes to get some of the items, or all of them. The numbers of items have 128 bits.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Over {
    /// How many it gives at most.
    pub(crate) gives: Var,
    /// How many are gone over at most, one after the other, those that it gives included.
    pub(crate) over: Var,
    /// What the closures take: so many steps for each of so many items.
    calls: Vec<(Var, u64)>,
}

impl Over {
    fn of(gives: Var) -> Over {
        Over { gives, over: gives, calls: Vec::new() }
    }

    /// Each of some items is given to a function that takes so long.
    pub(crate) fn calls(&mut self, items: Var, takes: u64) {
        match self.calls.iter_mut().find(|(n, _)| *n == items) {
            Some((_, all)) => *all = all.saturating_add(takes),
            None => self.calls.push((items, takes)),
        }
    }

    /// What each that is gone over takes in the closures, where that is so for all of them.
    fn each(&self) -> Option<u64> {
        match self.calls[..] {
            [] => Some(0),
            [(n, takes)] if n == self.over => Some(takes),
            _ => None,
        }
    }

    fn and(mut self, other: Over) -> Over {
        self.gives = smt::add(self.gives, other.gives);
        self.over = smt::add(self.over, other.over);
        self.calls.extend(other.calls);
        self
    }

    /// The steps in the closures.
    pub(super) fn steps_in_calls(&self) -> Var {
        let each = self.calls.iter().filter(|(_, takes)| *takes > 0);
        each.fold(number(0), |all, (n, takes)| plus(all, times(narrow(*n), *takes)))
    }

    /// How far it is to the end.
    pub(crate) fn went(self) -> Went {
        Went { items: self.gives, steps: smt::truncate(self.steps(), 128) }
    }

    /// All steps, where each item that is gone over is one.
    pub(crate) fn steps(mut self) -> Var {
        self.calls(self.over, 1);
        self.steps_in_calls()
    }
}

fn less(a: Var, b: Var) -> Var {
    smt::ite(smt::ult(a, b), a, b)
}

/// The least of what is there.
fn least(a: Option<Var>, b: Option<Var>) -> Option<Var> {
    match (a, b) {
        (Some(a), Some(b)) => Some(less(a, b)),
        (a, b) => a.or(b),
    }
}

fn wide(n: u128) -> Var {
    smt::word(n, 128)
}

/// More items than anybody asks for.
const ENDLESS: u128 = 1 << 65;

/// How many of some positions `step_by` stops at. The first one that it gives is the next one, and
/// from then on it leaves out all but the last of so many.
fn stops(n: Var, by: u64, first: Pred) -> Var {
    // In 64 bits, which is more than anybody counts to.
    let (n, by) = (narrow(n), number(by));
    let from_the_next = plus(smt::udiv(smt::sub(n, number(1)), by), number(1));
    let from_the_next = smt::ite(smt::eq_const(n, 0), number(0), from_the_next);
    smt::truncate(smt::ite(first, from_the_next, smt::udiv(n, by)), 128)
}

fn without(a: Var, b: Var) -> Var {
    smt::ite(smt::ult(b, a), smt::sub(a, b), smt::word(0, 128))
}

impl Machine<'_, '_> {
    /// How many items an iterator still gives when it is asked for all of them: the least, and the
    /// most, of which there are none where no end is known. They are the same where that does not
    /// hang on the items.
    pub(super) fn items_left(&self, st: &State, it: &Iter) -> (Var, Option<Var>) {
        let of = |v: &Value| match self.numbers_left(v) {
            Some(n) => (n, Some(n)),
            None if matches!(v, Value::Record(d, _) if d.name.ends_with("RangeFrom")) => {
                (wide(ENDLESS), None)
            }
            None => (wide(0), None),
        };
        let two = |a, b, f: fn(Var, Var) -> Var| {
            let ((a, most_a), (b, most_b)): ((Var, Option<Var>), (Var, Option<Var>)) =
                (self.items_left(st, a), self.items_left(st, b));
            (f(a, b), most_a, most_b)
        };
        match it {
            Iter::Elements { .. } => match self.positions_left(st, it) {
                Some(n) => (n, Some(n)),
                None => (wide(0), None),
            },
            Iter::Range(v) => of(v),
            // A character has one byte or more, and no more than four.
            Iter::Chars(_) => {
                let most = self.positions_left(st, it);
                (most.map_or(wide(0), |n| stops(n, 4, smt::truth(true))), most)
            }
            Iter::At(at) => match self.follow(st, &Value::Ref(at.clone())) {
                Value::Iter(it) => self.items_left(st, &it),
                v => of(&v),
            },
            Iter::Copied(i) | Iter::Enumerate(i, _) | Iter::Rev(i) | Iter::Map(i, _) => {
                self.items_left(st, i)
            }
            Iter::Skip(i, n) => {
                let n = smt::truncate(*n, 128);
                let (few, most) = self.items_left(st, i);
                (without(few, n), most.map(|most| without(most, n)))
            }
            Iter::Take(i, n) => {
                let n = smt::truncate(*n, 128);
                let (few, most) = self.items_left(st, i);
                (less(few, n), least(most, Some(n)))
            }
            Iter::StepBy(i, by, first) => {
                let (few, most) = self.items_left(st, i);
                (stops(few, *by, *first), most.map(|most| stops(most, *by, *first)))
            }
            Iter::Zip(a, b, _) => {
                let (few, a, b) = two(a, b, less);
                (few, least(a, b))
            }
            Iter::Chain(a, b) => {
                let (few, a, b) = two(a, b, smt::add);
                (few, a.zip(b).map(|(a, b)| smt::add(a, b)))
            }
            // What is there decides how many these leave out.
            Iter::Filter(..)
            | Iter::FilterMap(..)
            | Iter::SkipWhile(..)
            | Iter::TakeWhile(..)
            | Iter::Pieces(_)
            | Iter::Front(..)
            | Iter::Past(..)
            | Iter::Kept(..)
            | Iter::Queue(_)
            | Iter::Lost => (wide(0), self.positions_left(st, it)),
        }
    }

    /// What it takes to ask for `wanted` items, or for all there are and then once more. From the
    /// `back`, if so. `None` where that is not known.
    pub(super) fn asked(
        &self,
        st: &State,
        it: &Iter,
        back: bool,
        wanted: Option<Var>,
    ) -> Option<Over> {
        let left = |i: &Iter| self.items_left(st, i).1;
        let all_of = |i: &Iter| self.asked(st, i, back, None);
        Some(match it {
            Iter::Elements { .. } | Iter::Range(_) | Iter::Chars(_) => {
                Over::of(least(left(it), wanted)?)
            }
            Iter::Queue(q) if q.items.is_empty() => Over::of(smt::word(0, 128)),
            Iter::Queue(q) => {
                let gone = q.gone.as_ref()?;
                let left = gone.all.beyond(gone.front).beyond(gone.back);
                Over { gives: left.items, over: left.steps, calls: Vec::new() }
            }
            Iter::Pieces(_) | Iter::Front(..) | Iter::Past(..) => {
                let all = left(it)?;
                let mut o = Over::of(all);
                o.calls(all, self.closures_take(st, it)?);
                o
            }
            // The closure that left some out is not here any more.
            Iter::Kept(..) | Iter::Lost => return None,
            Iter::At(at) => match self.follow(st, &Value::Ref(at.clone())) {
                Value::Iter(it) => self.asked(st, &it, back, wanted)?,
                _ => Over::of(least(left(it), wanted)?),
            },
            Iter::Rev(i) => self.asked(st, i, !back, wanted)?,
            Iter::Enumerate(i, _) => self.asked(st, i, back, wanted)?,
            // Where the items are to be cloned that is known, or they are plain.
            Iter::Copied(i) => {
                let mut o = self.asked(st, i, back, wanted)?;
                o.calls(o.gives, self.copies_take(st, i).unwrap_or(0));
                o
            }
            Iter::Map(i, f) => {
                let mut o = self.asked(st, i, back, wanted)?;
                o.calls(o.gives, self.one_call(st, f)?);
                o
            }
            // It gives up at the first that is not one.
            Iter::TakeWhile(i, f, _) => {
                let mut o = self.asked(st, i, back, wanted)?;
                o.calls(o.gives, self.one_call(st, f)?);
                o
            }
            // It can take all of them to find one.
            Iter::Filter(i, f) | Iter::FilterMap(i, f) | Iter::SkipWhile(i, f, _) => {
                let mut o = all_of(i)?;
                o.calls(o.gives, self.one_call(st, f)?);
                o
            }
            Iter::Skip(i, n) => {
                let n = smt::truncate(*n, 128);
                let there = left(i).map(|all| without(all, n));
                let gives = least(there, wanted);
                if back {
                    return self.asked(st, i, true, Some(gives?));
                }
                let mut o = self.asked(st, i, false, wanted.map(|w| smt::add(w, n)))?;
                o.gives = gives.map_or(o.gives, |n| less(n, o.gives));
                if jumps(i, self) {
                    o.over = o.gives;
                }
                o
            }
            Iter::Take(i, n) => {
                let n = smt::truncate(*n, 128);
                let gives = least(wanted, Some(n))?;
                if !back {
                    return self.asked(st, i, false, Some(gives));
                }
                // Those behind the last one that it gives are asked for first.
                let beyond = without(left(i)?, n);
                let mut o = self.asked(st, i, true, Some(smt::add(beyond, gives)))?;
                o.gives = less(gives, o.gives);
                if jumps(i, self) {
                    o.over = o.gives;
                }
                o
            }
            Iter::StepBy(i, by, first) => {
                let asks = wanted.map(|n| {
                    // The first one is the next one.
                    let ahead = smt::ite(*first, wide(u128::from(*by) - 1), wide(0));
                    let n = less(n, wide(1 << 64));
                    without(smt::mul(n, wide((*by).into())), ahead)
                });
                // From behind there are those in front of the end that it does not stop at.
                let asks = asks.filter(|_| !back);
                let mut o = self.asked(st, i, back, asks)?;
                // At the end it can go over some, and give none of them.
                o.gives = match wanted.and_then(smt::const_of) {
                    Some(1) => {
                        let at_once = smt::and(*first, smt::ult(wide(0), o.gives));
                        let some = smt::or(at_once, smt::ule(wide((*by).into()), o.gives));
                        smt::ite(some, wide(1), wide(0))
                    }
                    _ => least(Some(stops(o.gives, *by, *first)), wanted)?,
                };
                if jumps(i, self) {
                    o.over = o.gives;
                }
                o
            }
            Iter::Zip(a, b, true) => {
                let mut o = self.asked(st, a, back, wanted)?;
                let n = o.gives;
                o = o.and(self.asked(st, b, back, wanted)?);
                (o.gives, o.over) = (n, n);
                o
            }
            // One of them can go over many before the other one is asked again.
            Iter::Zip(a, b, false) if looks_for(st, a, self) || looks_for(st, b, self) => {
                let (a, b) = (all_of(a)?, all_of(b)?);
                let gives = less(a.gives, b.gives);
                Over { gives, ..a.and(b) }
            }
            Iter::Zip(a, b, false) => {
                let both = least(left(a), left(b));
                let gives = least(both, wanted)?;
                let one = smt::word(1, 128);
                let (of_a, of_b) = match back {
                    // The first one is asked until it has none, and the second one for each that
                    // the first one has, which is once more where it is shorter.
                    false => {
                        let more = smt::add(gives, one);
                        (more, least(left(a), Some(more))?)
                    }
                    true => {
                        let few = less(self.items_left(st, a).0, self.items_left(st, b).0);
                        let more = |i| Some(smt::add(without(left(i)?, few), gives));
                        (more(a)?, more(b)?)
                    }
                };
                let of_a = least(Some(of_a), wanted.filter(|_| !back))?;
                let of_b = least(Some(of_b), wanted.filter(|_| !back))?;
                let mut over = Vec::new();
                let mut calls = Vec::new();
                for (i, n) in [(a, of_a), (b, of_b)] {
                    let o = self.asked(st, i, back, Some(n))?;
                    let given = if back { gives } else { o.gives };
                    if !jumps(i, self) && o.over != given {
                        over.push((o.over, given));
                    }
                    calls.extend(o.calls);
                }
                // A pair is one position, and besides there are those that an iterator inside
                // leaves out.
                let over = match over[..] {
                    [(over, _)] => over,
                    _ => over.iter().fold(gives, |sum, (n, m)| smt::add(sum, without(*n, *m))),
                };
                Over { gives, over, calls }
            }
            Iter::Chain(a, b) => {
                let (first, second) = if back { (b, a) } else { (a, b) };
                // The second one is asked for what the first one does not have, which can be all.
                let then = wanted.map(|n| without(n, self.items_left(st, first).0));
                let (a, b) =
                    (self.asked(st, first, back, wanted)?, self.asked(st, second, back, then)?);
                let leaves_none_out = a.over == a.gives && b.over == b.gives;
                let mut o = a.and(b);
                o.gives = least(Some(o.gives), wanted)?;
                if leaves_none_out {
                    o.over = o.gives;
                }
                o
            }
        })
    }

    /// What it took to get the next item, or the most that it can have taken, and which.
    pub(super) fn next_takes(
        &self,
        (before, now): (&State, &State),
        it: &Iter,
        how: Asked,
        (at, gave): (&Value, &Value),
    ) -> Option<(Var, bool)> {
        let back = how == Asked::Back;
        let one = smt::word(1, 128);
        if !looks_for(before, it, self) {
            let n = match how {
                Asked::Nth(n) => smt::add(smt::truncate(n, 128), one),
                _ => one,
            };
            let o = self.asked(before, it, back, Some(n))?;
            let is_next = n == one && o.over == o.gives && !self.steps_over(before, it);
            let is_next = is_next || jumps(it, self);
            return Some((if is_next { o.steps_in_calls() } else { o.steps() }, true));
        }
        let first = self.asked(before, it, back, None)?;
        let left = match self.follow(now, at) {
            Value::Iter(it) => self.asked(now, &it, back, None),
            v => self.as_iter(v).and_then(|it| self.asked(now, &it, back, None)),
        };
        let all = first.clone().steps();
        let (Some(left), Some((some, _))) = (left, self.cx.some_of(gave)) else {
            return Some((all, false));
        };
        let took = match (first.each(), left.each()) {
            (Some(each), Some(same)) if each == same => {
                times(narrow(smt::sub(first.over, left.over)), each + 1)
            }
            _ => {
                let left = left.steps();
                smt::ite(smt::ult(all, left), all, smt::sub(all, left))
            }
        };
        // Where there is none it was looked for to the end.
        Some((smt::ite(some, took, all), true))
    }

    /// Whether there is a `step_by` in it that goes over all of what is between two items.
    fn steps_over(&self, st: &State, it: &Iter) -> bool {
        match it {
            Iter::StepBy(i, ..) => !jumps(i, self) || self.steps_over(st, i),
            Iter::At(at) => match self.follow(st, &Value::Ref(at.clone())) {
                Value::Iter(it) => self.steps_over(st, &it),
                _ => false,
            },
            it => it.clone().asks_mut().into_iter().flatten().any(|i| self.steps_over(st, i)),
        }
    }

    /// What one position takes in the closures of an iterator.
    pub(super) fn closures_take(&self, st: &State, it: &Iter) -> Option<u64> {
        Some(match it {
            Iter::Elements { .. } | Iter::Range(_) | Iter::Chars(_) | Iter::Lost => 0,
            Iter::Queue(q) if q.items.is_empty() => 0,
            Iter::Queue(q) => q.gone.as_ref()?.one? - 1,
            Iter::Pieces(p) => self.pattern_takes(st, &p.sought)?.1 - 1,
            Iter::At(at) => match self.follow(st, &Value::Ref(at.clone())) {
                Value::Iter(it) => self.closures_take(st, &it)?,
                _ => 0,
            },
            Iter::Map(i, f)
            | Iter::Filter(i, f)
            | Iter::FilterMap(i, f)
            | Iter::TakeWhile(i, f, _)
            | Iter::SkipWhile(i, f, _) => self.closures_take(st, i)? + self.one_call(st, f)?,
            Iter::Copied(i) => self.closures_take(st, i)? + self.copies_take(st, i).unwrap_or(0),
            Iter::Enumerate(i, _)
            | Iter::Rev(i)
            | Iter::Skip(i, _)
            | Iter::Take(i, _)
            | Iter::StepBy(i, ..)
            | Iter::Front(i, _)
            | Iter::Past(i, _) => self.closures_take(st, i)?,
            // The closure that left some out is not here any more.
            Iter::Kept(..) => return None,
            Iter::Zip(a, b, _) | Iter::Chain(a, b) => {
                self.closures_take(st, a)? + self.closures_take(st, b)?
            }
        })
    }
}

/// Whether what an iterator goes over for the next item depends on what is there.
pub(super) fn looks_for(st: &State, it: &Iter, m: &Machine<'_, '_>) -> bool {
    match it {
        Iter::Filter(..) | Iter::FilterMap(..) | Iter::SkipWhile(..) => true,
        Iter::Kept(..) | Iter::Past(..) | Iter::Queue(_) | Iter::Lost => true,
        Iter::Pieces(_) => true,
        Iter::At(at) => match m.follow(st, &Value::Ref(Target::clone(at))) {
            Value::Iter(it) => looks_for(st, &it, m),
            _ => false,
        },
        Iter::Elements { .. } | Iter::Range(_) | Iter::Chars(_) => false,
        Iter::Copied(i) | Iter::Enumerate(i, _) | Iter::Rev(i) | Iter::Map(i, _) => {
            looks_for(st, i, m)
        }
        Iter::Skip(i, _) | Iter::Take(i, _) | Iter::TakeWhile(i, ..) | Iter::Front(i, _) => {
            looks_for(st, i, m)
        }
        Iter::StepBy(i, ..) => looks_for(st, i, m),
        Iter::Zip(a, b, _) | Iter::Chain(a, b) => looks_for(st, a, m) || looks_for(st, b, m),
    }
}

/// Whether an iterator gets behind any number of items at once. It has to drop those that it owns.
fn jumps(it: &Iter, m: &Machine<'_, '_>) -> bool {
    match it {
        Iter::Elements { .. } => m.owns(it) == Glue::Nothing,
        Iter::Range(_) => true,
        Iter::Copied(i) | Iter::Enumerate(i, _) | Iter::Rev(i) | Iter::Take(i, _) => jumps(i, m),
        Iter::Skip(i, _) | Iter::StepBy(i, ..) => jumps(i, m),
        _ => false,
    }
}
