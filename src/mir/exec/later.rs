//! An iterator some items later, for the head of a loop that goes over it.
//!
//! What a loop does with an iterator is to ask it for one item after the other. So where it is
//! at the head it is the one that the loop was reached with after some number of items, and all
//! that is in it went on together: both sides of a `zip`, what an `enumerate` counts and what it
//! counts it for, what a `take` has left. Only a loop that does something else with it, as one
//! that takes from both ends, leaves it anywhere.

use crate::mir::exec::arith::compare;
use crate::mir::exec::machine::Machine;
use crate::mir::exec::memory::Memory;
use crate::mir::exec::rvalue::convert;
use crate::mir::exec::state::State;
use crate::mir::exec::symbols::{Show, Symbols};
use crate::mir::exec::value::{Chars, Iter, Value, constant};
use crate::mir::parse::{BinOp, Int, USIZE_WIDTH};
use crate::smt::{self, Pred, Var};

/// `n - used`, or zero when more was used than there was.
pub(crate) fn less(n: Var, used: Var) -> Var {
    match (constant(n), constant(used)) {
        (Some(n), Some(used)) => number(n.saturating_sub(used)),
        (_, Some(0)) => n,
        _ => smt::ite(smt::ult(used, n), smt::sub(n, used), number(0)),
    }
}

fn number(k: u64) -> Var {
    smt::word(k.into(), USIZE_WIDTH)
}

/// What says of an iterator where it is, where the number of positions behind it does not.
#[derive(Clone, Copy)]
enum Like<'a> {
    /// Nothing does: it is anything that is not against what is known.
    Any,
    /// The iterator that this one may be.
    This(&'a Iter),
    /// It gives an item for each position, and it is the items that are counted.
    Items,
}

/// How a loop asks an iterator for its items, as far as one can tell by now.
#[derive(Clone, Copy, Debug, PartialEq, PartialOrd)]
pub(super) enum Asked {
    InFront,
    AtBothEnds,
    /// Or it puts another one there.
    Anyhow,
}

impl Asked {
    pub(super) fn or_else(self) -> Asked {
        match self {
            Asked::InFront => Asked::AtBothEnds,
            _ => Asked::Anyhow,
        }
    }
}

impl<'a> Like<'a> {
    /// The same for the only iterator inside.
    fn inside(self) -> Like<'a> {
        match self {
            Like::This(it) => only(it).map_or(Like::Any, Like::This),
            like => like,
        }
    }

    /// The same for one of those inside, which is counted by items where that says it all.
    fn of(self, inside: &Iter, get: impl Fn(&'a Iter) -> Option<&'a Iter>) -> Like<'a> {
        match self {
            _ if is_full(inside) => Like::Items,
            Like::This(it) => get(it).map_or(Like::Any, Like::This),
            like => like,
        }
    }
}

impl Symbols<'_> {
    /// The iterator after any number of items, by a variable that may have a name.
    pub(crate) fn some_later(&self, it: &Iter, label: &str, mem: &Memory) -> Option<Iter> {
        let k = match it {
            Iter::Enumerate(_, n) if constant(*n) == Some(0) => {
                self.var(USIZE_WIDTH, label, Show::Int(Int::Usize))
            }
            _ => self.hidden(USIZE_WIDTH),
        };
        let mut known = vec![smt::ule(k, self.farthest(it, mem)?)];
        let later = self.later(it, k, Like::Any, mem, &mut known)?;
        known.into_iter().for_each(|p| self.assume(p));
        Some(later)
    }

    /// The iterator after any number of items from both ends.
    pub(crate) fn some_inner(&self, it: &Iter, mem: &Memory) -> Option<Iter> {
        let (k, n) = (self.hidden(USIZE_WIDTH), self.hidden(USIZE_WIDTH));
        let it = &self.evened(it, mem)?;
        let all = self.positions(it, mem)?;
        let inner = self.inner(it, (k, n), mem)?;
        self.assume(smt::and(smt::ule(k, all), smt::ule(n, smt::sub(all, k))));
        Some(inner)
    }

    /// The iterator with both sides of each `zip` as long as the shorter one, where nobody can
    /// tell the difference.
    fn evened(&self, it: &Iter, mem: &Memory) -> Option<Iter> {
        let inner = |i: &Iter| self.evened(i, mem).map(Box::new);
        Some(match it {
            Iter::Copied(i) => Iter::Copied(inner(i)?),
            Iter::Map(i, f) => Iter::Map(inner(i)?, f.clone()),
            Iter::Enumerate(i, n) => Iter::Enumerate(inner(i)?, *n),
            Iter::Rev(i) => Iter::Rev(inner(i)?),
            Iter::Zip(a, b, false) if is_plain(a) && is_plain(b) => {
                let (a, b) = (inner(a)?, inner(b)?);
                let (n, m) = (self.positions(&a, mem)?, self.positions(&b, mem)?);
                let cut = |i: &Iter, more| {
                    self.without_last(i, more, Like::Items, mem, &mut Vec::new()).map(Box::new)
                };
                Iter::Zip(cut(&a, less(n, m))?, cut(&b, less(m, n))?, true)
            }
            it => it.clone(),
        })
    }

    /// The iterator without so many items at both ends, of which it has as many.
    fn inner(&self, it: &Iter, (k, n): (Var, Var), mem: &Memory) -> Option<Iter> {
        let mut known = Vec::new();
        let later = self.later(it, k, Like::Items, mem, &mut known).filter(|_| is_full(it))?;
        let inner = self.without_last(&later, n, Like::Items, mem, &mut known)?;
        known.is_empty().then_some(inner)
    }

    /// The iterator without so many of its first items, or without any where it has fewer.
    pub(crate) fn past_items(&self, it: &Iter, n: Var, mem: &Memory) -> Option<Iter> {
        let all = self.positions(it, mem).or_else(|| self.saturated(it))?;
        let is_exact = is_full(it).then(Vec::new);
        self.later(it, smt::ite(smt::ult(n, all), n, all), Like::Items, mem, &mut is_exact?)
    }

    /// The iterator after it went past some positions, of which it has as many.
    fn later(
        &self,
        it: &Iter,
        k: Var,
        like: Like<'_>,
        mem: &Memory,
        known: &mut Vec<Pred>,
    ) -> Option<Iter> {
        let mut inner =
            |i: &Iter, k, like: Like<'_>| self.later(i, k, like, mem, known).map(Box::new);
        let none = smt::eq_const(k, 0);
        Some(match it {
            Iter::Elements { of, len, front, back } => Iter::Elements {
                of: of.clone(),
                len: *len,
                front: smt::add(*front, k),
                back: *back,
            },
            Iter::Range(v) => Iter::Range(self.range_without(v, k, false, like, known)?),
            Iter::Chars(c) => {
                let front = smt::add(c.front, k);
                known.push(self.is_boundary(&c.of, front)?);
                Iter::Chars(Chars { front, ..c.clone() })
            }
            Iter::Rev(i) => {
                Iter::Rev(Box::new(self.without_last(i, k, like.inside(), mem, known)?))
            }
            Iter::Copied(i) => Iter::Copied(inner(i, k, like.inside())?),
            Iter::Map(i, f) => Iter::Map(inner(i, k, like.inside())?, f.clone()),
            Iter::Filter(i, f) => Iter::Filter(inner(i, k, like.inside())?, f.clone()),
            Iter::FilterMap(i, f) => Iter::FilterMap(inner(i, k, like.inside())?, f.clone()),
            Iter::TakeWhile(i, f, ended) if smt::truth_of(*ended) == Some(false) => {
                Iter::TakeWhile(inner(i, k, like.inside())?, f.clone(), *ended)
            }
            Iter::SkipWhile(i, f, begun) => {
                let i = inner(i, k, like.inside())?;
                let is = match like {
                    Like::This(Iter::SkipWhile(_, _, begun)) => *begun,
                    _ => self.hidden(1).eq_val(1),
                };
                // It skips them when it is asked for the first one.
                known.push(smt::or(is, smt::and(none, smt::not(*begun))));
                Iter::SkipWhile(i, f.clone(), is)
            }
            Iter::Enumerate(i, n) if is_full(i) => {
                let now = inner(i, k, like.inside())?;
                // The last of `a..=b` is given without a step past it.
                let more = match like {
                    Like::Items => None,
                    _ => given_last(i).zip(given_last(&now)),
                };
                let last = more.map(|(was, is)| smt::and(is, smt::not(was)));
                let last = last.map_or(number(0), |l| smt::ite(l, number(1), number(0)));
                Iter::Enumerate(now, smt::add(*n, smt::add(k, last)))
            }
            Iter::Enumerate(i, n) => {
                let i = inner(i, k, like.inside())?;
                let count = match like {
                    Like::This(Iter::Enumerate(_, n)) => *n,
                    _ => self.hidden(USIZE_WIDTH),
                };
                // Those that were dropped are not counted.
                known.push(smt::and(smt::ule(*n, count), smt::ule(smt::sub(count, *n), k)));
                Iter::Enumerate(i, count)
            }
            Iter::Zip(a, b, even) if is_full(it) => {
                Iter::Zip(inner(a, k, Like::Items)?, inner(b, k, Like::Items)?, *even)
            }
            Iter::Chain(a, b) => {
                let all = self.positions(a, mem)?;
                let of_a = smt::ite(smt::ult(k, all), k, all);
                let (first, second) =
                    (like.of(a, |i| pair(i, false)), like.of(b, |i| pair(i, true)));
                Iter::Chain(inner(a, of_a, first)?, inner(b, smt::sub(k, of_a), second)?)
            }
            // What it skips it skips when it is asked for the first one.
            Iter::Skip(i, n) if is_full(i) => {
                let by = smt::ite(none, number(0), smt::add(*n, k));
                Iter::Skip(inner(i, by, Like::Items)?, smt::ite(none, *n, number(0)))
            }
            Iter::Skip(i, n) => {
                let i = inner(i, k, like.inside())?;
                let left = match like {
                    Like::This(Iter::Skip(_, n)) => *n,
                    _ => self.hidden(USIZE_WIDTH),
                };
                let same = smt::and(none, smt::eq(left, *n));
                known.push(smt::or(smt::eq_const(left, 0), same));
                Iter::Skip(i, left)
            }
            Iter::Take(i, n) if is_full(i) => {
                Iter::Take(inner(i, k, Like::Items)?, smt::sub(*n, k))
            }
            Iter::Take(i, n) => {
                let i = inner(i, k, like.inside())?;
                let left = match like {
                    Like::This(Iter::Take(_, n)) => *n,
                    _ => self.hidden(USIZE_WIDTH),
                };
                known.push(smt::and(smt::ule(left, *n), smt::ule(smt::sub(*n, left), k)));
                Iter::Take(i, left)
            }
            Iter::StepBy(i, step, first) if is_full(i) => {
                let after = smt::mul(k, number(*step));
                let from_first = smt::sub(after, number(*step - 1));
                let by = smt::ite(smt::and(*first, smt::not(none)), from_first, after);
                Iter::StepBy(inner(i, by, Like::Items)?, *step, smt::and(*first, none))
            }
            _ => return None,
        })
    }

    /// The same without the last items.
    fn without_last(
        &self,
        it: &Iter,
        k: Var,
        like: Like<'_>,
        mem: &Memory,
        known: &mut Vec<Pred>,
    ) -> Option<Iter> {
        let mut inner =
            |i: &Iter, k| self.without_last(i, k, like.inside(), mem, known).map(Box::new);
        Some(match it {
            Iter::Elements { of, len, front, back } => Iter::Elements {
                of: of.clone(),
                len: *len,
                front: *front,
                back: smt::add(*back, k),
            },
            Iter::Range(v) => Iter::Range(self.range_without(v, k, true, like, known)?),
            Iter::Copied(i) => Iter::Copied(inner(i, k)?),
            Iter::Map(i, f) => Iter::Map(inner(i, k)?, f.clone()),
            Iter::Enumerate(i, n) if is_full(i) => Iter::Enumerate(inner(i, k)?, *n),
            Iter::Rev(i) => Iter::Rev(Box::new(self.later(i, k, like.inside(), mem, known)?)),
            Iter::Zip(a, b, true) => Iter::Zip(inner(a, k)?, inner(b, k)?, true),
            _ => return None,
        })
    }

    /// A range without its first or last numbers. `a..=b` gives the last one that it has
    /// without a step, so there it is said besides whether that is gone.
    fn range_without(
        &self,
        v: &Value,
        k: Var,
        last: bool,
        like: Like<'_>,
        known: &mut Vec<Pred>,
    ) -> Option<Value> {
        let Value::Record(def, parts) = v else { return None };
        let (start, end, int, left) = self.ends_of(v)?;
        let (mut by, mut parts) = (k, parts.clone());
        if let Some(left) = left {
            let is_gone = match like {
                // As many as there are, unless that is more than one can count to.
                Like::Items => {
                    let steps = self.steps_of(v)?;
                    let all = smt::eq(smt::sub(k, number(1)), steps);
                    let all = smt::and(all, smt::not(smt::eq_const(k, 0)));
                    by = smt::ite(all, steps, k);
                    smt::or(all, smt::not(left))
                }
                Like::This(Iter::Range(now)) => smt::not(self.ends_of(now)?.3?),
                _ => self.hidden(1).eq_val(1),
            };
            let some = compare(BinOp::Le, start, end, int.is_signed());
            let was = smt::and(smt::not(left), is_gone);
            let now = smt::implies(is_gone, smt::eq(k, self.steps_of(v)?));
            let is = smt::or(smt::and(smt::and(left, some), now), was);
            // One that is empty from the start is never through.
            let empty = smt::all(&[left, smt::not(some), smt::not(is_gone)]);
            if !matches!(like, Like::Items) {
                known.push(smt::or(is, empty));
            }
            parts[2] = Value::Bool(is_gone);
        }
        let by = convert(by, Int::Usize, int.with_sign(false));
        match last {
            true => parts[1] = Value::Word(smt::sub(end, by), int),
            false => parts[0] = Value::Word(smt::add(start, by), int),
        }
        Some(Value::Record(def.clone(), parts))
    }

    /// How many steps there are from one end of a range to the other.
    fn steps_of(&self, v: &Value) -> Option<Var> {
        let (start, end, int, left) = self.ends_of(v).filter(|e| e.2.width() <= 64)?;
        let some = compare(BinOp::Lt, start, end, int.is_signed());
        let some = smt::and(some, left.unwrap_or(smt::truth(true)));
        let n = convert(smt::sub(end, start), int.with_sign(false), Int::Usize);
        Some(smt::ite(some, n, number(0)))
    }

    /// How many positions an iterator can go past. The last of `a..=b` is none of them.
    fn farthest(&self, it: &Iter, mem: &Memory) -> Option<Var> {
        match it {
            Iter::Range(v) => self.steps_of(v),
            Iter::Copied(i) | Iter::Rev(i) | Iter::Map(i, _) | Iter::Enumerate(i, _) => {
                self.farthest(i, mem)
            }
            Iter::Filter(i, _) | Iter::FilterMap(i, _) => self.farthest(i, mem),
            Iter::TakeWhile(i, ..) | Iter::SkipWhile(i, ..) => self.farthest(i, mem),
            Iter::Skip(i, _) | Iter::Take(i, _) if !is_full(i) => self.farthest(i, mem),
            it => self.positions(it, mem),
        }
    }

    /// How many items there are in an `a..=b` that can have one more than there are numbers. As
    /// many as there are numbers stand for all that are more.
    pub(crate) fn saturated(&self, it: &Iter) -> Option<Var> {
        match it {
            Iter::Range(v) => {
                let (start, end, int, left) = self.ends_of(v)?;
                let steps = self.steps_of(v)?;
                let some = smt::and(left?, compare(BinOp::Le, start, end, int.is_signed()));
                let more = smt::not(smt::eq_const(steps, u64::MAX.into()));
                let all = smt::add(steps, smt::ite(more, number(1), number(0)));
                Some(smt::ite(some, all, number(0)))
            }
            Iter::Copied(i) | Iter::Rev(i) | Iter::Map(i, _) | Iter::Enumerate(i, _) => {
                self.saturated(i)
            }
            _ => None,
        }
    }

    /// How many positions an iterator went past since it was another one, as far as one can see
    /// from where they are, or how many items it gave.
    fn went(&self, start: &Iter, now: &Iter, (reversed, items): (bool, bool)) -> Option<Var> {
        let since = |a: &Iter, b: &Iter| self.went(a, b, (reversed, items));
        let part = |a: &Iter, b: &Iter| self.went(a, b, (reversed, items || is_full(a)));
        Some(match (start, now) {
            (Iter::Elements { front, back, .. }, Iter::Elements { front: f, back: b, .. }) => {
                match reversed {
                    true => smt::sub(*b, *back),
                    false => smt::sub(*f, *front),
                }
            }
            (Iter::Range(a), Iter::Range(b)) => {
                let ((from, to, int, was), (f, t, _, is)) = (self.ends_of(a)?, self.ends_of(b)?);
                let by = if reversed { smt::sub(to, t) } else { smt::sub(f, from) };
                let by = convert(by, int.with_sign(false), Int::Usize);
                match was.zip(is).filter(|_| items) {
                    Some((was, is)) => {
                        let last = smt::and(was, smt::not(is));
                        smt::add(by, smt::ite(last, number(1), number(0)))
                    }
                    None => by,
                }
            }
            (Iter::Chars(a), Iter::Chars(b)) if !reversed => smt::sub(b.front, a.front),
            (Iter::Rev(a), Iter::Rev(b)) => self.went(a, b, (!reversed, items))?,
            (Iter::Copied(a), Iter::Copied(b))
            | (Iter::Map(a, _), Iter::Map(b, _))
            | (Iter::Filter(a, _), Iter::Filter(b, _))
            | (Iter::FilterMap(a, _), Iter::FilterMap(b, _))
            | (Iter::TakeWhile(a, ..), Iter::TakeWhile(b, ..))
            | (Iter::SkipWhile(a, ..), Iter::SkipWhile(b, ..))
            | (Iter::Enumerate(a, _), Iter::Enumerate(b, _)) => since(a, b)?,
            (Iter::Zip(a, c, _), Iter::Zip(b, d, _)) => part(a, b).or_else(|| part(c, d))?,
            (Iter::Chain(a, b), Iter::Chain(c, d)) => smt::add(part(a, c)?, part(b, d)?),
            (Iter::Skip(a, n), Iter::Skip(b, m)) if is_full(a) => {
                let by = part(a, b)?;
                let still = smt::and(smt::eq(*n, *m), smt::eq_const(by, 0));
                smt::ite(still, number(0), smt::sub(by, *n))
            }
            (Iter::Take(a, n), Iter::Take(_, m)) if is_full(a) => smt::sub(*n, *m),
            (Iter::Skip(a, _), Iter::Skip(b, _)) | (Iter::Take(a, _), Iter::Take(b, _)) => {
                since(a, b)?
            }
            (Iter::StepBy(a, step, first), Iter::StepBy(b, _, still)) => {
                let by = part(a, b)?;
                let whole = smt::divmod(by, number(*step)).0;
                let more = smt::and(*first, smt::not(*still));
                smt::add(whole, smt::ite(more, number(1), number(0)))
            }
            _ => return None,
        })
    }

    /// The same iterator, where one that was asked for more items than it had is at its end and
    /// not behind it. It gives none either way.
    pub(super) fn at_most_ended(&self, it: &Iter) -> Iter {
        self.ended(it, false)
    }

    fn ended(&self, it: &Iter, reversed: bool) -> Iter {
        let inner = |i: &Iter| Box::new(self.ended(i, reversed));
        let behind =
            |now: &Iter, it: &Iter| self.went(now, it, (reversed, true)).unwrap_or(number(0));
        match it {
            Iter::Elements { of, len, front, back } => {
                let inside = smt::ule(smt::add(*front, *back), *len);
                let (mut front, mut back) = (*front, *back);
                match reversed {
                    true => back = smt::ite(inside, back, smt::sub(*len, front)),
                    false => front = smt::ite(inside, front, smt::sub(*len, back)),
                }
                Iter::Elements { of: of.clone(), len: *len, front, back }
            }
            Iter::Copied(i) => Iter::Copied(inner(i)),
            Iter::Enumerate(i, n) => {
                // Those that were not there are not counted.
                let now = inner(i);
                let n = if reversed { *n } else { smt::sub(*n, behind(&now, i)) };
                Iter::Enumerate(now, n)
            }
            Iter::Rev(i) => Iter::Rev(Box::new(self.ended(i, !reversed))),
            Iter::Map(i, f) => Iter::Map(inner(i), f.clone()),
            Iter::Zip(a, b, even) => Iter::Zip(inner(a), inner(b), *even),
            Iter::Take(i, n) => {
                let now = inner(i);
                let n = smt::add(*n, behind(&now, i));
                Iter::Take(now, n)
            }
            Iter::Skip(i, n) => Iter::Skip(inner(i), *n),
            it => it.clone(),
        }
    }

    /// When two iterators are the same one. `None` where they are of another kind.
    fn same_iter(&self, a: &Iter, b: &Iter) -> Option<Pred> {
        let same = |a: Pred, b: Pred| smt::or(smt::and(a, b), smt::not(smt::or(a, b)));
        let eq = |x: Var, y: Var| smt::eq(self.settled(x), self.settled(y));
        Some(match (a, b) {
            (
                Iter::Elements { of, len, front, back },
                Iter::Elements { of: other, len: n, front: f, back: b },
            ) if of == other => smt::all(&[eq(*len, *n), eq(*front, *f), eq(*back, *b)]),
            (Iter::Chars(a), Iter::Chars(b))
                if a.at == b.at && a.of == b.of && a.placed == b.placed =>
            {
                smt::and(eq(a.front, b.front), eq(a.back, b.back))
            }
            (Iter::Range(a), Iter::Range(b)) => {
                let ((from, to, int, was), (f, t, i, is)) = (self.ends_of(a)?, self.ends_of(b)?);
                let left = match (was, is) {
                    _ if int != i => return None,
                    (None, None) => smt::truth(true),
                    (Some(was), Some(is)) => same(was, is),
                    _ => return None,
                };
                smt::all(&[eq(from, f), eq(to, t), left])
            }
            (Iter::Copied(a), Iter::Copied(b)) | (Iter::Rev(a), Iter::Rev(b)) => {
                self.same_iter(a, b)?
            }
            (Iter::Map(a, f), Iter::Map(b, g))
            | (Iter::Filter(a, f), Iter::Filter(b, g))
            | (Iter::FilterMap(a, f), Iter::FilterMap(b, g))
                if f == g =>
            {
                self.same_iter(a, b)?
            }
            (Iter::TakeWhile(a, f, x), Iter::TakeWhile(b, g, y))
            | (Iter::SkipWhile(a, f, x), Iter::SkipWhile(b, g, y))
                if f == g =>
            {
                smt::and(self.same_iter(a, b)?, same(*x, *y))
            }
            (Iter::Enumerate(a, n), Iter::Enumerate(b, m))
            | (Iter::Skip(a, n), Iter::Skip(b, m))
            | (Iter::Take(a, n), Iter::Take(b, m)) => smt::and(self.same_iter(a, b)?, eq(*n, *m)),
            (Iter::Zip(a, b, _), Iter::Zip(c, d, _)) | (Iter::Chain(a, b), Iter::Chain(c, d)) => {
                smt::and(self.same_iter(a, c)?, self.same_iter(b, d)?)
            }
            (Iter::StepBy(a, n, x), Iter::StepBy(b, m, y)) if n == m => {
                smt::and(self.same_iter(a, b)?, same(*x, *y))
            }
            _ => return None,
        })
    }
}

/// The one iterator inside of another.
fn only(it: &Iter) -> Option<&Iter> {
    match it {
        Iter::Copied(i) | Iter::Map(i, _) | Iter::Filter(i, _) | Iter::FilterMap(i, _) => Some(i),
        Iter::Enumerate(i, _) | Iter::Rev(i) => Some(i),
        Iter::TakeWhile(i, ..) | Iter::SkipWhile(i, ..) => Some(i),
        Iter::Skip(i, _) | Iter::Take(i, _) => Some(i),
        _ => None,
    }
}

/// The first or the second one of a `chain`.
fn pair(it: &Iter, second: bool) -> Option<&Iter> {
    match it {
        Iter::Chain(a, b) => Some(if second { b } else { a }),
        _ => None,
    }
}

/// Whether it is over the elements of slices and runs nothing. A range at its end stays as it is,
/// and such a slice does not.
pub(crate) fn is_plain(it: &Iter) -> bool {
    match it {
        Iter::Elements { .. } => true,
        Iter::Copied(i) | Iter::Rev(i) | Iter::Enumerate(i, _) => is_plain(i),
        Iter::Zip(a, b, _) => is_plain(a) && is_plain(b),
        _ => false,
    }
}

/// Whether the last of an `a..=b` was given, where each item is made of one of its numbers.
fn given_last(it: &Iter) -> Option<Pred> {
    match it {
        Iter::Range(Value::Record(_, parts)) => match parts.get(2) {
            Some(Value::Bool(gone)) => Some(*gone),
            _ => None,
        },
        Iter::Copied(i) | Iter::Map(i, _) | Iter::Rev(i) | Iter::Enumerate(i, _) => given_last(i),
        _ => None,
    }
}

/// Whether an iterator gives an item for each of its positions.
pub(crate) fn is_full(it: &Iter) -> bool {
    match it {
        Iter::Elements { .. } | Iter::Range(_) | Iter::Kept(..) => true,
        Iter::Copied(i) | Iter::Enumerate(i, _) | Iter::Rev(i) | Iter::Map(i, _) => is_full(i),
        Iter::Skip(i, _) | Iter::Take(i, _) | Iter::StepBy(i, ..) => is_full(i),
        Iter::TakeWhile(i, ..) => is_full(i),
        // Until it has begun, it does not say how many it is going to skip.
        Iter::SkipWhile(i, _, begun) => smt::truth_of(*begun) == Some(true) && is_full(i),
        Iter::Front(i, _) | Iter::Past(i, _) => is_full(i),
        Iter::Zip(a, b, _) | Iter::Chain(a, b) => is_full(a) && is_full(b),
        // It is asked at each byte, and gives one for the first of each character.
        Iter::Chars(_) | Iter::Filter(..) | Iter::FilterMap(..) => false,
        Iter::Pieces(_) | Iter::At(_) | Iter::Queue(_) | Iter::Lost => false,
    }
}

impl Machine<'_, '_> {
    /// Whether an iterator is another one after some items, or where it is `asked` from both ends
    /// what is left between them.
    pub(super) fn is_later(&self, st: &State, start: &Iter, now: &Iter, asked: Asked) -> bool {
        let (cx, mem) = (self.cx, &st.mem);
        let same = || match asked {
            Asked::InFront => {
                let k = cx.went(start, now, (false, false))?;
                let mut all = vec![smt::ule(k, cx.farthest(start, mem)?)];
                let later = cx.later(start, k, Like::This(now), mem, &mut all)?;
                all.push(cx.same_iter(&later, now)?);
                Some(smt::all(&all))
            }
            Asked::AtBothEnds => {
                let (start, now) = (&cx.evened(start, mem)?, &cx.evened(now, mem)?);
                let k = cx.went(start, now, (false, true))?;
                let n = cx.went(start, now, (true, true))?;
                let all = cx.positions(start, mem)?;
                let there = smt::and(smt::ule(k, all), smt::ule(n, smt::sub(all, k)));
                Some(smt::and(there, cx.same_iter(&cx.inner(start, (k, n), mem)?, now)?))
            }
            Asked::Anyhow => Some(smt::truth(true)),
        };
        let p = same();
        p.is_some_and(|p| smt::truth_of(p).unwrap_or_else(|| self.always(st.path, p)))
    }
}
