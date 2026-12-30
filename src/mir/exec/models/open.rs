//! Iterators over any number of items.
//!
//! Where the number of items is not known they cannot be pulled one by one. What an
//! iterator gives is worked out from the position of an item instead, which a closure that
//! only computes something allows, and what a consumer finds is said with quantifiers:
//! `any` is true when not every item fails the test, and `find` gives the item at some
//! position that passes it, when every one before fails. What a `filter` leaves at `k` is the
//! item that was kept and has `k` in front of it that were. Nothing is lost in that, so a
//! counterexample is one.
//!
//! A closure that writes something is not run this way, and the consumer is refused. So is
//! one that can panic, where it depends on another iterator which items it is run on.

use crate::mir::exec::arith::compare;
use crate::mir::exec::later::{is_full, less};
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::memory::Memory;
use crate::mir::exec::models::StdCall;
use crate::mir::exec::models::iter::Pulled;
use crate::mir::exec::models::numeric::enum_def;
use crate::mir::exec::quantifier::Range;
use crate::mir::exec::rvalue::convert;
use crate::mir::exec::state::State;
use crate::mir::exec::sums::Term;
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::{
    Chars, Contents, Each, Elements, Index, Iter, Picks, Rest, Seq, Step, Text, Value, constant,
};
use crate::mir::parse::{BinOp, Int, Ty};
use crate::smt::{self, Pred, Var, Verdict};
use std::rc::Rc;

/// Up to this many items are pulled one by one.
const FEW: u64 = 16;

/// What is at one position of an iterator.
struct Item {
    /// A filter may have dropped it.
    kept: Pred,
    value: Value,
    /// When working it out panics, and how.
    panics: Vec<(Pred, String)>,
}

impl Item {
    fn is(value: Value) -> Item {
        Item { kept: smt::truth(true), value, panics: Vec::new() }
    }
}

/// Whether the search of a consumer ends at a position.
pub(super) struct Tested {
    pub(super) ends: Pred,
    pub(super) panics: Vec<(Pred, String)>,
}

impl Tested {
    pub(super) fn is(ends: Pred) -> Tested {
        Tested { ends, panics: Vec::new() }
    }
}

/// A question about the item at a position. It is asked again about others later on, so it
/// owns what it needs.
pub(super) type Test = Rc<dyn Fn(&Symbols<'_>, Var) -> Result<Tested, String>>;

fn number(k: u64) -> Var {
    smt::word(k.into(), 64)
}

impl Symbols<'_> {
    /// How many positions an iterator has, a dropped item included. Where its end is still
    /// to be found, it has at most that many.
    pub(crate) fn positions(&self, it: &Iter, mem: &Memory) -> Option<Var> {
        Some(match it {
            Iter::Elements { len, front, back, .. } => less(*len, smt::add(*front, *back)),
            Iter::Range(v) => {
                let (start, end, int, last) = self.ends_of(v)?;
                if int.width() > 64 {
                    return None;
                }
                let some = compare(BinOp::Lt, start, end, int.is_signed());
                let n = convert(smt::sub(end, start), int.with_sign(false), Int::Usize);
                match last {
                    None => smt::ite(some, n, number(0)),
                    // With as many as there are numbers, the count would not fit.
                    Some(_) if int.width() == 64 => return None,
                    Some(left) => {
                        let some = smt::and(left, smt::or(some, smt::eq(start, end)));
                        smt::ite(some, smt::add(n, number(1)), number(0))
                    }
                }
            }
            Iter::Chars(c) => less(self.settled(c.of.len), smt::add(c.front, c.back)),
            Iter::Copied(i) | Iter::Rev(i) | Iter::Map(i, _) | Iter::Enumerate(i, _) => {
                self.positions(i, mem)?
            }
            Iter::Filter(i, _) | Iter::FilterMap(i, _) => self.positions(i, mem)?,
            Iter::TakeWhile(i, ..) | Iter::SkipWhile(i, ..) => self.positions(i, mem)?,
            // As many as there are is at least as many as are left.
            Iter::Skip(i, _) | Iter::Take(i, _) | Iter::StepBy(i, ..) if !is_full(i) => {
                self.positions(i, mem)?
            }
            Iter::Front(_, n) => *n,
            Iter::Kept(i, _) => self.kept_before(i, self.positions(i, mem)?, mem).ok()?,
            Iter::Skip(i, n) | Iter::Past(i, n) => less(self.positions(i, mem)?, *n),
            Iter::Take(i, n) => {
                let all = self.positions(i, mem).or_else(|| self.saturated(i))?;
                smt::ite(smt::ult(all, *n), all, *n)
            }
            Iter::StepBy(i, step, first) => {
                let all = self.positions(i, mem)?;
                let whole = smt::divmod(all, number(*step)).0;
                // The first of each group, and the last group may be short.
                match smt::truth_of(*first) {
                    Some(false) => whole,
                    _ => {
                        let part = smt::divmod(all, number(*step)).1;
                        let short = smt::and(*first, smt::not(smt::eq_const(part, 0)));
                        smt::add(whole, smt::ite(short, number(1), number(0)))
                    }
                }
            }
            Iter::Zip(a, _, true) => self.positions(a, mem)?,
            Iter::Zip(a, b, _) => {
                let (n, m) = match (self.positions(a, mem), self.positions(b, mem)) {
                    (Some(n), Some(m)) => (n, m),
                    // The other one ends in time.
                    (Some(n), None) => (n, self.saturated(b)?),
                    (None, Some(m)) => (self.saturated(a)?, m),
                    (None, None) => return None,
                };
                smt::ite(smt::ult(n, m), n, m)
            }
            Iter::Chain(a, b) if self.most(it) <= u128::from(u64::MAX) => {
                smt::add(self.positions(a, mem)?, self.positions(b, mem)?)
            }
            _ => return None,
        })
    }

    /// The lower bound of `size_hint`, or the largest number where it says that there are more.
    pub(super) fn at_least(&self, it: &Iter, mem: &Memory) -> Option<Var> {
        let all = number(u64::MAX);
        Some(match it {
            Iter::Filter(..) | Iter::FilterMap(..) => number(0),
            Iter::TakeWhile(..) | Iter::SkipWhile(..) => number(0),
            Iter::Pieces(_) => number(0),
            // Each has four bytes at most.
            Iter::Chars(_) => {
                let bytes = self.positions(it, mem)?;
                smt::lshr(smt::add(bytes, number(3)), 2)
            }
            Iter::Copied(i) | Iter::Rev(i) | Iter::Map(i, _) | Iter::Enumerate(i, _) => {
                self.at_least(i, mem)?
            }
            Iter::Chain(a, b) => {
                let (a, b) = (self.at_least(a, mem)?, self.at_least(b, mem)?);
                let sum = smt::add(a, b);
                smt::ite(smt::ult(sum, a), all, sum)
            }
            Iter::Range(v) => {
                let (start, end, int, last) = self.ends_of(v)?;
                match last {
                    Some(left) if int.width() == 64 => {
                        let n = smt::sub(end, start);
                        let some = compare(BinOp::Le, start, end, int.is_signed());
                        let more = smt::ite(smt::eq(n, all), all, smt::add(n, number(1)));
                        smt::ite(smt::and(left, some), more, number(0))
                    }
                    _ => self.positions(it, mem)?,
                }
            }
            _ if is_full(it) => self.positions(it, mem)?,
            _ => return None,
        })
    }

    /// The most positions an iterator can have.
    fn most(&self, it: &Iter) -> u128 {
        match it {
            Iter::Elements { len, .. } => match constant(*len) {
                Some(n) => n.into(),
                None => {
                    let unbounded = self.unbounded.borrow();
                    let any = smt::variables(&[len.0]).iter().any(|v| unbounded.contains(v));
                    if any { u64::MAX.into() } else { i64::MAX as u128 }
                }
            },
            Iter::Chars(c) => constant(c.of.len).map_or(i64::MAX as u128, u128::from),
            // With one more than there are bytes.
            Iter::Pieces(_) => 1 << 63,
            Iter::At(_) | Iter::Queue(_) | Iter::Lost => u64::MAX.into(),
            Iter::Range(Value::Record(_, parts)) => match parts.first() {
                Some(Value::Word(_, int)) => 1 << int.width(),
                _ => u128::MAX >> 8,
            },
            Iter::Range(_) => u128::MAX >> 8,
            Iter::Copied(i) | Iter::Enumerate(i, _) | Iter::Rev(i) => self.most(i),
            Iter::Map(i, _) | Iter::Filter(i, _) | Iter::FilterMap(i, _) => self.most(i),
            Iter::TakeWhile(i, ..) | Iter::SkipWhile(i, ..) => self.most(i),
            Iter::Front(i, _) | Iter::Past(i, _) | Iter::Kept(i, _) => self.most(i),
            Iter::Skip(i, _) | Iter::Take(i, _) | Iter::StepBy(i, ..) => self.most(i),
            Iter::Zip(a, b, _) => self.most(a).min(self.most(b)),
            Iter::Chain(a, b) => self.most(a) + self.most(b),
        }
    }

    /// The ends of a range of numbers, and for `a..=b` whether its last is still to come.
    pub(crate) fn ends_of(&self, v: &Value) -> Option<(Var, Var, Int, Option<Pred>)> {
        let Value::Record(def, parts) = v else { return None };
        let (Value::Word(start, int), Value::Word(end, _)) =
            (self.force(parts.first()?), self.force(parts.get(1)?))
        else {
            return None;
        };
        let last = match def.name == "std::ops::RangeInclusive" {
            true => match self.force(parts.get(2)?) {
                Value::Bool(done) => Some(smt::not(done)),
                _ => return None,
            },
            false => None,
        };
        Some((self.settled(start), self.settled(end), int, last))
    }

    /// The item at a position, which has to be one that there is.
    fn item(&self, it: &Iter, at: Var, mem: &Memory) -> Result<Item, String> {
        let other = || "an iterator that is not known".to_string();
        Ok(match it {
            Iter::Elements { of, len: _, front, back: _ } => {
                Item::is(self.element_at(of, smt::add(*front, at)))
            }
            Iter::Range(v) => {
                let (start, _, int, _) = self.ends_of(v).ok_or_else(other)?;
                let at = convert(at, Int::Usize, int.with_sign(false));
                Item::is(Value::Word(smt::add(start, at), int))
            }
            Iter::Chars(c) => {
                let at = smt::add(c.front, at);
                let got = self.begins(&c.of, at).zip(self.char_at(&c.of, at));
                let (kept, got) = got.ok_or("a text that is not known")?;
                Item { kept, ..Item::is(c.item(got)) }
            }
            Iter::Copied(i) => {
                let item = self.item(i, at, mem)?;
                let value = match self.force(&item.value) {
                    Value::Ref(at) => mem.read_target(self, &at),
                    _ => return Err(other()),
                };
                Item { value, ..item }
            }
            Iter::Enumerate(i, n) => {
                let item = self.item(i, at, mem)?;
                let index = smt::add(*n, self.kept_before(i, at, mem)?);
                Item { value: Value::tuple(vec![Value::usize(index), item.value]), ..item }
            }
            Iter::Rev(i) => {
                let n = self.positions(i, mem).ok_or_else(other)?;
                self.item(i, smt::sub(smt::sub(n, number(1)), at), mem)?
            }
            Iter::Kept(i, picks) => {
                let at = self.picked(i, picks, Index::of(at), mem)?;
                Item { kept: smt::truth(true), ..self.item(i, at, mem)? }
            }
            Iter::Skip(i, n) | Iter::Past(i, n) => self.item(i, smt::add(*n, at), mem)?,
            Iter::Take(i, _) | Iter::Front(i, _) => self.item(i, at, mem)?,
            Iter::StepBy(i, step, first) => {
                let from = smt::mul(at, number(*step));
                let from = smt::ite(*first, from, smt::add(from, number(*step - 1)));
                self.item(i, from, mem)?
            }
            Iter::Zip(a, b, _) => {
                let (a, b) = (self.item(a, at, mem)?, self.item(b, at, mem)?);
                let value = Value::tuple(vec![a.value, b.value]);
                Item { value, panics: [a.panics, b.panics].concat(), ..a }
            }
            Iter::Chain(a, b) => {
                let n = self.positions(a, mem).ok_or_else(other)?;
                let first = smt::ult(at, n);
                let (a, b) = (self.item(a, at, mem)?, self.item(b, smt::sub(at, n), mem)?);
                let only = |when: Pred, of: Vec<(Pred, String)>| {
                    of.into_iter().map(move |(p, why)| (smt::and(when, p), why))
                };
                Item {
                    kept: smt::and(smt::implies(first, a.kept), smt::or(first, b.kept)),
                    value: self.select(first, &a.value, &b.value),
                    panics: only(first, a.panics).chain(only(smt::not(first), b.panics)).collect(),
                }
            }
            Iter::Map(i, f) => {
                let mut item = self.item(i, at, mem)?;
                let made = self.apply(f, vec![item.value], mem)?;
                item.panics.extend(when(item.kept, made.panics));
                Item { value: made.value, ..item }
            }
            Iter::Filter(i, f) => {
                let mut item = self.item(i, at, mem)?;
                let asked = self.apply(f, vec![item.value.clone()], mem)?;
                let Value::Bool(yes) = asked.value else { return Err(other()) };
                item.panics.extend(when(item.kept, asked.panics));
                Item { kept: smt::and(item.kept, yes), ..item }
            }
            Iter::FilterMap(i, f) => {
                let mut item = self.item(i, at, mem)?;
                let made = self.apply(f, vec![item.value], mem)?;
                item.panics.extend(when(item.kept, made.panics));
                let (some, value) = self.some_of(&made.value).ok_or_else(other)?;
                Item { kept: smt::and(item.kept, some), value, panics: item.panics }
            }
            Iter::TakeWhile(..) | Iter::SkipWhile(..) => return Err(other()),
            Iter::Pieces(_) | Iter::At(_) | Iter::Queue(_) | Iter::Lost => return Err(other()),
        })
    }

    /// An iterator without its first positions, of which there are at least as many. `None`
    /// where that is not said like this.
    fn behind(&self, it: &Iter, n: Var, mem: &Memory) -> Option<Iter> {
        let inner = |i: &Iter| self.behind(i, n, mem).map(Box::new);
        Some(match it {
            Iter::Elements { of, len, front, back } => Iter::Elements {
                of: of.clone(),
                len: *len,
                front: smt::add(*front, n),
                back: *back,
            },
            Iter::Range(Value::Record(def, parts)) if def.name == "std::ops::Range" => {
                let (start, _, int, _) =
                    self.ends_of(&Value::Record(def.clone(), parts.clone()))?;
                let by = convert(n, Int::Usize, int.with_sign(false));
                let mut parts = parts.clone();
                parts[0] = Value::Word(smt::add(start, by), int);
                Iter::Range(Value::Record(def.clone(), parts))
            }
            Iter::Chars(c) => {
                let front = self.boundary_from(&c.of, smt::add(c.front, n), c.end(self))?;
                Iter::Chars(Chars { front, ..c.clone() })
            }
            Iter::Copied(i) => Iter::Copied(inner(i)?),
            Iter::Enumerate(i, k) => {
                Iter::Enumerate(inner(i)?, smt::add(*k, self.kept_before(i, n, mem).ok()?))
            }
            Iter::Map(i, f) => Iter::Map(inner(i)?, f.clone()),
            Iter::Filter(i, f) => Iter::Filter(inner(i)?, f.clone()),
            Iter::FilterMap(i, f) => Iter::FilterMap(inner(i)?, f.clone()),
            it if is_full(it) => self.past_items(it, n, mem)?,
            _ => return None,
        })
    }

    pub(crate) fn element_at(&self, of: &Elements, at: Var) -> Value {
        match of {
            Elements::Borrowed(t) => Value::Ref(t.step(Step::Elem(Index::of(at)))),
            Elements::Parts { of, all, size, step } => {
                let from = smt::mul(at, number(*step));
                let left = smt::sub(*all, from);
                let len = smt::ite(smt::ult(left, number(*size)), left, number(*size));
                Value::Ref(of.step(Step::window(from, len)))
            }
            Elements::Owned(s) | Elements::Drained(s, _) => match constant(at).zip(constant(s.len))
            {
                Some((k, n)) if k >= n => Value::Unknown,
                _ => self.element(s, Index::of(at)),
            },
        }
    }

    /// The element at an index of a sequence that was collected.
    pub(crate) fn collected(&self, each: &Each, at: Index) -> Value {
        let item = self.item(&each.items, at.word(), &each.mem);
        item.map_or(Value::Unknown, |i| i.value)
    }

    /// The position of the item that a filter left at an index: it was kept, and there are
    /// as many kept in front of it.
    fn picked(&self, it: &Iter, picks: &Picks, at: Index, mem: &Memory) -> Result<Var, String> {
        let known = picks.borrow().iter().find(|(i, _)| *i == at).map(|(_, v)| *v);
        let v = known.unwrap_or_else(|| self.hidden(64));
        if known.is_none() {
            picks.borrow_mut().push((at, v));
        }
        let n = self.positions(it, mem).ok_or("how many items there are is not known")?;
        let here = self.item(it, v, mem)?.kept;
        let before = smt::eq(self.kept_before(it, v, mem)?, at.word());
        let there = smt::ult(at.word(), self.kept_before(it, n, mem)?);
        // Past the end it is any position, so that it does not stand open.
        let found = smt::or(smt::not(there), smt::all(&[smt::ult(v, n), here, before]));
        self.assume(smt::and(found, smt::or(there, v.eq_val(0))));
        Ok(v)
    }

    /// How many items there are in front of a position.
    fn kept_before(&self, items: &Iter, at: Var, mem: &Memory) -> Result<Var, String> {
        if is_full(items) {
            return Ok(at);
        }
        let (items, mem) = (items.clone(), mem.clone());
        self.count(at, Rc::new(move |cx, i| Ok(cx.item(&items, i, &mem)?.kept)))
    }
}

pub(super) fn when(it: Pred, panics: Vec<(Pred, String)>) -> impl Iterator<Item = (Pred, String)> {
    panics.into_iter().map(move |(p, why)| (smt::and(it, p), why))
}

/// The positions before one.
pub(super) fn within(n: Var) -> Range {
    Range { from: number(0), to: n, closed: false, signed: false }
}

/// The items that an iterator gives, by how many come before each.
fn without_dropped(it: Iter) -> Iter {
    match is_full(&it) {
        true => it,
        false => Iter::Kept(Box::new(it), Rc::default()),
    }
}

/// How an iterator is asked for its items: for the `whole` of them, or for some, and from the
/// `back`, where a longer one is made as short as the other first by asking it.
#[derive(Clone, Copy)]
struct Asked {
    whole: bool,
    back: bool,
}

/// What a consumer goes through: the items at `0..n`, and the memory that they are in.
struct Open {
    items: Iter,
    n: Var,
    mem: Memory,
}

impl Open {
    /// Whether there is an item at a position.
    fn kept(&self) -> Test {
        let (items, mem) = (self.items.clone(), self.mem.clone());
        Rc::new(move |cx, at| {
            let i = cx.item(&items, at, &mem)?;
            Ok(Tested { ends: i.kept, panics: i.panics })
        })
    }

    /// Whether there is an item for which a closure says this.
    fn tested(&self, f: &Value, says: bool) -> Test {
        let (items, mem, f) = (self.items.clone(), self.mem.clone(), f.clone());
        Rc::new(move |cx, at| {
            let mut i = cx.item(&items, at, &mem)?;
            let asked = cx.apply(&f, vec![i.value], &mem)?;
            let Value::Bool(yes) = asked.value else {
                return Err("a test that is not known".into());
            };
            i.panics.extend(when(i.kept, asked.panics));
            let yes = if says { yes } else { smt::not(yes) };
            Ok(Tested { ends: smt::and(i.kept, yes), panics: i.panics })
        })
    }

    /// What the items are compared by.
    fn key(&self, by: Option<Value>) -> Key {
        let (items, mem) = (self.items.clone(), self.mem.clone());
        Rc::new(move |cx, at| {
            let mut i = cx.item(&items, at, &mem)?;
            if let Some(f) = &by {
                let made = cx.apply(f, vec![i.value], &mem)?;
                i.panics.extend(when(i.kept, made.panics));
                i.value = made.value;
            }
            Ok(i)
        })
    }
}

/// How many items an iterator gives at most, where a `take` of a constant says so.
fn gives_at_most(it: &Iter) -> Option<u64> {
    match it {
        Iter::Take(i, n) => constant(*n).into_iter().chain(gives_at_most(i)).min(),
        Iter::Copied(i) | Iter::Enumerate(i, _) | Iter::Rev(i) | Iter::Skip(i, _) => {
            gives_at_most(i)
        }
        Iter::Map(i, _) | Iter::Filter(i, _) | Iter::FilterMap(i, _) => gives_at_most(i),
        Iter::Zip(a, b, _) => gives_at_most(a).into_iter().chain(gives_at_most(b)).min(),
        _ => None,
    }
}

/// The value of an item that it is compared by.
type Key = Rc<dyn Fn(&Symbols<'_>, Var) -> Result<Item, String>>;

impl Machine<'_, '_> {
    /// Answer a consumer of any number of items, or `None` where they can be pulled one by
    /// one, or where this cannot say what comes out. With it comes what is left of the
    /// iterator. `any` is for a few items as well.
    pub(crate) fn consume(
        &mut self,
        st: &mut State,
        c: &StdCall<'_>,
        it: &Iter,
        any: bool,
    ) -> Result<Option<(Value, Iter)>, Stuck> {
        let m = c.method();
        let stops = matches!(m, "all" | "any" | "find" | "position");
        let whole =
            matches!(m, "last" | "max" | "min" | "max_by_key" | "min_by_key" | "count" | "sum");
        if !stops && !whole {
            return Ok(None);
        }
        let pieces = match it {
            Iter::Pieces(p) => Some((p, false)),
            Iter::Rev(i) => match &**i {
                Iter::Pieces(p) => Some((p, true)),
                _ => None,
            },
            _ => None,
        };
        if let ("count" | "last", Some((p, back))) = (m, pieces) {
            let mut after = st.clone();
            let found = self.attempt(|m| match (c.method(), back) {
                ("count", _) => Ok(Value::usize(m.count_pieces(&mut after, p)?)),
                _ => {
                    let p = m.last_piece(&mut after, p, !back, c.name())?;
                    let def = enum_def(m, &c.call.ret).ok_or("not an `Option`")?;
                    Ok(Value::some(&def, p.some, p.item))
                }
            });
            let Ok(v) = found else { return Ok(None) };
            *st = after;
            return Ok(Some((v, Iter::nothing())));
        }
        // What this could not finish leaves nothing behind.
        let (mut after, asked) = (st.clone(), it);
        let Ok(it) = self.taken(&mut after, it, whole) else { return Ok(None) };
        if self.are_few(st, &it, any) {
            return Ok(None);
        }
        let found = self.attempt(|m| {
            let o = m.open(&mut after, &it, c.name(), whole)?;
            if whole {
                m.leave_the_rest(st, &mut after, asked, &o)?;
            }
            m.found(&mut after, c, &o)
        });
        let Ok(Some((value, until))) = found else { return Ok(None) };
        let left = match until {
            None => Some(self.emptied(&it)),
            Some(n) => self.cx.behind(&it, n, &after.mem),
        };
        *st = after;
        Ok(Some((value, left.unwrap_or(Iter::Lost))))
    }

    /// The next of the items that a filter leaves of any number of them. `None` where that is
    /// not known.
    pub(super) fn next_kept(
        &mut self,
        st: &mut State,
        it: &mut Iter,
        name: &str,
    ) -> Option<Pulled> {
        let (mut after, asked) = (st.clone(), &*it);
        let found = self.attempt(|m| {
            let o = m.open(&mut after, asked, name, false)?;
            let kept = o.kept();
            m.runs_through(&mut after, o.n, &kept, true)?;
            let some = smt::not(m.none(within(o.n), &kept)?);
            let at = m.cx.hidden(64);
            let before = m.none(within(at), &kept)?;
            let here = smt::and(smt::ult(at, o.n), (kept)(m.cx, at)?.ends);
            after.assume(smt::implies(some, smt::and(here, before)));
            let past = smt::ite(some, smt::add(at, number(1)), o.n);
            let left = match (asked, &o.items) {
                (Iter::SkipWhile(_, f, _), Iter::Past(i, skipped)) => {
                    let left = m.cx.behind(i, smt::add(*skipped, past), &after.mem);
                    left.map(|i| Iter::SkipWhile(Box::new(i), f.clone(), smt::truth(true)))
                }
                (_, items) => m.cx.behind(items, past, &after.mem),
            };
            let left = left.ok_or("what is left of the iterator is not known")?;
            Ok((Pulled::new(some, m.cx.item(&o.items, at, &o.mem)?.value), left))
        });
        let (p, left) = found.ok()?;
        (*st, *it) = (after, left);
        Some(p)
    }

    /// A `Vec` of any number of items, or `None` as for a consumer.
    pub(crate) fn collect_open(
        &mut self,
        st: &mut State,
        it: &Iter,
        elem: &Ty,
        name: &str,
        any: bool,
    ) -> Result<Option<Value>, Stuck> {
        let (mut after, asked) = (st.clone(), it);
        let Ok(it) = self.taken(&mut after, it, true) else { return Ok(None) };
        if self.are_few(st, &it, any) {
            return Ok(None);
        }
        let opened = self.attempt(|m| {
            let o = m.open(&mut after, &it, name, true)?;
            m.leave_the_rest(st, &mut after, asked, &o)?;
            m.runs_through(&mut after, o.n, &o.kept(), false)?;
            let len = m.cx.kept_before(&o.items, o.n, &o.mem)?;
            Ok((o, len))
        });
        let Ok((o, len)) = opened else { return Ok(None) };
        let rest = Rest::Each(Rc::new(Each { items: without_dropped(o.items), mem: o.mem }));
        let contents = Rc::new(Contents::Base { rest, writes: Vec::new() });
        *st = after;
        let s =
            Seq { elem: elem.clone(), len, growable: true, room: None, text: Text::No, contents };
        Ok(Some(self.cx.vec(s)))
    }

    /// Run the closures of an iterator that is used up, for each of any number of items.
    pub(super) fn goes_over(&mut self, st: &mut State, it: &Iter, name: &str) -> Result<(), Stuck> {
        if it.is_borrowed() {
            return Err(format!("`{name}` on a borrowed iterator over any number of items"));
        }
        let o = self.open(st, it, name, true)?;
        self.runs_through(st, o.n, &o.kept(), false)
    }

    /// What a `take_while` on a `&mut I` leaves there, once it is known where it ended: what
    /// comes after the item that failed. Of anything else nothing is known by now.
    fn leave_the_rest(
        &self,
        before: &State,
        st: &mut State,
        asked: &Iter,
        o: &Open,
    ) -> Result<(), Stuck> {
        fn under<'i>(it: &'i Iter, ends: &impl Fn(&Iter) -> bool) -> Option<&'i Iter> {
            match it {
                it if ends(it) => Some(it),
                Iter::Copied(i) | Iter::Enumerate(i, _) | Iter::Map(i, _) => under(i, ends),
                Iter::Filter(i, _) | Iter::FilterMap(i, _) => under(i, ends),
                _ => None,
            }
        }
        let asked = under(asked, &|it| matches!(it, Iter::TakeWhile(..)));
        let ended = under(&o.items, &|it| matches!(it, Iter::Front(..)));
        let (Some(Iter::TakeWhile(i, ..)), Some(Iter::Front(all, at))) = (asked, ended) else {
            return Ok(());
        };
        let Iter::At(place) = &**i else { return Ok(()) };
        let Some(there) = self.there(before, place).filter(|i| !i.is_borrowed()) else {
            return Ok(());
        };
        let Some(n) = self.cx.positions(all, &o.mem) else { return Ok(()) };
        let past = smt::ite(smt::ult(*at, n), smt::add(*at, number(1)), n);
        match self.cx.behind(&there, past, &o.mem) {
            Some(rest) => self.leave(st, place, rest),
            None => Ok(()),
        }
    }

    /// Whether the items are to be pulled one by one. `any` number of them is not.
    fn are_few(&mut self, st: &mut State, it: &Iter, any: bool) -> bool {
        // What a `take` of a few leaves where they were is known once they are pulled.
        if !any && gives_at_most(it).is_some_and(|n| n <= FEW) {
            return true;
        }
        let Some(n) = self.cx.positions(it, &st.mem) else { return true };
        match constant(n) {
            _ if any => false,
            Some(n) => n <= FEW * 4,
            None => {
                st.absorb(self.cx);
                let many = smt::and(st.path, smt::not(smt::ule_const(n, FEW.into())));
                self.is_dead(many)
            }
        }
    }

    fn open(&mut self, st: &mut State, it: &Iter, name: &str, whole: bool) -> Result<Open, Stuck> {
        self.discards_all(it, name)?;
        let mem = st.mem.clone();
        let items = self.placed(st, it, &mem, Asked { whole, back: false })?;
        let n = self.cx.positions(&items, &mem).ok_or("how many items there are is not known")?;
        Ok(Open { items, n, mem })
    }

    /// The same iterator with the position found where one that depends on its items ends or
    /// begins.
    fn placed(
        &mut self,
        st: &mut State,
        it: &Iter,
        mem: &Memory,
        asked: Asked,
    ) -> Result<Iter, Stuck> {
        let Asked { whole, back } = asked;
        let inner = |m: &mut Self, st: &mut State, i: &Iter, whole: bool| {
            let items = m.placed(st, i, mem, Asked { whole, back })?;
            let n = m.cx.positions(&items, mem).ok_or("how many items there are is not known")?;
            Ok::<_, Stuck>(Open { items, n, mem: mem.clone() })
        };
        // The same without what was dropped, where the closures can be run on any of it.
        let kept = |m: &mut Self, st: &mut State, o: Open| {
            if !is_full(&o.items) {
                m.quiet(st, o.n, &o.kept())?;
            }
            Ok::<_, Stuck>(Box::new(without_dropped(o.items)))
        };
        let boxed = |o: Open| Box::new(o.items);
        Ok(match it {
            Iter::Copied(i) => Iter::Copied(boxed(inner(self, st, i, whole)?)),
            Iter::Enumerate(i, n) => Iter::Enumerate(boxed(inner(self, st, i, whole)?), *n),
            Iter::Map(i, f) => Iter::Map(boxed(inner(self, st, i, whole)?), f.clone()),
            Iter::Filter(i, f) => Iter::Filter(boxed(inner(self, st, i, whole)?), f.clone()),
            Iter::FilterMap(i, f) => Iter::FilterMap(boxed(inner(self, st, i, whole)?), f.clone()),
            Iter::Rev(i) => {
                Iter::Rev(Box::new(self.placed(st, i, mem, Asked { whole, back: true })?))
            }
            Iter::StepBy(i, step, first) => {
                let o = inner(self, st, i, whole)?;
                self.quiet(st, o.n, &o.kept())?;
                Iter::StepBy(kept(self, st, o)?, *step, *first)
            }
            Iter::Zip(a, b, even) => {
                let (a, b) = (inner(self, st, a, false)?, inner(self, st, b, false)?);
                // The first is asked once more than the second has items.
                self.quiet(st, a.n, &a.kept())?;
                if back {
                    self.quiet(st, b.n, &b.kept())?;
                }
                Iter::Zip(kept(self, st, a)?, kept(self, st, b)?, *even)
            }
            Iter::Chain(a, b) => {
                let (a, b) = (inner(self, st, a, whole)?, inner(self, st, b, whole)?);
                Iter::Chain(boxed(a), boxed(b))
            }
            Iter::Take(i, n) => {
                let o = inner(self, st, i, false)?;
                if back {
                    self.quiet(st, o.n, &o.kept())?;
                }
                Iter::Take(kept(self, st, o)?, *n)
            }
            Iter::Skip(i, n) => {
                let o = inner(self, st, i, whole)?;
                self.quiet(st, o.n, &o.kept())?;
                Iter::Skip(kept(self, st, o)?, *n)
            }
            Iter::TakeWhile(i, f, ended) if smt::truth_of(*ended) == Some(false) => {
                let o = inner(self, st, i, whole)?;
                let at = self.first_not(st, &o, f, whole)?;
                Iter::Front(boxed(o), at)
            }
            Iter::SkipWhile(i, _, begun) if smt::truth_of(*begun) == Some(true) => {
                return self.placed(st, i, mem, asked);
            }
            Iter::SkipWhile(i, f, begun) if smt::truth_of(*begun) == Some(false) => {
                let o = inner(self, st, i, whole)?;
                let at = self.first_not(st, &o, f, whole)?;
                Iter::Past(boxed(o), at)
            }
            Iter::Elements { .. } | Iter::Range(_) | Iter::Chars(_) => it.clone(),
            _ => return Err("an iterator that is not known".into()),
        })
    }

    /// The position of the first item for which a closure is false, or the number of them.
    fn first_not(
        &mut self,
        st: &mut State,
        o: &Open,
        f: &Value,
        whole: bool,
    ) -> Result<Var, Stuck> {
        let test = o.tested(f, false);
        match whole {
            true => self.runs_through(st, o.n, &test, true)?,
            false => self.quiet(st, o.n, &test)?,
        }
        let at = self.cx.hidden(64);
        let before = self.none(within(at), &test)?;
        let here = smt::or(smt::eq(at, o.n), (test)(self.cx, at)?.ends);
        st.assume(smt::all(&[smt::ule(at, o.n), before, here]));
        Ok(at)
    }

    /// What a consumer finds, and for one that ends early how many positions it went past.
    fn found(
        &mut self,
        st: &mut State,
        c: &StdCall<'_>,
        o: &Open,
    ) -> Result<Option<(Value, Option<Var>)>, Stuck> {
        let (m, n) = (c.method(), o.n);
        if !matches!(m, "all" | "any" | "find" | "position") {
            return Ok(self.gone_through(st, c, o)?.map(|v| (v, None)));
        }
        let test = o.tested(&c.arg(1), m != "all");
        self.runs_through(st, n, &test, true)?;
        let none = self.none(within(n), &test)?;
        let found = smt::not(none);
        let at = self.cx.hidden(64);
        let before = self.none(within(at), &test)?;
        let here = smt::and(smt::ult(at, n), (test)(self.cx, at)?.ends);
        st.assume(smt::implies(found, smt::and(here, before)));
        let past = smt::ite(found, smt::add(at, number(1)), n);
        let value = match m {
            "all" => Value::Bool(none),
            "any" => Value::Bool(found),
            _ => {
                let Some(def) = enum_def(self, &c.call.ret) else { return Ok(None) };
                let hit = match m {
                    "find" => self.cx.item(&o.items, at, &o.mem)?.value,
                    _ => Value::usize(self.cx.kept_before(&o.items, at, &o.mem)?),
                };
                Value::some(&def, found, hit)
            }
        };
        Ok(Some((value, Some(past))))
    }

    /// What a consumer makes of all the items.
    fn gone_through(
        &mut self,
        st: &mut State,
        c: &StdCall<'_>,
        o: &Open,
    ) -> Result<Option<Value>, Stuck> {
        let (m, n) = (c.method(), o.n);
        let kept = o.kept();
        Ok(Some(match m {
            "last" => {
                let Some(def) = enum_def(self, &c.call.ret) else { return Ok(None) };
                self.runs_through(st, n, &kept, false)?;
                if is_full(&o.items) {
                    let last = self.cx.item(&o.items, smt::sub(n, number(1)), &o.mem)?.value;
                    return Ok(Some(Value::some(&def, smt::not(smt::eq_const(n, 0)), last)));
                }
                let some = smt::not(self.none(within(n), &kept)?);
                let at = self.cx.hidden(64);
                let after = Range { from: smt::add(at, number(1)), ..within(n) };
                let after = self.none(after, &kept)?;
                let here = smt::and(smt::ult(at, n), (kept)(self.cx, at)?.ends);
                st.assume(smt::implies(some, smt::and(here, after)));
                Value::some(&def, some, self.cx.item(&o.items, at, &o.mem)?.value)
            }
            "max" | "min" | "max_by_key" | "min_by_key" => {
                let Some(def) = enum_def(self, &c.call.ret) else { return Ok(None) };
                let key = o.key(m.ends_with("_by_key").then(|| c.arg(1)));
                let runs: Test = {
                    let key = key.clone();
                    Rc::new(move |cx, at| {
                        let i = key(cx, at)?;
                        Ok(Tested { ends: i.kept, panics: i.panics })
                    })
                };
                self.runs_through(st, n, &runs, false)?;
                let some = match is_full(&o.items) {
                    true => smt::not(smt::eq_const(n, 0)),
                    false => smt::not(self.none(within(n), &kept)?),
                };
                let at = self.cx.hidden(64);
                let best = key(self.cx, at)?;
                // `max` gives the last of equal ones, and `min` the first.
                let max = m.starts_with("max");
                let beaten: Test = {
                    let (key, mem, top) = (key.clone(), o.mem.clone(), best.value.clone());
                    Rc::new(move |cx, k| {
                        let i = key(cx, k)?;
                        let level = cx.level(&mem, &i.value, &top);
                        let (less, equal) =
                            level.ok_or_else(|| "an item with no known order".to_string())?;
                        let past = if max { smt::not(smt::or(less, equal)) } else { less };
                        let beside = if max { smt::ult(at, k) } else { smt::ult(k, at) };
                        let ends = smt::or(past, smt::and(beside, equal));
                        Ok(Tested { ends: smt::and(i.kept, ends), panics: Vec::new() })
                    })
                };
                let unbeaten = self.none(within(n), &beaten)?;
                let here = smt::and(smt::ult(at, n), best.kept);
                st.assume(smt::implies(some, smt::and(here, unbeaten)));
                Value::some(&def, some, self.cx.item(&o.items, at, &o.mem)?.value)
            }
            "count" => {
                self.runs_through(st, n, &kept, false)?;
                Value::usize(self.cx.kept_before(&o.items, n, &o.mem)?)
            }
            "sum" => {
                let Some(int) = Int::of(&c.call.ret) else { return Ok(None) };
                self.runs_through(st, n, &kept, false)?;
                let (items, mem) = (o.items.clone(), o.mem.clone());
                let term: Term = Rc::new(move |cx, at| {
                    let i = cx.item(&items, at, &mem)?;
                    match cx.follow(&mem, &i.value) {
                        Value::Word(x, t) if t == int => {
                            Ok(smt::ite(i.kept, x, smt::word(0, int.width())))
                        }
                        _ => Err("only numbers can be added up".into()),
                    }
                });
                let (sum, over) = self.cx.sum(n, term, int.is_signed())?;
                st.absorb(self.cx);
                self.overflow_if(st, over, "attempt to add with overflow");
                Value::Word(sum, int)
            }
            _ => return Ok(None),
        }))
    }

    /// Run the closures for one item that stands for each of them, and report how they can
    /// panic: for all of the items, or for those up to the one where the search ends.
    pub(super) fn runs_through(
        &mut self,
        st: &mut State,
        n: Var,
        test: &Test,
        stops: bool,
    ) -> Result<(), Stuck> {
        let at = self.cx.hidden(64);
        let one = (test)(self.cx, at)?;
        st.absorb(self.cx);
        if !one.panics.is_empty() {
            let mut inside = st.clone();
            inside.assume(smt::ult(at, n));
            if stops {
                let before = self.none(within(at), test)?;
                inside.assume(before);
            }
            for (panics, message) in one.panics {
                self.panic_if(&mut inside, panics, message);
            }
        }
        Ok(())
    }

    /// That the closures panic for no item, whichever of them they are run on.
    pub(super) fn quiet(&mut self, st: &mut State, n: Var, test: &Test) -> Result<(), Stuck> {
        let at = self.cx.hidden(64);
        let one = (test)(self.cx, at)?;
        let panics: Vec<Pred> = one.panics.iter().map(|(p, _)| *p).collect();
        st.absorb(self.cx);
        let reached = smt::all(&[st.path, smt::ult(at, n), smt::any(&panics)]);
        match panics.is_empty() || self.find(reached) == Verdict::Unsat {
            true => Ok(()),
            false => Err("a closure can panic for an item that may not be asked for".into()),
        }
    }

    /// That a search ends at no position in a range.
    pub(super) fn none(&self, range: Range, test: &Test) -> Result<Pred, Stuck> {
        let test = test.clone();
        let goes_on = Rc::new(move |cx: &Symbols<'_>, at: Var| Ok(smt::not((test)(cx, at)?.ends)));
        self.cx.all_in(range.from, range.to, goes_on)
    }
}
