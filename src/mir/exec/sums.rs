//! Sums and counts of any number of terms.
//!
//! What `n` terms add up to is a variable, as an element is, and a query that mentions it is
//! told what makes it that sum: no terms add up to nothing, one term more adds that term,
//! two sums of the same terms are equal, and a longer one of numbers that are not negative
//! is no smaller. A count is the sum of a one for each item that counts.
//!
//! An input that is found is believed only after the sums were written out, so these facts
//! decide whether there is a proof and never whether there is a counterexample.

use crate::mir::exec::arith::overflow_pred;
use crate::mir::exec::quantifier::{Property, Range, Read, SPELLED_OUT, distances, number_at};
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::constant;
use crate::mir::parse::BinOp;
use crate::smt::{self, Pred, Var, Verdict};
use std::collections::BTreeMap;
use std::rc::Rc;

/// The number at a position. It is asked again about others later on, so it owns what it
/// needs.
pub(crate) type Term = Rc<dyn Fn(&Symbols<'_>, Var) -> Result<Var, String>>;

/// What the terms at `0..n` add up to.
pub(crate) struct Sum {
    /// In as many bits as a term has.
    pub(crate) value: Var,
    /// A bit that is set when it did not fit, there or on the way.
    over: Var,
    n: Var,
    term: Term,
    signed: bool,
    /// No term is larger than this, or for signed ones farther from zero.
    most: Option<u128>,
    /// The elements that a term is about, by the distance from its position.
    reads: Vec<Read>,
    /// Positions of a term that is not zero, and of one that is, where there are any.
    witnesses: [Var; 2],
    /// What a term is about, whatever its position.
    about: Var,
}

impl Sum {
    fn is_over(&self) -> Pred {
        self.over.eq_val(1)
    }

    /// The sum with one term more, and whether that fits.
    fn plus(&self, term: Var) -> (Var, Pred) {
        plus((self.value, self.is_over()), term, self.signed)
    }

    fn holds(&self, (value, over): (Var, Pred)) -> Pred {
        smt::and(smt::eq(self.value, value), smt::iff(self.is_over(), over))
    }
}

fn plus((sum, over): (Var, Pred), term: Var, signed: bool) -> (Var, Pred) {
    let past = overflow_pred(BinOp::Add, sum, term, signed).expect("an addition has one");
    (smt::add(sum, term), smt::or(over, past))
}

/// The sums of one run, and the facts made of them so far.
#[derive(Default)]
pub(crate) struct Sums {
    /// By both of the variables that stand for each.
    all: BTreeMap<u32, Rc<Sum>>,
    /// By how many terms there are, and what one of them is.
    same: BTreeMap<(u32, u32, bool), Rc<Sum>>,
    /// By what they are about: a sum alone, beside another, or with one of its terms.
    facts: BTreeMap<(u8, u32, u32), Pred>,
}

impl Sums {
    pub(super) fn is_empty(&self) -> bool {
        self.all.is_empty()
    }

    /// What the facts about a variable are about, where it stands for one of these.
    pub(super) fn brings_in(&self, v: u32, reads: &mut dyn FnMut(&[Read]), also: &mut Vec<Var>) {
        if let Some(s) = self.all.get(&v) {
            reads(&s.reads);
            also.extend([s.value, s.over, s.n, s.about]);
            also.extend(s.witnesses);
        }
    }

    /// The sum that a variable stands for, by the variable that is its value.
    pub(super) fn named(&self, v: u32) -> Option<u32> {
        self.all.get(&v).map(|s| smt::index(s.value))
    }
}

impl Symbols<'_> {
    /// What the terms at `0..n` add up to, and whether that does not fit.
    pub(crate) fn sum(&self, n: Var, term: Term, signed: bool) -> Result<(Var, Pred), String> {
        let probe = self.probe(64);
        let ((one, reads), _) = self.with_facts(|cx| cx.watch(|| term(cx, probe)));
        let one = one?;
        let width = smt::bits(one);
        if let Some(n) = constant(n).filter(|n| *n <= SPELLED_OUT) {
            return self.added_up(n, &term, width, signed);
        }
        let key = (n.0.id(), one.0.id(), signed);
        if let Some(s) = self.sums.borrow().same.get(&key) {
            return Ok((s.value, s.is_over()));
        }
        let within = |b: &u128| {
            let up = smt::word(*b, width);
            let holds = match signed {
                true => {
                    smt::and(smt::sle(one, up), smt::sle(smt::sub(smt::word(0, width), up), one))
                }
                false => smt::ule(one, up),
            };
            smt::prove(holds) == Verdict::Valid
        };
        let largest = smt::mask(width) >> u32::from(signed);
        // The largest of each width that was made wider, and how far the least is from zero.
        let ends = [8, 16, 32, 64].map(smt::mask);
        let ends = ends.into_iter().flat_map(|all| [all >> 1, (all >> 1) + 1, all]);
        let mut bounds = std::iter::once(1).chain(ends).filter(|b| *b <= largest);
        let most = bounds.find(|b| within(b));
        let s = Rc::new(Sum {
            value: self.hidden(width),
            over: self.hidden(1),
            n,
            term,
            signed,
            most: most.or((!signed).then_some(largest)),
            reads: distances(&reads, probe),
            witnesses: [self.hidden(64), self.hidden(64)],
            about: one,
        });
        let mut sums = self.sums.borrow_mut();
        sums.all.insert(smt::index(s.value), s.clone());
        sums.all.insert(smt::index(s.over), s.clone());
        sums.same.insert(key, s.clone());
        Ok((s.value, s.is_over()))
    }

    fn added_up(
        &self,
        n: u64,
        term: &Term,
        width: u8,
        signed: bool,
    ) -> Result<(Var, Pred), String> {
        let mut out = (smt::word(0, width), smt::truth(false));
        for k in 0..n {
            out = plus(out, term(self, smt::word(k.into(), 64))?, signed);
        }
        Ok(out)
    }

    /// How many of the items at `0..n` count.
    pub(crate) fn count(&self, n: Var, counts: Property) -> Result<Var, String> {
        let term: Term = Rc::new(move |cx, at| {
            Ok(smt::ite(counts(cx, at)?, smt::word(1, 64), smt::word(0, 64)))
        });
        // There are no more of them than fit.
        Ok(self.sum(n, term, false)?.0)
    }

    /// The number of terms of a sum, and what says that it is what those add up to when
    /// there are that many.
    pub(super) fn terms(&self, sum: u32) -> Var {
        self.sums.borrow().all[&sum].n
    }

    pub(super) fn spelled(&self, sum: u32, n: u64) -> Option<Pred> {
        let s = self.sums.borrow().all[&sum].clone();
        let made = |cx: &Self| cx.added_up(n, &s.term, smt::bits(s.value), s.signed).ok();
        let (made, relied) = self.with_facts(made);
        Some(smt::and(relied, s.holds(made?)))
    }

    /// The same for any number of terms up to this one.
    pub(super) fn spelled_up_to(&self, sum: u32, most: u64) -> Option<Pred> {
        let s = self.sums.borrow().all[&sum].clone();
        let made = |cx: &Self| {
            let mut out = (smt::word(0, smt::bits(s.value)), smt::truth(false));
            for k in (0..most).map(|k| smt::word(k.into(), 64)) {
                let there = smt::ult(k, s.n);
                let (sum, over) = plus(out, (s.term)(cx, k).ok()?, s.signed);
                out = (smt::ite(there, sum, out.0), smt::or(out.1, smt::and(there, over)));
            }
            Some(out)
        };
        let (made, relied) = self.with_facts(made);
        Some(smt::and(relied, s.holds(made?)))
    }

    /// Work something out, with the facts that it relies on.
    pub(crate) fn with_facts<R>(&self, work: impl FnOnce(&Self) -> R) -> (R, Pred) {
        let outer = self.take_facts();
        let out = work(self);
        let relied = smt::all(&self.take_facts());
        outer.into_iter().for_each(|f| self.assume(f));
        (out, relied)
    }

    /// The facts about some sums, with the elements that a query is about.
    pub(super) fn of_sums(&self, sums: &[u32], read: &[(u32, Var)], budget: &mut usize) -> Pred {
        let sums: Vec<Rc<Sum>> = {
            let known = self.sums.borrow();
            sums.iter().map(|s| known.all[s].clone()).collect()
        };
        let mut facts = smt::truth(true);
        let id = |s: &Sum| smt::index(s.value);
        let mut add = |key: (u8, u32, u32), make: &dyn Fn() -> Option<Pred>| {
            let known = self.sums.borrow().facts.get(&key).copied();
            let fact = known.unwrap_or_else(|| {
                if *budget == 0 {
                    return smt::truth(true);
                }
                *budget -= 1;
                let (fact, relied) = self.with_facts(|_| make());
                let fact = fact.map_or(smt::truth(true), |f| smt::and(f, relied));
                self.sums.borrow_mut().facts.insert(key, fact);
                fact
            });
            facts = smt::and(facts, fact);
        };
        for s in &sums {
            add((0, id(s), 0), &|| self.of_one(s));
        }
        for (i, a) in sums.iter().enumerate() {
            for b in sums[..i].iter().filter(|b| alike(a, b)) {
                for (long, short) in [(a, b), (b, a)] {
                    add((1, id(long), id(short)), &|| self.of_two(long, short));
                }
            }
        }
        for s in sums.iter().filter(|s| !s.signed) {
            for (origin, at) in read {
                for (_, d) in s.reads.iter().filter(|(o, _)| o == origin) {
                    let at = number_at(*at, *d);
                    add((2, id(s), at.0.id()), &|| {
                        // A part is no more than the whole.
                        let part = (s.term)(self, at).ok()?;
                        let there = smt::and(smt::ult(at, s.n), smt::not(s.is_over()));
                        Some(smt::implies(there, smt::ule(part, s.value)))
                    });
                }
            }
        }
        facts
    }

    fn of_one(&self, s: &Sum) -> Option<Pred> {
        let w = smt::bits(s.value);
        let zero = smt::word(0, w);
        let nothing = smt::and(s.value.eq_val(0), smt::not(s.is_over()));
        let mut facts = vec![smt::implies(s.n.eq_val(0), nothing)];
        if let Some(b) = s.most {
            let room = smt::mask(w) >> u32::from(s.signed);
            // As wide as the count and as what is added up.
            let v = w.max(64);
            let most = smt::mul(smt::truncate(s.n, v), smt::word(b, v));
            let below = match s.signed {
                true => {
                    let x = smt::sign_extend(s.value, v);
                    let least = smt::sub(smt::word(0, v), most);
                    smt::and(smt::sle(x, most), smt::sle(least, x))
                }
                false => smt::ule(smt::truncate(s.value, v), most),
            };
            let fits = smt::ule_const(s.n, room / b);
            facts.push(smt::implies(fits, smt::and(below, smt::not(s.is_over()))));
        }
        let [some, none] = s.witnesses;
        let at_some = smt::not(smt::eq((s.term)(self, some).ok()?, zero));
        facts.push(smt::or(nothing, smt::and(smt::ult(some, s.n), at_some)));
        if s.most == Some(1) && !s.signed && w == 64 {
            let at_none = smt::eq((s.term)(self, none).ok()?, zero);
            facts.push(smt::or(smt::eq(s.value, s.n), smt::and(smt::ult(none, s.n), at_none)));
        }
        Some(smt::all(&facts))
    }

    /// What follows for two sums when the terms of the shorter are the first ones, or the
    /// last ones, of the longer.
    fn of_two(&self, long: &Rc<Sum>, short: &Rc<Sum>) -> Option<Pred> {
        let one_more = smt::eq(long.n, smt::add(short.n, smt::word(1, 64)));
        // It has a term more, and not none for as many as there are numbers.
        let one_more = smt::and(one_more, smt::not(long.n.eq_val(0)));
        let mut facts = Vec::new();
        let first = self.overlap(long, short, 0);
        // Two parts that begin at one place do not end at one place as well.
        let begins = first.is_some_and(|p| smt::truth_of(p) == Some(true));
        if let Some(first) = first {
            let same = smt::and(smt::eq(long.n, short.n), first);
            facts.push(smt::implies(same, long.holds((short.value, short.is_over()))));
            let next = (long.term)(self, short.n).ok()?;
            let more = short.plus(next);
            facts.push(smt::implies(smt::and(one_more, first), long.holds(more)));
            if !long.signed {
                let before = smt::and(smt::ult(short.n, long.n), first);
                let rest = smt::and(smt::not(more.1), smt::ule(more.0, long.value));
                facts.push(smt::implies(smt::and(before, smt::not(long.is_over())), rest));
            }
        }
        let last = if begins { None } else { self.overlap(long, short, 1) };
        if let Some(last) = last {
            let (sum, over) = short.plus((long.term)(self, smt::word(0, 64)).ok()?);
            let when = smt::and(one_more, last);
            facts.push(smt::implies(when, smt::eq(long.value, sum)));
            // In which order they are added matters to numbers that can be negative.
            if !long.signed {
                facts.push(smt::implies(when, smt::iff(long.is_over(), over)));
            }
        }
        Some(smt::all(&facts))
    }

    /// Whether the terms of `short` are those of `long` from a position on.
    fn overlap(&self, long: &Rc<Sum>, short: &Rc<Sum>, from: u64) -> Option<Pred> {
        let same = {
            let (long, short) = (long.clone(), short.clone());
            move |cx: &Symbols<'_>, at: Var| {
                let x = (long.term)(cx, smt::add(at, smt::word(from.into(), 64)))?;
                Ok::<_, String>(smt::eq(x, (short.term)(cx, at)?))
            }
        };
        let probe = self.probe(64);
        let ((seen, reads), _) = self.with_facts(|cx| cx.watch(|| same(cx, probe)));
        let seen = seen.ok()?;
        match smt::truth_of(seen) {
            Some(true) => return Some(seen),
            Some(false) => return None,
            None => {}
        }
        let range = Range { from: smt::word(0, 64), to: short.n, closed: false, signed: false };
        Some(self.every(range, Rc::new(same), probe, seen, &reads))
    }
}

/// Whether two sums can be of the same terms.
fn alike(a: &Sum, b: &Sum) -> bool {
    let of = |s: &Sum| s.reads.iter().map(|(o, _)| *o).collect::<Vec<_>>();
    let (x, y) = (of(a), of(b));
    let same = if x.is_empty() { y.is_empty() } else { x.iter().any(|o| y.contains(o)) };
    same && a.signed == b.signed && smt::bits(a.value) == smt::bits(b.value)
}
