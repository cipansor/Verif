//! What a query is told about the elements and the quantified clauses it mentions.
//!
//! The engine has no arrays and no quantifiers. An element of an input is a variable, and
//! so is "every index in this range has that property". What makes them what they are is a
//! set of facts without end, and [`Symbols::decide`] adds those that a query can use:
//!
//! * two elements at equal indices are equal;
//! * a property of a whole range holds at an index that the query is about, and where it
//!   does not hold of the range there is an index, a witness, where it fails.
//!
//! All of them are true, so what follows with them follows. An input that is found may be
//! wrong, because it can break the property at an index nobody asked about. It is believed
//! only after the search has been made again with every range cut down to a few indices and
//! every property spelled out for each of them.

use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::{Index, constant};
use crate::smt::{self, Pred, Var, Verdict};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// The longest range that is written out in place of a quantifier.
const SPELLED_OUT: u64 = 32;
/// How many rounds of facts a query gets. A fact can mention new elements, and those lead
/// to new facts.
const ROUNDS: usize = 3;
/// How many facts about quantifiers one query gets.
const MAX_INSTANCES: usize = 256;
/// The longest ranges of an input that is searched for.
const SMALL: u64 = 8;
/// How many indices one search spells out.
const MAX_SPELLED: usize = 512;
/// How many sizes of the ranges are tried.
const TRIES: usize = 3;

/// The numbers a quantifier is about: `from..to`, or `from..=to` when `closed`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Range {
    pub(crate) from: Var,
    pub(crate) to: Var,
    pub(crate) closed: bool,
    pub(crate) signed: bool,
}

impl Range {
    /// Whether a number is in it.
    pub(crate) fn holds(&self, i: Var) -> Pred {
        let (le, lt) = match self.signed {
            true => (smt::sle(self.from, i), smt::slt(i, self.to)),
            false => (smt::ule(self.from, i), smt::ult(i, self.to)),
        };
        let below = if self.closed { smt::or(lt, smt::eq(i, self.to)) } else { lt };
        smt::and(le, below)
    }

    /// The numbers in it, when both ends are known and there are at most `most`.
    fn members(&self, from: u64, to: u64, most: u64) -> Option<Vec<Var>> {
        let w = smt::bits(self.from);
        let shift = 64 - u32::from(w);
        let number = |k: u64| match self.signed {
            true => i128::from(((k << shift) as i64) >> shift),
            false => i128::from(k),
        };
        let (from, to) = (number(from), number(to) + i128::from(self.closed));
        let mask = if w == 64 { u64::MAX } else { (1 << w) - 1 };
        (to - from <= i128::from(most))
            .then(|| (from..to).map(|k| smt::word(k as u64 & mask, w)).collect())
    }

    /// The numbers in a range between two constants.
    pub(crate) fn spelled_out(&self) -> Option<Vec<Var>> {
        self.members(constant(self.from)?, constant(self.to)?, SPELLED_OUT)
    }

    /// Whether at most this many are in it.
    fn at_most(&self, n: u64) -> Pred {
        let n = if self.closed { n - 1 } else { n };
        smt::or(self.empty(), smt::ule_const(smt::sub(self.to, self.from), n))
    }

    fn empty(&self) -> Pred {
        let less = |x, y| if self.signed { smt::slt(x, y) } else { smt::ult(x, y) };
        match self.closed {
            true => less(self.to, self.from),
            false => smt::not(less(self.from, self.to)),
        }
    }
}

/// When a property holds of a number. It is asked about new numbers long after the clause
/// was read, so it owns all that the clause can mention.
pub(crate) type Property = Rc<dyn Fn(&Symbols<'_>, Var) -> Result<Pred, String>>;

/// "Every number in this range has this property."
pub(crate) struct Quantifier {
    /// The variable that stands for the whole statement.
    holds: Var,
    range: Range,
    property: Property,
    /// A number in the range that lacks the property, when there is one.
    witness: Var,
    /// The elements the property is about: of which input, and at what distance from the
    /// number it is asked about.
    reads: Vec<(u32, Distance)>,
    /// The elements it is about whatever the number.
    fixed: Vec<(u32, Var)>,
}

/// How the index of an element depends on the number a property is asked about.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Distance {
    /// The index is the number and this.
    Plus(Var),
    /// The index and the number add up to this.
    Mirror(Var),
    /// In some other way.
    Other,
}

/// The quantifiers of one run.
#[derive(Default)]
pub(crate) struct Quantifiers {
    /// By the variable that stands for each.
    all: BTreeMap<u32, Rc<Quantifier>>,
    /// The facts made so far, by quantifier and number.
    facts: BTreeMap<(u32, u32), Pred>,
    /// The elements read while a property is looked at.
    log: Vec<(u32, Index)>,
    logging: usize,
}

impl Quantifiers {
    pub(super) fn note_read(&mut self, origin: u32, at: Index) {
        if self.logging > 0 {
            self.log.push((origin, at));
        }
    }
}

/// What a formula mentions: the elements, and the quantifiers.
#[derive(Default, PartialEq)]
struct Mentions {
    elements: Vec<u32>,
    /// With whether the formula can need it to hold, and whether it can need it not to.
    quantifiers: Vec<(u32, bool, bool)>,
}

impl<'a> Symbols<'a> {
    /// Look at a property of a number that is `probe`, and find out which elements it is
    /// about.
    pub(crate) fn watch<R>(&self, look: impl FnOnce() -> R) -> (R, Vec<(u32, Index)>) {
        let first = {
            let mut q = self.quantifiers.borrow_mut();
            q.logging += 1;
            q.log.len()
        };
        let out = look();
        let mut q = self.quantifiers.borrow_mut();
        q.logging -= 1;
        let reads = q.log[first..].to_vec();
        if q.logging == 0 {
            q.log.clear();
        }
        (out, reads)
    }

    /// Whether every number in a range has a property. When the property was asked about
    /// `probe` it was `seen`, and `reads` are the elements it read.
    pub(crate) fn every(
        &self,
        range: Range,
        property: Property,
        probe: Var,
        seen: Pred,
        reads: &[(u32, Index)],
    ) -> Pred {
        let w = smt::bits(range.from);
        let holds = self.hidden(1);
        let mut distances = Vec::new();
        for (origin, at) in reads {
            let d = match at {
                Index::At(_) => continue,
                Index::Sym(at) => match distance(*at, probe) {
                    Some(d) => d,
                    None => continue,
                },
            };
            if !distances.contains(&(*origin, d)) {
                distances.push((*origin, d));
            }
        }
        let of_probe = |at: Var| smt::variables(&[at.0]).contains(&smt::index(probe));
        let mut fixed = self.read(&self.mentions(seen).elements);
        fixed.retain(|(_, at)| !of_probe(*at));
        let (witness, reads) = (self.hidden(w), distances);
        let q = Quantifier { holds, range, property, witness, reads, fixed };
        self.quantifiers.borrow_mut().all.insert(smt::index(holds), Rc::new(q));
        holds.eq_val(1)
    }

    fn mentions(&self, of: Pred) -> Mentions {
        let (placed, quantifiers) = (self.placed.borrow(), self.quantifiers.borrow());
        let mut out = Mentions::default();
        for (v, yes, no) in smt::needs(of) {
            if placed.contains_key(&v) {
                out.elements.push(v);
            }
            if quantifiers.all.contains_key(&v) {
                out.quantifiers.push((v, yes, no));
            }
        }
        out
    }

    /// The inputs these are elements of, and at which index.
    fn read(&self, elements: &[u32]) -> Vec<(u32, Var)> {
        let placed = self.placed.borrow();
        let mut read = Vec::new();
        for v in elements {
            let place = &placed[v].place;
            let origin = place.shape.split('[').next().and_then(|o| o.parse().ok());
            let (Some(origin), Some(at)) = (origin, place.at.first()) else { continue };
            if !read.contains(&(origin, at.word())) {
                read.push((origin, at.word()));
            }
        }
        read
    }

    /// That equal indices have equal elements, for every two of these.
    fn agreement(&self, elements: &[u32]) -> Pred {
        let placed = self.placed.borrow();
        let mut alike: BTreeMap<&str, Vec<_>> = BTreeMap::new();
        for v in elements {
            let p = &placed[v];
            alike.entry(&p.place.shape).or_default().push(p);
        }
        let mut all = smt::truth(true);
        for group in alike.values() {
            for (i, a) in group.iter().enumerate() {
                for b in &group[..i] {
                    let same = a.place.at.iter().zip(&b.place.at).map(|(x, y)| match (x, y) {
                        (Index::At(x), Index::At(y)) => smt::truth(x == y),
                        (x, y) => smt::eq(x.word(), y.word()),
                    });
                    let same = smt::all(&same.collect::<Vec<_>>());
                    all = smt::and(all, smt::implies(same, smt::eq(a.var, b.var)));
                }
            }
        }
        all
    }

    /// Run a property, and take up what it relied on as part of the answer.
    fn ask(&self, q: &Quantifier, at: Var) -> Option<(Pred, Pred)> {
        let outer = self.take_facts();
        let holds = (q.property)(self, at);
        let relied = self.take_facts();
        outer.into_iter().for_each(|f| self.assume(f));
        Some((holds.ok()?, smt::all(&relied)))
    }

    /// The facts about the quantifiers that the query mentions, at the numbers it is about.
    fn instances(&self, m: &Mentions, budget: &mut usize) -> Pred {
        let all: Vec<(Rc<Quantifier>, bool, bool)> = {
            let known = self.quantifiers.borrow();
            let with = |(q, yes, no): &(u32, bool, bool)| (known.all[q].clone(), *yes, *no);
            m.quantifiers.iter().map(with).collect()
        };
        let mut read = self.read(&m.elements);
        for (origin, at) in all.iter().flat_map(|(q, ..)| &q.fixed) {
            if !read.contains(&(*origin, *at)) {
                read.push((*origin, *at));
            }
        }
        let mut facts = smt::truth(true);
        for (q, yes, no) in &all {
            let id = smt::index(q.holds);
            let w = smt::bits(q.range.from);
            let holds = q.holds.eq_val(1);
            let mut numbers = vec![q.range.from];
            for (origin, at) in read.iter().filter(|(_, at)| smt::bits(*at) == w) {
                for d in q.reads.iter().filter(|(o, _)| o == origin).map(|(_, d)| d) {
                    numbers.push(match d {
                        Distance::Plus(by) => smt::sub(*at, *by),
                        Distance::Mirror(sum) => smt::sub(*sum, *at),
                        Distance::Other => *at,
                    });
                }
            }
            if q.reads.is_empty() {
                for (other, _, no) in all.iter().filter(|(o, ..)| smt::bits(o.range.from) == w) {
                    numbers.extend(no.then_some(other.witness));
                    numbers.push(other.range.from);
                }
            }
            let mut seen = BTreeSet::new();
            let known = |key: &(u32, u32)| self.quantifiers.borrow().facts.get(key).copied();
            for (i, at) in std::iter::once(q.witness).chain(numbers).enumerate() {
                // Holding is of use only where it can be needed, and failing too.
                if !(if i == 0 { *no } else { *yes }) {
                    continue;
                }
                let key = (id, at.0.id() * 2 + u32::from(i == 0));
                if !seen.insert(key.1) {
                    continue;
                }
                let fact = known(&key).unwrap_or_else(|| {
                    if *budget == 0 {
                        return smt::truth(true);
                    }
                    *budget -= 1;
                    let Some((p, relied)) = self.ask(q, at) else { return smt::truth(true) };
                    let within = q.range.holds(at);
                    let fact = match i {
                        0 => smt::or(holds, smt::and(within, smt::not(p))),
                        _ => smt::implies(smt::and(holds, within), p),
                    };
                    let fact = smt::and(fact, relied);
                    self.quantifiers.borrow_mut().facts.insert(key, fact);
                    fact
                });
                facts = smt::and(facts, fact);
            }
        }
        facts
    }

    /// Ask whether something can be, with the facts about it that the answer needs.
    ///
    /// `ask` puts what it is given beside the question, and `settled` tells the answer that
    /// it cannot be. The input that the engine found last belongs to any other answer.
    pub(crate) fn decide(
        &self,
        question: Pred,
        ask: &dyn Fn(Pred) -> Verdict,
        settled: &dyn Fn(&Verdict) -> bool,
    ) -> Verdict {
        let mut known = smt::truth(true);
        // Most questions need no facts at all.
        let mut answer = ask(known);
        if settled(&answer) || answer == Verdict::Unknown {
            return answer;
        }
        if self.placed.borrow().is_empty() && self.quantifiers.borrow().all.is_empty() {
            return self.short(question, known, ask, settled, answer);
        }
        // Equal elements first: an index can be an element itself.
        let agree = |mut known: Pred| {
            let mut m = self.mentions(smt::and(question, known));
            loop {
                known = smt::and(known, self.agreement(&m.elements));
                let more = self.mentions(smt::and(question, known));
                if more.elements == m.elements {
                    return (known, more);
                }
                m = more;
            }
        };
        let mut budget = MAX_INSTANCES;
        let (mut more, mut m) = agree(known);
        for _ in 0..ROUNDS {
            if settled(&answer) || answer == Verdict::Unknown {
                return answer;
            }
            (more, m) = agree(smt::and(more, self.instances(&m, &mut budget)));
            if more == known {
                break;
            }
            known = more;
            answer = ask(known);
        }
        if settled(&answer) || answer == Verdict::Unknown {
            return answer;
        }
        if m.quantifiers.is_empty() {
            return self.short(question, known, ask, settled, answer);
        }
        self.confirm(question, known, &agree, ask, settled)
    }

    /// Look for an input with short sequences where there is one with others, which is
    /// easier to read. `answer` is what `ask` said last.
    fn short(
        &self,
        question: Pred,
        known: Pred,
        ask: &dyn Fn(Pred) -> Verdict,
        settled: &dyn Fn(&Verdict) -> bool,
        answer: Verdict,
    ) -> Verdict {
        let about = smt::variables(&[question.0, known.0]);
        let lengths = self.lengths.borrow();
        let long = |v: &&Var| {
            let i = smt::index(**v);
            about.binary_search(&i).is_ok() && smt::found(i).is_some_and(|n| n > SMALL)
        };
        if lengths.iter().find(long).is_none() {
            return answer;
        }
        for most in [SMALL, SMALL * 8] {
            let few = lengths.iter().filter(|v| about.contains(&smt::index(**v)));
            let few = few.fold(known, |all, v| smt::and(all, smt::ule_const(*v, most)));
            match ask(few) {
                v if settled(&v) || v == Verdict::Unknown => {}
                v => return v,
            }
        }
        ask(known)
    }

    /// Search for an input again with every quantifier spelled out.
    fn confirm(
        &self,
        question: Pred,
        known: Pred,
        agree: &dyn Fn(Pred) -> (Pred, Mentions),
        ask: &dyn Fn(Pred) -> Verdict,
        settled: &dyn Fn(&Verdict) -> bool,
    ) -> Verdict {
        let quantifier = |q: &u32| self.quantifiers.borrow().all[q].clone();
        let mut small = known;
        for (q, ..) in &agree(known).1.quantifiers {
            small = smt::and(small, quantifier(q).range.at_most(SMALL));
        }
        for _ in 0..TRIES {
            let v = ask(small);
            if settled(&v) || v == Verdict::Unknown {
                return Verdict::Unknown;
            }
            // Read now: a property can ask the engine something of its own.
            let input: BTreeMap<u32, u64> = {
                let all = smt::variables(&[question.0, small.0]);
                all.into_iter().filter_map(|i| Some((i, smt::found(i)?))).collect()
            };
            let number = |t: Var| smt::evaluate(t, |i| Some(input.get(&i).copied().unwrap_or(0)));
            let ends = |q: &Quantifier| Some((number(q.range.from)?, number(q.range.to)?));
            let mut fixed: BTreeMap<u32, (u64, u64)> = BTreeMap::new();
            let mut sizes = smt::truth(true);
            let mut exact = known;
            let mut left = MAX_SPELLED;
            loop {
                let (more, m) = agree(exact);
                exact = more;
                let new: Vec<u32> =
                    m.quantifiers.iter().map(|q| q.0).filter(|q| !fixed.contains_key(q)).collect();
                if new.is_empty() {
                    break;
                }
                for id in new {
                    let q = quantifier(&id);
                    let Some((from, to)) = ends(&q) else { return Verdict::Unknown };
                    let Some(members) = q.range.members(from, to, SMALL * 2) else {
                        return Verdict::Unknown;
                    };
                    if members.len() > left {
                        return Verdict::Unknown;
                    }
                    left -= members.len();
                    fixed.insert(id, (from, to));
                    let size =
                        smt::and(smt::eq_const(q.range.from, from), smt::eq_const(q.range.to, to));
                    sizes = smt::and(sizes, size);
                    let mut all = smt::truth(true);
                    let mut relied = size;
                    for i in members {
                        let Some((p, facts)) = self.ask(&q, i) else { return Verdict::Unknown };
                        all = smt::and(all, p);
                        relied = smt::and(relied, facts);
                    }
                    let spelled = smt::iff(q.holds.eq_val(1), all);
                    exact = smt::and(exact, smt::and(relied, spelled));
                }
            }
            let v = ask(exact);
            if !settled(&v) {
                return match v {
                    Verdict::Unknown => v,
                    v => self.short(question, exact, ask, settled, v),
                };
            }
            small = smt::and(small, smt::not(sizes));
        }
        Verdict::Unknown
    }
}

/// How an index depends on `number`, or `None` when it does not.
fn distance(at: Var, number: Var) -> Option<Distance> {
    if at == number {
        return Some(Distance::Plus(smt::word(0, smt::bits(at))));
    }
    let depends = |t: Var| smt::variables(&[t.0]).contains(&smt::index(number));
    if !depends(at) {
        return None;
    }
    if smt::bits(at) != smt::bits(number) {
        return Some(Distance::Other);
    }
    let by = smt::sub(at, number);
    if !depends(by) {
        return Some(Distance::Plus(by));
    }
    let sum = smt::add(at, number);
    if !depends(sum) {
        return Some(Distance::Mirror(sum));
    }
    Some(Distance::Other)
}
