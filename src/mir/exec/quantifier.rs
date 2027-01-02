//! What a query is told about the elements and the quantified clauses it mentions.
//!
//! The engine has no arrays and no quantifiers. An element of an input is a variable, and
//! so is "every index in this range has that property". What makes them what they are is a
//! set of facts without end, and [`Symbols::decide`] adds those that a query can use:
//!
//! * two elements at equal indices are equal;
//! * a byte of a text is in one whole character, as `text` says;
//! * a property of a whole range holds at an index that the query is about, and where it
//!   does not hold of the range there is an index, a witness, where it fails;
//! * a sum is what its terms add up to, as `sums` says.
//!
//! All of them are true, so what follows with them follows. An input that is found may be
//! wrong, because it can break the property at an index nobody asked about. It is believed
//! only after the search has been made again with every range cut down to a few indices and
//! every property spelled out for each of them.

use crate::mir::exec::parted::origin_of;
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::text::goes_on;
use crate::mir::exec::value::Index;
use crate::smt::{self, Pred, Var, Verdict};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// The longest range that is written out in place of a quantifier.
pub(super) const SPELLED_OUT: u64 = 32;
/// How many rounds of facts a query gets. A fact can mention new elements, and those lead
/// to new facts.
const ROUNDS: usize = 4;
/// And of a path that may be dead.
const FEW_ROUNDS: usize = 1;
/// How many facts about quantifiers one query gets.
pub(super) const MAX_INSTANCES: usize = 256;
/// The longest ranges of an input that is searched for.
const SMALL: u64 = 8;
/// The longest ones where every size is searched at once.
const SMALLEST: u64 = 4;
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
    fn members(&self, from: u128, to: u128, most: u64) -> Option<Vec<Var>> {
        let w = smt::bits(self.from);
        // With the sign the other way round they are in the order of their bits.
        let sign = if self.signed { 1 << (w - 1) } else { 0 };
        let (first, last) = (from ^ sign, to ^ sign);
        let n = match self.closed && first <= last {
            true => (last - first).checked_add(1)?,
            false => last.saturating_sub(first),
        };
        (n <= most.into())
            .then(|| (0..n).map(|k| smt::word(from.wrapping_add(k) & smt::mask(w), w)).collect())
    }

    /// The numbers in a range between two constants.
    pub(crate) fn spelled_out(&self) -> Option<Vec<Var>> {
        self.members(smt::const_of(self.from)?, smt::const_of(self.to)?, SPELLED_OUT)
    }

    /// Whether at most this many are in it.
    fn at_most(&self, n: u64) -> Pred {
        let n = if self.closed { n - 1 } else { n };
        smt::or(self.empty(), smt::ule_const(smt::sub(self.to, self.from), n.into()))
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
    reads: Vec<Read>,
    /// The elements it is about whatever the number.
    fixed: Vec<(u32, Var)>,
    /// The texts of which it says that each character is one of ASCII, and how far the byte is
    /// from the number.
    ascii: Vec<(u32, Var)>,
    /// What it is about besides the number that it is asked of.
    about: Vec<Var>,
    /// Whether it is asked about the first number of the range, whatever else a query is about.
    asks_first: bool,
}

/// How the index of an element depends on the number a property is asked about.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Distance {
    /// The index is the number and this.
    Plus(Var),
    /// The index and the number add up to this.
    Mirror(Var),
    /// In some other way.
    Other,
}

/// An input whose elements are read, and which of them.
pub(super) type Read = (u32, Distance);

/// Whether two numbers are related, the first of them the smaller one.
pub(crate) type Relation = Rc<dyn Fn(&Symbols<'_>, Var, Var) -> Result<Pred, String>>;

/// What holds of any two numbers in `0..to`, because it holds of each and the next.
struct Chain {
    to: Var,
    related: Relation,
    /// The elements that it is about, as for a quantifier.
    reads: Vec<Read>,
}

/// The quantifiers of one run.
#[derive(Default)]
pub(crate) struct Quantifiers {
    /// By the variable that stands for each.
    all: BTreeMap<u32, Rc<Quantifier>>,
    /// Those that say it of each number and the next, of a relation that is transitive.
    chains: BTreeMap<u32, Rc<Chain>>,
    /// The facts about two numbers, by the quantifier and them.
    links: BTreeMap<(u32, u32, u32), Pred>,
    /// The facts made so far, by quantifier and number.
    facts: BTreeMap<(u32, u32), Pred>,
    /// The elements read while a property is looked at.
    log: Vec<(u32, Index)>,
    logging: usize,
    /// The number each property is looked at with first, by how many are being looked at
    /// around it, and how wide it is. Two that then say the same are one.
    probes: BTreeMap<(usize, u8), Var>,
    /// The quantifiers by their range and what they say of the probe.
    same: BTreeMap<(u32, u32, bool, bool, u32), Var>,
}

impl Quantifiers {
    /// What the facts about a variable are about, where it stands for one of these.
    pub(super) fn brings_in(&self, v: u32, reads: &mut dyn FnMut(&[Read]), also: &mut Vec<Var>) {
        let Some(q) = self.all.get(&v) else { return };
        reads(&q.reads);
        for (origin, at) in &q.fixed {
            reads(&[(*origin, Distance::Plus(*at))]);
            also.push(*at);
        }
        also.extend([q.witness, q.range.from, q.range.to]);
        also.extend(&q.about);
        if let Some(chain) = self.chains.get(&v) {
            reads(&chain.reads);
            also.push(chain.to);
        }
    }

    pub(super) fn note_read(&mut self, origin: u32, at: Index) {
        if self.logging > 0 {
            self.log.push((origin, at));
        }
    }
}

/// What a formula mentions: the elements, and the quantifiers.
#[derive(Default, PartialEq)]
pub(super) struct Mentions {
    pub(super) elements: Vec<u32>,
    /// With whether the formula can need it to hold, and whether it can need it not to.
    quantifiers: Vec<(u32, bool, bool)>,
    sums: Vec<u32>,
}

impl<'a> Symbols<'a> {
    /// The number to look at a property with.
    pub(crate) fn probe(&self, width: u8) -> Var {
        let depth = self.quantifiers.borrow().logging;
        let known = self.quantifiers.borrow().probes.get(&(depth, width)).copied();
        known.unwrap_or_else(|| {
            let v = self.hidden(width);
            self.quantifiers.borrow_mut().probes.insert((depth, width), v);
            v
        })
    }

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
        let Range { from, to, closed, signed } = range;
        let key = (from.0.id(), to.0.id(), closed, signed, seen.0.id());
        if let Some(holds) = self.quantifiers.borrow().same.get(&key) {
            return holds.eq_val(1);
        }
        let holds = self.hidden(1);
        let of_probe = |at: Var| smt::variables(&[at.0]).contains(&smt::index(probe));
        let mut fixed = self.read(&self.mentions(seen, &[]).elements);
        fixed.retain(|(_, at)| !of_probe(*at));
        let (witness, reads) = (self.hidden(w), distances(reads, probe));
        let ascii = self.all_ascii(&range, seen, probe, &reads);
        let about = vec![Var(seen.0)];
        let q = Quantifier {
            holds,
            range,
            property,
            witness,
            reads,
            fixed,
            ascii,
            about,
            asks_first: true,
        };
        let mut known = self.quantifiers.borrow_mut();
        known.all.insert(smt::index(holds), Rc::new(q));
        known.same.insert(key, holds);
        holds.eq_val(1)
    }

    /// A property of every number in a range that is true, and that is asked only about where an
    /// element is that a query is about. `reads` are those of `probe`.
    pub(crate) fn of_what_is_read(
        &self,
        range: Range,
        property: Property,
        probe: Var,
        reads: &[(u32, Index)],
    ) -> Pred {
        let (holds, witness) = (self.hidden(1), self.hidden(smt::bits(range.from)));
        let q = Quantifier {
            holds,
            range,
            property,
            witness,
            reads: distances(reads, probe),
            fixed: Vec::new(),
            ascii: Vec::new(),
            about: Vec::new(),
            asks_first: false,
        };
        self.quantifiers.borrow_mut().all.insert(smt::index(holds), Rc::new(q));
        holds.eq_val(1)
    }

    /// The texts of which a property says that a byte is one of ASCII where a character begins.
    /// Then every byte of the range is, and that is what a byte read later has to be told: what
    /// is said of characters says nothing of a byte inside one.
    fn all_ascii(&self, range: &Range, seen: Pred, probe: Var, reads: &[Read]) -> Vec<(u32, Var)> {
        let there = smt::and(seen, range.holds(probe));
        let of_text = reads.iter().filter_map(|(origin, d)| match d {
            Distance::Plus(by) if self.is_of_text(*origin) => Some((*origin, *by)),
            _ => None,
        });
        let is_said = |(origin, by): &(u32, Var)| {
            let byte = self.beside(*origin, Index::of(smt::add(probe, *by)));
            let there = smt::and(there, self.is_text(&[smt::index(byte)]));
            let says = |p| smt::prove(smt::implies(there, p)) == Verdict::Valid;
            let ascii = smt::ult_const(byte, 0x80);
            says(smt::or(ascii, goes_on(byte))) && !says(ascii)
        };
        match range.closed || range.signed || smt::bits(probe) != 64 {
            true => Vec::new(),
            false => of_text.filter(is_said).collect(),
        }
    }

    /// Say of a quantifier that what it says of each number in `0..to` and the next holds of
    /// any two.
    pub(crate) fn chain(&self, quantifier: Pred, to: Var, related: Relation) {
        let probes = [self.hidden(64), self.hidden(64)];
        let look = |cx: &Self| cx.watch(|| related(cx, probes[0], probes[1]));
        let ((seen, reads), _) = self.with_facts(look);
        let known = &mut *self.quantifiers.borrow_mut();
        // One that was written out is none.
        let id = known.all.iter().find(|(_, q)| q.holds.eq_val(1) == quantifier).map(|(id, _)| *id);
        let (Some(id), Ok(_)) = (id, seen) else { return };
        let reads = distances(&reads, probes[0]);
        known.chains.entry(id).or_insert_with(|| Rc::new(Chain { to, related, reads }));
    }

    /// What a formula mentions, and these numbers.
    pub(super) fn mentions(&self, of: Pred, also: &[Var]) -> Mentions {
        let (placed, quantifiers) = (self.placed.borrow(), self.quantifiers.borrow());
        let sums = self.sums.borrow();
        let mut out = Mentions::default();
        for (v, yes, no) in self.needs(of, also) {
            if placed.contains_key(&v) {
                out.elements.push(v);
            }
            if quantifiers.all.contains_key(&v) {
                out.quantifiers.push((v, yes, no));
            }
            if let Some(s) = sums.named(v).filter(|s| !out.sums.contains(s)) {
                out.sums.push(s);
            }
        }
        out
    }

    /// The inputs these are elements of, and at which index. Those that were only looked at
    /// because they are near one of a text are left out.
    pub(super) fn read(&self, elements: &[u32]) -> Vec<(u32, Var)> {
        let bytes = self.bytes.borrow();
        self.places_of(elements.iter().filter(|v| bytes.get(v).is_none_or(|b| b.asked)))
    }

    fn places_of<'v>(&self, elements: impl Iterator<Item = &'v u32>) -> Vec<(u32, Var)> {
        let placed = self.placed.borrow();
        let mut read = Vec::new();
        for v in elements {
            let place = &placed[v].place;
            let (Some(origin), Some(at)) = (origin_of(place), place.at.first()) else { continue };
            if !read.contains(&(origin, at.word())) {
                read.push((origin, at.word()));
            }
        }
        read
    }

    /// Run a property, and take up what it relied on as part of the answer.
    fn ask(&self, q: &Quantifier, at: Var) -> Option<(Pred, Pred)> {
        let outer = self.take_facts();
        let was = self.is_asking.replace(true);
        let holds = (q.property)(self, at);
        self.is_asking.set(was);
        let relied = self.take_facts();
        outer.into_iter().for_each(|f| self.assume(f));
        Some((holds.ok()?, smt::all(&relied)))
    }

    /// The facts about the quantifiers that the query mentions, at the numbers it is about and
    /// where there is one of `also`. The terms of a sum are looked at only where the question
    /// itself is about them, `asked`.
    pub(super) fn instances(
        &self,
        m: &Mentions,
        asked: &[(u32, Var)],
        also: &[(u32, Var)],
        budget: &mut usize,
    ) -> Pred {
        let all: Vec<(Rc<Quantifier>, bool, bool)> = {
            let known = self.quantifiers.borrow();
            let with = |(q, yes, no): &(u32, bool, bool)| (known.all[q].clone(), *yes, *no);
            m.quantifiers.iter().map(with).collect()
        };
        let mut read = self.read(&m.elements);
        for (origin, at) in all.iter().flat_map(|(q, ..)| &q.fixed).chain(also) {
            if !read.contains(&(*origin, *at)) {
                read.push((*origin, *at));
            }
        }
        let mut facts = smt::truth(true);
        for (q, yes, no) in &all {
            let id = smt::index(q.holds);
            let w = smt::bits(q.range.from);
            let holds = q.holds.eq_val(1);
            let mut numbers: Vec<Var> = q.asks_first.then_some(q.range.from).into_iter().collect();
            for (origin, at) in read.iter().filter(|(_, at)| smt::bits(*at) == w) {
                let d = q.reads.iter().filter(|(o, _)| o == origin);
                numbers.extend(d.map(|(_, d)| number_at(*at, *d)));
            }
            if q.reads.is_empty() && q.asks_first {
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
                        _ => {
                            let there = smt::and(holds, within);
                            let ascii = q.ascii.iter().map(|(o, by)| {
                                self.goes_on_as_ascii(
                                    *o,
                                    smt::add(q.range.from, *by),
                                    smt::add(at, *by),
                                )
                            });
                            smt::implies(there, smt::and(p, smt::all(&ascii.collect::<Vec<_>>())))
                        }
                    };
                    let fact = smt::and(fact, relied);
                    self.quantifiers.borrow_mut().facts.insert(key, fact);
                    fact
                });
                facts = smt::and(facts, fact);
            }
            if *yes {
                facts = smt::and(facts, self.links(id, holds, &read, budget));
            }
        }
        // Last, because there are many of them.
        smt::and(facts, self.of_sums(&m.sums, asked, budget))
    }

    /// The facts about two of the elements that a query is about, where they are in order.
    fn links(&self, id: u32, holds: Pred, read: &[(u32, Var)], budget: &mut usize) -> Pred {
        let Some(chain) = self.quantifiers.borrow().chains.get(&id).cloned() else {
            return smt::truth(true);
        };
        let mut numbers: Vec<Var> = Vec::new();
        for (origin, at) in read {
            for (_, d) in chain.reads.iter().filter(|(o, _)| o == origin) {
                let at = number_at(*at, *d);
                if !numbers.contains(&at) {
                    numbers.push(at);
                }
            }
        }
        let mut facts = smt::truth(true);
        for &i in &numbers {
            for &j in numbers.iter().filter(|j| **j != i) {
                let key = (id, i.0.id(), j.0.id());
                let known = self.quantifiers.borrow().links.get(&key).copied();
                let fact = known.unwrap_or_else(|| {
                    let within = smt::and(smt::ult(i, j), smt::ult(j, chain.to));
                    if *budget == 0 || smt::truth_of(within) == Some(false) {
                        return smt::truth(true);
                    }
                    *budget -= 1;
                    let (p, relied) = self.with_facts(|cx| (chain.related)(cx, i, j));
                    let fact = p.map_or(smt::truth(true), |p| {
                        smt::and(smt::implies(smt::and(holds, within), p), relied)
                    });
                    self.quantifiers.borrow_mut().links.insert(key, fact);
                    fact
                });
                facts = smt::and(facts, fact);
            }
        }
        facts
    }

    /// Whether something cannot be, as far as a few facts about it tell. This is for a path
    /// that is not worth following: what holds there is proved with all of them.
    pub(crate) fn is_ruled_out(&self, question: Pred, ask: &dyn Fn(Pred) -> Option<bool>) -> bool {
        self.cannot_be(question, ask, FEW_ROUNDS, true) == Some(true)
    }

    /// Whether something cannot be, as far as all facts about it tell that [`Self::decide`]
    /// uses. `ask` says whether what it is given can be, and `None` where it gave up.
    pub(crate) fn is_never(
        &self,
        question: Pred,
        ask: &dyn Fn(Pred) -> Option<bool>,
    ) -> Option<bool> {
        self.cannot_be(question, ask, ROUNDS, false)
    }

    fn cannot_be(
        &self,
        question: Pred,
        ask: &dyn Fn(Pred) -> Option<bool>,
        rounds: usize,
        soon: bool,
    ) -> Option<bool> {
        // A property that runs a closure has questions of its own on the way. If those needed what
        // the property is asked for, they would never end.
        let rounds = if self.is_asking.get() { 0 } else { rounds };
        let never = |part| self.all_cannot_be(part, ask, rounds);
        self.is_a_part_never(question, rounds, soon, &never)
    }

    /// The same of what is all about the same.
    fn all_cannot_be(
        &self,
        question: Pred,
        ask: &dyn Fn(Pred) -> Option<bool>,
        rounds: usize,
    ) -> Option<bool> {
        let ask = |known| ask(smt::and(question, known));
        let is_found = |v: &Option<bool>| *v == Some(true);
        let ask = &|known| self.where_they_agree(question, known, &ask, &is_found, &smt::held);
        self.put_off.set(false);
        let mut known = smt::truth(true);
        let mut budget = MAX_INSTANCES;
        for round in 0..=rounds {
            let can = ask(known)?;
            if !can || round == rounds || self.has_no_facts() {
                return Some(!can);
            }
            let (more, m) = self.agree(question, known);
            let facts = self.instances(&m, &self.read(&m.elements), &[], &mut budget);
            let (more, _) = self.agree(question, smt::and(more, facts));
            if more == known {
                return Some(false);
            }
            known = more;
        }
        Some(false)
    }

    /// The numbers at which the quantifiers that a question can need to fail do so.
    fn witnesses(&self, m: &Mentions) -> BTreeSet<u32> {
        let known = self.quantifiers.borrow();
        let failing = m.quantifiers.iter().filter(|(.., no)| *no);
        failing.map(|(q, ..)| smt::index(known.all[q].witness)).collect()
    }

    /// Whether there is nothing to add to any question.
    fn has_no_facts(&self) -> bool {
        !self.can_meet.get()
            && self.quantifiers.borrow().all.is_empty()
            && self.sums.borrow().is_empty()
            && self.bytes.borrow().is_empty()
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
        let is_found = |v: &Verdict| !settled(v) && *v != Verdict::Unknown;
        let number = |i: u32| smt::found(i).unwrap_or(0);
        let ask = &|known| self.where_they_agree(question, known, ask, &is_found, &number);
        self.put_off.set(false);
        let mut known = smt::truth(true);
        // Most questions need no facts at all.
        let mut answer = ask(known);
        if settled(&answer) || answer == Verdict::Unknown {
            return answer;
        }
        if self.has_no_facts() {
            return self.short(question, known, ask, settled, answer);
        }
        let mut budget = MAX_INSTANCES;
        // Whether the answer is one for which was looked after what is put off. That is not said in
        // `more`, so there can be nothing new in it and still something to ask for.
        let mut looked = false;
        let (mut more, mut m) = self.agree(question, known);
        let mut asked = self.read(&m.elements);
        let witnesses = self.witnesses(&m);
        for round in 0..ROUNDS {
            let facts = self.instances(&m, &asked, &[], &mut budget);
            (more, m) = self.agree(question, smt::and(more, facts));
            if round == 0 && !m.sums.is_empty() {
                // Where what the question says of each is wrong is something it is about too.
                let there = |at: Var| smt::variables(&[at.0]).iter().any(|v| witnesses.contains(v));
                let more = self.read(&m.elements).into_iter().filter(|(_, at)| there(*at));
                asked.extend(more);
            }
            if more == known && self.put_off.get() == looked {
                break;
            }
            looked = self.put_off.get();
            match ask(more) {
                v if settled(&v) => return v,
                // With all these facts it is too hard, or more than fits. What was found
                // before leaves some of them out, so it is only where to look for an input.
                Verdict::Unknown => return self.confirm(question, known, ask, settled),
                v => (known, answer) = (more, v),
            }
        }
        if m.quantifiers.is_empty() && m.sums.is_empty() {
            return self.short(question, known, ask, settled, answer);
        }
        let more = self.with_those_before(question, known, m, ask, settled, &mut budget);
        more.unwrap_or_else(|| self.confirm(question, known, ask, settled))
    }

    /// The answer where the properties are asked about the byte before each of a text too, if that
    /// settles it. Whether a character begins at a place is told by the byte before: there is one
    /// after each that is a character by itself.
    fn with_those_before(
        &self,
        question: Pred,
        mut known: Pred,
        mut m: Mentions,
        ask: &dyn Fn(Pred) -> Verdict,
        settled: &dyn Fn(&Verdict) -> bool,
        budget: &mut usize,
    ) -> Option<Verdict> {
        for _ in 0..ROUNDS {
            let bytes = self.bytes.borrow();
            let is_before = |v: &&u32| bytes.get(v).is_some_and(|b| !b.asked && b.is_before);
            let before = self.places_of(m.elements.iter().filter(is_before));
            drop(bytes);
            if before.is_empty() {
                return None;
            }
            let facts = self.instances(&m, &self.read(&m.elements), &before, budget);
            let (more, next) = self.agree(question, smt::and(known, facts));
            if more == known {
                return None;
            }
            match ask(more) {
                v if settled(&v) => return Some(v),
                Verdict::Unknown => return None,
                _ => (known, m) = (more, next),
            }
        }
        None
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
            about.binary_search(&i).is_ok() && smt::found(i).is_some_and(|n| n > SMALL.into())
        };
        if lengths.iter().find(long).is_none() {
            return answer;
        }
        for most in [SMALL, SMALL * 8] {
            let few = lengths.iter().filter(|v| about.contains(&smt::index(**v)));
            let few = few.fold(known, |all, v| smt::and(all, smt::ule_const(*v, most.into())));
            match ask(few) {
                v if settled(&v) || v == Verdict::Unknown => {}
                v => return v,
            }
        }
        ask(known)
    }

    /// Search for an input again with every quantifier and every sum written out: first for
    /// the sizes that the engine comes up with, and then for all of the smallest. There is
    /// none of any size when there is none of these, and the question leaves no others.
    fn confirm(
        &self,
        question: Pred,
        known: Pred,
        ask: &dyn Fn(Pred) -> Verdict,
        settled: &dyn Fn(&Verdict) -> bool,
    ) -> Verdict {
        let about = self.agree(question, known).1;
        let no_longer = |most: u64| {
            let ranges = about.quantifiers.iter();
            let ranges = ranges.map(|(q, ..)| self.quantifiers.borrow().all[q].range.at_most(most));
            let sums = about.sums.iter().map(|s| smt::ule_const(self.terms(*s), most.into()));
            smt::all(&ranges.chain(sums).collect::<Vec<Pred>>())
        };
        // Longer ones only where there is nothing among the short ones.
        let (mut most, mut small) = (SMALL, no_longer(SMALL));
        // What is left when the sizes that were tried are not it.
        let mut left = known;
        for _ in 0..TRIES {
            let mut near = smt::and(left, small);
            let mut v = ask(near);
            if settled(&v) && most == SMALL {
                (most, small) = (SPELLED_OUT, no_longer(SPELLED_OUT));
                near = smt::and(left, small);
                v = ask(near);
            }
            if settled(&v) || v == Verdict::Unknown {
                return Verdict::Unknown;
            }
            // Read now: a property can ask the engine something of its own.
            let input: BTreeMap<u32, u128> = {
                let all = smt::variables(&[question.0, near.0]);
                all.into_iter().filter_map(|i| Some((i, smt::found(i)?))).collect()
            };
            let number = |t: Var| smt::evaluate(t, |i| input.get(&i).copied());
            let Some((exact, sizes)) = self.written_out(question, known, &number, most) else {
                break;
            };
            match ask(exact) {
                v if settled(&v) => left = smt::and(left, smt::not(sizes)),
                Verdict::Unknown => break,
                v => return self.short(question, exact, ask, settled, v),
            }
            match ask(left) {
                v if settled(&v) => return v,
                _ => {}
            }
        }
        let Some((exact, sizes)) = self.written_out(question, known, &|_| None, SMALLEST) else {
            return Verdict::Unknown;
        };
        match ask(exact) {
            v if settled(&v) => match ask(smt::and(left, smt::not(sizes))) {
                v if settled(&v) => v,
                _ => Verdict::Unknown,
            },
            v => v,
        }
    }

    /// What is known, with all that the question depends on written out, and the sizes that
    /// this takes for given. `number` gives a size, and where it has none it is any up to
    /// `most`.
    fn written_out(
        &self,
        question: Pred,
        known: Pred,
        number: &dyn Fn(Var) -> Option<u128>,
        most: u64,
    ) -> Option<(Pred, Pred)> {
        let mut done: BTreeSet<u32> = BTreeSet::new();
        let (mut exact, mut sizes) = (known, smt::truth(true));
        let mut left = MAX_SPELLED;
        loop {
            let (more, m) = self.agree(question, exact);
            exact = more;
            let before = done.len();
            for &id in m.sums.iter().filter(|s| !done.contains(s)) {
                let terms = self.terms(id);
                let (n, size, spelled) = match number(terms) {
                    Some(k) => {
                        let n = u64::try_from(k).ok().filter(|n| *n <= most * 2)?;
                        (n, smt::eq_const(terms, k), self.spelled(id, n)?)
                    }
                    None => {
                        (most, smt::ule_const(terms, most.into()), self.spelled_up_to(id, most)?)
                    }
                };
                left = left.checked_sub(n as usize)?;
                sizes = smt::and(sizes, size);
                exact = smt::and(exact, smt::and(size, spelled));
            }
            for &(id, ..) in m.quantifiers.iter().filter(|q| !done.contains(&q.0)) {
                let q = self.quantifiers.borrow().all[&id].clone();
                let Range { from, to, .. } = q.range;
                let (members, size) = match (number(from), number(to)) {
                    (Some(a), Some(b)) => {
                        let size = smt::and(smt::eq_const(from, a), smt::eq_const(to, b));
                        (q.range.members(a, b, most * 2)?, size)
                    }
                    _ => {
                        let w = smt::bits(from);
                        let nth = |k: u64| smt::add(from, smt::word(k.into(), w));
                        ((0..most).map(nth).collect(), q.range.at_most(most))
                    }
                };
                left = left.checked_sub(members.len())?;
                let mut all = smt::truth(true);
                let mut relied = size;
                for i in members {
                    let (p, facts) = self.ask(&q, i)?;
                    all = smt::and(all, smt::implies(q.range.holds(i), p));
                    relied = smt::and(relied, facts);
                }
                sizes = smt::and(sizes, size);
                let spelled = smt::iff(q.holds.eq_val(1), all);
                exact = smt::and(exact, smt::and(relied, spelled));
            }
            done.extend(&m.sums);
            done.extend(m.quantifiers.iter().map(|q| q.0));
            if done.len() == before {
                return Some((exact, sizes));
            }
        }
    }
}

/// The number that a property is asked about where it reads the element at an index.
pub(super) fn number_at(at: Var, d: Distance) -> Var {
    match d {
        Distance::Plus(by) => smt::sub(at, by),
        Distance::Mirror(sum) => smt::sub(sum, at),
        Distance::Other => at,
    }
}

/// How the elements that were read depend on `probe`, for those that do.
pub(super) fn distances(reads: &[(u32, Index)], probe: Var) -> Vec<Read> {
    let mut out = Vec::new();
    for (origin, at) in reads {
        let Index::Sym(at) = at else { continue };
        if let Some(d) = distance(*at, probe).filter(|d| !out.contains(&(*origin, *d))) {
            out.push((*origin, d));
        }
    }
    out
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
