//! That elements at equal indices are equal.
//!
//! Every two elements of one input can be the same one, so there is a fact for each pair of
//! them. For a few that is said at once. A question about a text is soon about hundreds of its
//! bytes, though, and then nearly none of the tens of thousands of facts matter: an input is
//! looked for without them, and only what it gets wrong is said. The input that is left in the
//! end is right about all of them, and where there is none, there is none with more facts.

use crate::mir::exec::quantifier::Mentions;
use crate::mir::exec::symbols::{Placed, Symbols};
use crate::mir::exec::value::Index;
use crate::smt::{self, Pred, Var};
use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};

/// For how many pairs it is said at once.
const AT_ONCE: usize = 512;
/// How many inputs are looked at before it is said for all of them after all.
const LOOKS: usize = 64;

/// What was said of two elements because an input had it wrong, by their variables.
pub(super) type Learnt = BTreeMap<(u32, u32), Pred>;

/// The elements by what they are elements of, those whose index is a number apart.
struct Groups<'p> {
    fixed: BTreeMap<(&'p str, Vec<u64>), &'p Placed>,
    others: BTreeMap<&'p str, Vec<&'p Placed>>,
    /// Two at the same number.
    same: Vec<(&'p Placed, &'p Placed)>,
}

impl<'p> Groups<'p> {
    fn of(elements: impl Iterator<Item = &'p Placed>) -> Groups<'p> {
        let mut out = Groups { fixed: BTreeMap::new(), others: BTreeMap::new(), same: Vec::new() };
        for p in elements {
            let numbers = p.place.at.iter().map(|i| match i {
                Index::At(k) => Some(*k),
                Index::Sym(_) => None,
            });
            match numbers.collect::<Option<Vec<_>>>() {
                Some(at) => match out.fixed.entry((&p.place.shape, at)) {
                    Entry::Occupied(one) => out.same.push((p, one.get())),
                    Entry::Vacant(free) => _ = free.insert(p),
                },
                None => out.others.entry(&p.place.shape).or_default().push(p),
            }
        }
        out
    }

    /// Those of one input whose index is a number.
    fn numbered(&self, shape: &'p str) -> impl Iterator<Item = &'p Placed> {
        let all = self.fixed.range((shape, Vec::new())..);
        all.take_while(move |((s, _), _)| *s == shape).map(|(_, p)| *p)
    }

    /// Every two that can be the same one, for as long as `f` wants more. Of two whose indices
    /// are numbers that is known, and there can be hundreds of those.
    fn each_pair(&self, mut f: impl FnMut(&'p Placed, &'p Placed) -> bool) -> bool {
        self.same.iter().all(|(a, b)| f(a, b))
            && self.others.iter().all(|(shape, group)| {
                let numbered: Vec<&Placed> = self.numbered(shape).collect();
                group
                    .iter()
                    .enumerate()
                    .all(|(i, a)| numbered.iter().chain(&group[..i]).all(|b| f(a, b)))
            })
    }

    /// That they are equal, for each two.
    fn agree(&self) -> Pred {
        let mut all = smt::truth(true);
        self.each_pair(|a, b| {
            all = smt::and(all, agree(a, b));
            true
        });
        all
    }

    /// Whether there are more pairs than this.
    fn has_more_than(&self, most: usize) -> bool {
        let mut left = most;
        !self.each_pair(|_, _| {
            let more = left > 0;
            left = left.saturating_sub(1);
            more
        })
    }
}

/// That two elements are equal where their indices are.
fn agree(a: &Placed, b: &Placed) -> Pred {
    let mut same = smt::truth(true);
    for (x, y) in a.place.at.iter().zip(&b.place.at) {
        match (x, y) {
            (Index::At(x), Index::At(y)) if x == y => {}
            (Index::At(_), Index::At(_)) => return smt::truth(true),
            (x, y) => same = smt::and(same, smt::eq(x.word(), y.word())),
        }
    }
    smt::implies(same, smt::eq(a.var, b.var))
}

impl Symbols<'_> {
    /// What is known, that equal elements are equal, since an index can be an element itself, and
    /// that a text is one.
    pub(super) fn agree(&self, question: Pred, mut known: Pred) -> (Pred, Mentions) {
        let mut m = self.mentions(smt::and(question, known), &[]);
        loop {
            let (agreement, put_off) = self.agreement(&m.elements);
            known = smt::and(known, smt::and(agreement, self.is_text(&m.elements)));
            // What was not said is about the indices.
            let also = if put_off { self.indices(&m.elements) } else { Vec::new() };
            self.put_off.set(self.put_off.get() || put_off);
            let more = self.mentions(smt::and(question, known), &also);
            if more.elements == m.elements {
                return (known, more);
            }
            m = more;
        }
    }

    /// That equal indices have equal elements, for every two of these. Where there are many,
    /// only for those that an input had wrong, and whether that is so.
    fn agreement(&self, elements: &[u32]) -> (Pred, bool) {
        let placed = self.placed.borrow();
        let groups = Groups::of(elements.iter().map(|v| &placed[v]));
        if !groups.has_more_than(AT_ONCE) {
            return (groups.agree(), false);
        }
        let mentioned: BTreeSet<&u32> = elements.iter().collect();
        let learnt = self.learnt.borrow();
        let learnt =
            learnt.iter().filter(|((a, b), _)| mentioned.contains(a) && mentioned.contains(b));
        (learnt.fold(smt::truth(true), |all, (_, fact)| smt::and(all, *fact)), true)
    }

    /// The indices of these elements that are not just a number.
    fn indices(&self, elements: &[u32]) -> Vec<Var> {
        let placed = self.placed.borrow();
        let mut out = BTreeMap::new();
        for i in elements.iter().flat_map(|v| &placed[v].place.at) {
            if let Index::Sym(at) = i {
                out.insert(at.0.id(), *at);
            }
        }
        out.into_values().collect()
    }

    /// Ask what `ask` does, and again with what the input gets wrong for as long as it has two
    /// elements that are the same one and not equal. `number` is what a variable is in the input
    /// that was found last.
    pub(super) fn where_they_agree<V>(
        &self,
        question: Pred,
        mut known: Pred,
        ask: &dyn Fn(Pred) -> V,
        is_found: &dyn Fn(&V) -> bool,
        number: &dyn Fn(u32) -> u128,
    ) -> V {
        for looked in 0.. {
            let answer = ask(known);
            if !self.put_off.get() || !is_found(&answer) {
                return answer;
            }
            let mut elements = self.mentions(smt::and(question, known), &[]).elements;
            loop {
                let of_indices = self.mentions(smt::truth(true), &self.indices(&elements)).elements;
                let before = elements.len();
                elements.extend(of_indices);
                elements.sort_unstable();
                elements.dedup();
                if elements.len() == before {
                    break;
                }
            }
            let wrong = self.wrong_in(&elements, number, looked >= LOOKS);
            if smt::truth_of(wrong) == Some(true) {
                return answer;
            }
            known = smt::and(known, wrong);
        }
        unreachable!("all of it is said in the end")
    }

    /// That those of these elements are equal which an input has at the same index and which
    /// are not equal in it. For all that can be the same one, if there are any and it is `all`
    /// that is wanted.
    fn wrong_in(&self, elements: &[u32], number: &dyn Fn(u32) -> u128, all: bool) -> Pred {
        let placed = self.placed.borrow();
        let mut learnt = self.learnt.borrow_mut();
        let mut seen: BTreeMap<(&str, Vec<Option<u128>>), &Placed> = BTreeMap::new();
        let mut wrong = smt::truth(true);
        let value = |v: Var| smt::evaluate(v, |i| Some(number(i)));
        for p in elements.iter().map(|v| &placed[v]) {
            let at = p.place.at.iter().map(|i| match i {
                Index::At(k) => Some((*k).into()),
                Index::Sym(at) => value(*at),
            });
            match seen.entry((&p.place.shape, at.collect())) {
                Entry::Vacant(free) => _ = free.insert(p),
                Entry::Occupied(one) if value(one.get().var) != value(p.var) => {
                    let one = *one.get();
                    let fact = agree(p, one);
                    learnt.insert((smt::index(p.var), smt::index(one.var)), fact);
                    wrong = smt::and(wrong, fact);
                }
                Entry::Occupied(_) => {}
            }
        }
        if all && smt::truth_of(wrong) != Some(true) {
            let groups = Groups::of(elements.iter().map(|v| &placed[v]));
            return smt::and(wrong, groups.agree());
        }
        wrong
    }
}
