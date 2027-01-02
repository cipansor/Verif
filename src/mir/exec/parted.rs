//! The parts of a question that have nothing to do with each other.
//!
//! Whether a path can be taken is asked at each step of it, and each time of all that is known by
//! then. Most of that has nothing to do with what is new. Where no input is in two parts of it,
//! there is an input for all of them exactly when there is one for each, and each was asked about
//! before but the one that the new condition is in.
//!
//! A part says less than the whole, so where it cannot be the whole cannot either, whatever ties
//! them together. What is not seen to tie two parts can only leave open what could have been told.

use crate::mir::exec::quantifier::Read;
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::{Index, Place};
use crate::smt::{self, Pred, Var};
use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// Something that two conditions are both about.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Tie {
    Input(u32),
    /// The elements of an origin. Two of them can be the same one.
    Elements(u32),
}

/// An input, whether a condition can need it to be true, and whether to be false.
type Need = (u32, bool, bool);

/// A part of a question, by the numbers of its conditions, and how far it was looked at.
type Part = (Vec<u32>, usize);

/// What was found out about the parts of the questions of one run.
#[derive(Default)]
pub(super) struct Parts {
    /// What each condition is about.
    ties: BTreeMap<u32, Rc<[Tie]>>,
    /// The inputs that each condition depends on.
    needs: BTreeMap<u32, Rc<[Need]>>,
    /// Whether there is no input for a part.
    never: BTreeMap<Part, bool>,
    /// The parts for which that was too hard to tell soon.
    hard: BTreeSet<Part>,
}

/// The origin that the element at a place is one of, or is somewhere inside of one of.
pub(super) fn origin_of(place: &Place) -> Option<u32> {
    place.shape.split('[').next()?.parse().ok()
}

impl Symbols<'_> {
    /// Whether a part of this cannot be, which `never` tells of each that was not asked about so
    /// far. `None` where it gave up on one, and none of the others is a no. It is not asked twice
    /// about a hard one where it is to be answered `soon`.
    pub(super) fn is_a_part_never(
        &self,
        question: Pred,
        rounds: usize,
        soon: bool,
        never: &dyn Fn(Pred) -> Option<bool>,
    ) -> Option<bool> {
        let (mut open, mut all) = (Vec::new(), Some(false));
        for part in self.parts(question) {
            let key = (part.iter().map(|p| p.0.id()).collect(), rounds);
            match self.parted.borrow().never.get(&key) {
                Some(true) => return Some(true),
                Some(false) => {}
                None if soon && self.parted.borrow().hard.contains(&key) => all = None,
                None => open.push((key, part)),
            }
        }
        // What came last is what is new.
        for (key, part) in open.into_iter().rev() {
            let answer = never(smt::all(&part));
            let mut known = self.parted.borrow_mut();
            match answer {
                Some(answer) => _ = known.never.insert(key, answer),
                None if soon => _ = known.hard.insert(key),
                None => {}
            }
            match answer {
                Some(true) => return answer,
                Some(false) => {}
                None => all = None,
            }
        }
        all
    }

    /// The inputs that a formula and these numbers depend on, as [`smt::needs`] has them. Most of
    /// the conditions of a path were looked at for the question before.
    pub(super) fn needs(&self, of: Pred, also: &[Var]) -> Vec<Need> {
        let mut all = if also.is_empty() { Vec::new() } else { smt::needs(smt::truth(true), also) };
        for condition in smt::conjuncts(of) {
            let id = condition.0.id();
            let known = self.parted.borrow().needs.get(&id).cloned();
            let needs = known.unwrap_or_else(|| {
                let needs: Rc<[Need]> = smt::needs(condition, &[]).into();
                self.parted.borrow_mut().needs.insert(id, needs.clone());
                needs
            });
            all.extend_from_slice(&needs);
        }
        // What was made last comes first.
        all.sort_unstable_by(|a, b| b.cmp(a));
        all.dedup_by(|b, a| {
            let is_same = a.0 == b.0;
            if is_same {
                (a.1, a.2) = (a.1 | b.1, a.2 | b.2);
            }
            is_same
        });
        all
    }

    /// The conditions that have to hold for this to, those together that are about the same.
    fn parts(&self, question: Pred) -> Vec<Vec<Pred>> {
        let mut conditions = smt::conjuncts(question);
        if conditions.is_empty() {
            conditions.push(question);
        }
        // For each the first one that it has to do with, which is itself for one of each part.
        let mut first: Vec<usize> = (0..conditions.len()).collect();
        fn root(first: &mut [usize], mut i: usize) -> usize {
            while first[i] != i {
                first[i] = first[first[i]];
                i = first[i];
            }
            i
        }
        let mut by: BTreeMap<Tie, usize> = BTreeMap::new();
        for (i, condition) in conditions.iter().enumerate() {
            for tie in self.ties(*condition).iter() {
                match by.entry(*tie) {
                    Entry::Vacant(free) => _ = free.insert(i),
                    Entry::Occupied(other) => {
                        let (a, b) = (root(&mut first, *other.get()), root(&mut first, i));
                        first[a.max(b)] = a.min(b);
                    }
                }
            }
        }
        let mut parts: BTreeMap<usize, Vec<Pred>> = BTreeMap::new();
        for (i, condition) in conditions.into_iter().enumerate() {
            parts.entry(root(&mut first, i)).or_default().push(condition);
        }
        parts.into_values().collect()
    }

    /// What a condition is about: its inputs, and all that the facts about them can bring in.
    fn ties(&self, condition: Pred) -> Rc<[Tie]> {
        let id = condition.0.id();
        if let Some(known) = self.parted.borrow().ties.get(&id) {
            return known.clone();
        }
        let mut ties: BTreeSet<Tie> = BTreeSet::new();
        let mut left = smt::variables(&[condition.0]);
        while let Some(v) = left.pop() {
            if !ties.insert(Tie::Input(v)) {
                continue;
            }
            let (origins, also) = self.brings_in(v);
            left.extend(smt::variables(&also.iter().map(|v| v.0).collect::<Vec<_>>()));
            for origin in origins {
                if ties.insert(Tie::Elements(origin)) && self.is_of_text(origin) {
                    left.extend(smt::variables(&[self.length_of(origin).0]));
                }
            }
        }
        let ties: Rc<[Tie]> = ties.into_iter().collect();
        self.parted.borrow_mut().ties.insert(id, ties.clone());
        ties
    }

    /// The origins whose elements the facts about an input are about, and the numbers that are in
    /// them.
    fn brings_in(&self, v: u32) -> (Vec<u32>, Vec<Var>) {
        let (mut origins, mut also) = (Vec::new(), Vec::new());
        if let Some(p) = self.placed.borrow().get(&v) {
            origins.extend(origin_of(&p.place));
            also.extend(p.place.at.iter().filter_map(|i| match i {
                Index::Sym(at) => Some(*at),
                Index::At(_) => None,
            }));
        }
        let mut reads = |of: &[Read]| origins.extend(of.iter().map(|(o, _)| *o));
        self.quantifiers.borrow().brings_in(v, &mut reads, &mut also);
        self.sums.borrow().brings_in(v, &mut reads, &mut also);
        let inside: Vec<u32> = origins.iter().filter_map(|o| self.origin_around(*o)).collect();
        origins.extend(inside);
        (origins, also)
    }
}
