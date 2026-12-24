//! What is said about whole numbers, and what follows from it about each.

use crate::smt::linear::NEAR;
use crate::smt::linear::sum::{Atom, Room, Sum, div_up, gcd};
use crate::smt::term::Id;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::vec::Vec;

/// How often one statement is looked at after something about its atoms changed. Two that push
/// each other on by one at a time would not end.
const LOOKS: u8 = 12;

/// What number an atom stands for.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Is {
    /// The term.
    Term(Id),
    /// The sum divided by the number, rounded down.
    Over(Sum, i128),
    /// 1 where the sum is at most zero, and 0 elsewhere.
    Holds(Sum),
    Product(Atom, Atom),
}

/// Statements that are true together, or [`System::wrong`].
#[derive(Default)]
pub(in crate::smt) struct System {
    pub(super) rooms: Vec<Room>,
    /// Each of these is at most zero.
    pub(super) says: Vec<Sum>,
    /// The statements that an atom is in.
    pub(super) about: Vec<Vec<u32>>,
    /// The most that is known of the atoms of a statement, without the number that is added.
    most: BTreeMap<Vec<(Atom, i128)>, i128>,
    /// What each atom is.
    pub(super) is: Vec<Is>,
    /// The number of each atom where the search for a point begins, if that is known.
    pub(super) begin: Vec<i128>,
    /// The number of each atom at a point where all of them are true.
    pub(super) found: Option<Vec<i128>>,
    /// They cannot all be true.
    pub(super) wrong: bool,
    queue: VecDeque<u32>,
}

impl System {
    pub(super) fn atom(&mut self, room: Room, is: Is) -> Atom {
        debug_assert!(room.0 <= room.1);
        self.is.push(is);
        self.rooms.push(room);
        self.about.push(Vec::new());
        self.rooms.len() as Atom - 1
    }

    /// From where to where a sum can be. That `a <= b` was said tells about `b - a` what the
    /// rooms of the two do not.
    pub(super) fn room(&self, s: &Sum) -> Option<Room> {
        let (mut least, mut most) = s.room(&self.rooms)?;
        if s.of.len() > 1 {
            let mut parts = Sum { of: s.of.clone(), plus: 0 };
            let each = s.of.iter().fold(0, |g, (_, n)| gcd(g, *n));
            parts.tighten();
            let ends = |p: i128| p.checked_mul(each)?.checked_add(s.plus);
            if let Some(end) = self.most.get(&parts.of).and_then(|m| ends(*m)) {
                most = most.min(end);
            }
            parts.of.iter_mut().for_each(|(_, n)| *n = n.wrapping_neg());
            let other = self.most.get(&parts.of).and_then(|m| ends(m.checked_neg()?));
            if let Some(end) = other {
                least = least.max(end);
            }
        }
        // What contradicts itself is found where it is said.
        Some((least, most)).filter(|(least, most)| least <= most).or(s.room(&self.rooms))
    }

    /// Begin where the terms have some numbers. `None` where one does not fit.
    pub(super) fn begin_at(&mut self, value: &dyn Fn(Id) -> Option<u128>) -> Option<()> {
        self.begin.clear();
        for is in &self.is {
            let number = |x: &Atom| self.begin[*x as usize];
            let of = |s: &Sum| {
                let mut parts = s.of.iter().map(|(x, n)| number(x).checked_mul(*n));
                parts.try_fold(s.plus, |sum, n| sum.checked_add(n?))
            };
            let n = match is {
                Is::Term(id) => i128::try_from(value(*id)?).ok()?,
                Is::Over(s, by) => of(s)?.div_euclid(*by),
                Is::Holds(s) => i128::from(of(s)? <= 0),
                Is::Product(x, y) => number(x).checked_mul(number(y))?,
            };
            self.begin.push(n);
        }
        Some(())
    }

    /// The statements that are about the atoms of a sum, then those about the atoms of these,
    /// and so on until there are enough.
    pub(super) fn near(&self, sum: &Sum) -> Vec<u32> {
        let (mut out, mut seen) = (Vec::new(), BTreeSet::new());
        let mut atoms: VecDeque<Atom> = sum.of.iter().map(|(x, _)| *x).collect();
        let mut met: BTreeSet<Atom> = atoms.iter().copied().collect();
        while let Some(x) = atoms.pop_front() {
            for &i in self.about[x as usize].iter().rev() {
                if out.len() == NEAR {
                    return out;
                }
                if seen.insert(i) {
                    out.push(i);
                    let new = self.says[i as usize].of.iter().map(|(y, _)| *y);
                    atoms.extend(new.filter(|y| met.insert(*y)));
                }
            }
        }
        out
    }

    /// Add that a sum is at most zero. One that did not fit into numbers says nothing.
    pub(super) fn say(&mut self, sum: Option<Sum>) {
        let Some(mut sum) = sum else { return };
        let Some((least, most)) = self.room(&sum) else { return };
        if most <= 0 {
            return;
        }
        if least > 0 {
            self.wrong = true;
            return;
        }
        sum.tighten();
        if let (true, Some(most)) = (sum.of.len() > 1, sum.plus.checked_neg()) {
            let known = self.most.entry(sum.of.clone()).or_insert(most);
            *known = most.min(*known);
        }
        let this = self.says.len() as u32;
        sum.of.iter().for_each(|(x, _)| self.about[*x as usize].push(this));
        self.says.push(sum);
        self.queue.push_back(this);
    }

    /// Narrow the room of each atom as far as single statements tell.
    pub(super) fn settle(&mut self) {
        let mut looks = std::vec![0; self.says.len()];
        while let Some(i) = self.queue.pop_front() {
            if self.wrong {
                break;
            }
            let look: &mut u8 = &mut looks[i as usize];
            if *look < LOOKS {
                *look += 1;
                self.narrow(i);
            }
        }
        self.queue.clear();
    }

    /// The same after a guess about one atom.
    pub(super) fn guess(&mut self, x: Atom, room: Room) {
        self.rooms[x as usize] = room;
        self.queue.extend(&self.about[x as usize]);
        self.settle();
    }

    fn narrow(&mut self, i: u32) {
        let sum = &self.says[i as usize];
        let Some((least, _)) = sum.room(&self.rooms) else { return };
        if least > 0 {
            self.wrong = true;
            return;
        }
        for &(x, n) in &sum.of {
            let (from, to) = self.rooms[x as usize];
            // What is left for this one when all others are as small as they can be. As this one
            // is part of what fitted, so does that.
            let own = if n > 0 { from * n } else { to * n };
            let Some(left) = own.checked_sub(least) else { continue };
            let (from, to) = match n > 0 {
                true => (from, to.min(left.div_euclid(n))),
                false => match (left.checked_neg(), n.checked_neg()) {
                    (Some(left), Some(n)) => (from.max(div_up(left, n)), to),
                    _ => continue,
                },
            };
            if (from, to) != self.rooms[x as usize] {
                if from > to {
                    self.wrong = true;
                    return;
                }
                self.rooms[x as usize] = (from, to);
                self.queue.extend(&self.about[x as usize]);
            }
        }
    }
}
