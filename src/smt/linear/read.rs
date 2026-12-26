//! Terms as sums of whole numbers.
//!
//! A word is a number from zero on, and a sum of two words is the sum of the two numbers less
//! 2^w where it wrapped. How often it wrapped is an atom of its own, which is zero in most
//! cases, and then the word is just the sum. In the same way a remainder is what a quotient
//! leaves, a signed number is the word less 2^w for its sign, and a condition is 0 or 1. There
//! is no number here for 2^128. A word of that many bits that may have wrapped is only known as
//! what it would be if it had not, and a comparison with it looks at the sign of that first.
//!
//! Everything that is said here is true for each input for which the facts are. It may say too
//! little, and `tests/linear.rs` checks with numbers that it does not say too much.

use crate::smt::arena::{Terms, mask};
use crate::smt::linear::sum::{Atom, Room, Sum};
use crate::smt::linear::system::{Is, System};
use crate::smt::term::{FIRST, Id, Op};
use std::collections::{BTreeMap, BTreeSet};
use std::vec::Vec;

/// A longer sum gets an atom.
const LONGEST: usize = 24;
/// The most parts that a product of two sums is written out in.
const PARTS: usize = 9;
/// With more atoms than this, nothing more is said about terms.
const MOST: usize = 1 << 15;
/// A word that wraps further than this below zero is not looked at.
const FAR: i128 = 1 << 126;
/// Of more constants than this it is not read when a term is which. The number of the first bit that
/// is set in a word is one of 65, and that it is less than 64 follows from there being one.
const TABLE: usize = 65;
/// How many steps of the search for a point are taken while reading.
const ASKING: u32 = 6000;

/// A sum, and from where to where it can be. That is not always seen from the sum itself: a
/// remainder is `x - 60 * q`, and below 60.
#[derive(Clone, Debug)]
struct Part {
    sum: Sum,
    room: Room,
}

impl Part {
    fn number(n: i128) -> Part {
        Part { sum: Sum::number(n), room: (n, n) }
    }

    /// One that is 0 or 1.
    fn condition(sum: Sum) -> Part {
        Part { sum, room: (0, 1) }
    }

    /// `self + other * n`
    fn and(&self, other: &Part, n: i128) -> Option<Part> {
        let (from, to) = if n > 0 { other.room } else { (other.room.1, other.room.0) };
        let from = self.room.0.checked_add(from.checked_mul(n)?)?;
        let to = self.room.1.checked_add(to.checked_mul(n)?)?;
        Some(Part { sum: self.sum.and(&other.sum, n)?, room: (from, to) })
    }
}

pub(super) struct Reader<'t> {
    terms: &'t Terms,
    pub(super) system: System,
    /// Which atom is what.
    known: BTreeMap<Is, Atom>,
    /// The terms that were read, where they are a sum of numbers that fit.
    words: BTreeMap<Id, Option<Part>>,
    /// The words of 128 bits that may have wrapped below zero: with 2^128 less where they did.
    around: BTreeMap<Id, Part>,
    /// Conditions that are facts.
    facts: BTreeMap<Id, bool>,
    /// Atoms that stand for a long sum.
    shortened: BTreeSet<Atom>,
    /// How many steps of the search for a point are left for questions while reading.
    steps: u32,
}

impl<'t> Reader<'t> {
    pub(super) fn new(terms: &'t Terms) -> Reader<'t> {
        Reader {
            terms,
            system: System::default(),
            known: BTreeMap::new(),
            words: BTreeMap::new(),
            around: BTreeMap::new(),
            facts: BTreeMap::new(),
            shortened: BTreeSet::new(),
            steps: ASKING,
        }
    }

    /// Take a condition to be true.
    pub(super) fn add(&mut self, fact: Id) {
        let (of, yes) = self.without_not(fact, true);
        let n = self.terms.node(of);
        let parts: Vec<Id> = n.operands().collect();
        self.read(&parts);
        self.say(of, yes);
        self.facts.insert(of, yes);
        self.system.settle();
    }

    /// `yes` of a condition, as one of what it negates.
    fn without_not(&self, mut id: Id, mut yes: bool) -> (Id, bool) {
        while self.terms.op(id) == Op::Not && self.terms.width(id) == 1 {
            (id, yes) = (self.terms.node(id).a, !yes);
        }
        (id, yes)
    }

    /// What it means that a condition holds, or that it does not. Its operands were read.
    fn say(&mut self, id: Id, yes: bool) {
        let n = self.terms.node(id);
        if let Some(v) = self.terms.value(id) {
            self.system.wrong |= (v == 1) != yes;
            return;
        }
        let two = match n.op {
            Op::Eq => self.of_equal(n.a, n.b),
            op if op.arity() == 2 => self.of(n.a).zip(self.of(n.b)),
            _ => None,
        };
        let one = n.width == 1 && self.terms.width(n.a) == 1;
        match (n.op, two) {
            (Op::Eq, Some((a, b))) => match yes {
                true => self.are_equal(&a.sum, &b.sum),
                false => self.differ(&a, &b),
            },
            (Op::Xor, Some((a, b))) if one => match yes {
                true => {
                    let b = Sum::number(1).and(&b.sum, -1);
                    b.into_iter().for_each(|b| self.are_equal(&a.sum, &b));
                }
                false => self.are_equal(&a.sum, &b.sum),
            },
            (Op::And, Some((a, b))) if one => match yes {
                true => [a, b].iter().for_each(|x| self.is_set(&x.sum, true)),
                false => self.system.say(a.sum.and(&b.sum, 1).and_then(|s| s.plus(-1))),
            },
            (Op::Or, Some((a, b))) if one => match yes {
                true => {
                    let less = Sum::number(1).and(&a.sum, -1);
                    self.system.say(less.and_then(|s| s.and(&b.sum, -1)));
                }
                false => [a, b].iter().for_each(|x| self.is_set(&x.sum, false)),
            },
            (Op::Ult, Some(two)) => {
                let (a, b) = self.without_division(n.a, n.b).unwrap_or(two);
                self.compare(&a.sum, &b.sum, yes);
            }
            (Op::Slt, Some(_)) => {
                let (a, b) = (self.signed(n.a), self.signed(n.b));
                if let (Some(a), Some(b)) = (a, b) {
                    self.compare(&a.sum, &b.sum, yes);
                }
            }
            _ => {
                self.read(&[id]);
                if let Some(x) = self.of(id) {
                    self.is_set(&x.sum, yes);
                }
            }
        }
    }

    fn compare(&mut self, a: &Sum, b: &Sum, less: bool) {
        self.system.say(match less {
            true => a.and(b, -1).and_then(|s| s.plus(1)),
            false => b.and(a, -1),
        });
    }

    fn are_equal(&mut self, a: &Sum, b: &Sum) {
        self.system.say(a.and(b, -1));
        self.system.say(b.and(a, -1));
    }

    fn is_set(&mut self, x: &Sum, yes: bool) {
        self.are_equal(x, &Sum::number(yes.into()));
    }

    fn differ(&mut self, a: &Part, b: &Part) {
        if let (Some(x), Some(y)) = (self.is_below(a, b), self.is_below(b, a)) {
            self.are_equal(&x.and(&y, 1).unwrap_or(Sum::number(1)), &Sum::number(1));
        }
    }

    /// Read some terms and everything in them, the first made first.
    fn read(&mut self, roots: &[Id]) {
        let (mut left, mut new) = (roots.to_vec(), BTreeSet::new());
        let mut tables = BTreeSet::new();
        while let Some(id) = left.pop() {
            if id >= FIRST && !self.words.contains_key(&id) && new.insert(id) {
                if self.is_table(id) {
                    tables.insert(id);
                } else {
                    left.extend(self.terms.node(id).operands());
                }
            }
        }
        for id in new {
            let small = self.system.rooms.len() < MOST || self.terms.op(id) == Op::Const;
            let read = match small {
                true if tables.contains(&id) => self.out_of_table(id),
                true => self.word(id),
                false => None,
            };
            let short = read.or_else(|| self.opaque(id)).and_then(|s| self.shorter(id, s));
            self.words.insert(id, short);
        }
    }

    /// Whether a term is one of so many constants that nothing is gained by going through when it
    /// is which: a number out of a table.
    fn is_table(&self, id: Id) -> bool {
        let (mut left, mut found) = (Vec::from([id]), 0);
        while let Some(id) = left.pop() {
            let n = self.terms.node(id);
            match n.op {
                Op::Ite => left.extend([n.b, n.c]),
                Op::Const => found += 1,
                _ => return false,
            }
            if found > TABLE {
                return true;
            }
        }
        false
    }

    fn of(&self, id: Id) -> Option<Part> {
        if let Some(yes) = self.facts.get(&id) {
            return Some(Part::number((*yes).into()));
        }
        let mut part = self.words.get(&id).cloned().flatten()?;
        self.narrow(&mut part);
        Some(part)
    }

    /// The same, or what a word is but for 2^128. It is below zero where that is missing.
    fn around(&self, id: Id) -> Option<Part> {
        self.of(id).or_else(|| {
            let mut part = self.around.get(&id)?.clone();
            self.narrow(&mut part);
            Some(part)
        })
    }

    /// A word of 128 bits that is a sum, but for 2^128.
    fn may_wrap(&mut self, id: Id, sum: Part) -> Option<Part> {
        let whole = self.low(sum.clone(), 128);
        if whole.is_none() && sum.room.0 > -FAR && sum.room.1 < FAR {
            self.around.insert(id, sum);
        }
        whole
    }

    /// Two words, as numbers that are the same exactly where the words are. Two that may have
    /// wrapped are not as far from each other as 2^128.
    fn of_equal(&self, a: Id, b: Id) -> Option<(Part, Part)> {
        self.around(a).zip(self.around(b))
    }

    /// 1 where a word is below another one, of which one may have wrapped below zero. That
    /// one is larger than all that there is a number for then.
    fn is_below_around(&mut self, id: Id, a: Id, b: Id) -> Option<Part> {
        let (whole, other) = (self.of(a), self.of(b));
        let (a, b) = (self.around(a)?, self.around(b)?);
        let less = self.is_below(&a, &b)?;
        let wrapped = match (whole, other) {
            (Some(_), Some(_)) => return Some(Part::condition(less)),
            (None, Some(_)) => &a,
            (Some(_), None) => &b,
            (None, None) => return None,
        };
        let is_whole = self.holds(Part::number(0).and(wrapped, -1)?)?;
        let sum = match std::ptr::eq(wrapped, &a) {
            true => self.connective(id, Op::And, &is_whole, &less)?,
            false => {
                let is_not = Sum::number(1).and(&is_whole, -1)?;
                self.connective(id, Op::Or, &is_not, &less)?
            }
        };
        Some(Part::condition(sum))
    }

    /// Take up what is known of a sum by now. Of `n - (n - 1)` that is more than what follows
    /// from the two.
    fn narrow(&self, part: &mut Part) {
        if let Some((from, to)) = self.system.room(&part.sum) {
            let narrow = (from.max(part.room.0), to.min(part.room.1));
            if narrow.0 <= narrow.1 {
                part.room = narrow;
            }
        }
    }

    /// A sum that is a term, and somewhere in this room.
    fn part(&mut self, id: Id, sum: Sum, (from, to): Room) -> Option<Part> {
        let (least, most) = self.system.room(&sum).unwrap_or((i128::MIN, i128::MAX));
        let room = (from.max(least).max(0), to.min(most).min(most_of(self.terms.width(id))));
        if room.0 > room.1 {
            // There is no number for it.
            self.system.wrong = true;
            return None;
        }
        Some(Part { sum, room })
    }

    /// The atom for something, and whether nothing was said of it before.
    fn atom(&mut self, is: Is, room: Room) -> (Part, bool) {
        if room.0 == room.1 {
            return (Part::number(room.0), false);
        }
        if let Some(x) = self.known.get(&is) {
            return (Part { sum: Sum::atom(*x), room }, false);
        }
        let x = self.system.atom(room, is.clone());
        self.known.insert(is, x);
        (Part { sum: Sum::atom(x), room }, true)
    }

    /// A term of which only the width is known. `None` where that is too wide.
    fn opaque(&mut self, id: Id) -> Option<Part> {
        let most = i128::try_from(mask(self.terms.width(id))).ok()?;
        Some(self.atom(Is::Term(id), (0, most)).0)
    }

    /// A number out of a table, of which only the least and the largest are known.
    fn out_of_table(&mut self, id: Id) -> Option<Part> {
        let (from, to) = self.terms.room(id);
        self.within(id, (i128::try_from(from).ok()?, i128::try_from(to).ok()?))
    }

    /// A term between two numbers.
    fn within(&mut self, id: Id, (from, to): Room) -> Option<Part> {
        let (from, to) = (from.max(0), to.min(most_of(self.terms.width(id))));
        (from <= to).then(|| self.atom(Is::Term(id), (from, to)).0)
    }

    /// The same sum, or an atom that is equal to it.
    fn shorter(&mut self, id: Id, part: Part) -> Option<Part> {
        if part.sum.of.len() <= LONGEST {
            return Some(part);
        }
        let x = self.within(id, part.room)?;
        self.shortened.extend(x.sum.of.iter().map(|(x, _)| *x));
        self.are_equal(&x.sum, &part.sum);
        Some(x)
    }

    /// Something divided by a number above zero and rounded down.
    fn over(&mut self, a: &Part, by: i128) -> Option<Part> {
        if by == 1 {
            return Some(a.clone());
        }
        let q = self.quotient(a, by)?;
        // by * q <= a <= by * q + by - 1
        let left = a.sum.and(&q.sum, by.checked_neg()?)?;
        self.system.say(left.times(-1));
        self.system.say(left.plus(1 - by));
        Some(q)
    }

    /// The quotient of [`Self::over`], as the same sum however it was written.
    fn quotient(&mut self, a: &Part, by: i128) -> Option<Part> {
        let (from, to) = (a.room.0.div_euclid(by), a.room.1.div_euclid(by));
        if from == to {
            return Some(Part::number(from));
        }
        // `(60 * x + y) / 60` is `x + y / 60`.
        let mut whole = Sum::number(a.sum.plus.div_euclid(by));
        whole.of = a.sum.of.iter().map(|(x, n)| (*x, n / by)).filter(|(_, n)| *n != 0).collect();
        if whole != Sum::number(0) {
            let rest = self.anywhere(a.sum.and(&whole, by.checked_neg()?)?);
            let below = self.over(&rest, by)?;
            let mut all = Part { sum: whole.and(&below.sum, 1)?, room: (from, to) };
            self.narrow(&mut all);
            return Some(all);
        }
        // `(x / 60 + y) / 60` is `(x + 60 * y) / 3600`.
        for &(x, _) in a.sum.of.iter().filter(|(_, n)| *n == 1) {
            if let Is::Over(inner, first) = self.system.is[x as usize].clone() {
                let others = a.sum.and(&Sum::atom(x), -1)?;
                let mut inner = self.anywhere(inner.and(&others, first)?);
                let times = |n: i128| n.checked_mul(first);
                inner.room.0 = inner.room.0.max(times(a.room.0)?);
                inner.room.1 = inner.room.1.min(times(a.room.1)?.checked_add(first - 1)?);
                return self.over(&inner, times(by)?);
            }
        }
        if to.checked_sub(from)? == 1 {
            // One of two numbers, and which one can also be asked with a comparison.
            let below = a.and(&Part::number(to.checked_mul(by)? - 1), -1)?;
            let is_first = self.holds(below)?;
            return Some(Part { sum: Sum::number(to).and(&is_first, -1)?, room: (from, to) });
        }
        Some(self.atom(Is::Over(a.sum.clone(), by), (from, to)).0)
    }

    /// A sum of which only the atoms tell how large it is.
    fn anywhere(&self, sum: Sum) -> Part {
        let mut part = Part { sum, room: (i128::MIN, i128::MAX) };
        self.narrow(&mut part);
        part
    }

    /// What is left of something that is divided by a number above zero.
    fn rest(&mut self, a: &Part, by: i128) -> Option<Part> {
        let q = self.over(a, by)?;
        let sum = a.sum.and(&q.sum, by.checked_neg()?)?;
        let room = match q.sum.known() {
            Some(q) => (a.room.0 - q * by, a.room.1 - q * by),
            None => (0, by - 1),
        };
        Some(Part { sum, room })
    }

    /// What the low bits of a sum are.
    fn low(&mut self, mut a: Part, width: u8) -> Option<Part> {
        self.narrow(&mut a);
        // Whether it wraps at all can follow from what is known, of which each alone does not
        // tell: with `a + b < n` there is an `n - (a + 1)`.
        if a.room.0 < 0 && self.system.is_above_zero(a.sum.clone().plus(1), &mut self.steps) {
            a.room.0 = 0;
        }
        let most = i128::try_from(mask(width)).unwrap_or(i128::MAX);
        let up = || Sum::number(most).plus(1)?.and(&a.sum, -1);
        if a.room.1 > most && self.system.is_above_zero(up(), &mut self.steps) {
            a.room.1 = most;
        }
        if a.room.0 > a.room.1 {
            self.system.wrong = true;
            return None;
        }
        match width {
            // It does not wrap before it does not fit here.
            127.. => (a.room.0 >= 0).then_some(a),
            _ => self.rest(&a, 1 << width),
        }
    }

    /// A term as the signed number it is.
    fn signed(&mut self, id: Id) -> Option<Part> {
        let (a, w) = (self.of(id)?, self.terms.width(id));
        if w >= 127 {
            return (w == 128 || a.room.1 < 1 << 126).then_some(a);
        }
        let sign = self.over(&a, 1 << (w - 1))?;
        let sum = a.sum.and(&sign.sum, -(1 << w))?;
        let half = 1 << (w - 1);
        let room = match sign.sum.known() {
            Some(0) => a.room,
            Some(_) => (a.room.0 - 2 * half, a.room.1 - 2 * half),
            None => (-half, half - 1),
        };
        Some(Part { sum, room })
    }

    /// 1 where a sum is at most zero, and 0 where not.
    fn holds(&mut self, mut a: Part) -> Option<Sum> {
        self.narrow(&mut a);
        let (least, most) = a.room;
        if most <= 0 || least > 0 {
            return Some(Sum::number((most <= 0).into()));
        }
        // What an atom has of another sum is not seen from the two.
        if a.sum.of.iter().any(|(x, _)| self.shortened.contains(x)) {
            if self.system.is_above_zero(Some(a.sum.clone()), &mut self.steps) {
                return Some(Sum::number(0));
            }
            if self.system.is_above_zero(Sum::number(1).and(&a.sum, -1), &mut self.steps) {
                return Some(Sum::number(1));
            }
        }
        // That it is not is the same of another sum.
        let other = Sum::number(1).and(&a.sum, -1)?;
        if let Some(x) = self.known.get(&Is::Holds(other.clone())) {
            return Sum::number(1).and(&Sum::atom(*x), -1);
        }
        let (x, new) = self.atom(Is::Holds(a.sum.clone()), (0, 1));
        if new {
            // a <= most * (1 - x), and 1 - a <= (1 - least) * x
            self.system.say(a.sum.and(&x.sum, most).and_then(|s| s.plus(-most)));
            self.system.say(other.and(&x.sum, least - 1));
        }
        Some(x.sum)
    }

    /// 1 where `a < b`, and 0 elsewhere.
    fn is_below(&mut self, a: &Part, b: &Part) -> Option<Sum> {
        let less = a.and(b, -1)?;
        self.holds(less.and(&Part::number(1), 1)?)
    }

    /// The product of two sums, however large.
    fn product(&mut self, a: &Part, b: &Part) -> Option<Part> {
        let (p, q) = (&a.sum, &b.sum);
        if p.of.len() * q.of.len() > PARTS {
            return None;
        }
        let mut sum = p.times(q.plus)?.and(&Sum { of: q.of.clone(), plus: 0 }, p.plus)?;
        for &(x, n) in &p.of {
            for &(y, m) in &q.of {
                let both = self.of_two(x.min(y), x.max(y))?;
                sum = sum.and(&both, n.checked_mul(m)?)?;
            }
        }
        if p.of.len() > 1 || q.of.len() > 1 {
            // Of `a % 60 * b` more is known than of `a * b` and of `a / 60 * b`.
            self.bound(&sum, a, b);
        }
        Some(Part { sum, room: ends(a.room, b.room)? })
    }

    /// Say how large the product of two sums is, by how large they are.
    ///
    /// `(a - from) * (b - from)` is not below zero, and so on for each end of both rooms.
    fn bound(&mut self, of: &Sum, a: &Part, b: &Part) {
        let ((p, q), (r, s)) = (a.room, b.room);
        for (u, v, sign) in [(p, r, -1), (q, s, -1), (p, s, 1), (q, r, 1)] {
            let less = of.and(&b.sum, -u).and_then(|x| x.and(&a.sum, -v));
            let all = less.and_then(|x| x.plus(u.checked_mul(v)?));
            self.system.say(all.and_then(|x| x.times(sign)));
        }
    }

    /// The product of two atoms.
    fn of_two(&mut self, x: Atom, y: Atom) -> Option<Sum> {
        if let Some(known) = self.known.get(&Is::Product(x, y)) {
            return Some(Sum::atom(*known));
        }
        let one = |x: Atom| Part { sum: Sum::atom(x), room: self.system.rooms[x as usize] };
        let (a, b) = (one(x), one(y));
        let of = self.atom(Is::Product(x, y), ends(a.room, b.room)?).0.sum;
        self.bound(&of, &a, &b);
        Some(of)
    }

    /// A term in terms of what it is made of, which was read. `None` where nothing is known
    /// but how wide it is.
    fn word(&mut self, id: Id) -> Option<Part> {
        let made = self.made_of(id)?;
        self.part(id, made.sum, made.room)
    }

    fn made_of(&mut self, id: Id) -> Option<Part> {
        let constant = |t: Id| self.terms.value(t).and_then(|v| i128::try_from(v).ok());
        let n = self.terms.node(id);
        if n.op == Op::Const {
            return constant(id).map(Part::number);
        }
        let w = n.width;
        let one = Part::number(1);
        // The second operand where it is a constant.
        let by = if n.op.arity() == 2 { constant(n.b) } else { None };
        match n.op {
            Op::Slt => {
                let (a, b) = (self.signed(n.a)?, self.signed(n.b)?);
                return self.is_below(&a, &b).map(Part::condition);
            }
            Op::Extend => {
                let signed = self.signed(n.a)?;
                return self.low(signed, w);
            }
            Op::Ult => {
                return match self.without_division(n.a, n.b) {
                    Some((a, b)) => self.is_below(&a, &b).map(Part::condition),
                    None => self.is_below_around(id, n.a, n.b),
                };
            }
            Op::Eq => {
                let (a, b) = self.of_equal(n.a, n.b)?;
                let (below, above) = (self.is_below(&a, &b)?, self.is_below(&b, &a)?);
                let differ = below.and(&above, 1)?;
                self.system.say(differ.clone().plus(-1));
                return Some(Part::condition(one.sum.and(&differ, -1)?));
            }
            // None of these depends on 2^128 more or less.
            Op::Add | Op::Sub if w == 128 => {
                let (a, b) = (self.around(n.a)?, self.around(n.b)?);
                return self.may_wrap(id, a.and(&b, if n.op == Op::Add { 1 } else { -1 })?);
            }
            Op::Mul | Op::Shl if w == 128 && by.is_some() && self.of(n.a).is_none() => {
                let by = match n.op {
                    Op::Mul => by?,
                    _ => 1i128.checked_shl(by?.try_into().ok()?).filter(|by| *by > 0)?,
                };
                let all = Part::number(0).and(&self.around(n.a)?, by)?;
                return self.may_wrap(id, all);
            }
            Op::Resize if w < 127 && self.of(n.a).is_none() => {
                let whole = self.around(n.a)?;
                return self.low(whole, w);
            }
            Op::Var => return None,
            _ => {}
        }
        let a = self.of(n.a)?;
        // Most of these have a second one.
        let second = |s: &Self| s.of(n.b);
        match n.op {
            Op::Not => Part::number(i128::try_from(mask(w)).ok()?).and(&a, -1),
            Op::Resize if w >= self.terms.width(n.a) => Some(a),
            Op::Resize => {
                let low = self.low(a, w)?;
                if self.terms.op(n.a) != Op::Var || low.sum.of.len() < 2 {
                    return Some(low);
                }
                // Most often it is all that is read of the variable, whose other bits are known
                // to be zero, and a product of it is better one of a single number.
                let x = self.within(id, low.room)?;
                self.are_equal(&x.sum, &low.sum);
                Some(x)
            }
            Op::Add => {
                let sum = a.and(&second(self)?, 1)?;
                self.low(sum, w)
            }
            Op::Sub => {
                let sum = a.and(&second(self)?, -1)?;
                self.low(sum, w)
            }
            Op::Mul => {
                let b = second(self)?;
                let product = self.product(&a, &b)?;
                self.low(product, w)
            }
            Op::Shl => {
                let by = 1i128.checked_shl(by?.try_into().ok()?).filter(|by| *by > 0)?;
                let all = a.and(&a, by - 1)?;
                self.low(all, w)
            }
            Op::LShr => match by {
                Some(by) if by < 126 => self.over(&a, 1 << by),
                Some(_) => None,
                None => {
                    let x = self.within(id, (0, a.room.1))?;
                    self.system.say(x.sum.and(&a.sum, -1));
                    Some(x)
                }
            },
            Op::AShr => {
                let by = by.filter(|by| *by < 126)?;
                let signed = self.signed(n.a)?;
                let less = self.over(&signed, 1 << by)?;
                self.low(less, w)
            }
            Op::UDiv | Op::URem => match by {
                Some(0) => None,
                Some(by) if n.op == Op::UDiv => self.over(&a, by),
                Some(by) => self.rest(&a, by),
                None => {
                    let b = second(self)?;
                    self.divided(id, &a, &b)
                }
            },
            Op::Ite => {
                let (b, c) = (self.of(n.b)?, self.of(n.c)?);
                self.chosen(id, &a.sum, &b, &c)
            }
            Op::And | Op::Or | Op::Xor if w == 1 => {
                let b = second(self)?;
                self.connective(id, n.op, &a.sum, &b.sum).map(Part::condition)
            }
            Op::And => match self.terms.value(n.b).or(self.terms.value(n.a)) {
                // The bits from one place to another: what is below the end, less what is
                // below the beginning.
                Some(bits) if bits != 0 && is_run(bits) => {
                    let x = if self.terms.value(n.b).is_some() { a } else { second(self)? };
                    let (from, to) = (bits.trailing_zeros() as u8, 128 - bits.leading_zeros());
                    let whole =
                        if to >= w.into() { x.clone() } else { self.low(x.clone(), to as u8)? };
                    if from == 0 {
                        return Some(whole);
                    }
                    let sum = whole.sum.and(&self.low(x, from)?.sum, -1)?;
                    Some(Part { sum, room: (0, whole.room.1) })
                }
                _ => {
                    let b = second(self)?;
                    let x = self.within(id, (0, a.room.1.min(b.room.1)))?;
                    self.system.say(x.sum.and(&a.sum, -1));
                    self.system.say(x.sum.and(&b.sum, -1));
                    Some(x)
                }
            },
            Op::Or | Op::Xor => {
                let b = second(self)?;
                let sign = 1u128 << (w - 1);
                if n.op == Op::Xor && w < 126 && by == i128::try_from(sign).ok() {
                    // Up by half of all numbers, and around.
                    let up = a.and(&Part::number(sign as i128), 1)?;
                    return self.low(up, w);
                }
                let x = self.opaque(id)?;
                let less = x.sum.and(&a.sum, -1);
                self.system.say(less.and_then(|s| s.and(&b.sum, -1)));
                if n.op == Op::Or {
                    self.system.say(a.sum.and(&x.sum, -1));
                    self.system.say(b.sum.and(&x.sum, -1));
                }
                Some(x)
            }
            _ => None,
        }
    }

    /// `x / b < a` is `x < a * b`, by zero as well: a quotient by zero is the largest number,
    /// and a product with it is none that anything is below. So is asked if `a * b` fits.
    fn without_division(&mut self, quotient: Id, a: Id) -> Option<(Part, Part)> {
        let n = self.terms.node(quotient);
        if n.op != Op::UDiv || self.terms.value(n.b).is_some() {
            return None;
        }
        let (a, b) = (self.of(a)?, self.of(n.b)?);
        let product = self.product(&a, &b)?;
        if self.terms.value(n.a).is_some_and(|x| i128::try_from(x).is_err()) {
            // It is larger than all that there is a number for here.
            return Some((Part::number(1), Part::number(0)));
        }
        Some((self.of(n.a)?, product))
    }

    /// A quotient or a remainder where what it is divided by is not a constant.
    fn divided(&mut self, id: Id, a: &Part, b: &Part) -> Option<Part> {
        let quotient = self.terms.op(id) == Op::UDiv;
        let least = if quotient { a.room.0 / b.room.1.max(1) } else { 0 };
        if b.room.0 < 1 && quotient {
            // It is the largest number where it is by zero.
            return self.within(id, (least, i128::MAX));
        }
        // The remainder by zero is what was divided.
        let x = self.within(id, (least, a.room.1))?;
        self.system.say(x.sum.and(&a.sum, -1));
        if b.room.0 < 1 {
            return Some(x);
        }
        if !quotient {
            self.system.say(x.sum.and(&b.sum, -1).and_then(|s| s.plus(1)));
        } else if let Some(product) = self.product(&x, b) {
            // x * b <= a <= x * b + b - 1
            self.system.say(product.sum.and(&a.sum, -1));
            let rest = a.sum.and(&product.sum, -1).and_then(|s| s.and(&b.sum, -1));
            self.system.say(rest.and_then(|s| s.plus(1)));
        }
        Some(x)
    }

    /// `if p { b } else { c }`
    fn chosen(&mut self, id: Id, p: &Sum, b: &Part, c: &Part) -> Option<Part> {
        if let Some(p) = p.known() {
            return Some(if p == 1 { b } else { c }.clone());
        }
        let room = (b.room.0.min(c.room.0), b.room.1.max(c.room.1));
        if let Some(more) = b.sum.and(&c.sum, -1)?.known() {
            return Some(Part { sum: c.sum.and(p, more)?, room });
        }
        let x = self.within(id, room)?;
        let other = Sum::number(1).and(p, -1)?;
        // `x - b <= most * (1 - p)` and so on: nothing where the other one is chosen.
        for (is, not) in [(b, &other), (c, p)] {
            for (one, two) in [(&x, is), (is, &x)] {
                let more = one.and(two, -1);
                let sum = more.and_then(|m| m.sum.and(not, m.room.1.max(0).checked_neg()?));
                self.system.say(sum);
            }
        }
        Some(x)
    }

    /// A connective of two conditions.
    fn connective(&mut self, id: Id, op: Op, a: &Sum, b: &Sum) -> Option<Sum> {
        let (p, q) = (a.known(), b.known());
        let other = if p.is_some() { b } else { a };
        match (op, p.or(q)) {
            (Op::And, Some(0)) => return Some(Sum::number(0)),
            (Op::Or, Some(1)) => return Some(Sum::number(1)),
            (Op::Xor, Some(1)) => return Sum::number(1).and(other, -1),
            (_, Some(_)) => return Some(other.clone()),
            _ => {}
        }
        let x = self.opaque(id)?.sum;
        let both = a.and(b, 1)?;
        match op {
            Op::And => {
                self.system.say(x.and(a, -1));
                self.system.say(x.and(b, -1));
                self.system.say(both.and(&x, -1).and_then(|s| s.plus(-1)));
            }
            Op::Or => {
                self.system.say(a.and(&x, -1));
                self.system.say(b.and(&x, -1));
                self.system.say(x.and(&both, -1));
            }
            _ => {
                self.system.say(x.and(&both, -1));
                self.system.say(a.and(b, -1).and_then(|s| s.and(&x, -1)));
                self.system.say(b.and(a, -1).and_then(|s| s.and(&x, -1)));
                self.system.say(x.and(&both, 1).and_then(|s| s.plus(-2)));
            }
        }
        Some(x)
    }
}

/// From where to where the product of two numbers can be.
fn ends((a, b): Room, (c, d): Room) -> Option<Room> {
    let all = [(a, c), (a, d), (b, c), (b, d)].map(|(x, y)| x.checked_mul(y));
    let [Some(p), Some(q), Some(r), Some(s)] = all else { return None };
    Some((p.min(q).min(r).min(s), p.max(q).max(r).max(s)))
}

/// The largest word of a width, or the largest number that there is here.
fn most_of(width: u8) -> i128 {
    i128::try_from(mask(width)).unwrap_or(i128::MAX)
}

/// Whether the bits that are set are next to each other.
fn is_run(bits: u128) -> bool {
    let bits = bits >> bits.trailing_zeros();
    bits & bits.wrapping_add(1) == 0
}
