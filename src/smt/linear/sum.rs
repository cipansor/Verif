//! Sums of whole numbers, and the least and the most that one can be.

use std::vec::Vec;

/// A whole number that is not known, by its place in the list of them.
pub(super) type Atom = u32;

/// `x * 2 + y * -1 + 7`, over whole numbers and not modulo anything. The atoms are in order,
/// and none is there zero times.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Sum {
    pub(super) of: Vec<(Atom, i128)>,
    pub(super) plus: i128,
}

/// From where to where an atom can be, both included.
pub(super) type Room = (i128, i128);

/// Everything here is `None` where a number does not fit.
impl Sum {
    pub(super) fn number(plus: i128) -> Sum {
        Sum { of: Vec::new(), plus }
    }

    pub(super) fn atom(x: Atom) -> Sum {
        Sum { of: std::vec![(x, 1)], plus: 0 }
    }

    /// The number that it is, whatever the atoms are.
    pub(super) fn known(&self) -> Option<i128> {
        self.of.is_empty().then_some(self.plus)
    }

    pub(super) fn times(&self, n: i128) -> Option<Sum> {
        if n == 0 {
            return Some(Sum::number(0));
        }
        let of = self.of.iter().map(|(x, m)| Some((*x, m.checked_mul(n)?)));
        Some(Sum { of: of.collect::<Option<_>>()?, plus: self.plus.checked_mul(n)? })
    }

    /// `self + other * n`
    pub(super) fn and(&self, other: &Sum, n: i128) -> Option<Sum> {
        let mut of = Vec::with_capacity(self.of.len() + other.of.len());
        let (mut i, mut k) = (0, 0);
        loop {
            // The next of each, where there is one.
            let (x, y) = (self.of.get(i), other.of.get(k));
            let at = x.into_iter().chain(y).map(|(x, _)| *x).min();
            let Some(at) = at else { break };
            let mut m = 0;
            if let Some((_, n)) = x.filter(|(x, _)| *x == at) {
                (m, i) = (*n, i + 1);
            }
            if let Some((_, times)) = y.filter(|(y, _)| *y == at) {
                (m, k) = (m.checked_add(times.checked_mul(n)?)?, k + 1);
            }
            if m != 0 {
                of.push((at, m));
            }
        }
        Some(Sum { of, plus: self.plus.checked_add(other.plus.checked_mul(n)?)? })
    }

    pub(super) fn plus(mut self, n: i128) -> Option<Sum> {
        self.plus = self.plus.checked_add(n)?;
        Some(self)
    }

    /// A sum that is at most zero where this one is, and closer to it: whole numbers of which
    /// each is there an even number of times make an even one.
    pub(super) fn tighten(&mut self) {
        let all = self.of.iter().fold(0, |g, (_, n)| gcd(g, *n));
        if all > 1 {
            self.of.iter_mut().for_each(|(_, n)| *n /= all);
            self.plus = div_up(self.plus, all);
        }
    }

    /// The same sum, without the atoms that can only be one number.
    pub(super) fn open(&self, rooms: &[Room]) -> Option<Sum> {
        let mut out = Sum { of: Vec::with_capacity(self.of.len()), plus: self.plus };
        for &(x, n) in &self.of {
            match rooms[x as usize] {
                (from, to) if from == to => {
                    out.plus = out.plus.checked_add(from.checked_mul(n)?)?;
                }
                _ => out.of.push((x, n)),
            }
        }
        Some(out)
    }

    /// The least and the most it can be where each atom is within its room.
    pub(super) fn room(&self, rooms: &[Room]) -> Option<Room> {
        let (mut least, mut most) = (self.plus, self.plus);
        for &(x, n) in &self.of {
            let (from, to) = rooms[x as usize];
            let (from, to) = if n > 0 { (from, to) } else { (to, from) };
            least = least.checked_add(from.checked_mul(n)?)?;
            most = most.checked_add(to.checked_mul(n)?)?;
        }
        Some((least, most))
    }
}

pub(super) fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.unsigned_abs(), b.unsigned_abs());
    while b != 0 {
        (a, b) = (b, a % b);
    }
    // Only where one of them is the least number there is.
    i128::try_from(a).unwrap_or(1)
}

/// `a / b` rounded up, for a `b` above zero.
pub(super) fn div_up(a: i128, b: i128) -> i128 {
    a.div_euclid(b) + i128::from(a.rem_euclid(b) != 0)
}
