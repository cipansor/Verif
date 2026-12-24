//! Whether two sums of products are the same one, written differently.
//!
//! `(a + b) * (a + b)` and `a * a + 2 * a * b + b * b` are equal in every width, and no
//! circuit shows it soon. Written out as a sum of products with their numbers, they are the
//! same sum.

use crate::smt::arena::{Terms, mask};
use crate::smt::term::{Id, Op};

/// How many products a sum may have, and how many factors one of them.
const MOST: usize = 24;
const FACTORS: usize = 4;

/// The factors of a product, the highest first. Unused ones are zero, which is no term.
type Product = [Id; FACTORS];

/// A sum of products, each with how often it is in the sum, wrapping at 128 bits.
#[derive(Clone, Copy)]
struct Sum {
    of: [(Product, u128); MOST],
    len: usize,
}

impl Sum {
    fn of(product: Product, times: u128) -> Sum {
        let mut of = [([0; FACTORS], 0); MOST];
        of[0] = (product, times);
        Sum { of, len: 1 }
    }

    /// Add a product to the sum. `None` when there is no room.
    fn add(&mut self, product: Product, times: u128) -> Option<()> {
        match self.of[..self.len].iter_mut().find(|(p, _)| *p == product) {
            Some((_, n)) => *n = n.wrapping_add(times),
            None => {
                *self.of.get_mut(self.len)? = (product, times);
                self.len += 1;
            }
        }
        Some(())
    }

    fn plus(mut self, other: &Sum, times: u128) -> Option<Sum> {
        for (p, n) in &other.of[..other.len] {
            self.add(*p, n.wrapping_mul(times))?;
        }
        Some(self)
    }

    fn times(&self, other: &Sum) -> Option<Sum> {
        let mut out = Sum { len: 0, ..*self };
        for (p, n) in &self.of[..self.len] {
            for (q, m) in &other.of[..other.len] {
                out.add(joined(p, q)?, n.wrapping_mul(*m))?;
            }
        }
        Some(out)
    }
}

/// The product of two products.
fn joined(p: &Product, q: &Product) -> Option<Product> {
    let mut all = [0; 2 * FACTORS];
    all[..FACTORS].copy_from_slice(p);
    all[FACTORS..].copy_from_slice(q);
    all.sort_unstable_by(|a, b| b.cmp(a));
    let (first, rest) = all.split_at(FACTORS);
    (rest[0] == 0).then(|| first.try_into().expect("as many as it has"))
}

impl Terms {
    /// A term as a sum of products. `left` is how many operations may still be looked at.
    /// Unless `all`, a product of two terms is left as it is.
    fn written_out(&self, t: Id, all: bool, left: &mut u32) -> Option<Sum> {
        *left = left.checked_sub(1)?;
        let n = self.node(t);
        if let Some(v) = self.value(t) {
            return Some(Sum::of([0; FACTORS], v));
        }
        match n.op {
            Op::Add | Op::Sub => {
                let (a, b) = (self.written_out(n.a, all, left)?, self.written_out(n.b, all, left)?);
                a.plus(&b, if n.op == Op::Add { 1 } else { u128::MAX })
            }
            Op::Mul if all || self.value(n.b).is_some() => {
                self.written_out(n.a, all, left)?.times(&self.written_out(n.b, all, left)?)
            }
            // `!x` is `-x - 1`.
            Op::Not => {
                Sum::of([0; FACTORS], u128::MAX).plus(&self.written_out(n.a, all, left)?, u128::MAX)
            }
            Op::Shl => match self.value(n.b) {
                Some(k) => {
                    let none = Sum { len: 0, ..Sum::of([0; FACTORS], 0) };
                    none.plus(&self.written_out(n.a, all, left)?, 1u128.checked_shl(k as u32)?)
                }
                None => Some(Sum::of([t, 0, 0, 0], 1)),
            },
            _ => Some(Sum::of([t, 0, 0, 0], 1)),
        }
    }

    /// Whether two words are equal for every input, or for none, where that can be seen by
    /// writing them out.
    pub(super) fn same_sum(&self, a: Id, b: Id, width: u8) -> Option<bool> {
        let sums = |t: Id| matches!(self.node(t).op, Op::Add | Op::Sub | Op::Mul | Op::Shl);
        if !sums(a) && !sums(b) {
            return None;
        }
        let mut left = 64;
        let a = self.written_out(a, true, &mut left)?;
        let less = a.plus(&self.written_out(b, true, &mut left)?, u128::MAX)?;
        let mut rest = less.of[..less.len].iter().filter(|(_, n)| n & mask(width) != 0);
        match (rest.next(), rest.next()) {
            (None, _) => Some(true),
            (Some((p, _)), None) if *p == [0; FACTORS] => Some(false),
            _ => None,
        }
    }
}

/// Writing sums in one way, for [`simplify`](crate::smt::simplify).
#[cfg(feature = "std")]
impl Terms {
    /// The term of a sum: what is added, then what is taken away, then the number.
    fn sum_of(&mut self, sum: &Sum, width: u8) -> Id {
        let (mut plus, mut less, mut number) = (std::vec![], std::vec![], 0);
        for &(p, n) in &sum.of[..sum.len] {
            let n = n & mask(width);
            let back = n.wrapping_neg() & mask(width);
            match p == [0; FACTORS] {
                true => number = n,
                false if n == 0 => {}
                false if n <= back => plus.push((p[0], n)),
                false => less.push((p[0], back)),
            }
        }
        plus.sort_unstable();
        less.sort_unstable();
        let times = |t: &mut Terms, (x, n): (Id, u128)| {
            let n = t.number(n, width);
            t.binary(Op::Mul, x, n)
        };
        let mut out = None;
        for x in plus {
            let x = times(self, x);
            out = Some(out.map_or(x, |out| self.binary(Op::Add, out, x)));
        }
        let first = out.is_none();
        let number = self.number(number, width);
        let mut out = out.unwrap_or(number);
        for x in less {
            let x = times(self, x);
            out = self.binary(Op::Sub, out, x);
        }
        if first { out } else { self.binary(Op::Add, out, number) }
    }

    /// `a - b`, with the products of two terms as they are.
    fn difference(&self, a: Id, b: Id) -> Option<Sum> {
        let mut left = 64;
        let a = self.written_out(a, false, &mut left)?;
        a.plus(&self.written_out(b, false, &mut left)?, u128::MAX)
    }

    /// The same term, with a sum in it at the top written in the one way that every sum with
    /// the same parts is.
    pub(super) fn tidy(&mut self, t: Id) -> Id {
        if t < crate::smt::term::FIRST {
            return t;
        }
        let n = self.node(t);
        let w = if n.op == Op::Eq { self.width(n.a) } else { n.width };
        let sums = |s: &Self, t: Id| matches!(s.op(t), Op::Add | Op::Sub | Op::Shl | Op::Mul);
        let same = match n.op {
            _ if w == 1 => None,
            Op::Add | Op::Sub => {
                self.written_out(t, false, &mut 64).map(|sum| self.sum_of(&sum, w))
            }
            // All that is added on one side, and all that is taken away on the other.
            Op::Eq if sums(self, n.a) || sums(self, n.b) => self.difference(n.a, n.b).map(|sum| {
                let (mut left, mut right) = (Sum { len: 0, ..sum }, Sum { len: 0, ..sum });
                let mut terms: std::vec::Vec<_> = sum.of[..sum.len].to_vec();
                terms.sort_unstable();
                // The first term is one of those on the left.
                let negative = |n: u128| n & mask(w) > n.wrapping_neg() & mask(w);
                let turn = terms.iter().find(|(p, n)| *p != [0; FACTORS] && n & mask(w) != 0);
                let turn = turn.is_some_and(|(_, n)| negative(*n));
                for (p, n) in terms {
                    let n = if turn { n.wrapping_neg() } else { n };
                    let on_left = p != [0; FACTORS] && !negative(n);
                    let (side, n) =
                        if on_left { (&mut left, n) } else { (&mut right, n.wrapping_neg()) };
                    side.add(p, n).expect("they fit in one sum");
                }
                let (a, b) = (self.sum_of(&left, w), self.sum_of(&right, w));
                self.binary(Op::Eq, a, b)
            }),
            _ => None,
        };
        same.unwrap_or(t)
    }

    /// The variables that `a == b` gives a value, each with the value.
    pub(super) fn solved_for(&mut self, a: Id, b: Id) -> std::vec::Vec<(Id, Id)> {
        let mut out = std::vec::Vec::new();
        let Some(sum) = self.difference(a, b) else { return out };
        let w = self.width(a);
        for i in 0..sum.len {
            let ([x, y, ..], n) = sum.of[i];
            let n = n & mask(w);
            if x == 0 || y != 0 || self.op(x) != Op::Var || (n != 1 && n != mask(w)) {
                continue;
            }
            let mut rest = sum;
            rest.of[i].1 = 0;
            // `x + rest == 0`, or `rest - x == 0`.
            let times = if n == 1 { u128::MAX } else { 1 };
            rest.of.iter_mut().for_each(|(_, n)| *n = n.wrapping_mul(times));
            out.push((x, self.sum_of(&rest, w)));
        }
        out
    }
}
