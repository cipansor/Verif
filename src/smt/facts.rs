//! What is known of a product or a quotient without computing it.
//!
//! The circuit of a product is what makes a query hard, and most proofs about code do not
//! need it: they need that the product of two numbers is one number, whichever way it was
//! come by. So a query is first asked with nothing but these facts in place of the
//! circuits. They are true of every product, so what follows from them is proved. An input
//! that is found may be none, and is tried on the formula itself.

use crate::smt::gates::{Bit, FALSE, Gates, TRUE, WIDEST, add, below, constant, divide, multiply};
use crate::smt::term::Op;

/// How many products and quotients of one query are set apart.
pub(crate) const MOST_APART: usize = 32;
/// For how many of them it is said what a step of a loop makes of them.
pub(crate) const MOST_STEPS: usize = 6;
/// How often an input that was none is learnt from.
pub(crate) const MOST_LESSONS: usize = 24;
/// Narrower ones are computed.
pub(crate) const NARROW: usize = 6;
/// How many of the low bits of a product are computed all the same.
const LOW: usize = 4;

/// A product or a quotient, and its operands.
#[derive(Clone, Copy)]
pub(crate) struct Apart<'a> {
    pub(crate) op: Op,
    pub(crate) a: &'a [Bit],
    pub(crate) b: &'a [Bit],
    pub(crate) out: &'a [Bit],
}

/// Requires a bit where some others hold.
fn follows<G: Gates, const N: usize>(g: &mut G, when: [Bit; N], then: Bit) {
    let mut any = [then; 8];
    for (l, w) in any.iter_mut().zip(when) {
        *l = w ^ 1;
    }
    g.require(&any[..=N]);
}

/// Requires two numbers to be equal where some bits hold.
fn equal_where<G: Gates, const N: usize>(g: &mut G, when: [Bit; N], x: &[Bit], y: &[Bit]) {
    for (&x, &y) in x.iter().zip(y) {
        let same = g.xor(x, y) ^ 1;
        follows(g, when, same);
    }
}

fn any<G: Gates>(g: &mut G, x: &[Bit]) -> Bit {
    x.iter().fold(FALSE, |any, &b| g.or(any, b))
}

fn is_one<G: Gates>(g: &mut G, x: &[Bit]) -> Bit {
    let more = any(g, &x[1..]);
    g.and(x[0], more ^ 1)
}

fn equal<G: Gates>(g: &mut G, x: &[Bit], y: &[Bit]) -> Bit {
    x.iter().zip(y).fold(TRUE, |all, (&x, &y)| {
        let differ = g.xor(x, y);
        g.and(all, differ ^ 1)
    })
}

/// `x <= y`
fn at_most<G: Gates>(g: &mut G, x: &[Bit], y: &[Bit]) -> Bit {
    below(g, y, x) ^ 1
}

impl Apart<'_> {
    /// How many of the highest bits of the product are zero because the operands are short.
    /// `None` when it can wrap.
    fn spare(&self) -> Option<usize> {
        let zeros = |x: &[Bit]| x.iter().rev().take_while(|b| **b == FALSE).count();
        (zeros(self.a) + zeros(self.b)).checked_sub(self.a.len())
    }

    /// What is true of this one.
    pub(crate) fn alone<G: Gates>(&self, g: &mut G) {
        let Apart { op, a, b, out } = *self;
        let zero = [FALSE; WIDEST];
        let zero = &zero[..a.len()];
        let (some_a, some_b) = (any(g, a), any(g, b));
        let (one_a, one_b) = (is_one(g, a), is_one(g, b));
        match op {
            Op::Mul => {
                equal_where(g, [some_a ^ 1], out, zero);
                equal_where(g, [some_b ^ 1], out, zero);
                equal_where(g, [one_a], out, b);
                equal_where(g, [one_b], out, a);
                let mut low = [FALSE; LOW];
                multiply(g, &a[..LOW], &b[..LOW], &mut low);
                equal_where(g, [TRUE], &out[..LOW], &low);
                if let Some(spare) = self.spare() {
                    out[a.len() - spare..].iter().for_each(|&o| follows(g, [TRUE], o ^ 1));
                    let (least_a, least_b) = (at_most(g, a, out), at_most(g, b, out));
                    follows(g, [some_b], least_a);
                    follows(g, [some_a], least_b);
                }
            }
            Op::UDiv => {
                let ones = [TRUE; WIDEST];
                equal_where(g, [some_b ^ 1], out, &ones[..a.len()]);
                equal_where(g, [one_b], out, a);
                let less = below(g, a, b);
                equal_where(g, [less], out, zero);
                let some = any(g, out);
                follows(g, [less ^ 1], some);
                let most = at_most(g, out, a);
                follows(g, [some_b], most);
            }
            _ => {
                equal_where(g, [some_b ^ 1], out, a);
                let less = below(g, a, b);
                equal_where(g, [less], out, a);
                let (most, rest) = (at_most(g, out, a), below(g, out, b));
                follows(g, [TRUE], most);
                follows(g, [some_b], rest);
            }
        }
    }

    /// What is true of this one and another of the same operator and width.
    pub(crate) fn with<G: Gates>(&self, other: &Apart<'_>, g: &mut G) {
        self.beside((other.a, other.b), other, g);
        if self.op == Op::Mul && self.a != self.b && other.a != other.b {
            self.beside((other.b, other.a), other, g);
        }
    }

    /// What is true of this product where it is a quotient times what was divided by.
    pub(crate) fn of_quotient<G: Gates>(&self, quotient: &Apart<'_>, g: &mut G) {
        let Apart { a, b, out, .. } = *quotient;
        if (self.a, self.b) != (out, b) && (self.a, self.b) != (b, out) {
            return;
        }
        let mut rest = [FALSE; WIDEST];
        let not_negative = add(g, a, self.out, true, &mut rest[..a.len()]);
        let less = below(g, &rest[..a.len()], b);
        let some = any(g, b);
        // By zero it is all ones times zero.
        follows(g, [TRUE], not_negative);
        follows(g, [some], less);
    }

    /// What is true of this product and one whose factors are one less or one more, which is
    /// what a loop makes of one.
    pub(crate) fn a_step_from<G: Gates>(&self, other: &Apart<'_>, g: &mut G) {
        for (x, y) in [(self, other), (other, self)] {
            step(g, (x.a, x.b, x.out), (y.a, y.b, y.out));
            if x.a != x.b && y.a != y.b {
                step(g, (x.a, x.b, x.out), (y.b, y.a, y.out));
            }
        }
    }

    /// What is true of this one where its operands are, or are near, the numbers of an input
    /// that was none.
    pub(crate) fn near<G: Gates>(&self, (x, y): (u64, u64), g: &mut G) {
        let Apart { op, a, b, out } = *self;
        let w = a.len();
        let number = |v: u64| {
            let mut bits = [FALSE; WIDEST];
            bits.iter_mut().enumerate().for_each(|(i, b)| *b = constant(v >> i & 1 == 1));
            bits
        };
        let (kx, ky) = (number(x), number(y));
        let (kx, ky) = (&kx[..w], &ky[..w]);
        let (at_x, at_y) = (equal(g, a, kx), equal(g, b, ky));
        let mut row = [FALSE; WIDEST];
        let mut rest = [FALSE; WIDEST];
        if op != Op::Mul {
            if y != 0 {
                divide(g, a, ky, &mut row[..w], &mut rest[..w]);
                equal_where(g, [at_y], out, if op == Op::UDiv { &row[..w] } else { &rest[..w] });
            }
            return;
        }
        multiply(g, a, ky, &mut row[..w]);
        equal_where(g, [at_y], out, &row[..w]);
        multiply(g, b, kx, &mut row[..w]);
        equal_where(g, [at_x], out, &row[..w]);
        let whole = u128::from(x) * u128::from(y);
        if whole >> w == 0 {
            let k = number(whole as u64);
            let (a_less, b_less) = (at_most(g, a, kx), at_most(g, b, ky));
            let less = at_most(g, out, &k[..w]);
            follows(g, [a_less, b_less], less);
            // Short enough not to wrap: their lengths together are at most the width.
            let i = 64 - x.leading_zeros() as usize;
            let j = (64 - y.leading_zeros() as usize).max(w / 2);
            if i <= w - j {
                let (long_a, long_b) = (any(g, &a[w - j..]), any(g, &b[j..]));
                let (a_more, b_more) = (at_most(g, kx, a), at_most(g, ky, b));
                let more = at_most(g, &k[..w], out);
                follows(g, [long_a ^ 1, long_b ^ 1, a_more, b_more], more);
            }
        }
    }

    fn beside<G: Gates>(&self, (a, b): (&[Bit], &[Bit]), other: &Apart<'_>, g: &mut G) {
        let (same_a, same_b) = (equal(g, self.a, a), equal(g, self.b, b));
        equal_where(g, [same_a, same_b], self.out, other.out);
        match self.op {
            Op::Mul if self.spare().is_some() && other.spare().is_some() => {
                larger(g, (self.a, self.b, self.out), (a, b, other.out));
                larger(g, (a, b, other.out), (self.a, self.b, self.out));
            }
            Op::UDiv => {
                shorter(g, (self.a, self.b, self.out), (a, b, other.out));
                shorter(g, (a, b, other.out), (self.a, self.b, self.out));
            }
            _ => {}
        }
    }
}

/// `(c + 1) * d` is `c * d + d`, and so on.
fn step<G: Gates>(g: &mut G, (a, b, x): Of<'_>, (c, d, y): Of<'_>) {
    let w = a.len();
    let zero = [FALSE; WIDEST];
    let plus = |g: &mut G, x: &[Bit], y: &[Bit], one: bool| {
        let mut out = [FALSE; WIDEST];
        // `x + y + 1` is `x - !y`.
        let y: [Bit; WIDEST] = core::array::from_fn(|i| y[i.min(w - 1)] ^ u32::from(one));
        add(g, x, &y[..w], one, &mut out[..w]);
        out
    };
    let (c_more, d_more) = (plus(g, c, &zero[..w], true), plus(g, d, &zero[..w], true));
    let (a_steps, b_steps) = (equal(g, a, &c_more[..w]), equal(g, b, &d_more[..w]));
    let (a_stays, b_stays) = (equal(g, a, c), equal(g, b, d));
    let (y_d, y_c) = (plus(g, y, d, false), plus(g, y, c, false));
    equal_where(g, [a_steps, b_stays], x, &y_d[..w]);
    equal_where(g, [a_stays, b_steps], x, &y_c[..w]);
    let both = plus(g, &y_d[..w], c, true);
    equal_where(g, [a_steps, b_steps], x, &both[..w]);
}

type Of<'a> = (&'a [Bit], &'a [Bit], &'a [Bit]);

/// Larger factors have a larger product, where neither wraps.
fn larger<G: Gates>(g: &mut G, (a, b, x): Of<'_>, (c, d, y): Of<'_>) {
    let (ac, bd, xy) = (at_most(g, a, c), at_most(g, b, d), at_most(g, x, y));
    follows(g, [ac, bd], xy);
    let less = below(g, x, y);
    let (a_less, some_d) = (below(g, a, c), any(g, d));
    follows(g, [a_less, bd, some_d], less);
    let (b_less, some_c) = (below(g, b, d), any(g, c));
    follows(g, [b_less, ac, some_c], less);
}

/// A larger number divided by a smaller one, not zero, has a larger quotient.
fn shorter<G: Gates>(g: &mut G, (a, b, x): Of<'_>, (c, d, y): Of<'_>) {
    let (ac, db, some, xy) = (at_most(g, a, c), at_most(g, d, b), any(g, d), at_most(g, x, y));
    follows(g, [ac, db, some], xy);
}
