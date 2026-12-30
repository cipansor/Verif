//! What is known of a product or a quotient without computing it.
//!
//! The circuit of a product is what makes a query hard, and most proofs about code do not
//! need it: they need that the product of two numbers is one number, whichever way it was
//! come by, and how large it is. So a query is first asked with nothing but these facts in
//! place of the circuits. They are true of every product, so what follows from them is
//! proved. An input that is found may be none, and is tried on the formula itself.
//!
//! Each fact is a list of bits that are not all true at once without another. Every one of
//! them is checked with numbers in `tests/facts.rs`, since a wrong one would prove what is
//! false.

use crate::smt::gates::{
    Bit, FALSE, Gates, TRUE, WIDEST, add, below, constant, divide, equal, multiply,
};
use crate::smt::term::Op;

/// How many of the low bits of a product are computed all the same.
const LOW: usize = 4;

/// A product or a quotient, and its operands.
#[derive(Clone, Copy)]
pub(crate) struct Apart<'a> {
    pub(crate) op: Op,
    pub(crate) a: &'a [Bit],
    pub(crate) b: &'a [Bit],
    pub(crate) out: &'a [Bit],
    /// Whether the product is the whole one, and did not wrap. It is a bit of its own, that
    /// has to be set where something shows it and that other facts ask for.
    pub(crate) whole: Bit,
}

pub(crate) type Wide = [Bit; WIDEST];

/// What is said of two of them, where an input that is none goes against it. The first are
/// the ones that help most often.
#[derive(Clone, Copy)]
pub(crate) enum Fact {
    Same,
    LowPart,
    Fits,
    Smaller,
    Next,
    Rounded,
}

impl Fact {
    pub(crate) const ALL: [Fact; 6] =
        [Fact::Same, Fact::LowPart, Fact::Fits, Fact::Smaller, Fact::Next, Fact::Rounded];

    /// Say this of two, in one of four ways: with either one first, and with the factors of
    /// the first either way round.
    pub(crate) fn say<G: Gates>(self, way: usize, x: &Apart<'_>, y: &Apart<'_>, g: &mut G) {
        let (x, y) = if way & 1 == 0 { (x, y) } else { (y, x) };
        let turned = way & 2 != 0;
        if turned && x.op != Op::Mul {
            return;
        }
        let x = &if turned { x.turned() } else { *x };
        let (v, w) = (x.a.len(), y.a.len());
        match (self, x.op, y.op) {
            (Fact::Same, a, b) if a == b && v == w => x.is_same(y, g),
            (Fact::LowPart, Op::Mul, Op::Mul) if v < w => x.is_low_part(y, g),
            (Fact::Fits, Op::Mul, Op::UDiv) if v >= w => x.fits(y, g),
            (Fact::Rounded, Op::Mul, Op::UDiv) if v >= w => x.is_rounded(y, g),
            (Fact::Smaller, Op::Mul, Op::Mul) if v == w => x.is_smaller_product(y, g),
            (Fact::Smaller, Op::UDiv, Op::UDiv) if v == w => x.is_smaller_quotient(y, g),
            (Fact::Next, Op::Mul, Op::Mul) if v == w => x.is_next_product(y, g),
            _ => {}
        }
    }
}

/// Requires a bit where some others hold.
pub(super) fn follows<G: Gates, const N: usize>(g: &mut G, when: [Bit; N], then: Bit) {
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

/// `x + y`, and one more with `one`.
fn plus<G: Gates>(g: &mut G, x: &[Bit], y: &[Bit], one: bool) -> Wide {
    let mut out = [FALSE; WIDEST];
    // `x + y + 1` is `x - !y`.
    let y: Wide = core::array::from_fn(|i| y.get(i).unwrap_or(&FALSE) ^ u32::from(one));
    add(g, x, &y[..x.len()], one, &mut out[..x.len()]);
    out
}

/// `x - y`, and whether that is not below zero.
fn less<G: Gates>(g: &mut G, x: &[Bit], y: &[Bit]) -> (Wide, Bit) {
    let mut out = [FALSE; WIDEST];
    let enough = add(g, x, y, true, &mut out[..x.len()]);
    (out, enough)
}

/// What is left of `x` when `y` is taken from it once, and whether that is less than `y`. So
/// it is with the sum of two numbers that are both below what it is divided by.
fn goes_once<G: Gates>(g: &mut G, x: &[Bit], y: &[Bit]) -> (Wide, Bit) {
    let (left, enough) = less(g, x, y);
    let short = below(g, &left[..x.len()], y);
    (left, g.and(enough, short))
}

/// `x <= y`
fn at_most<G: Gates>(g: &mut G, x: &[Bit], y: &[Bit]) -> Bit {
    below(g, y, x) ^ 1
}

/// For each place, whether a number has a bit there or above it.
fn reaches<G: Gates>(g: &mut G, x: &[Bit]) -> [Bit; WIDEST + 1] {
    let mut out = [FALSE; WIDEST + 1];
    (0..x.len()).rev().for_each(|i| out[i] = g.or(out[i + 1], x[i]));
    out
}

/// How many of the highest bits are the same.
fn copies_of_the_sign(x: &[Bit]) -> usize {
    x.iter().rev().take_while(|b| **b == x[x.len() - 1]).count()
}

impl<'a> Apart<'a> {
    /// The same product, with its factors the other way round.
    fn turned(self) -> Apart<'a> {
        Apart { a: self.b, b: self.a, ..self }
    }

    /// What is always said of one.
    pub(crate) fn alone<G: Gates>(&self, g: &mut G) {
        let Apart { op, a, b, out, whole } = *self;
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
                let (least_a, least_b) = (at_most(g, a, out), at_most(g, b, out));
                follows(g, [whole, some_b], least_a);
                follows(g, [whole, some_a], least_b);
                let (a, b) = (reaches(g, a), reaches(g, b));
                for i in 0..=out.len() {
                    // `x < 2^i` and `y < 2^(w - i)`
                    follows(g, [a[i] ^ 1, b[out.len() - i] ^ 1], whole);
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
                let (_, once) = goes_once(g, a, b);
                equal_where(g, [once], &out[1..], &zero[1..]);
                follows(g, [once], out[0]);
            }
            _ => {
                equal_where(g, [some_b ^ 1], out, a);
                let less = below(g, a, b);
                equal_where(g, [less], out, a);
                let (most, rest) = (at_most(g, out, a), below(g, out, b));
                follows(g, [TRUE], most);
                follows(g, [some_b], rest);
                let (left, once) = goes_once(g, a, b);
                equal_where(g, [once], out, &left[..a.len()]);
            }
        }
    }

    /// The length of a product is that of its factors together, or one less.
    ///
    /// Short factors have a short product, which bounds the product of two bounded numbers
    /// without a number for each. And a quotient is as much shorter as its divisor is long.
    pub(crate) fn lengths<G: Gates>(&self, g: &mut G) {
        let w = self.a.len();
        let (a, b, out) = (reaches(g, self.a), reaches(g, self.b), reaches(g, self.out));
        for (i, j) in (0..w).flat_map(|i| (0..w - i).map(move |j| (i, j))) {
            match self.op {
                Op::Mul => {
                    // `x < 2^i` and `y < 2^j`, or neither is.
                    follows(g, [a[i] ^ 1, b[j] ^ 1], out[i + j] ^ 1);
                    follows(g, [self.whole, a[i], b[j]], out[i + j]);
                }
                Op::UDiv => {
                    // `x < 2^(i + j)` and `y >= 2^i`, or neither is.
                    follows(g, [a[i + j] ^ 1, b[i]], out[j] ^ 1);
                    follows(g, [a[i + j], b[i] ^ 1], out[j]);
                }
                _ => {}
            }
        }
    }

    fn is_same<G: Gates>(&self, other: &Apart<'_>, g: &mut G) {
        let (same_a, same_b) = (equal(g, self.a, other.a), equal(g, self.b, other.b));
        equal_where(g, [same_a, same_b], self.out, other.out);
    }

    /// A smaller number divided by a larger one has a smaller quotient.
    fn is_smaller_quotient<G: Gates>(&self, of: &Apart<'_>, g: &mut G) {
        let some = any(g, of.b);
        let (less, more) = (at_most(g, self.a, of.a), at_most(g, of.b, self.b));
        let smaller = at_most(g, self.out, of.out);
        follows(g, [less, more, some], smaller);
    }

    /// Smaller factors have a smaller product, and one that is whole where the other is. With
    /// `x < u` it is smaller by `y` at least, which is how `x * y + z` is within an array of
    /// `u` rows of `y`.
    fn is_smaller_product<G: Gates>(&self, of: &Apart<'_>, g: &mut G) {
        let whole = of.whole;
        let (less_a, less_b) = (at_most(g, self.a, of.a), at_most(g, self.b, of.b));
        let smaller = at_most(g, self.out, of.out);
        follows(g, [whole, less_a, less_b], smaller);
        follows(g, [whole, less_a, less_b], self.whole);
        let (short_a, some) = (below(g, self.a, of.a), any(g, of.b));
        let short = below(g, self.out, of.out);
        follows(g, [whole, short_a, less_b, some], short);
        let (short_b, some) = (below(g, self.b, of.b), any(g, of.a));
        follows(g, [whole, less_a, short_b, some], short);
        let (room, _) = less(g, of.out, self.out);
        let room = &room[..self.a.len()];
        let (by_a, by_b) = (at_most(g, self.a, room), at_most(g, self.b, room));
        follows(g, [whole, short_a, less_b], by_b);
        follows(g, [whole, less_a, short_b], by_a);
    }

    /// `(x + 1) * y` is `x * y + y`, and so on, which is what a loop makes of a product.
    fn is_next_product<G: Gates>(&self, of: &Apart<'_>, g: &mut G) {
        let w = self.a.len();
        let (next_a, next_b) = (plus(g, of.a, &[], true), plus(g, of.b, &[], true));
        let (next_a, next_b) = (equal(g, self.a, &next_a[..w]), equal(g, self.b, &next_b[..w]));
        let (same_a, same_b) = (equal(g, self.a, of.a), equal(g, self.b, of.b));
        let (by_b, by_a) = (plus(g, of.out, of.b, false), plus(g, of.out, of.a, false));
        equal_where(g, [next_a, same_b], self.out, &by_b[..w]);
        equal_where(g, [same_a, next_b], self.out, &by_a[..w]);
        let both = plus(g, &by_b[..w], of.a, true);
        equal_where(g, [next_a, next_b], self.out, &both[..w]);
    }

    /// The low bits of a product are the product of the low bits.
    fn is_low_part<G: Gates>(&self, of: &Apart<'_>, g: &mut G) {
        let w = self.a.len();
        let (same_a, same_b) = (equal(g, self.a, &of.a[..w]), equal(g, self.b, &of.b[..w]));
        equal_where(g, [same_a, same_b], self.out, &of.out[..w]);
    }

    /// A product `x * b` is at most `a` just where `x` is at most the quotient `a / b`.
    ///
    /// This says whether it is too large for a type in whichever of the two ways that was
    /// asked. What is left of `a` is less than `b` just where `x` is the quotient.
    fn fits<G: Gates>(&self, quotient: &Apart<'_>, g: &mut G) {
        let w = self.a.len();
        let [a, b, q] = quotient.widened();
        let [a, b, q] = [&a[..w], &b[..w], &q[..w]];
        let (same, some) = (equal(g, self.b, b), any(g, b));
        let on = g.and(same, some);
        let (rest, within) = less(g, a, self.out);
        let short = below(g, &rest[..w], b);
        let (fits, is) = (at_most(g, self.a, q), equal(g, self.a, q));
        follows(g, [on, fits], within);
        follows(g, [on, fits], self.whole);
        follows(g, [on, within, self.whole], fits);
        follows(g, [on, is], short);
        follows(g, [on, fits, short], is);
    }

    /// Where `x` is one less than the quotient `a / b`, `a` less `x * b` is once more than
    /// `b`, and by less than that. So it is where a number was rounded up.
    fn is_rounded<G: Gates>(&self, quotient: &Apart<'_>, g: &mut G) {
        let w = self.a.len();
        let [a, b, q] = quotient.widened();
        let [a, b, q] = [&a[..w], &b[..w], &q[..w]];
        let (same, some) = (equal(g, self.b, b), any(g, b));
        let on = g.and(same, some);
        let less_than = below(g, self.a, q);
        let next = plus(g, self.a, &[], true);
        let is_next = equal(g, &next[..w], q);
        let (rest, _) = less(g, a, self.out);
        let (rest, _) = less(g, &rest[..w], b);
        let short = below(g, &rest[..w], b);
        follows(g, [on, less_than, is_next], short);
        follows(g, [on, less_than, short], is_next);
    }

    /// The operands and the result, with zeros above them.
    fn widened(&self) -> [Wide; 3] {
        [self.a, self.b, self.out]
            .map(|x| core::array::from_fn(|i| x.get(i).copied().unwrap_or(FALSE)))
    }

    /// Whether this is a product of signed numbers, as far as that shows: a factor was
    /// widened by its sign, or something else is divided by, which can be a magnitude.
    pub(crate) fn is_signed<'q>(&self, mut others: impl Iterator<Item = Apart<'q>>) -> bool {
        let last = |x: &[Bit]| x[x.len() - 1] > FALSE;
        let widened = |x: &[Bit]| last(x) && copies_of_the_sign(x) > 1;
        let by_another = |o: Apart<'_>| {
            o.op == Op::UDiv && o.a.len() == self.a.len() && o.b != self.a && o.b != self.b
        };
        self.op == Op::Mul
            && (widened(self.a)
                || widened(self.b)
                || last(self.a) && last(self.b) && others.any(by_another))
    }

    /// The product of the magnitudes of the factors, with its bits in `room`.
    ///
    /// Signed products are not in the order of their bits. This one is, so what is true of
    /// products that do not wrap can be said of it.
    pub(crate) fn magnitudes<G: Gates>(&self, room: &mut [Wide; 3], g: &mut G) {
        let w = self.a.len();
        for (size, x) in room.iter_mut().zip([self.a, self.b]) {
            // The highest bit that is not a copy is needed: the least number has it.
            let v = w + 1 - copies_of_the_sign(x);
            let (negated, _) = less(g, &[FALSE; WIDEST][..v], &x[..v]);
            size.fill(FALSE);
            (0..v).for_each(|i| size[i] = g.ite(x[w - 1], negated[i], x[i]));
        }
        (0..w).for_each(|i| room[2][i] = g.guess().unwrap_or(FALSE));
        let differ = g.xor(self.a[w - 1], self.b[w - 1]);
        let (negated, _) = less(g, &[FALSE; WIDEST][..w], &room[2][..w]);
        equal_where(g, [differ], self.out, &negated[..w]);
        equal_where(g, [differ ^ 1], self.out, &room[2][..w]);
    }

    /// What is true of this one where its operands are, or are near, the numbers of an input
    /// that was none.
    pub(crate) fn near<G: Gates>(&self, (x, y): (u128, u128), g: &mut G) {
        let Apart { op, a, b, out, whole } = *self;
        let w = a.len();
        let number = |v: u128| -> Wide { core::array::from_fn(|i| constant(v >> i & 1 == 1)) };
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
            if op == Op::UDiv && y != 0 {
                let k = number(x / y);
                let (a_less, b_more) = (at_most(g, a, kx), at_most(g, ky, b));
                let less = at_most(g, out, &k[..w]);
                follows(g, [a_less, b_more], less);
                let (a_more, b_less) = (at_most(g, kx, a), at_most(g, b, ky));
                let more = at_most(g, &k[..w], out);
                follows(g, [a_more, b_less], more);
            }
            return;
        }
        multiply(g, a, ky, &mut row[..w]);
        equal_where(g, [at_y], out, &row[..w]);
        multiply(g, b, kx, &mut row[..w]);
        equal_where(g, [at_x], out, &row[..w]);
        let whole_one = x.checked_mul(y).filter(|p| *p <= u128::MAX >> (WIDEST - w));
        if let Some(product) = whole_one {
            let k = number(product);
            let (a_less, b_less) = (at_most(g, a, kx), at_most(g, b, ky));
            let less = at_most(g, out, &k[..w]);
            follows(g, [a_less, b_less], less);
            let (a_more, b_more) = (at_most(g, kx, a), at_most(g, ky, b));
            let more = at_most(g, &k[..w], out);
            follows(g, [whole, a_more, b_more], more);
        }
    }
}
