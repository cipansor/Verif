//! Circuits for the operators, over any kind of gate.
//!
//! The decision diagram and the SAT solver are both reached through [`Gates`], so there is
//! one adder, one multiplier and one divider, and a query cannot mean one thing to one of
//! them and another to the other.

use crate::smt::term::Op;

/// One bit. The lowest bit of it says whether it is negated.
pub(crate) type Bit = u32;

pub(crate) const TRUE: Bit = 0;
pub(crate) const FALSE: Bit = 1;

/// The most bits a term has.
pub(crate) const WIDEST: usize = 128;

pub(crate) trait Gates {
    fn and(&mut self, a: Bit, b: Bit) -> Bit;
    fn xor(&mut self, a: Bit, b: Bit) -> Bit;
    fn ite(&mut self, p: Bit, t: Bit, e: Bit) -> Bit;

    /// A bit that can be either, for [`require`](Gates::require) to say more about. `None`
    /// where a formula cannot have one.
    fn guess(&mut self) -> Option<Bit> {
        None
    }

    /// Allow only what makes one of some bits true.
    fn require(&mut self, any: &[Bit]) {
        let _ = any;
    }

    fn or(&mut self, a: Bit, b: Bit) -> Bit {
        self.and(a ^ 1, b ^ 1) ^ 1
    }

    /// Whether an odd number of three bits is set.
    fn sum(&mut self, a: Bit, b: Bit, c: Bit) -> Bit {
        let ab = self.xor(a, b);
        self.xor(ab, c)
    }

    /// Whether two of three bits are set.
    fn majority(&mut self, a: Bit, b: Bit, c: Bit) -> Bit {
        let ab = self.xor(a, b);
        self.ite(ab, c, a)
    }
}

pub(crate) const fn constant(b: bool) -> Bit {
    if b { TRUE } else { FALSE }
}

/// `a + b + carry` into `out`, giving the carry out of the highest bit.
///
/// `b` is negated bit by bit when `flip`, which with a carry of one subtracts it.
pub(super) fn add<G: Gates>(g: &mut G, a: &[Bit], b: &[Bit], flip: bool, out: &mut [Bit]) -> Bit {
    let mut carry = constant(flip);
    for i in 0..a.len() {
        let b = b[i] ^ u32::from(flip);
        out[i] = g.sum(a[i], b, carry);
        carry = g.majority(a[i], b, carry);
    }
    carry
}

/// `a < b`, both without a sign.
pub(super) fn below<G: Gates>(g: &mut G, a: &[Bit], b: &[Bit]) -> Bit {
    // The borrow of `a - b`.
    a.iter().zip(b).fold(FALSE, |borrow, (&a, &b)| g.majority(a ^ 1, b, borrow))
}

/// `a == b`
pub(super) fn equal<G: Gates>(g: &mut G, a: &[Bit], b: &[Bit]) -> Bit {
    a.iter().zip(b).fold(TRUE, |all, (&a, &b)| {
        let same = g.xor(a, b) ^ 1;
        g.and(all, same)
    })
}

/// Whether every bit is a constant.
pub(super) fn is_known(bits: &[Bit]) -> bool {
    bits.iter().all(|b| *b <= FALSE)
}

pub(super) fn multiply<G: Gates>(g: &mut G, a: &[Bit], b: &[Bit], out: &mut [Bit]) {
    let w = a.len();
    // The operand that is known, or more of which is, picks the rows.
    let known = |x: &[Bit]| x.iter().filter(|b| **b <= FALSE).count();
    let (a, b) = if known(a) > known(b) { (b, a) } else { (a, b) };
    out.fill(FALSE);
    if is_known(b) {
        // By a constant: add and subtract shifted copies, as few as there can be. A run
        // of ones is one of each.
        let mut c = b.iter().rev().fold(0u128, |c, b| c << 1 | u128::from(*b == TRUE));
        let mut k = 0;
        while c != 0 && k < w {
            if c & 1 == 1 {
                let minus = c & 3 == 3;
                // What it wraps at is above the highest bit.
                c = if minus { c.wrapping_add(1) } else { c - 1 };
                let mut row = [FALSE; WIDEST];
                row[..w - k].copy_from_slice(&out[k..]);
                add(g, &row[..w - k], &a[..w - k], minus, &mut out[k..]);
            }
            c >>= 1;
            k += 1;
        }
        return;
    }
    for (j, &bj) in b.iter().enumerate() {
        let mut carry = FALSE;
        for i in j..w {
            let partial = g.and(a[i - j], bj);
            let sum = g.sum(out[i], partial, carry);
            carry = g.majority(out[i], partial, carry);
            out[i] = sum;
        }
    }
}

/// Long division, one bit of the quotient at a time from the highest.
///
/// Nothing is ever too small for a divisor of zero to be taken from, so the quotient comes
/// out as all ones and the remainder as the dividend, which is what the operators mean.
///
/// Both are computed, the quotient into `out` and the remainder into `rest`.
pub(super) fn divide<G: Gates>(g: &mut G, a: &[Bit], b: &[Bit], out: &mut [Bit], rest: &mut [Bit]) {
    if by_number(g, a, b, out, rest) {
        return;
    }
    let w = a.len();
    let mut rem = [FALSE; WIDEST + 1];
    let mut divisor = [FALSE; WIDEST + 1];
    divisor[..w].copy_from_slice(b);
    for i in (0..w).rev() {
        rem.copy_within(0..w, 1);
        rem[0] = a[i];
        let mut less = [FALSE; WIDEST + 1];
        let fits = add(g, &rem[..=w], &divisor[..=w], true, &mut less[..=w]);
        for k in 0..=w {
            rem[k] = g.ite(fits, less[k], rem[k]);
        }
        out[i] = fits;
    }
    rest.copy_from_slice(&rem[..w]);
}

/// Divide by a number that is known, by saying what the quotient is: with `q` at most what
/// does not wrap, `a - q * k` is not negative and less than `k`. There is one such `q`.
///
/// False where bits cannot be guessed, or the number is zero.
fn by_number<G: Gates>(g: &mut G, a: &[Bit], b: &[Bit], out: &mut [Bit], rest: &mut [Bit]) -> bool {
    if !is_known(b) {
        return false;
    }
    let w = a.len();
    let k = b.iter().rev().fold(0u128, |k, b| k << 1 | u128::from(*b == TRUE));
    let Some(most) = (u128::MAX >> (WIDEST - w)).checked_div(k) else { return false };
    let long = (u128::BITS - most.leading_zeros()) as usize;
    for (i, o) in out.iter_mut().enumerate() {
        *o = match i < long {
            true => match g.guess() {
                Some(bit) => bit,
                None => return false,
            },
            false => FALSE,
        };
    }
    let mut limit = [FALSE; WIDEST];
    limit.iter_mut().enumerate().for_each(|(i, l)| *l = constant(most >> i & 1 == 1));
    let too_large = below(g, &limit[..w], out);
    g.require(&[too_large ^ 1]);
    let mut product = [FALSE; WIDEST];
    multiply(g, out, b, &mut product[..w]);
    let not_negative = add(g, a, &product[..w], true, rest);
    g.require(&[not_negative]);
    let less = below(g, rest, b);
    g.require(&[less]);
    true
}

fn shift<G: Gates>(g: &mut G, op: Op, a: &[Bit], b: &[Bit], out: &mut [Bit]) {
    let w = a.len();
    let fill = if op == Op::AShr { a[w - 1] } else { FALSE };
    out.copy_from_slice(a);
    let stages = w.next_power_of_two().trailing_zeros() as usize;
    for (s, &by) in b.iter().take(stages).enumerate() {
        let k = 1 << s;
        let mut moved = [fill; WIDEST];
        if op == Op::Shl {
            moved[k..w].copy_from_slice(&out[..w - k]);
        } else {
            moved[..w - k].copy_from_slice(&out[k..]);
        }
        for i in 0..w {
            out[i] = g.ite(by, moved[i], out[i]);
        }
    }
    // An amount that needs more bits than those is the width or more.
    let far = b.iter().skip(stages).fold(FALSE, |far, &by| g.or(far, by));
    for bit in out {
        *bit = g.ite(far, fill, *bit);
    }
}

/// The circuit of an operator. `out` is as long as the result is wide.
pub(crate) fn circuit<G: Gates>(g: &mut G, op: Op, [a, b, c]: [&[Bit]; 3], out: &mut [Bit]) {
    let w = a.len();
    match op {
        Op::Poison | Op::Var | Op::Const => unreachable!("not an operator"),
        Op::Not => (0..w).for_each(|i| out[i] = a[i] ^ 1),
        Op::And => (0..w).for_each(|i| out[i] = g.and(a[i], b[i])),
        Op::Or => (0..w).for_each(|i| out[i] = g.or(a[i], b[i])),
        Op::Xor => (0..w).for_each(|i| out[i] = g.xor(a[i], b[i])),
        Op::Add => _ = add(g, a, b, false, out),
        Op::Sub => _ = add(g, a, b, true, out),
        Op::Mul => multiply(g, a, b, out),
        Op::UDiv => divide(g, a, b, out, &mut [FALSE; WIDEST][..w]),
        Op::URem => divide(g, a, b, &mut [FALSE; WIDEST][..w], out),
        Op::Shl | Op::LShr | Op::AShr => shift(g, op, a, b, out),
        Op::Eq => out[0] = equal(g, a, b),
        Op::Ult => out[0] = below(g, a, b),
        Op::Slt => {
            let rest = below(g, &a[..w - 1], &b[..w - 1]);
            // The sign counts the other way round.
            out[0] = g.majority(a[w - 1], b[w - 1] ^ 1, rest);
        }
        Op::Ite => (0..b.len()).for_each(|i| out[i] = g.ite(a[0], b[i], c[i])),
        Op::Resize | Op::Extend => {
            let fill = if op == Op::Extend { a[w - 1] } else { FALSE };
            out.iter_mut().enumerate().for_each(|(i, o)| *o = *a.get(i).unwrap_or(&fill));
        }
    }
}
