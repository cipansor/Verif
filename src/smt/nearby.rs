//! An input that is found by changing one that is almost right.
//!
//! The input for a path is often one for the path that goes on from it, but for the last
//! condition. What has to be otherwise is followed from there down to a variable: for
//! `x + 1 < n` to be true where it is not, `x + 1` could be `n - 1`, so `x` could be `n - 2`.
//! That variable is changed, and the whole formula is computed again, since something else can
//! depend on it.
//!
//! It is a guess each time, and what comes of it is only believed when the formula is true for
//! it.

use crate::smt::arena::mask;
use crate::smt::engine::Engine;
use crate::smt::semantics::signed;
use crate::smt::term::{Id, Op};

/// How often one input is changed.
const CHANGES: u32 = 12;

impl Engine {
    /// Change the input at hand, for which `p` was computed, until `p` is `want` for it.
    pub(super) fn go_nearby(&mut self, p: Id, want: bool) -> bool {
        // Which of two operands is changed is taken from here, and any order will do.
        let mut turns = 0x2d35_8dcc_aa6c_78a5_u64;
        for _ in 0..CHANGES {
            // The next one goes another way where this one led to nothing.
            if self.change(p, want, &mut turns) && self.is_input(p, want) {
                return true;
            }
        }
        false
    }

    /// Change one variable so that `p` is closer to `want`. False when it is not seen how.
    fn change(&mut self, p: Id, want: bool, turns: &mut u64) -> bool {
        let (mut id, mut want) = (p, u128::from(want));
        loop {
            let n = self.terms.node(id);
            if n.op == Op::Var {
                self.model[n.a as usize] = want;
                return true;
            }
            let Some(next) = self.step(id, want, turns) else { return false };
            (id, want) = next;
            // There is nothing to change in this one, so the step was no good.
            if self.result(id) == Some(want) {
                return false;
            }
        }
    }

    /// One operand of a term, and what it could be for the term to be `want`, which it is not.
    fn step(&self, id: Id, want: u128, turns: &mut u64) -> Option<(Id, u128)> {
        let n = self.terms.node(id);
        let all = mask(n.width);
        let a = if n.op.arity() > 0 { self.result(n.a)? } else { return None };
        let w = self.terms.width(n.a);
        match n.op {
            Op::Not => return Some((n.a, !want & all)),
            Op::Resize if n.width <= w => return Some((n.a, a & !all | want)),
            Op::Resize => return (want <= mask(w)).then_some((n.a, want)),
            Op::Extend => {
                let low = want & mask(w);
                let same = signed(low, w) == signed(want, n.width);
                return same.then_some((n.a, low));
            }
            _ => {}
        }
        let b = self.result(n.b)?;
        // The first operand is changed, or the second one.
        *turns = turns.rotate_left(1);
        let constant = |x: Id| self.terms.value(x).is_some();
        let first = constant(n.b) || (!constant(n.a) && *turns & 1 == 1);
        let either = |x: u128, y: u128| Some(if first { (n.a, x) } else { (n.b, y) });
        let most = mask(w);
        match n.op {
            // The one that is in the way, where only one is.
            Op::And if n.width == 1 && want == 1 => Some((if a == 0 { n.a } else { n.b }, 1)),
            Op::Or if n.width == 1 && want == 0 => Some((if a == 1 { n.a } else { n.b }, 0)),
            Op::And | Op::Or if n.width == 1 => either(want, want),
            // The bits that the other one lets through.
            Op::And => {
                let (own, other) = if first { (a, b) } else { (b, a) };
                (want & !other == 0).then(|| either(own & !other | want, own & !other | want))?
            }
            Op::Or => {
                let other = if first { b } else { a };
                (other & !want == 0).then(|| either(want & !other, want & !other))?
            }
            Op::Xor => either(want ^ b, want ^ a),
            Op::Add => either(want.wrapping_sub(b) & all, want.wrapping_sub(a) & all),
            Op::Sub => either(want.wrapping_add(b) & all, a.wrapping_sub(want) & all),
            Op::Mul => {
                let other = if first { b } else { a };
                let part = want.checked_div(other).filter(|x| x * other == want)?;
                either(part, part)
            }
            Op::UDiv if constant(n.b) && b > 0 => {
                let least = want.checked_mul(b).filter(|x| *x <= all)?;
                Some((n.a, least.checked_add(a % b).filter(|x| *x <= all).unwrap_or(least)))
            }
            Op::URem if constant(n.b) && want < b => Some((n.a, a - a % b + want)),
            Op::Shl if constant(n.b) && b < w.into() => {
                let up = want >> b;
                (up << b & all == want).then_some((n.a, up))
            }
            Op::LShr if constant(n.b) && b < w.into() => {
                let up = want << b & all;
                (up >> b == want).then_some((n.a, up | a & ((1 << b) - 1)))
            }
            Op::Eq if want == 1 => either(b, a),
            Op::Eq => either(b ^ 1, a ^ 1),
            Op::Ult if want == 1 => match first {
                true => b.checked_sub(1).map(|x| (n.a, x)),
                false => (a < most).then(|| (n.b, a + 1)),
            },
            Op::Slt if want == 1 => match first {
                true => (b != 1 << (w - 1)).then(|| (n.a, b.wrapping_sub(1) & most)),
                false => (a != most >> 1).then(|| (n.b, a.wrapping_add(1) & most)),
            },
            // At least as large is as large, too.
            Op::Ult | Op::Slt => either(b, a),
            Op::Ite => {
                let c = self.result(n.c)?;
                let (now, other) = if a == 1 { (n.b, c) } else { (n.c, b) };
                Some(if other == want { (n.a, a ^ 1) } else { (now, want) })
            }
            _ => None,
        }
    }
}
