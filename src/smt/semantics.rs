//! What each operator does to numbers.
//!
//! The one definition of the logic. Constants are folded with it, counterexamples are
//! checked with it, and the circuits in `gates` are tested against it.

use crate::smt::arena::mask;
use crate::smt::term::Op;

/// A number of a width as a signed one.
pub(crate) const fn signed(x: u128, width: u8) -> i128 {
    let unused = 128 - width as u32;
    (x << unused) as i128 >> unused
}

/// The result of an operator on numbers of `width` bits, in `out` bits.
///
/// `width` is that of the first operand, or of the branches for [`Op::Ite`]. `None` for
/// what is no operator.
pub(crate) fn apply(op: Op, x: u128, y: u128, z: u128, width: u8, out: u8) -> Option<u128> {
    let shift = |f: &dyn Fn(u32) -> u128, fill: u128| {
        if y < u128::from(width) { f(y as u32) } else { fill }
    };
    let r = match op {
        Op::Poison | Op::Var | Op::Const => return None,
        Op::Not => !x,
        Op::And => x & y,
        Op::Or => x | y,
        Op::Xor => x ^ y,
        Op::Add => x.wrapping_add(y),
        Op::Sub => x.wrapping_sub(y),
        Op::Mul => x.wrapping_mul(y),
        Op::UDiv => x.checked_div(y).unwrap_or(u128::MAX),
        Op::URem => x.checked_rem(y).unwrap_or(x),
        Op::Shl => shift(&|k| x << k, 0),
        Op::LShr => shift(&|k| x >> k, 0),
        Op::AShr => {
            let x = signed(x, width);
            shift(&|k| (x >> k) as u128, (x >> 127) as u128)
        }
        Op::Eq => u128::from(x == y),
        Op::Ult => u128::from(x < y),
        Op::Slt => u128::from(signed(x, width) < signed(y, width)),
        Op::Ite => return Some(if x != 0 { y } else { z }),
        Op::Resize => x,
        Op::Extend => signed(x, width) as u128,
    };
    Some(r & mask(out))
}
