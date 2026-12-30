//! Unit tests of the engine: the rules and the circuits against what the operators mean,
//! and what a query does when there is no answer.

mod circuits;
mod facts;
#[cfg(feature = "std")]
mod products;
mod queries;
// These make more terms than the smaller tables hold, and are about the same code.
#[cfg(feature = "std")]
pub(super) mod random;
#[cfg(feature = "std")]
mod recall;
#[cfg(feature = "std")]
mod rules;
#[cfg(feature = "std")]
mod simplify;
mod terms;
#[cfg(feature = "std")]
mod usual;

use crate::smt::term::Op;

/// The operators of two words.
const BINARY: [Op; 14] = [
    Op::And,
    Op::Or,
    Op::Xor,
    Op::Add,
    Op::Sub,
    Op::Mul,
    Op::UDiv,
    Op::URem,
    Op::Shl,
    Op::LShr,
    Op::AShr,
    Op::Eq,
    Op::Ult,
    Op::Slt,
];

/// How many bits an operator on words of `w` bits gives.
fn width_of(op: Op, w: u8) -> u8 {
    if op.compares() { 1 } else { w }
}
