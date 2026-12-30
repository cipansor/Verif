//! Terms, and the handles a caller holds to them.

use crate::smt::engine::with_engine;
use core::fmt;

/// Where a term is in the arena.
pub(crate) type Id = u32;

/// The operators of the logic.
///
/// Each is total, and means what the SMT-LIB operator of its name does: dividing by zero
/// gives all ones, the remainder is then the dividend, and shifting by the width or more
/// leaves nothing of the value but its sign.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum Op {
    /// What an operation that has no meaning gives. See [`NONE`].
    Poison = 0,
    /// The input with the index `a`.
    Var,
    /// The number `a + (b << 32)`, and above bit 64 that of the constant `c` when there is one.
    Const,
    Not,
    And,
    Or,
    Xor,
    Add,
    Sub,
    Mul,
    UDiv,
    URem,
    Shl,
    LShr,
    AShr,
    /// The three comparisons have the operands' width in the operands and are one bit.
    Eq,
    Ult,
    Slt,
    /// `if a { b } else { c }`
    Ite,
    /// The low bits of `a`, with zeros above them when this is wider.
    Resize,
    /// `a` with copies of its sign above it.
    Extend,
}

impl Op {
    /// How many of `a`, `b` and `c` are terms.
    pub(crate) fn arity(self) -> usize {
        match self {
            Op::Poison | Op::Var | Op::Const => 0,
            Op::Not | Op::Resize | Op::Extend => 1,
            Op::Ite => 3,
            _ => 2,
        }
    }

    pub(crate) fn commutes(self) -> bool {
        matches!(self, Op::And | Op::Or | Op::Xor | Op::Add | Op::Mul | Op::Eq)
    }

    pub(crate) fn compares(self) -> bool {
        matches!(self, Op::Eq | Op::Ult | Op::Slt)
    }

    /// Whether the operation reads its operands as separate bits, so that on one bit it is
    /// the connective of the same name.
    pub(crate) fn is_bitwise(self) -> bool {
        matches!(self, Op::Not | Op::And | Op::Or | Op::Xor)
    }
}

/// One operation on terms made before it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Node {
    pub(crate) op: Op,
    pub(crate) width: u8,
    pub(crate) a: u32,
    pub(crate) b: u32,
    pub(crate) c: u32,
}

impl Node {
    /// The terms this one is made of. Each has a lower [`Id`].
    pub(crate) fn operands(&self) -> impl Iterator<Item = Id> {
        [self.a, self.b, self.c].into_iter().take(self.op.arity())
    }
}

/// The ids below [`FIRST`] are no terms. An operation without a meaning gives one of them,
/// so does every operation on one, and a query about one is not answered.
pub(crate) const NONE: Id = 0;
/// Operands of different widths, a number too large for its width, a width of 0 or 129, two
/// replacements for one variable.
pub(crate) const ILL_FORMED: Id = 1;
/// A handle from before the last reset, or from another thread.
pub(crate) const STALE: Id = 2;
/// The arena is full.
pub(crate) const FULL: Id = 3;
pub(crate) const FIRST: Id = 4;

/// The bits of a handle that are the [`Id`].
const ID_BITS: u32 = 20;

/// A term, and the arena it is in.
///
/// Ids start over at every reset and in every thread, so an id alone can name another term
/// than the one it was given for. The number of the arena is part of the handle, and no
/// two arenas in one process have the same.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Term(u64);

impl Term {
    pub(crate) const NONE: Term = Term(0);
    /// The last number an arena can have. Numbers are never used again.
    pub(crate) const LAST_ERA: u64 = u64::MAX >> ID_BITS;

    pub(crate) fn new(era: u64, id: Id) -> Term {
        Term((era << ID_BITS) | u64::from(id))
    }

    pub(crate) fn id(self) -> Id {
        (self.0 & ((1 << ID_BITS) - 1)) as Id
    }

    pub(crate) fn era(self) -> u64 {
        self.0 >> ID_BITS
    }
}

impl fmt::Debug for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}@{}", self.id(), self.era())
    }
}

/// A symbolic number of 1 to 128 bits.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Var(pub(crate) Term);

impl Var {
    /// No variable, for filling a buffer of them. It equals none that was made, and a
    /// query about it is not answered.
    pub const SENTINEL: Var = Var(Term::NONE);
}

/// A symbolic truth value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Pred(pub(crate) Term);

impl fmt::Display for Var {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let n = with_engine(|e| e.terms.node_of(self.0));
        write!(f, "u{}({})", n.width, n.a)
    }
}
