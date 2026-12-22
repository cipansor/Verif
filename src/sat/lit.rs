//! Variables, literals and the three-valued answer.

use core::fmt;

/// A SAT variable, 0-based.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Var(pub u32);

/// A literal: a variable with a sign, encoded as `var << 1 | sign`.
///
/// The encoding makes negation `^ 1` and comparison a plain `u32` compare, which keeps
/// the propagation loop short.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Lit(pub u32);

impl Lit {
    /// The positive literal of `v`.
    pub const fn pos(v: Var) -> Lit {
        Lit(v.0 << 1)
    }
    /// The negative literal of `v`.
    pub const fn neg(v: Var) -> Lit {
        Lit((v.0 << 1) | 1)
    }
    /// The variable this literal is about.
    pub const fn var(self) -> Var {
        Var(self.0 >> 1)
    }
    /// Whether the literal is negated.
    pub const fn sign(self) -> bool {
        self.0 & 1 == 1
    }
    /// The complementary literal.
    pub const fn not(self) -> Lit {
        Lit(self.0 ^ 1)
    }
    /// Index into a per-literal array.
    pub(super) const fn idx(self) -> usize {
        self.0 as usize
    }
}

/// The outcome of a SAT query.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Sat {
    /// Satisfiable; read the model with [`Solver::model_value`](crate::sat::Solver::model_value).
    Sat,
    /// Unsatisfiable, established by a conflict at decision level 0.
    Unsat,
    /// A fixed capacity was exhausted. Not a proof of anything.
    Unknown,
}

impl fmt::Display for Sat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Sat::Sat => f.write_str("sat"),
            Sat::Unsat => f.write_str("unsat"),
            Sat::Unknown => f.write_str("unknown (resource exhausted)"),
        }
    }
}
