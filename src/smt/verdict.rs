//! What a query answers, and the input that shows it.

use crate::smt::limits::MAX_CEX;
use core::fmt;

/// An input for which a formula has the value that was asked about.
///
/// It has every variable the formula depends on, up to [`MAX_CEX`]. When there are more,
/// [`Cex::is_complete`] is false.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Cex {
    assignments: [(u32, u8, u128); MAX_CEX],
    n: u8,
    total: u32,
}

impl Cex {
    pub(crate) const EMPTY: Cex = Cex { assignments: [(0, 0, 0); MAX_CEX], n: 0, total: 0 };

    /// Add a variable, keeping them in the order of their index.
    pub(crate) fn push(&mut self, var: u32, width: u8, value: u128) {
        self.total += 1;
        let n = self.n as usize;
        let at = self.assignments[..n].partition_point(|a| a.0 < var);
        if at == MAX_CEX {
            return;
        }
        let end = n.min(MAX_CEX - 1);
        self.assignments.copy_within(at..end, at + 1);
        self.assignments[at] = (var, width, value);
        self.n = (end + 1) as u8;
    }

    /// The number a variable has, by its index.
    pub fn value_of(&self, var: u32) -> Option<u128> {
        self.iter().find(|a| a.0 == var).map(|a| a.2)
    }

    /// How many assignments it carries.
    pub fn len(&self) -> usize {
        self.n as usize
    }

    /// Whether the formula depends on no variable.
    pub fn is_empty(&self) -> bool {
        self.n == 0
    }

    /// Each variable's index, width and value.
    pub fn iter(&self) -> impl Iterator<Item = (u32, u8, u128)> + '_ {
        self.assignments[..self.len()].iter().copied()
    }

    /// Whether every variable the formula depends on is among the assignments.
    pub fn is_complete(&self) -> bool {
        u32::from(self.n) == self.total
    }

    /// How many variables the formula depends on.
    pub fn total(&self) -> u32 {
        self.total
    }
}

impl fmt::Debug for Cex {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Cex({self})")
    }
}

impl fmt::Display for Cex {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, (v, w, val)) in self.iter().enumerate() {
            let sep = if i > 0 { ", " } else { "" };
            write!(f, "{sep}v{v}:u{w} = {val}")?;
        }
        if !self.is_complete() {
            write!(f, " … {}/{} shown (TRUNCATED)", self.n, self.total)?;
        }
        Ok(())
    }
}

/// The answer to a query.
///
/// `Valid` and `Unsat` are proofs over every input. The other two are not the opposite of
/// each other: `Unknown` says nothing about the formula.
#[allow(clippy::large_enum_variant)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[must_use = "a query that is not looked at has proved nothing"]
pub enum Verdict {
    /// True for every input.
    Valid,
    /// False for every input.
    Unsat,
    /// The input asked for: from [`prove`](crate::smt::prove) one that makes the formula
    /// false, from [`find_model`](crate::smt::find_model) one that makes it true.
    ///
    /// The formula was run on it, so it is one. When a formula is false for every input,
    /// `prove` may give one of them in place of [`Verdict::Unsat`], and `find_model` one in
    /// place of [`Verdict::Valid`] when it is true for every input.
    Counterexample(Cex),
    /// Not decided. [`why_unknown`](crate::smt::why_unknown) has the reason.
    Unknown,
}

impl Verdict {
    /// Whether the formula was proved to be true for every input.
    pub const fn is_proved(&self) -> bool {
        matches!(self, Verdict::Valid)
    }

    /// Whether there is an answer at all.
    pub const fn is_decided(&self) -> bool {
        !matches!(self, Verdict::Unknown)
    }
}

impl fmt::Display for Verdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Verdict::Valid => write!(f, "valid (proved for all inputs)"),
            Verdict::Unsat => write!(f, "unsat (no input satisfies it)"),
            Verdict::Counterexample(c) => write!(f, "refuted: {}", c),
            Verdict::Unknown => write!(
                f,
                "unknown (no conclusion: budget exhausted, ill-formed query, or stale handle)"
            ),
        }
    }
}
