//! Asking whether a formula holds.

use crate::sat::Budget;
use crate::smt::engine::with_engine;
use crate::smt::ops::{iff, implies};
use crate::smt::term::Pred;
use crate::smt::verdict::Verdict;

/// Whether `p` is true for every input.
pub fn prove(p: Pred) -> Verdict {
    with_engine(|e| e.prove(p.0, &Budget::default()))
}

/// An input for which `p` is true.
///
/// [`Verdict::Unsat`] says there is none. Any other answer but
/// [`Verdict::Unknown`] says there is one.
pub fn find_model(p: Pred) -> Verdict {
    with_engine(|e| e.find(p.0, &Budget::default()))
}

/// Whether `post` is true for every input for which `pre` is.
///
/// This is so for any `post` when nothing makes `pre` true, so ask
/// [`find_model`] about `pre` too.
pub fn prove_implies(pre: Pred, post: Pred) -> Verdict {
    prove(implies(pre, post))
}

/// Whether `a` and `b` are the same for every input.
pub fn prove_equiv(a: Pred, b: Pred) -> Verdict {
    prove(iff(a, b))
}

/// The same for a caller with a clock, which give up at a time.
#[cfg(feature = "std")]
pub(crate) mod until {
    use super::*;
    use std::time::Instant;

    /// How long is searched for an answer that one can do without. It is a number of steps and
    /// not a time, so that the answer does not depend on what else the machine does.
    #[derive(Clone, Copy, Debug)]
    pub(crate) enum Effort {
        /// Enough for what follows from a few numbers.
        Little = 2_000_000,
        /// Enough for what is known of each element of a sequence.
        Fair = 60_000_000,
    }

    fn budget(deadline: Option<Instant>) -> Budget {
        Budget { deadline, ..Budget::default() }
    }

    pub(crate) fn prove_implies(pre: Pred, post: Pred, deadline: Option<Instant>) -> Verdict {
        let p = implies(pre, post);
        with_engine(|e| e.prove(p.0, &budget(deadline)))
    }

    pub(crate) fn find_model(p: Pred, deadline: Option<Instant>) -> Verdict {
        with_engine(|e| e.find(p.0, &budget(deadline)))
    }

    /// Whether there is an input for `p`. `None` when that was not decided.
    pub(crate) fn is_possible(p: Pred, deadline: Option<Instant>) -> Option<bool> {
        with_engine(|e| e.is_possible(p.0, &budget(deadline)))
    }

    /// The same for one who can do without an answer, and for whom a hard question is as good
    /// as a no.
    pub(crate) fn is_soon_possible(
        p: Pred,
        effort: Effort,
        deadline: Option<Instant>,
    ) -> Option<bool> {
        with_engine(|e| e.is_possible(p.0, &budget(deadline).with(effort as u64)))
    }
}

/// The number a variable has in an input for which the last question of [`until::is_possible`]
/// was a yes.
#[cfg(feature = "std")]
pub(crate) fn held(index: u32) -> u128 {
    with_engine(|e| e.held(index))
}

/// The number a variable has in the input the last query found. `None` when the formula
/// does not depend on it.
#[cfg(feature = "std")]
pub(crate) fn found(index: u32) -> Option<u128> {
    with_engine(|e| e.input(index))
}
