//! What a query answers: a proof, a refutation with its witness, or a refusal.

use crate::smt::limits::MAX_CEX;
use core::fmt;

/// A concrete assignment (model or counterexample), as bit-vector values.
///
/// `MAX_CEX` entries are inlined rather than heap-allocated, which keeps the
/// type `Copy` and allocation-free. That makes this the largest variant of
/// [`Verdict`]; boxing it would require an allocator, which this crate does not
/// use, so the size is accepted deliberately.
///
/// Because the buffer is fixed, a model with more than `MAX_CEX` variables cannot be
/// reported in full. It used to be truncated silently, and `value_of` then returned
/// `None` for a *dropped* variable exactly as it does for one that was never mentioned —
/// so a caller could not tell an incomplete witness from a complete one. A model is the
/// evidence for a refutation; a truncated one is evidence with a hole in it, and the hole
/// has to be visible. [`Cex::is_complete`] reports it, and `total` records how many
/// variables the model actually touched.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Cex {
    pub(super) assignments: [(u32, u8, u64); MAX_CEX],
    pub(super) n: u8,
    /// How many variables the model touched, which may exceed `n` when the buffer was
    /// too small to hold them all. `n < total` means the witness is truncated.
    pub(super) total: u32,
}

impl Cex {
    /// Value assigned to variable `var`, if that variable appears in the model.
    ///
    /// `None` means either that the variable was not mentioned or that the model was
    /// truncated before reaching it. Check [`Cex::is_complete`] to tell those apart; a
    /// `None` from an incomplete model is not evidence that the variable is unconstrained.
    pub fn value_of(&self, var: u32) -> Option<u64> {
        self.assignments[..self.n as usize].iter().find(|a| a.0 == var).map(|a| a.2)
    }

    /// Number of variables reported.
    pub fn len(&self) -> usize {
        self.n as usize
    }

    /// True when no variable was mentioned.
    pub fn is_empty(&self) -> bool {
        self.n == 0
    }

    /// Render the model with source names, e.g. `x = 224, y = 0`.
    ///
    /// `names` maps a variable index to the source name the MIR `debug` binding
    /// recorded for its local. An index with no name -- a temporary, a promoted
    /// constant, a variable the frontend created for an aggregate part -- falls
    /// back to `v{index}:u{width}`, so the rendering is always at least as
    /// readable as the plain `Display` output and never less.
    ///
    /// The type of `names` is a slice of pairs rather than a map because the
    /// engine is `no_std` and allocation-free: the caller owns the table and this
    /// is a lookup, not an allocation.
    ///
    /// `std`-only, like its one caller: the MIR frontend that renders reports is
    /// behind the `std` feature, so this method is too rather than dragging an
    /// allocator into the bare-metal build.
    #[cfg(feature = "std")]
    pub fn render_named(&self, names: &[(&str, u32)]) -> String {
        // The write into a `String` cannot fail, so the `fmt::Result` is ignored
        // rather than threaded back.
        let mut out = String::new();
        let _ = self.fmt_named(&mut out, names);
        out
    }

    /// The one rendering behind both [`fmt::Display`] (which passes no names) and
    /// [`Self::render_named`], so the fallback spelling and the truncation marker
    /// cannot drift between the two.
    fn fmt_named<W: fmt::Write>(&self, w: &mut W, names: &[(&str, u32)]) -> fmt::Result {
        for (i, (v, w_, val)) in self.assignments[..self.n as usize].iter().enumerate() {
            if i > 0 {
                w.write_str(", ")?;
            }
            match names.iter().find(|(_, idx)| idx == v) {
                Some((name, _)) => write!(w, "{name} = {val}")?,
                None => write!(w, "v{v}:u{w_} = {val}")?,
            }
        }
        if !self.is_complete() {
            // Say so in the rendering, not only in the API: a truncated witness printed
            // as if complete is the failure mode this flag exists to prevent.
            write!(w, " … {}/{} shown (TRUNCATED)", self.n, self.total)?;
        }
        Ok(())
    }

    /// True when every variable the model touched is present.
    ///
    /// A complete model is a witness: replaying its assignments satisfies the query. An
    /// incomplete one is a *partial* witness — the assignments it does carry are correct,
    /// but the model also relied on variables that were dropped, so replaying it alone
    /// need not reproduce the verdict.
    pub fn is_complete(&self) -> bool {
        self.n as u32 == self.total
    }

    /// How many variables the model touched, reported or not.
    pub fn total(&self) -> u32 {
        self.total
    }
}

impl fmt::Display for Cex {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // No name table: the unnamed spelling is the fallback inside `fmt_named`,
        // so there is one rendering rather than two that can drift.
        self.fmt_named(f, &[])
    }
}

/// Result of a decision-procedure query.
///
/// The `Counterexample` variant inlines its assignments so that `Verdict` stays
/// `Copy` and allocation-free. That makes it the largest variant, which the
/// `large_enum_variant` lint flags; boxing it would require an allocator, which
/// this crate deliberately does not use.
#[allow(clippy::large_enum_variant)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    /// Holds for every input.
    Valid,
    /// Holds for no input (unsatisfiable).
    Unsat,
    /// A concrete input falsifies the property (for a validity query).
    Counterexample(Cex),
    /// The node budget was exhausted before a conclusion was reached. We refuse
    /// to guess: "unknown" is a first-class, safe answer.
    Unknown,
}

impl Verdict {
    /// True only when the property was *proved*. `Unknown` is not a proof.
    pub const fn is_proved(&self) -> bool {
        matches!(self, Verdict::Valid)
    }

    /// True when the query completed with a definite answer.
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
            // `Unknown` has more than one cause: the node budget, an ill-formed query
            // (a width clash, an out-of-range constant, or a duplicated binding target),
            // an out-of-range variable index, or a stale handle. Naming only the budget
            // made an ill-formed query read as "try a smaller formula". The cause is not
            // carried in the verdict (it would widen a `Copy` enum used in hot loops), so
            // the message stays general and honest.
            Verdict::Unknown => write!(
                f,
                "unknown (no conclusion: budget exhausted, ill-formed query, or stale handle)"
            ),
        }
    }
}
