//! A function's contract, as written.

/// The clauses of one contract, as text.
///
/// What a clause may say, and what it means, is the evaluator's business
/// (`crate::mir::contract`). This is what the source says and where.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FnContract {
    /// `requires:` what a caller owes.
    pub requires: Vec<String>,
    /// `ensures:` what the function owes back.
    pub ensures: Vec<String>,
    /// `invariant:` what holds at the head of the function's loop.
    ///
    /// It is the induction hypothesis, and guessing one would be guessing the proof. The
    /// text does not say which loop it is about, so a function may have only one.
    pub invariants: Vec<String>,
    /// `decreases:` the measure a recursion counts down.
    ///
    /// Assuming a function's own contract at a recursive call is sound only when some
    /// measure is smaller there than at entry. Without this clause it is not assumed.
    pub decreases: Vec<String>,
    /// `variant:` the measure a loop counts down. An `invariant:` alone shows the loop is
    /// right if it ends; this shows that it ends.
    pub variant: Option<String>,
    /// `unwind:` how many times to go round a loop that has no invariant.
    pub unwind: Option<u32>,
    /// `panics_if:` when the function may panic. It does for no other input.
    pub panics_if: Vec<String>,
    /// `breaks:` the structs whose `invariant:` the function neither relies on nor keeps.
    pub breaks: Vec<String>,
    /// What looks like a clause and is not one, with its line and what is wrong with it.
    ///
    /// A typo such as `ensuers:` must not read as documentation: the function would pass
    /// without the claim its author wrote. One entry refuses the function.
    pub unknown: Vec<(usize, String)>,
    /// The line of the first clause.
    pub line: usize,
}

impl FnContract {
    /// What each clause that is a formula says.
    pub(crate) fn clauses(&self) -> impl Iterator<Item = &str> {
        let all =
            [&self.requires, &self.ensures, &self.invariants, &self.decreases, &self.panics_if];
        all.into_iter().flatten().chain(&self.variant).map(String::as_str)
    }

    /// True when nothing was written, not even something wrong.
    pub fn is_empty(&self) -> bool {
        self.requires.is_empty()
            && self.ensures.is_empty()
            && self.invariants.is_empty()
            && self.decreases.is_empty()
            && self.variant.is_none()
            && self.unwind.is_none()
            && self.panics_if.is_empty()
            && self.breaks.is_empty()
            && self.unknown.is_empty()
    }

    pub(super) fn refuse(&mut self, line: usize, why: impl Into<String>) {
        self.note(line);
        self.unknown.push((line, why.into()));
    }

    pub(super) fn note(&mut self, line: usize) {
        if self.line == 0 {
            self.line = line;
        }
    }
}
