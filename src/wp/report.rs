//! Proving the claims of a program, and what that shows.

use crate::smt::{self, Pred, Verdict};
use crate::wp::obligation::{Claims, MAX_OBLIGATIONS, Obligation, Rule};
use crate::wp::stmt::{Proc, Stmt};
use crate::wp::transform::{before, is_measured};
use core::fmt;

/// What was found out about a program.
///
/// Everything is proved when the report is made, so it can be read after the arena is
/// reset, and nothing but [`verify`] can make one.
#[derive(Clone, Copy)]
#[must_use = "a report that is not looked at has shown nothing"]
pub struct Report {
    /// Each claim and whether it was proved, the postcondition last.
    checked: [(Rule, bool); MAX_CHECKED],
    n: usize,
    failure: Option<(Obligation, Verdict)>,
    ends: bool,
}

/// The claims, too many of them, the precondition and the postcondition.
const MAX_CHECKED: usize = MAX_OBLIGATIONS + 3;

/// What a [`Report`] shows.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Established {
    /// Nothing: some claim was not proved.
    Nothing,
    /// Every claim is true of a run that ends. Nothing says that every run does.
    Partial,
    /// Every run ends, and every claim is true.
    Total,
}

impl Report {
    /// The first claim that was not proved, in the order of the program, with what the
    /// engine said of it.
    ///
    /// The formula is in the arena, and gone after a reset. The verdict stays.
    pub fn first_failure(&self) -> Option<(Obligation, Verdict)> {
        self.failure
    }

    /// Every claim that was looked at and whether it was proved, in the order of the
    /// program. The postcondition, [`Rule::Body`], is last.
    pub fn claims(&self) -> impl Iterator<Item = (Rule, bool)> + '_ {
        self.checked[..self.n].iter().copied()
    }

    /// Whether every claim was proved.
    pub fn is_verified(&self) -> bool {
        self.failure.is_none()
    }

    /// Whether every loop was shown to end, those of the procedures it calls included.
    ///
    /// That a variant of such a procedure gets smaller is a claim of its own report, as
    /// everything about its body is. See [`verify_proc`].
    pub fn terminates(&self) -> bool {
        self.ends
    }

    /// What the report shows.
    pub fn establishes(&self) -> Established {
        match (self.is_verified(), self.terminates()) {
            (false, _) => Established::Nothing,
            (true, false) => Established::Partial,
            (true, true) => Established::Total,
        }
    }

    fn add(&mut self, rule: Rule, goal: Pred, verdict: Verdict) {
        let proved = verdict.is_proved();
        self.checked[self.n] = (rule, proved);
        self.n += 1;
        if !proved && self.failure.is_none() {
            self.failure = Some((Obligation { rule, goal }, verdict));
        }
        self.ends &= proved || !matches!(rule, Rule::LoopVariant | Rule::DivergentCall);
    }

    /// Report a fault that is no formula.
    fn fault(&mut self, rule: Rule) {
        self.add(rule, smt::truth(false), Verdict::Unsat);
    }
}

impl fmt::Debug for Report {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Report")
            .field("claims", &&self.checked[..self.n])
            .field("failure", &self.failure)
            .field("ends", &self.ends)
            .finish()
    }
}

/// Whether a program that is started where `pre` is true keeps every claim it makes, and
/// has made `post` true if it ends.
///
/// A program that calls a [`Proc`] is only shown to be right if the procedure keeps its
/// contract, which [`verify_proc`] shows.
pub fn verify(s: &Stmt<'_>, pre: Pred, post: Pred) -> Report {
    let mut report = Report {
        checked: [(Rule::Body, false); MAX_CHECKED],
        n: 0,
        failure: None,
        ends: is_measured(s),
    };
    if smt::find_model(pre) == Verdict::Unsat {
        report.fault(Rule::VacuousPrecondition);
    }
    let claims = Claims::of(s);
    for c in claims.iter() {
        let goal = smt::implies(pre, c.goal);
        match c.reach {
            None => report.add(c.rule, goal, smt::prove(goal)),
            Some(reach) => {
                let nothing_past = smt::prove(goal).is_proved();
                if nothing_past && !smt::prove_implies(pre, reach).is_proved() {
                    report.fault(c.rule);
                }
            }
        }
    }
    if claims.dropped {
        report.fault(Rule::ObligationOverflow);
    }
    let goal = smt::implies(pre, before(s, post, false));
    report.add(Rule::Body, goal, smt::prove(goal));
    report
}

/// Whether a procedure keeps its contract. Do this once for each procedure a program calls.
pub fn verify_proc(p: &Proc<'_>) -> Report {
    verify(p.body, p.requires, p.ensures)
}
