//! Verdicts for a program: which obligations held, and what that establishes.

use crate::smt;
use crate::smt::{Pred, Verdict};
use crate::wp::collect::push_notice;
use crate::wp::obligation::{MAX_OBLIGATIONS, Obligation, Rule, obligations_checked};
use crate::wp::stmt::{Proc, Stmt};

/// The result of verifying a program: every obligation, in the order the rules
/// were applied, plus the verdict of the contract as a whole.
#[derive(Debug, Clone, Copy)]
pub struct Report {
    /// Loop, assertion and call obligations, in the order generated, plus one spare
    /// slot at the end for a report-level finding. See [`MAX_OBLIGATIONS`].
    pub obligations: [Option<Obligation>; MAX_OBLIGATIONS + 1],
    /// How many entries of `obligations` are set.
    pub count: usize,
    /// The overall contract condition, `pre => wp(body, post)`.
    pub contract: Obligation,
}

impl Report {
    /// The first obligation that did not hold, or `None` when everything did.
    pub fn first_failure(&self) -> Option<(Obligation, Verdict)> {
        for ob in self.obligations[..self.count].iter().flatten() {
            let v = ob.discharge();
            if !v.is_proved() {
                return Some((*ob, v));
            }
        }
        let v = self.contract.discharge();
        if v.is_proved() { None } else { Some((self.contract, v)) }
    }

    /// True when every obligation, including the contract itself, was proved.
    pub fn is_verified(&self) -> bool {
        self.first_failure().is_none()
    }

    /// True when every loop in the program carried a variant **that was proved to
    /// decrease**.
    ///
    /// Without a variant, a verified report only means *partial* correctness: correct
    /// if the program terminates. With a discharged variant for each loop, progress is
    /// proved too. A program with no loops counts as terminating, since there is
    /// nothing that could diverge.
    ///
    /// The variant obligations must be *discharged*, not merely present. A variant that
    /// is supplied but does not decrease proves nothing, so a report is `Total` only
    /// when each one was established. This was a real defect: counting variants instead
    /// of discharging them let a report call itself `Total` on the strength of a measure
    /// it had failed to justify. `a_variant_that_does_not_decrease_is_not_termination`
    /// in `tests/wp.rs` pins it.
    pub fn terminates(&self) -> bool {
        let mut loops = 0;
        let mut variants = 0;
        for ob in self.obligations[..self.count].iter().flatten() {
            match ob.rule {
                Rule::LoopPreserve => loops += 1,
                // Present *and* proved: an obligation that did not discharge is not
                // evidence of progress.
                Rule::LoopVariant if ob.discharge().is_proved() => variants += 1,
                // A call to a never-returning procedure is a termination finding, not a
                // loop one, so it has to be checked here too. Without this, a program
                // whose only divergence is a divergent call has `loops == variants == 0`
                // and this method would report progress on the strength of the loops it
                // does not have. `establishes` already refuses it via `is_verified`, but
                // `correctness` asks this question alone, and the answer has to be right
                // on its own.
                Rule::DivergentCall => return false,
                _ => {}
            }
        }
        loops == variants
    }

    /// What a verified report actually establishes.
    ///
    /// `Total` means every loop carried a variant that was proved to decrease, so
    /// termination is established as well as the contract. `Partial` means the contract
    /// holds for any run that terminates, but divergence is not ruled out.
    ///
    /// For a report that *is* verified, this is the honest classification. For one that
    /// is not, read it as the best case: it classifies what the obligations would
    /// establish if they all held. Check [`Report::is_verified`] first, or use
    /// [`Report::establishes`], which asks both questions at once.
    pub fn correctness(&self) -> Correctness {
        if self.terminates() { Correctness::Total } else { Correctness::Partial }
    }

    /// The single question a caller usually means to ask: what, if anything, did this
    /// report actually establish?
    ///
    /// [`Report::is_verified`] and [`Report::correctness`] answer two halves of that
    /// question, and asking only one of them is easy to get wrong — a `Total` claim
    /// from an unverified report is worth nothing. This asks both, so the answer cannot
    /// be read off the wrong half.
    pub fn establishes(&self) -> Established {
        if !self.is_verified() {
            Established::Nothing
        } else if self.terminates() {
            Established::Total
        } else {
            Established::Partial
        }
    }
}

/// What a [`Report`] actually established, as one value.
///
/// [`Report::establishes`] produces this. It exists because "is it verified?" and
/// "does it cover termination?" are two questions whose answers are only useful
/// together, and a caller who reads one of them in isolation can conclude the wrong
/// thing from a report that failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Established {
    /// Nothing: the report was not verified, so no claim was established. The other two
    /// variants say nothing about a report in this state, which is why this one exists.
    Nothing,
    /// The contract holds for any run that terminates; divergence is not ruled out.
    Partial,
    /// The contract holds and every loop was proved to make progress.
    Total,
}

/// How much a verified [`Report`] establishes.
///
/// This is the distinction between Hoare logic and total correctness, made
/// explicit in the type system rather than left to the reader.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Correctness {
    /// The contract holds whenever the program terminates. Divergent loops are
    /// not ruled out, because no loop carried a variant.
    Partial,
    /// The contract holds and every loop makes progress, so the program does
    /// terminate.
    Total,
}

/// Verify a program against a contract: for every input satisfying `pre`,
/// executing `s` establishes `post`.
///
/// This discharges the loop obligations *and* the body condition, and reports the
/// first failure with the rule that produced it.
pub fn verify(s: &Stmt<'_>, pre: Pred, post: Pred) -> Report {
    let mut slots: [Option<Obligation>; MAX_OBLIGATIONS + 1] = [None; MAX_OBLIGATIONS + 1];
    let (goal, mut count, overflow, vacuous, divergent) = obligations_checked(s, post, &mut slots);

    // An assertion's recorded goal has already been rewritten by the assignments
    // that dominate it, so it is `wp(prefix, c)`. The obligation to discharge is
    // that the precondition establishes it: `pre => wp(prefix, c)`. Loop goals are
    // deliberately left alone; see `obligations` for why.
    for slot in slots[..count].iter_mut() {
        if let Some(ob) = slot {
            if ob.rule == Rule::Assertion || ob.rule == Rule::CallRequires {
                *slot = Some(Obligation::new(ob.rule, smt::implies(pre, ob.goal)));
            }
        }
    }

    // A dropped obligation is a claim that was never checked. Record it as a failure
    // rather than letting `verified` mean "the ones that fit were fine": the report has
    // to shrink to what was actually proved. `false` is the goal because the obligation
    // is not about the program's state — it is about the report's own completeness.
    // Least severe first; each call may overwrite the single reserved slot, so the most
    // severe finding is the one that survives.
    if vacuous {
        push_notice(&mut slots, &mut count, Rule::VacuousAssume, smt::truth(false));
    }
    if overflow {
        push_notice(&mut slots, &mut count, Rule::ObligationOverflow, smt::truth(false));
    }

    // A precondition that cannot hold makes every obligation vacuously true, so the
    // report would say `verified` / `Total` about a specification that constrains
    // nothing. Checked *after* the overflow notice so that a report which is both
    // overflowing and vacuous still fits: the vacuity finding then overwrites the
    // reserved slot, which is the right precedence — vacuity is the stronger statement,
    // since it says the contract was never about anything.
    if smt::prove(smt::not(pre)).is_proved() {
        push_notice(&mut slots, &mut count, Rule::VacuousPrecondition, smt::truth(false));
    }

    // A call to a procedure whose postcondition cannot hold never returns, so every claim
    // after it is vacuously true. Same precedence argument as the two findings above:
    // recorded last, in the reserved slot, because "the program cannot get past this call"
    // is the strongest statement the report can make about it.
    if divergent {
        push_notice(&mut slots, &mut count, Rule::DivergentCall, smt::truth(false));
    }

    Report {
        obligations: slots,
        count,
        contract: Obligation::new(Rule::Body, smt::implies(pre, goal)),
    }
}

/// Verify one procedure against its own contract: for every input satisfying
/// `p.requires`, executing `p.body` establishes `p.ensures`.
///
/// This is the "once" half of modular verification. Do it for every procedure in
/// the program, then [`verify_modular`] can reason about the calls without looking
/// at any body again.
///
/// It is deliberately thin. `verify_proc` and [`verify`] differ only in which
/// predicate they take as the precondition, and that is the point: a procedure is
/// nothing more than a body with a contract attached, so it must not need a
/// different prover.
pub fn verify_proc(p: &Proc<'_>) -> Report {
    verify(p.body, p.requires, p.ensures)
}

/// The report for a program, with the *call obligations* attached to the
/// procedures they belong to.
///
/// [`verify`] checks a program's own loops and assertions. A call adds two things:
/// the obligation that the caller establishes the callee's precondition (checked
/// here), and the right to assume the callee's postcondition (which is sound only
/// if someone verified the callee's body — see [`verify_proc`]).
///
/// The obligation to establish a precondition is attached to the *caller*, not the
/// callee, because that is whose fault a failure is. This function returns the
/// caller's report; the callee's obligations come from [`verify_proc`].
pub fn verify_modular(s: &Stmt<'_>, pre: Pred, post: Pred) -> Report {
    verify(s, pre, post)
}

/// Convenience: verify and return just the overall verdict, treating a loop
/// failure as a failure of the contract.
pub fn verify_contract(s: &Stmt<'_>, pre: Pred, post: Pred) -> Verdict {
    match verify(s, pre, post).first_failure() {
        None => Verdict::Valid,
        Some((_, v)) => v,
    }
}
