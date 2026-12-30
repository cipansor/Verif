//! Contracts over symbolic values: what a caller must give, and what it then gets.
//!
//! For a program with assignments, loops and calls see [`crate::wp`]; for a Rust function,
//! the `mir` module.

use crate::proof::Certificate;
use crate::smt::{self, Pred, Var, Verdict};

/// A precondition that is still without its postcondition.
#[derive(Debug, Clone, Copy)]
pub struct Precondition(Pred);

/// Wherever the precondition holds, the postcondition does.
#[derive(Debug, Clone, Copy)]
pub struct Contract {
    pre: Pred,
    post: Pred,
}

/// State a precondition.
pub fn requires(pre: Pred) -> Precondition {
    Precondition(pre)
}

/// Add the postcondition.
pub fn ensures(pre: Precondition, post: Pred) -> Contract {
    Contract { pre: pre.0, post }
}

impl Contract {
    /// Prove the contract for every input.
    ///
    /// * [`Verdict::Valid`]: it holds, and there are inputs it is about.
    /// * [`Verdict::Counterexample`]: an input that meets the precondition and not the
    ///   postcondition.
    /// * [`Verdict::Unsat`]: no input meets the precondition, or each that there is breaks
    ///   the postcondition.
    /// * [`Verdict::Unknown`]: neither was shown, for the contract or for whether its
    ///   precondition can hold.
    pub fn discharge(&self) -> Verdict {
        match smt::find_model(self.pre) {
            Verdict::Valid | Verdict::Counterexample(_) => smt::prove_implies(self.pre, self.post),
            nothing => nothing,
        }
    }

    /// The precondition.
    pub fn precondition(&self) -> Pred {
        self.pre
    }

    /// The postcondition.
    pub fn postcondition(&self) -> Pred {
        self.post
    }

    /// A certificate for `pre => post`, where [`discharge`](Contract::discharge) proves it.
    pub fn certify(&self) -> Option<Certificate> {
        if !self.discharge().is_proved() {
            return None;
        }
        Certificate::discharge(smt::implies(self.pre, self.post))
    }
}

/// Prove that `body` turns every `width`-bit input that meets `pre` into an output that
/// meets `post`. It runs in an arena of its own.
pub fn verify_body(
    width: u8,
    pre: impl Fn(Var) -> Pred,
    body: impl Fn(Var) -> Var,
    post: impl Fn(Var, Var) -> Pred,
) -> Verdict {
    smt::with_fresh(|| {
        let input = smt::var(width);
        ensures(requires(pre(input)), post(input, body(input))).discharge()
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn below(pre: u128, post: u128) -> Contract {
        let x = smt::var(8);
        ensures(requires(smt::ult_const(x, pre)), smt::ult_const(x, post))
    }

    #[test]
    fn a_contract_is_proved_or_refuted() {
        smt::with_fresh(|| {
            assert_eq!(below(16, 32).discharge(), Verdict::Valid);
            assert!(below(16, 32).certify().is_some());
            let Verdict::Counterexample(c) = below(32, 16).discharge() else { panic!() };
            assert!((16..32).contains(&c.iter().next().unwrap().2));
            assert!(below(32, 16).certify().is_none());
        });
    }

    #[test]
    fn a_contract_about_no_input_is_not_proved() {
        smt::with_fresh(|| {
            assert_eq!(below(0, 16).discharge(), Verdict::Unsat);
            assert!(below(0, 16).certify().is_none());
            // Whether these two are ever equal has no answer.
            let mixed = smt::eq(smt::var(8), smt::var(16));
            assert_eq!(ensures(requires(mixed), smt::truth(true)).discharge(), Verdict::Unknown);
        });
    }

    #[test]
    fn a_body_is_checked_at_the_width_it_is_given() {
        let next = |x| smt::add(x, smt::word(1, smt::bits(x)));
        let grows = |x, y| smt::ult(x, y);
        for w in [8, 32, 64] {
            let bounded = verify_body(w, |x| smt::ult_const(x, 100), next, grows);
            assert!(bounded.is_proved(), "{w}: {bounded}");
            let any = verify_body(w, |_| smt::truth(true), next, grows);
            assert!(matches!(any, Verdict::Counterexample(_)), "{w}: {any}");
        }
    }
}
