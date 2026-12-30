//! Proofs as values.
//!
//! [`Theorem`] is about types: a proposition is a type, and a proof of it a value that only
//! the functions here can make. Something false has no proof, so a program that needs one
//! does not compile:
//!
//! ```
//! use verif::assert_proof;
//! use verif::proof::{And, Equals, Imp, Truth};
//!
//! assert_proof!(And<Truth, Imp<Truth, Truth>>);
//! assert_proof!(Equals<u8, u8>);
//! ```
//!
//! ```compile_fail
//! use verif::assert_proof;
//! use verif::proof::{Falsity, Imp, Truth};
//!
//! assert_proof!(Imp<Truth, Falsity>);
//! ```
//!
//! ```compile_fail
//! verif::assert_proof!(verif::proof::Falsity);
//! ```
//!
//! A [`Certificate`] is about a formula. Only the solver makes one, when it has proved the
//! formula, and what is made from certificates is proved again or follows from them.

use crate::smt::engine::is_current;
use crate::smt::{self, Pred};
use core::marker::PhantomData;

// ---------------------------------------------------------------------------
// Type-level kernel
// ---------------------------------------------------------------------------

/// The proposition that is trivially true.
pub struct Truth;

/// The proposition that is false. Note: no `Theorem` impl, and none can exist.
pub enum Falsity {}

/// Conjunction of two propositions.
pub struct And<P, Q>(PhantomData<(P, Q)>);

/// Implication between two propositions.
pub struct Imp<P, Q>(PhantomData<(P, Q)>);

/// Type-level equality. Only `Equals<A, A>` is inhabited.
pub struct Equals<A, B>(PhantomData<(A, B)>);

/// A proposition with a proof.
///
/// It cannot be implemented elsewhere, so what is one is decided here:
///
/// ```compile_fail
/// struct FermatIsWrong;
/// impl verif::proof::Theorem for FermatIsWrong {
///     type Proof = ();
/// }
/// ```
pub trait Theorem: sealed::Sealed {
    /// The proof term for this proposition.
    type Proof;
}

mod sealed {
    /// The propositions of this module.
    pub trait Sealed {}
    impl Sealed for super::Truth {}
    impl<P, Q> Sealed for super::And<P, Q> {}
    impl<P, Q> Sealed for super::Imp<P, Q> {}
    impl<A, B> Sealed for super::Equals<A, B> {}
}

/// The unique proof of [`Truth`].
#[derive(Debug, Clone, Copy)]
pub struct TruthProof;

/// Proof of [`And<P, Q>`] from proofs of `P` and `Q`.
#[derive(Debug, Clone, Copy)]
pub struct AndProof<A, B> {
    /// Proof of the left conjunct.
    pub left: A,
    /// Proof of the right conjunct.
    pub right: B,
}

/// Proof of [`Imp<P, Q>`]: a function turning a proof of `P` into a proof of `Q`.
#[derive(Clone, Copy)]
pub struct ImpProof<A, B> {
    /// The witness function.
    pub run: fn(A) -> B,
}

/// Proof of [`Equals<A, A>`].
#[derive(Debug, Clone, Copy)]
pub struct Refl;

impl Theorem for Truth {
    type Proof = TruthProof;
}

impl<P: Theorem, Q: Theorem> Theorem for And<P, Q> {
    type Proof = AndProof<P::Proof, Q::Proof>;
}

impl<P: Theorem, Q: Theorem> Theorem for Imp<P, Q> {
    // A function from proofs to proofs. Without the bounds `Truth => Falsity` would be a
    // theorem.
    type Proof = ImpProof<P::Proof, Q::Proof>;
}

impl<A> Theorem for Equals<A, A> {
    type Proof = Refl;
}

/// Introduce a conjunction.
pub fn conj<P: Theorem, Q: Theorem>(p: P::Proof, q: Q::Proof) -> AndProof<P::Proof, Q::Proof> {
    AndProof { left: p, right: q }
}

/// Eliminate a conjunction (left projection).
pub fn conj_left<P: Theorem, Q: Theorem>(p: AndProof<P::Proof, Q::Proof>) -> P::Proof {
    p.left
}

/// Eliminate a conjunction (right projection).
pub fn conj_right<P: Theorem, Q: Theorem>(p: AndProof<P::Proof, Q::Proof>) -> Q::Proof {
    p.right
}

/// Introduce an implication from a function that maps proofs to proofs.
pub fn imp_intro<P: Theorem, Q: Theorem>(
    f: fn(P::Proof) -> Q::Proof,
) -> ImpProof<P::Proof, Q::Proof> {
    ImpProof { run: f }
}

/// Modus ponens: from `P => Q` and `P`, conclude `Q`.
pub fn modus_ponens<P: Theorem, Q: Theorem>(
    imp: ImpProof<P::Proof, Q::Proof>,
    p: P::Proof,
) -> Q::Proof {
    (imp.run)(p)
}

/// The one proof of reflexivity.
pub fn refl<A>() -> Refl {
    Refl
}

/// `P => P`, for any provable `P`.
pub fn id_imp<P: Theorem>() -> ImpProof<P::Proof, P::Proof> {
    ImpProof { run: |p| p }
}

/// `Truth` is provable, always.
pub fn truth_proof() -> TruthProof {
    TruthProof
}

// ---------------------------------------------------------------------------
// Certificates from the decision procedure
// ---------------------------------------------------------------------------

/// A formula that was proved.
///
/// There is no other way to one than through [`Certificate::discharge`] and the rules
/// below. It is about a term of the arena it was made in: after a
/// [`reset`](crate::smt::reset) every rule gives `None`.
#[derive(Debug, Clone, Copy)]
pub struct Certificate {
    statement: Pred,
}

impl Certificate {
    /// Prove a formula. `None` when it is not true for every input, or not decided.
    pub fn discharge(statement: Pred) -> Option<Certificate> {
        smt::prove(statement).is_proved().then_some(Certificate { statement })
    }

    /// The formula, if its arena is still there.
    pub fn statement(&self) -> Option<Pred> {
        self.is_current().then_some(self.statement)
    }

    /// Whether the arena the formula is in is still there.
    pub fn is_current(&self) -> bool {
        is_current(self.statement)
    }

    /// From `P` and `Q`, `P && Q`. Nothing is proved again.
    pub fn and(self, other: Certificate) -> Option<Certificate> {
        let both = self.is_current() && other.is_current();
        both.then(|| Certificate { statement: smt::and(self.statement, other.statement) })
    }

    /// From `P`, a formula that follows from it.
    pub fn weaken_to(self, weaker: Pred) -> Option<Certificate> {
        let follows = smt::prove_implies(self.statement, weaker).is_proved();
        follows.then_some(Certificate { statement: weaker })
    }
}

/// An implication that was proved. Like a [`Certificate`], it is about terms of one arena.
#[derive(Debug, Clone, Copy)]
pub struct Implication {
    pre: Pred,
    post: Pred,
}

impl Implication {
    /// Prove `pre => post`.
    pub fn discharge(pre: Pred, post: Pred) -> Option<Implication> {
        smt::prove_implies(pre, post).is_proved().then_some(Implication { pre, post })
    }

    /// Whether the arena the two formulas are in is still there.
    pub fn is_current(&self) -> bool {
        is_current(self.pre) && is_current(self.post)
    }

    /// What it takes, if its arena is still there.
    pub fn antecedent(&self) -> Option<Pred> {
        self.is_current().then_some(self.pre)
    }

    /// What it gives, if its arena is still there.
    pub fn consequent(&self) -> Option<Pred> {
        self.is_current().then_some(self.post)
    }

    /// From `P => Q` and `P`, `Q`. That the certificate is one of `P` is proved, so the
    /// two may be written differently.
    pub fn apply(self, premise: Certificate) -> Option<Certificate> {
        let same = smt::prove_equiv(premise.statement, self.pre).is_proved();
        (same && self.is_current()).then_some(Certificate { statement: self.post })
    }

    /// From `P => Q` and `Q => R`, `P => R`.
    pub fn then(self, next: Implication) -> Option<Implication> {
        let same = smt::prove_equiv(self.post, next.pre).is_proved();
        let both = self.is_current() && next.is_current();
        (same && both).then_some(Implication { pre: self.pre, post: next.post })
    }
}
