//! Proofs as values: what the compiler checks, and what a certificate is worth.

use verif::prelude::*;
use verif::proof::*;
use verif::smt::{self, truth};

/// That this compiles is the test.
#[test]
fn the_imp_associated_proof_type_is_a_function_between_proofs() {
    assert_proof!(And<Truth, Imp<Truth, Truth>>);
    assert_proof!(Equals<u32, u32>);

    let both = conj::<Truth, Truth>(truth_proof(), truth_proof());
    let left: TruthProof = conj_left::<Truth, Truth>(both);
    let _right: TruthProof = conj_right::<Truth, Truth>(both);

    let same: <Imp<Truth, Truth> as Theorem>::Proof = id_imp::<Truth>();
    let _again: TruthProof = modus_ponens::<Truth, Truth>(same, left);
    let nested: <Imp<Truth, Imp<Truth, Truth>> as Theorem>::Proof =
        imp_intro::<Truth, Imp<Truth, Truth>>(|_| id_imp::<Truth>());
    let _inner = modus_ponens::<Truth, Imp<Truth, Truth>>(nested, left);
}

#[test]
fn a_certificate_is_only_for_what_is_true() {
    smt::with_fresh(|| {
        let x = var(8);
        let fits = Certificate::discharge(x.le_val(255)).unwrap();
        assert_eq!(fits.statement(), Some(x.le_val(255)));
        assert!(Certificate::discharge(x.lt_val(200)).is_none());
        // Whether these are equal has no answer.
        assert!(Certificate::discharge(eq(x, var(16))).is_none());

        assert!(fits.weaken_to(x.ge_val(0)).is_some());
        assert!(fits.weaken_to(x.lt_val(255)).is_none());
        let masked = Certificate::discharge((x & 15u32).lt_val(16)).unwrap();
        let both = fits.and(masked).unwrap();
        assert_eq!(both.statement(), Some(x.le_val(255) & (x & 15u32).lt_val(16)));
    });
}

#[test]
fn implications_are_applied_and_chained() {
    smt::with_fresh(|| {
        let x = var(8);
        let step = |a, b| Implication::discharge(x.lt_val(a), x.lt_val(b));
        assert!(step(32, 16).is_none());
        let (first, second) = (step(16, 32).unwrap(), step(32, 64).unwrap());
        let chain = first.then(second).unwrap();
        assert_eq!(chain.antecedent(), Some(x.lt_val(16)));
        assert_eq!(chain.consequent(), Some(x.lt_val(64)));
        // The end of one is not the start of the other.
        assert!(second.then(first).is_none());

        let small = (x & 15u32).lt_val(16);
        let given = Implication::discharge(small, small | x.lt_val(3)).unwrap();
        let masked = Certificate::discharge(small).unwrap();
        assert_eq!(given.apply(masked).unwrap().statement(), Some(small | x.lt_val(3)));
        assert!(first.apply(masked).is_none());
    });
}

/// In another arena the same handle would be of another formula.
#[test]
fn a_certificate_does_not_survive_an_arena_reset() {
    let (cert, imp) = smt::with_fresh(|| {
        let x = var(8);
        let cert = Certificate::discharge(x.le_val(255)).unwrap();
        assert!(cert.is_current());
        (cert, Implication::discharge(x.lt_val(16), x.lt_val(32)).unwrap())
    });
    smt::with_fresh(|| {
        let y = var(8);
        let now = Certificate::discharge(y.le_val(255)).unwrap();
        assert!(!cert.is_current() && cert.statement().is_none());
        assert!(cert.weaken_to(y.lt_val(200)).is_none());
        assert!(cert.weaken_to(truth(true)).is_none());
        assert!(cert.and(now).is_none() && now.and(cert).is_none() && cert.and(cert).is_none());
        assert!(!imp.is_current() && imp.antecedent().is_none() && imp.consequent().is_none());
        assert!(imp.then(imp).is_none() && imp.apply(now).is_none());
    });
}
