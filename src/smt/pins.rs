//! Variables a precondition leaves one value for.

use crate::smt::engine::with_engine;
use crate::smt::limits::MAX_SPINE;
use crate::smt::term::{FIRST, Id, Op, Pred};
use std::vec::Vec;

/// The variables that have one value whenever `p` is true, with that value.
///
/// Those are the ones `p` equates with a constant in one of its conjuncts, and then the
/// ones it equates with what is computed from those.
pub(crate) fn pinned_vars(p: Pred) -> Vec<(u32, u128)> {
    with_engine(|e| {
        let p = e.terms.open(p.0);
        let mut pins: Vec<(u32, u128)> = Vec::new();
        if p < FIRST {
            return pins;
        }
        let mut leaves: [Id; MAX_SPINE] = [0; MAX_SPINE];
        let n = e.terms.spine(Op::And, p, &mut leaves);
        loop {
            let before = pins.len();
            for &leaf in &leaves[..n] {
                let eq = e.terms.node(leaf);
                if eq.op != Op::Eq {
                    continue;
                }
                for (v, other) in [(eq.a, eq.b), (eq.b, eq.a)] {
                    let var = e.terms.node(v);
                    if var.op != Op::Var || pins.iter().any(|(i, _)| *i == var.a) {
                        continue;
                    }
                    e.cone.collect(&e.terms, [other].into_iter());
                    let known = |i: u32| pins.iter().find(|(j, _)| *j == i).map(|(_, k)| *k);
                    e.evaluate(|_, i| known(i));
                    if let Some(k) = e.result(other) {
                        pins.push((var.a, k));
                    }
                }
            }
            if pins.len() == before {
                return pins;
            }
        }
    })
}
