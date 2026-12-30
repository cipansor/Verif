//! From a program to its verification conditions, their proofs, and a text another solver
//! can check.
//!
//! `cargo run --features std --example pipeline`

use verif::prelude::*;
use verif::smt::{implies, truth, with_fresh};
use verif::wp::{Obligation, obligations, verify};

/// ```text
/// sum := 0; i := 0
/// while i < n { sum := sum + step; i := i + 1 }
/// ```
///
/// ends with `sum == n * step`. That takes an invariant that says how `sum` depends on
/// `i`; `linked` is whether it does.
fn accumulate(linked: bool) {
    let [sum, i, n, step] = [var(8), var(8), var(8), var(8)];
    let set = |var, expr| Stmt::Assign { var, expr };
    let link = if linked { sum.eq(i * step) } else { truth(true) };
    let (add, next) = (set(sum, sum + step), set(i, i + 1u32));
    let repeat = Stmt::While {
        cond: i.lt(n),
        invariant: i.le(n) & link,
        variant: Some(n - i),
        body: &Stmt::Seq { first: &add, second: &next },
    };
    let (no_sum, no_i) = (set(sum, word(0, 8)), set(i, word(0, 8)));
    let start = Stmt::Seq { first: &no_sum, second: &no_i };
    let program = Stmt::Seq { first: &start, second: &repeat };
    let (pre, post) = (truth(true), sum.eq(n * step));

    let report = verify(&program, pre, post);
    for (rule, proved) in report.claims() {
        println!("  {rule:?}: {}", if proved { "proved" } else { "not proved" });
    }
    println!("  this shows: {:?}", report.establishes());
    let Some((claim, verdict)) = report.first_failure() else { return };
    println!("  {:?} fails: {verdict}", claim.rule);

    // The same formulas, before anything is proved.
    let mut out = [None; 8];
    let (body, _, all) = obligations(&program, post, &mut out);
    assert!(all, "there is room for each");
    let body = Obligation { rule: Rule::Body, goal: body };
    let failed = out.iter().flatten().chain([&body]).find(|o| o.rule == claim.rule);
    let goal = implies(pre, failed.expect("it is one of them").goal);
    println!("\n{}", Query::new(&[n, step], goal).to_smtlib2());
}

fn main() {
    println!("with sum == i * step in the invariant");
    with_fresh(|| accumulate(true));
    println!("\nwith i <= n alone");
    with_fresh(|| accumulate(false));

    // A formula that needs no program.
    with_fresh(|| {
        let x = var(32);
        verify!((x & 0xffu32).lt_val(256));
        verify_implies!(x.lt_val(16), (x << 4).lt_val(256));
        println!("a mask bounds a word, and a small word can be shifted: proved");
    });
}
