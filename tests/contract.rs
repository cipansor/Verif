//! The two ways to state a contract, checked against each other and against running it.

use verif::contract::{self, Contract, Pred as Runtime};
use verif::prelude::*;
use verif::{smt, wp};

/// `if x < lo { lo } else if x > hi { hi } else { x }`
fn clamp(x: u8, lo: u8, hi: u8) -> u8 {
    x.max(lo).min(hi)
}

#[test]
fn a_program_is_proved_where_running_it_never_fails() {
    for limit in [19u8, 20, 100, 199, 200, 201, 255] {
        let report = smt::with_fresh(|| {
            let (x, y) = (var(8), var(8));
            let set = |v| Stmt::Assign { var: y, expr: v };
            let (low, high, same) = (set(word(20, 8)), set(word(200, 8)), set(x));
            let upper = Stmt::If { cond: x.gt_val(200), then_: &high, else_: &same };
            let both = Stmt::If { cond: x.lt_val(20), then_: &low, else_: &upper };
            wp::verify(&both, x.ge_val(1), y.le_val(limit.into()))
        });
        let fails = (1..=255u8).find(|&x| clamp(x, 20, 200) > limit);
        assert_eq!(report.is_verified(), fails.is_none(), "{limit}");
        if let Some((_, Verdict::Counterexample(c))) = report.first_failure() {
            let x = c.value_of(0).expect("x is what it is about") as u8;
            assert!(x >= 1 && clamp(x, 20, 200) > limit, "{c}");
        }
    }
}

/// `x <= 100` for a number, and for all of them.
#[test]
fn a_runtime_predicate_means_what_the_symbolic_one_does() {
    type Rust = fn(u64) -> Runtime;
    type Symbolic = fn(Var, u64) -> Pred;
    let pairs: [(Rust, Symbolic); 6] = [
        (Runtime::Eq, |x, k| x.eq_val(k.into())),
        (Runtime::Ne, |x, k| smt::not(x.eq_val(k.into()))),
        (Runtime::Lt, |x, k| x.lt_val(k.into())),
        (Runtime::Le, |x, k| x.le_val(k.into())),
        (Runtime::Gt, |x, k| x.gt_val(k.into())),
        (Runtime::Ge, |x, k| x.ge_val(k.into())),
    ];
    smt::with_fresh(|| {
        let x = var(8);
        for (runtime, symbolic) in pairs {
            for k in [0, 1, 100, 254, 255, 256, 1000] {
                let p = symbolic(x, k);
                for v in 0..256 {
                    let got = smt::evaluate_pred(p, |_| Some(v.into()));
                    assert_eq!(got, Some(runtime(k).eval(v)), "{:?} of {v}", runtime(k));
                }
            }
        }
    });
}

#[test]
fn a_contract_is_checked_and_proved() {
    let c = Contract::new(Runtime::Le(100), Runtime::Lt(200));
    assert!(c.check_pre(100).is_ok() && c.check_post(199).is_ok());
    assert_eq!(c.check_pre(101).unwrap_err().kind, contract::Obligation::Precondition);
    assert_eq!(c.check_post(200).unwrap_err().kind, contract::Obligation::Postcondition);
    smt::with_fresh(|| {
        let x = var(8);
        assert!(contract! { requires x.le_val(100), ensures x.lt_val(200) }.is_proved());
        assert!(!contract! { requires x.le_val(200), ensures x.lt_val(200) }.is_proved());
    });
}
