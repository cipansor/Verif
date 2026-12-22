//! Procedures that are checked once, and calls that rely on what they promise.
//!
//! `cargo run --features std --example contracts`

use verif::smt::{self, Verdict, implies, truth, var, word};
use verif::wp::{Proc, Report, Stmt, may_write, verify, verify_proc};

fn show(what: &str, report: Report) {
    println!("  {what}: {:?}", report.establishes());
    if let Some((claim, verdict)) = report.first_failure() {
        println!("    {:?} is not true", claim.rule);
        if let Verdict::Counterexample(input) = verdict {
            println!("    for example with {input}");
        }
    }
}

fn main() {
    smt::with_fresh(|| {
        let (x, r) = (var(8), var(8));
        let body = Stmt::Assign { var: r, expr: smt::ite(x.lt_val(20), x + 1u32, word(20, 8)) };
        let next = Proc {
            name: "next",
            requires: x.le_val(20),
            ensures: r.le_val(20) & implies(x.lt_val(20), r.eq(x + 1u32)),
            body: &body,
        };
        println!("next(x) -> r: requires x <= 20, ensures r <= 20 && (x < 20 => r == x + 1)");
        show("the body keeps the contract", verify_proc(&next));

        println!("\na := 3; a := next(a)");
        let a = var(8);
        let update = Stmt::Call { proc_: &next, actuals: &[(x, a), (r, a)] };
        let from = |k| Stmt::Assign { var: a, expr: word(k, 8) };
        let (three, many) = (from(3), from(200));
        let program = Stmt::Seq { first: &three, second: &update };
        show("a == 4", verify(&program, truth(true), a.eq_val(4)));
        show("a == 3", verify(&program, truth(true), a.eq_val(3)));

        println!("\na := 200; a := next(a)");
        let program = Stmt::Seq { first: &many, second: &update };
        show("a <= 20", verify(&program, truth(true), a.le_val(20)));

        // In a loop only what the contract promises is known. This one leaves out that the
        // result is at most 20, which the body does, and the loop needs it.
        let weaker = Proc { ensures: implies(x.lt_val(20), r.eq(x + 1u32)), ..next };
        println!("\nwhile k < 4 {{ a := next(a); k := k + 1 }}, where a <= 20 throughout");
        for (what, proc_) in [("with r <= 20 promised", &next), ("without", &weaker)] {
            let k = var(8);
            let call = Stmt::Call { proc_, actuals: &[(x, a), (r, a)] };
            let step = Stmt::Assign { var: k, expr: k + 1u32 };
            let repeat = Stmt::While {
                cond: k.lt_val(4),
                invariant: a.le_val(20),
                variant: Some(word(4, 8) - k),
                body: &Stmt::Seq { first: &call, second: &step },
            };
            show(what, verify(&repeat, a.eq_val(0), a.le_val(20)));
        }

        // What a procedure writes is found in its body, so it cannot be kept from a caller.
        println!("\nhide() writes b and does not say so");
        let b = var(8);
        let hidden = Stmt::Assign { var: b, expr: word(0, 8) };
        let hide =
            Proc { name: "hide", requires: truth(true), ensures: truth(true), body: &hidden };
        let call = Stmt::Call { proc_: &hide, actuals: &[] };
        println!("  may it write b? {}  and a? {}", may_write(&call, b), may_write(&call, a));
        show("b == 7 before and after", verify(&call, b.eq_val(7), b.eq_val(7)));
        show("a == 7 before and after", verify(&call, a.eq_val(7), a.eq_val(7)));
    });
}
