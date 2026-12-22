//! What each statement does to a claim, and what a report says.
//!
//! `tests/{wp,call,loopdiff,modular_differential}.rs` run programs and compare.

use crate::smt::{self, Pred, Var, Verdict, truth, var, word};
use crate::wp::*;

fn proved(s: &Stmt<'_>, pre: Pred, post: Pred) -> bool {
    let report = verify(s, pre, post);
    // The one formula and the separate claims agree.
    let whole = smt::prove_implies(pre, wp(post, s)).is_proved();
    let vacuous = report.claims().any(|(r, _)| {
        matches!(r, Rule::VacuousPrecondition | Rule::VacuousAssume | Rule::DivergentCall)
    });
    assert!(vacuous || whole == report.is_verified(), "{report:?}");
    report.is_verified()
}

fn failed(s: &Stmt<'_>, pre: Pred, post: Pred) -> Option<Rule> {
    verify(s, pre, post).first_failure().map(|(ob, _)| ob.rule)
}

const fn seq<'a>(first: &'a Stmt<'a>, second: &'a Stmt<'a>) -> Stmt<'a> {
    Stmt::Seq { first, second }
}

fn set(var: Var, expr: Var) -> Stmt<'static> {
    Stmt::Assign { var, expr }
}

#[test]
fn an_assignment_is_what_it_assigns() {
    smt::with_fresh(|| {
        let (x, y) = (var(8), var(8));
        let body = set(y, x + 1u32);
        assert!(proved(&body, x.lt_val(10), y.le_val(10)));
        assert!(!proved(&body, x.lt_val(10), y.le_val(5)));
        // x := x + 1; y := x + 1; x := y + 1, where each reads what the last one wrote.
        let (a, b, c) = (set(x, x + 1u32), set(y, x + 1u32), set(x, y + 1u32));
        let tail = seq(&b, &c);
        assert!(proved(&seq(&a, &tail), x.eq_val(7), x.eq_val(10)));
        let swap = Stmt::AssignMany { binds: &[(x, y), (y, x)] };
        assert!(proved(&swap, smt::ult(x, y), smt::ult(y, x)));
        let twice = Stmt::AssignMany { binds: &[(x, word(1, 8)), (x, word(2, 8))] };
        for v in [1, 2] {
            assert!(!proved(&twice, truth(true), x.eq_val(v)));
        }
    });
}

#[test]
fn a_branch_knows_which_it_is() {
    smt::with_fresh(|| {
        let (x, y) = (var(8), var(8));
        let small = Stmt::Assert(x.lt_val(100));
        let (then_, else_) = (set(y, x), set(y, word(100, 8)));
        let then_ = seq(&small, &then_);
        let clamp = Stmt::If { cond: x.lt_val(100), then_: &then_, else_: &else_ };
        assert!(proved(&clamp, truth(true), y.le_val(100)));
        // What is claimed after it is claimed of either branch.
        let after = Stmt::Assert(y.lt_val(100));
        assert_eq!(failed(&seq(&clamp, &after), truth(true), truth(true)), Some(Rule::Assertion));
        assert!(proved(&seq(&clamp, &after), x.lt_val(100), smt::eq(x, y)));
    });
}

/// `while i < 10 { i := i + 1 }`
fn count<'a>(i: Var, step: &'a Stmt<'a>, invariant: Pred) -> Stmt<'a> {
    let variant = Some(smt::sub(word(10, 8), i));
    Stmt::While { cond: i.lt_val(10), invariant, variant, body: step }
}

#[test]
fn a_loop_is_known_by_its_invariant() {
    smt::with_fresh(|| {
        let (i, k) = (var(8), var(8));
        let step = set(i, i + 1u32);
        let good = count(i, &step, i.le_val(10));
        assert!(proved(&good, i.le_val(10), i.eq_val(10)));
        let report = verify(&good, i.le_val(10), i.eq_val(10));
        assert_eq!(report.establishes(), Established::Total);
        let rules = [Rule::LoopEntry, Rule::LoopPreserve, Rule::LoopVariant, Rule::Body];
        assert!(report.claims().map(|(r, _)| r).eq(rules));

        assert_eq!(failed(&good, truth(true), truth(true)), Some(Rule::LoopEntry));
        let not_kept = count(i, &step, i.le_val(5));
        assert_eq!(failed(&not_kept, i.eq_val(0), truth(true)), Some(Rule::LoopPreserve));
        // Knowing where it starts does not help: `i == 0` is not kept.
        let start = count(i, &step, i.eq_val(0));
        assert_eq!(failed(&start, i.eq_val(0), truth(true)), Some(Rule::LoopPreserve));
        let weak = count(i, &step, truth(true));
        assert!(!proved(&weak, i.eq_val(0), i.eq_val(10)), "the count may start past 10");
        let idle = set(k, k + 1u32);
        let forever = count(i, &idle, i.le_val(10));
        let report = verify(&forever, i.eq_val(0), truth(true));
        assert_eq!(report.first_failure().unwrap().0.rule, Rule::LoopVariant);
        assert!(!report.terminates());

        // What the loop does not write is as it was, with nothing said about it.
        assert!(!may_write(&good, k) && may_write(&good, i));
        assert!(proved(&good, smt::and(i.eq_val(0), k.eq_val(7)), k.eq_val(7)));
        // What was true before of what it does write is not.
        let before = set(i, word(3, 8));
        let after = Stmt::Assert(i.eq_val(3));
        let both = seq(&good, &after);
        assert_eq!(failed(&seq(&before, &both), truth(true), truth(true)), Some(Rule::Assertion));
    });
}

#[test]
fn a_loop_without_a_variant_may_not_end() {
    smt::with_fresh(|| {
        let i = var(8);
        let skip = Stmt::Skip;
        let forever =
            Stmt::While { cond: truth(true), invariant: truth(true), variant: None, body: &skip };
        // True of every run that ends, as there is none.
        let report = verify(&forever, truth(true), i.eq_val(3));
        assert_eq!(report.establishes(), Established::Partial);
        // A procedure that does it makes its caller one that may not end.
        let p = Proc { name: "spin", requires: truth(true), ensures: i.eq_val(3), body: &forever };
        assert_eq!(verify_proc(&p).establishes(), Established::Partial);
        let call = Stmt::Call { proc_: &p, actuals: &[] };
        assert_eq!(verify(&call, i.eq_val(3), i.eq_val(3)).establishes(), Established::Partial);
    });
}

#[test]
fn a_call_is_known_by_its_contract() {
    smt::with_fresh(|| {
        // next(x) -> r: requires x < 100, ensures r == x + 1
        let (x, r) = (var(8), var(8));
        let body = set(r, x + 1u32);
        let next = Proc {
            name: "next",
            requires: x.lt_val(100),
            ensures: smt::eq(r, x + 1u32),
            body: &body,
        };
        assert_eq!(verify_proc(&next).establishes(), Established::Total);

        let (a, b) = (var(8), var(8));
        let call = Stmt::Call { proc_: &next, actuals: &[(x, a), (r, b)] };
        assert!(proved(&call, a.eq_val(7), smt::and(b.eq_val(8), a.eq_val(7))));
        assert_eq!(failed(&call, truth(true), truth(true)), Some(Rule::CallRequires));
        // What `b` was before is gone, and `wp` alone knows what the call asks for.
        assert!(!proved(&call, smt::and(a.eq_val(7), b.eq_val(9)), b.eq_val(9)));
        assert!(!smt::prove(wp(truth(true), &call)).is_proved());

        // a := next(a), and through an expression.
        let update = Stmt::Call { proc_: &next, actuals: &[(x, a), (r, a)] };
        assert!(proved(&update, a.eq_val(7), a.eq_val(8)));
        for wrong in [a.eq_val(7), a.eq_val(0), truth(false)] {
            assert!(!proved(&update, a.eq_val(7), wrong));
        }
        let sum = Stmt::Call { proc_: &next, actuals: &[(x, a + 2u32), (r, a)] };
        assert!(proved(&sum, a.eq_val(7), a.eq_val(10)));
        assert!(!proved(&sum, a.eq_val(7), truth(false)));
    });
}

/// A procedure may read a variable that is not a parameter. One of its results may go to
/// that very variable, and what it read is what was there before.
#[test]
fn a_result_may_go_to_a_variable_the_procedure_reads() {
    smt::with_fresh(|| {
        let (g, r) = (var(8), var(8));
        let body = set(r, g + 1u32);
        let p =
            Proc { name: "p", requires: truth(true), ensures: smt::eq(r, g + 1u32), body: &body };
        assert!(verify_proc(&p).is_verified());
        let call = Stmt::Call { proc_: &p, actuals: &[(r, g)] };
        assert!(proved(&call, g.eq_val(4), g.eq_val(5)));
        for wrong in [g.eq_val(4), truth(false)] {
            assert!(!proved(&call, g.eq_val(4), wrong));
        }
    });
}

/// What a procedure writes is changed for its caller, whether the caller was told or not,
/// however much it is, and through however many calls.
#[test]
fn a_call_changes_all_that_the_procedure_writes() {
    smt::with_fresh(|| {
        let v: [Var; 40] = core::array::from_fn(|_| var(8));
        let same = var(8);
        let binds = v.map(|x| (x, word(0, 8)));
        let body = Stmt::AssignMany { binds: &binds };
        let p = Proc { name: "p", requires: truth(true), ensures: truth(true), body: &body };
        let direct = Stmt::Call { proc_: &p, actuals: &[] };
        let through = Proc { name: "q", body: &direct, ..p };
        for call in [&direct, &Stmt::Call { proc_: &through, actuals: &[] }] {
            for x in v {
                assert!(may_write(call, x));
                assert!(!proved(call, x.eq_val(4), x.eq_val(4)));
            }
            assert!(!may_write(call, same));
            assert!(proved(call, same.eq_val(4), same.eq_val(4)));
        }
    });
}

#[test]
fn a_call_that_says_two_things_is_refused() {
    smt::with_fresh(|| {
        let (x, y) = (var(8), var(8));
        let body = Stmt::AssignMany { binds: &[(x, word(1, 8)), (y, word(2, 8))] };
        let ensures = smt::and(x.eq_val(1), y.eq_val(2));
        let p = Proc { name: "p", requires: truth(true), ensures, body: &body };
        let (a, b) = (var(8), var(8));
        for actuals in
            [[(x, a), (y, a)], [(x, a), (x, b)], [(x, a + 1u32), (y, b)], [(x, y), (word(3, 8), b)]]
        {
            let call = Stmt::Call { proc_: &p, actuals: &actuals };
            assert_eq!(failed(&call, truth(true), truth(true)), Some(Rule::CallFrame));
            assert_eq!(smt::prove(wp(truth(true), &call)), Verdict::Unsat);
        }
        let call = Stmt::Call { proc_: &p, actuals: &[(x, y), (y, x)] };
        assert!(proved(&call, truth(true), smt::and(y.eq_val(1), x.eq_val(2))));
    });
}

/// What a call requires has to be true in every state it is reached in, also those a loop
/// around it or before it makes.
#[test]
fn what_a_call_requires_is_asked_where_it_is() {
    smt::with_fresh(|| {
        let x = var(8);
        let skip = Stmt::Skip;
        let p = Proc { name: "p", requires: x.lt_val(5), ensures: truth(true), body: &skip };
        let i = var(8);
        let call = Stmt::Call { proc_: &p, actuals: &[(x, i)] };
        let step = set(i, i + 1u32);
        // i := 0; while i < 10 { p(i); i := i + 1 }
        let round = seq(&call, &step);
        let inside = count(i, &round, i.le_val(10));
        let start = set(i, word(0, 8));
        let program = seq(&start, &inside);
        assert_eq!(failed(&program, truth(true), truth(true)), Some(Rule::CallRequires));
        // i := 0; while i < 10 { i := i + 1 }; p(i)
        let loop_ = count(i, &step, i.le_val(10));
        let after = seq(&loop_, &call);
        let program = seq(&start, &after);
        assert_eq!(failed(&program, truth(true), truth(true)), Some(Rule::CallRequires));
        assert!(proved(&seq(&start, &call), truth(true), truth(true)));
    });
}

#[test]
fn a_program_that_gets_nowhere_shows_nothing() {
    smt::with_fresh(|| {
        let x = var(8);
        let never = smt::and(x.lt_val(3), x.gt_val(5));
        assert_eq!(failed(&Stmt::Skip, never, truth(true)), Some(Rule::VacuousPrecondition));
        let cut = Stmt::Assume(x.gt_val(5));
        assert_eq!(failed(&cut, x.lt_val(3), x.eq_val(9)), Some(Rule::VacuousAssume));
        assert!(proved(&cut, x.lt_val(9), x.gt_val(5)));
        // In a branch that is never taken there is nothing to get past.
        let branch = Stmt::If { cond: x.lt_val(3), then_: &Stmt::Skip, else_: &cut };
        assert!(proved(&branch, x.lt_val(3), x.lt_val(3)));

        let stop =
            Proc { name: "stop", requires: truth(true), ensures: truth(false), body: &Stmt::Skip };
        let call = Stmt::Call { proc_: &stop, actuals: &[] };
        let report = verify(&call, truth(true), x.eq_val(1));
        assert_eq!(report.first_failure().unwrap().0.rule, Rule::DivergentCall);
        assert!(!report.terminates());
    });
}

#[test]
fn more_claims_than_there_is_room_for_are_not_forgotten() {
    smt::with_fresh(|| {
        let x = var(8);
        let good = Stmt::Assert(x.lt_val(10));
        let nest = |n: usize, last: &Stmt<'_>, f: &mut dyn FnMut(&Stmt<'_>)| {
            fn go(n: usize, s: &Stmt<'_>, one: &Stmt<'_>, f: &mut dyn FnMut(&Stmt<'_>)) {
                if n == 0 { f(s) } else { go(n - 1, &seq(one, s), one, f) }
            }
            go(n, last, &good, f);
        };
        nest(MAX_OBLIGATIONS - 1, &good, &mut |s| {
            assert!(verify(s, x.lt_val(5), truth(true)).is_verified());
            let mut out = [None; MAX_OBLIGATIONS];
            let (_, n, all) = obligations(s, truth(true), &mut out);
            assert_eq!((n, all), (MAX_OBLIGATIONS, true));
            let (_, n, all) = obligations(s, truth(true), &mut out[..3]);
            assert_eq!((n, all), (3, false));
        });
        nest(MAX_OBLIGATIONS, &good, &mut |s| {
            let report = verify(s, x.lt_val(5), truth(true));
            assert_eq!(report.first_failure().unwrap().0.rule, Rule::ObligationOverflow);
        });
    });
}

#[test]
fn a_report_outlives_its_arena_and_its_formulas_do_not() {
    let (good, bad) = smt::with_fresh(|| {
        let x = var(8);
        let s = Stmt::Assert(x.lt_val(10));
        (verify(&s, x.lt_val(5), truth(true)), verify(&s, truth(true), truth(true)))
    });
    smt::with_fresh(|| {
        let _ = var(8);
        assert!(good.is_verified());
        let (ob, verdict) = bad.first_failure().unwrap();
        assert!(matches!(verdict, Verdict::Counterexample(_)));
        assert_eq!(ob.discharge(), Verdict::Unknown);
    });
}
