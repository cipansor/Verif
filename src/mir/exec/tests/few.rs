//! What a few conditions of a path settle against the whole of it.

use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::tests::parted::{can_be, with_symbols};
use crate::mir::exec::value::{Index, Seq, Value};
use crate::mir::parse::Ty;
use crate::smt::{self, Pred, Var};
use std::cell::Cell;
use std::rc::Rc;

fn bytes(cx: &Symbols<'_>, name: &str) -> Seq {
    match cx.force(&cx.any(&Ty::parse("[u8]"), name)) {
        Value::Seq(s) => s,
        v => panic!("no sequence: {v:?}"),
    }
}

fn at(cx: &Symbols<'_>, s: &Seq, i: Var) -> Var {
    cx.force(&cx.element(s, Index::of(i))).word().expect("a byte")
}

/// Every element of `s` is below 10, `t` has the same ones, and a lot is known of many of `s`.
fn digits(cx: &Symbols<'_>, s: &Seq, t: &Seq) -> Pred {
    let (of_s, of_t) = (s.clone(), t.clone());
    let small = move |cx: &Symbols<'_>, i: Var| Ok(smt::ult_const(at(cx, &of_s, i), 10));
    let of_s = s.clone();
    let same = move |cx: &Symbols<'_>, i: Var| Ok(smt::eq(at(cx, &of_s, i), at(cx, &of_t, i)));
    let zero = smt::word(0, 64);
    let small = cx.all_in(zero, s.len, Rc::new(small)).expect("is read");
    let same = cx.all_in(zero, s.len, Rc::new(same)).expect("is read");
    (0..20).fold(smt::and(small, same), |path, k| {
        let b = at(cx, s, smt::word(k, 64));
        smt::and(path, smt::not(smt::eq_const(b, k % 10)))
    })
}

#[test]
fn what_is_said_of_other_elements_is_not_asked_about() {
    with_symbols(|cx| {
        let (s, t, i) = (bytes(cx, "s"), bytes(cx, "t"), cx.hidden(64));
        let path = smt::and(digits(cx, &s, &t), smt::ult(i, s.len));
        let most = Cell::new(0);
        let ask = |p: Pred| {
            most.set(most.get().max(smt::conjuncts(p).len()));
            can_be(p)
        };
        // By the one of `t` to that of `s`, and from there to what all of `s` are.
        let wrong = smt::not(smt::ult_const(at(cx, &t, i), 10));
        assert!(cx.few_rule_out(path, wrong, &ask));
        assert!(most.get() < smt::conjuncts(path).len() / 2, "{} conditions", most.get());
        assert_eq!(cx.is_never(smt::and(path, wrong), &can_be), Some(true));
        // It can be 9, and there need not be an element at all.
        let right = smt::not(smt::ult_const(at(cx, &t, i), 9));
        assert!(!cx.few_rule_out(path, right, &can_be));
        assert!(!cx.few_rule_out(digits(cx, &s, &t), wrong, &can_be));
        // Nobody knows where it was given up.
        assert!(!cx.few_rule_out(path, wrong, &|_| None));
    });
}

#[test]
fn what_is_said_of_all_is_about_the_one_of_which_it_is_wrong() {
    with_symbols(|cx| {
        let (s, t) = (bytes(cx, "s"), bytes(cx, "t"));
        let path = smt::and(digits(cx, &s, &t), smt::eq(s.len, t.len));
        let below = |most: u128| {
            let of = t.clone();
            let p = move |cx: &Symbols<'_>, i: Var| Ok(smt::ult_const(at(cx, &of, i), most));
            cx.all_in(smt::word(0, 64), t.len, Rc::new(p)).expect("is read")
        };
        assert!(cx.few_rule_out(path, smt::not(below(10)), &can_be));
        assert!(!cx.few_rule_out(path, smt::not(below(9)), &can_be));
        assert!(!cx.few_rule_out(path, below(9), &can_be));
    });
}

/// Of a few small numbers every input is tried, for elements that can be the same one as well.
#[test]
fn nothing_is_ruled_out_that_the_whole_allows() {
    let mut seed = 5u64;
    let mut roll = |n: u64| {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (seed >> 33) % n
    };
    let (mut yes, mut no) = (0, 0);
    for round in 0..300 {
        with_symbols(|cx| {
            let (s, t) = (bytes(cx, "s"), bytes(cx, "t"));
            let index = [cx.hidden(64), cx.hidden(64), smt::word(0, 64), smt::word(1, 64)];
            let of: Vec<Var> =
                index.iter().flat_map(|i| [at(cx, &s, *i), at(cx, &t, *i)]).collect();
            let mut one = || {
                let (a, b) = (of[roll(8) as usize], of[roll(8) as usize]);
                match roll(5) {
                    0 => smt::ult(a, b),
                    1 => smt::eq(a, b),
                    2 => smt::eq_const(a, roll(4).into()),
                    3 => smt::eq(index[roll(4) as usize], index[roll(4) as usize]),
                    _ => smt::ult_const(a, 1 + u128::from(roll(3))),
                }
            };
            // As many that say nothing much as it takes to be worth it.
            let filled = digits(cx, &bytes(cx, "u"), &bytes(cx, "v"));
            let path = (0..3).fold(filled, |path, _| smt::and(path, one()));
            let wrong = one();
            let can = cx.is_never(smt::and(path, wrong), &can_be) == Some(false);
            match cx.few_rule_out(path, wrong, &can_be) {
                true => {
                    assert!(!can, "round {round}");
                    yes += 1;
                }
                false => no += 1,
            }
        });
    }
    assert!(yes > 20 && no > 100, "{yes} and {no}");
}
