//! A question that is taken apart against the whole of it.

use crate::mir::exec::layout::Layouts;
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::{Index, Value};
use crate::mir::parse::Ty;
use crate::mir::spec::Specs;
use crate::smt::{self, Pred, Var};
use std::cell::Cell;

/// Run with an engine and no inputs yet.
pub(super) fn with_symbols(run: impl FnOnce(&Symbols<'_>)) {
    smt::with_fresh(|| {
        let specs = Specs::default();
        run(&Symbols::new(Layouts::new(&specs.krate), 0));
    });
}

pub(super) fn can_be(p: Pred) -> Option<bool> {
    smt::until::is_possible(p, None)
}

#[test]
fn only_the_part_that_is_new_is_asked_about() {
    with_symbols(|cx| {
        let asked = Cell::new(0);
        let ask = |p: Pred| {
            asked.set(asked.get() + 1);
            can_be(p)
        };
        let never = |p: Pred| {
            asked.set(0);
            (cx.is_never(p, &ask), asked.get())
        };
        let of: Vec<Var> = (0..5).map(|_| cx.hidden(8)).collect();
        let path = of.iter().map(|v| smt::ult_const(*v, 9)).fold(smt::truth(true), smt::and);
        assert_eq!(never(path), (Some(false), 5));
        assert_eq!(never(path), (Some(false), 0));
        let more = smt::and(path, smt::ult(of[1], of[2]));
        assert_eq!(never(more), (Some(false), 1));
        // The two are one part now, and what was said of the others is still so.
        assert_eq!(never(smt::and(more, smt::eq_const(of[2], 0))), (Some(true), 1));
        assert_eq!(never(smt::and(more, smt::eq_const(of[2], 0))), (Some(true), 0));
        assert_eq!(never(smt::and(path, smt::truth(false))), (Some(true), 1));
        assert_eq!(never(smt::truth(true)), (Some(false), 1));
    });
}

#[test]
fn one_that_gives_up_leaves_the_others_their_answer() {
    with_symbols(|cx| {
        let (a, b) = (cx.hidden(8), cx.hidden(8));
        let hard = smt::ult_const(a, 7);
        let ask = |p: Pred| if p == hard { None } else { can_be(p) };
        let none = smt::and(smt::ult_const(b, 3), smt::eq_const(b, 5));
        assert_eq!(cx.is_never(smt::and(hard, smt::ult_const(b, 3)), &ask), None);
        assert_eq!(cx.is_never(smt::and(hard, none), &ask), Some(true));
        // It was not decided, so it is asked again.
        assert_eq!(cx.is_never(hard, &can_be), Some(false));
    });
}

/// Two conditions can have no input in common and still be about the same element.
#[test]
fn elements_that_can_be_the_same_one_are_in_one_part() {
    with_symbols(|cx| {
        let all = cx.force(&cx.any(&Ty::parse("[u8]"), "a"));
        let Value::Seq(seq) = all else { panic!("a sequence") };
        let at = |i: Var| cx.force(&cx.element(&seq, Index::of(i))).word().expect("a byte");
        let (i, j) = (cx.hidden(64), cx.hidden(64));
        let (a, b) = (at(i), at(j));
        let both = smt::and(smt::eq_const(a, 3), smt::eq_const(b, 4));
        assert_eq!(cx.is_never(both, &can_be), Some(false));
        let same = smt::and(smt::eq_const(i, 2), smt::eq_const(j, 2));
        assert_eq!(cx.is_never(smt::and(both, same), &can_be), Some(true));
    });
}

/// Of a few small numbers every input is tried.
#[test]
fn it_is_what_the_whole_question_says() {
    let mut seed = 11u64;
    let mut roll = |n: u64| {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (seed >> 33) % n
    };
    let (mut yes, mut no) = (0, 0);
    for round in 0..400 {
        with_symbols(|cx| {
            let of: Vec<Var> = (0..4).map(|_| cx.hidden(2)).collect();
            let mut path = smt::truth(true);
            for _ in 0..2 + roll(6) {
                let (a, b) = (of[roll(4) as usize], of[roll(4) as usize]);
                let one = match roll(4) {
                    0 => smt::ult(a, b),
                    1 => smt::not(smt::eq(a, b)),
                    2 => smt::eq_const(a, roll(4).into()),
                    _ => smt::or(smt::eq_const(a, roll(4).into()), smt::ult(b, a)),
                };
                path = smt::and(path, one);
                let digit = |k: u32, i: u32| {
                    of.iter().position(|v| smt::index(*v) == i).map(|n| (k >> (2 * n) & 3).into())
                };
                let is_one = |k| smt::evaluate_pred(path, |i| digit(k, i)) == Some(true);
                let can = (0..256).any(is_one);
                assert_eq!(cx.is_never(path, &can_be), Some(!can), "round {round}");
                *(if can { &mut yes } else { &mut no }) += 1;
            }
        });
    }
    assert!(yes > 300 && no > 300, "{yes} and {no}");
}
