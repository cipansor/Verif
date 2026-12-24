//! What single terms can be, against every input.

use crate::smt::arena::Terms;
use crate::smt::engine::with_engine;
use crate::smt::rooms::Room;
use crate::smt::semantics::apply;
use crate::smt::term::{FIRST, Id, Node, Op};
use crate::smt::tests::random::Random;
use crate::smt::tests::{BINARY, width_of};
use crate::smt::*;

/// The number of each of three variables of three bits in an input, and a flag.
fn number(k: u32) -> impl Fn(u32) -> Option<u128> {
    move |i| Some(u128::from(k >> (3 * i) & if i == 3 { 1 } else { 7 }))
}

const INPUTS: u32 = 1 << 10;

/// Questions with and without what was said to be usual, some about terms that were made
/// before that and some about new ones.
#[test]
fn what_is_ruled_out_has_no_input() {
    let mut r = Random(0x9e37_79b9_7f4a_7c15);
    // With what is usual in it, and without.
    let mut found = [[0; 2]; 2];
    for round in 0..4000 {
        with_fresh(|| {
            let vars = [var(3), var(3), var(3)];
            let flag = var(1);
            let mut required = truth(true);
            for _ in 0..r.below(3) {
                required = and(required, r.fact(&vars, 1));
            }
            let before = r.fact(&vars, 2);
            usually(required);
            for k in 0..6 {
                let is_usual = k % 3 != 0;
                let mut p = if is_usual { required } else { truth(true) };
                for _ in 0..1 + r.below(3) {
                    p = and(p, r.fact(&vars, 2));
                }
                if r.below(2) == 0 {
                    p = and(p, before);
                }
                if r.below(3) == 0 {
                    p = and(p, iff(flag.eq_val(1), r.fact(&vars, 1)));
                }
                let want = r.below(4) != 0;
                let is_answer = |k: u32| evaluate_pred(p, number(k)).unwrap() == want;
                let there_is = (0..INPUTS).any(is_answer);
                let ruled_out = with_engine(|e| {
                    let id = e.terms.open(p.0);
                    e.terms.is_ruled_out(id, want)
                });
                assert!(!(ruled_out && there_is), "round {round}: {p:?} can be {want}");
                if !there_is {
                    found[usize::from(is_usual)][usize::from(ruled_out)] += 1;
                }
            }
        });
    }
    // It sees a good part of them, with what is usual and without.
    let share = |[missed, seen]: [u32; 2]| seen * 100 / (missed + seen);
    println!("{found:?}: {:?} of 100", found.map(share));
    assert!(found.iter().all(|f| share(*f) > 30), "{found:?}");
}

/// Each operation, where its operands are anywhere from one number to another.
#[test]
fn a_result_is_where_it_is_said_to_be() {
    let w = 3;
    let all = 0..1u128 << w;
    let rooms: Vec<Room> = all.clone().flat_map(|a| (a..1 << w).map(move |b| (a, b))).collect();
    let mut terms = Box::new(Terms::new());
    terms.reset(1);
    let [p, a, b] = [(0, 1), (1, w), (2, w)].map(|(i, w)| terms.variable(i, w));
    let check = |n: Node, of: &dyn Fn(Id) -> Room| {
        let (least, most) = terms.room_of(&n, of);
        let numbers = |x: Id| if x >= FIRST { of(x).0..=of(x).1 } else { 0..=0 };
        for x in numbers(n.a) {
            for y in numbers(n.b) {
                for z in numbers(n.c) {
                    let is = apply(n.op, x, y, z, terms.width(n.a), n.width).unwrap();
                    let (x, y) = (of(n.a), of(n.b));
                    assert!((least..=most).contains(&is), "{n:?} of {x:?} and {y:?}: {is}");
                }
            }
        }
    };
    for &x in &rooms {
        let of = |id: Id| if id == a { x } else { (0, 0) };
        for (op, width) in [(Op::Not, w), (Op::Resize, 2), (Op::Resize, 5), (Op::Extend, 5)] {
            check(Node { op, width, a, b: 0, c: 0 }, &of);
        }
        for &y in &rooms {
            for op in BINARY {
                let of = |id: Id| if id == a { x } else { y };
                check(Node { op, width: width_of(op, w), a, b, c: 0 }, &of);
            }
            for when in [(0, 0), (0, 1), (1, 1)] {
                let of = |id: Id| if id == p { when } else { of_two(id == a, x, y) };
                check(Node { op: Op::Ite, width: w, a: p, b: a, c: b }, &of);
            }
        }
    }
}

fn of_two(first: bool, x: Room, y: Room) -> Room {
    if first { x } else { y }
}

/// A sum that counted up to 500 times needs no search, where it began with a number or where
/// what is required says how large it was.
#[test]
fn a_long_sum_is_known_to_fit() {
    for (most, fits) in [(65535 - 501, true), (65535 - 500, false)] {
        with_fresh(|| {
            let first = var(16);
            let required = ule_const(first, most);
            usually(required);
            let (mut sum, mut counter) = (first, word(0, 16));
            for _ in 0..500 {
                let up = var(1).eq_val(1);
                sum = ite(up, add(sum, word(1, 16)), sum);
                counter = ite(up, add(counter, word(1, 16)), counter);
            }
            // Without a question.
            assert_eq!(ult(word(500, 16), counter), truth(false));
            assert_ne!(ult(word(499, 16), counter), truth(false));
            let wraps = ult(add(sum, word(1, 16)), sum);
            let is_ruled_out = |p: Pred| {
                with_engine(|e| {
                    let id = e.terms.open(p.0);
                    e.terms.is_ruled_out(id, true)
                })
            };
            assert_eq!(is_ruled_out(and(required, wraps)), fits);
            assert!(!is_ruled_out(wraps), "nothing is known of the first");
        });
    }
}
