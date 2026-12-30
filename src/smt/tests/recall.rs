//! Questions that are answered from earlier ones.

use crate::smt::engine::with_engine;
use crate::smt::tests::random::Random;
use crate::smt::*;

/// Each question adds one fact to the last, as the paths of a function do.
#[test]
fn an_answer_does_not_depend_on_what_was_asked_before() {
    let mut r = Random(0x9e37_79b9_7f4a_7c15);
    let (mut yes, mut no) = (0, 0);
    for _ in 0..200 {
        with_fresh(|| {
            let vars = [var(7), var(7), var(7)];
            let mut path = truth(true);
            for _ in 0..8 {
                let fact = r.fact(&vars, 2);
                for p in [and(path, fact), and(path, not(fact)), and(path, fact)] {
                    let remembered = until::is_possible(p, None);
                    let expected = match find_model(p) {
                        Verdict::Unsat => Some(false),
                        Verdict::Unknown => continue,
                        _ => Some(true),
                    };
                    // It may know what the search does not find out.
                    if remembered.is_some() {
                        assert_eq!(remembered, expected);
                    }
                    yes += u32::from(expected == Some(true));
                    no += u32::from(expected == Some(false));
                }
                path = and(path, fact);
            }
        });
    }
    assert!(yes > 500 && no > 500, "{yes} can be and {no} cannot");
}

/// The handles of one arena are no questions of the next, though the numbers are the same.
#[test]
fn nothing_is_remembered_of_another_arena() {
    let ask = |least: u128| with_fresh(|| until::is_possible(ult_const(var(32), least), None));
    assert_eq!((ask(0), ask(5), ask(0)), (Some(false), Some(true), Some(false)));

    let stale = with_fresh(|| ult_const(var(32), 5));
    reset();
    assert_eq!(until::is_possible(stale, None), None);
}

/// An input that was found is tried again, and only where it is one.
#[test]
fn an_input_is_used_again() {
    with_fresh(|| {
        let (x, y) = (var(32), var(32));
        let large = ult(word(1000, 32), x);
        assert_eq!(until::is_possible(large, None), Some(true));
        let inputs = || with_engine(|e| e.inputs_kept());
        assert_eq!(inputs(), 1);
        // The same one does for this, and none that is kept for that.
        assert_eq!(until::is_possible(and(large, ule(y, x)), None), Some(true));
        assert_eq!(inputs(), 1);
        assert_eq!(until::is_possible(and(large, ult(x, y)), None), Some(true));
        assert_eq!(inputs(), 2);
        assert_eq!(until::is_possible(and(ult(x, y), ult(y, x)), None), Some(false));
        assert_eq!(inputs(), 2);
    });
}

/// Every input is zero, and each of these needs another one, that is seen from what is wrong.
#[test]
fn an_input_is_changed_into_one() {
    with_fresh(|| {
        let (x, y, z) = (var(32), var(32), var(64));
        let k = |n: u128| word(n, 32);
        let conditions = [
            ("a sum", eq(add(x, k(1)), k(500))),
            ("a difference", and(ugt_const(x, 9), eq(sub(x, y), k(3)))),
            ("a product", eq(mul(x, k(24)), k(24 * 31))),
            ("a quotient", eq(udiv(x, k(60)), k(77))),
            ("what is left", and(ugt_const(x, 60), eq(urem(x, k(60)), k(59)))),
            ("bits", and(eq(band(x, k(0xff00)), k(0x4200)), bit_set(x, 1))),
            ("a shift", eq(lshr(x, 8), k(0x1234))),
            ("a wider word", ugt_const(add(sign_extend(x, 64), z), 1 << 40)),
            ("a narrower one", eq(truncate(z, 8), word(65, 8))),
            ("either of two", or(ugt_const(x, 70), eq(k(3), k(4)))),
            ("a choice", eq(ite(ult(x, y), k(3), k(4)), k(3))),
            ("one after another", all(&[ult(x, y), ult(y, k(9)), ugt_const(x, 6)])),
            ("with a sign", and(slt(x, y), negative(x))),
        ];
        for (what, p) in conditions {
            with_engine(|e| {
                let p = e.terms.open(p.0);
                e.cone.collect(&e.terms, [p].into_iter());
                e.no_input();
                assert!(!e.is_input(p, true), "{what} is so with zeros");
                assert!(e.go_nearby(p, true), "{what}");
                assert!(e.is_input(p, true), "{what} is not so");
            });
        }
        // And nothing is, for what cannot be.
        for p in [and(ult(x, y), ult(y, x)), eq(mul(x, k(2)), k(7))] {
            with_engine(|e| {
                let p = e.terms.open(p.0);
                e.cone.collect(&e.terms, [p].into_iter());
                e.no_input();
                assert!(!e.is_input(p, true) && !e.go_nearby(p, true));
            });
        }
    });
}
