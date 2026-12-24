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
