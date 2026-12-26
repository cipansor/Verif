//! What a term is, and what a handle to one is worth.

use crate::smt::*;

#[test]
fn a_literal_too_large_for_its_width_has_no_meaning() {
    with_fresh(|| {
        for bad in [word(300, 8), word(1, 0), word(1, 129), word(1, 255)] {
            assert_eq!(prove(eq(bad, bad)), Verdict::Unknown);
            assert_eq!(why_unknown(), Some(Why::IllFormed));
        }
        assert!(is_ill_formed());
        for w in [1, 8, 16, 64, 65, 128] {
            assert_eq!(prove(eq(word(1, w), word(1, w))), Verdict::Valid);
        }
    });
}

#[test]
fn a_mistake_is_only_about_what_it_is_in() {
    with_fresh(|| {
        let (x, y) = (var(8), var(16));
        let bad = eq(add(x, y), word(3, 8));
        assert_eq!(prove(bad), Verdict::Unknown);
        assert_eq!(prove(or(bad, truth(true))), Verdict::Unknown);
        assert_eq!(prove(eq(x, x)), Verdict::Valid, "another formula is not affected");
    });
}

#[test]
fn a_variable_has_one_width() {
    with_fresh(|| {
        let a = var_named(3, 8);
        assert_eq!(var_named(3, 8), a);
        assert_eq!(prove(eq(var_named(3, 16), var_named(3, 16))), Verdict::Unknown);
        assert_eq!((var_width(3), var_width(2)), (8, 0));
        // The next one without a name comes after it.
        assert_eq!(index(var(8)), 4);
    });
}

#[test]
fn a_handle_is_worth_nothing_after_a_reset() {
    let saved = with_fresh(|| {
        let x = var(8);
        and(x.eq_val(1), eq(x, var(8)))
    });
    // Whatever is where it was, the handle is not to it.
    for filler in 0..48 {
        with_fresh(|| {
            (0..filler).for_each(|j| _ = word(j, 8));
            for p in [saved, not(saved), or(saved, truth(true)), implies(saved, truth(true))] {
                assert_eq!(prove(p), Verdict::Unknown);
                assert_eq!(why_unknown(), Some(Why::Stale));
            }
            assert_eq!(evaluate_pred(saved, |_| Some(1)), None);
        });
    }
}

#[test]
fn a_handle_is_worth_nothing_in_another_thread() {
    with_fresh(|| {
        let x = var(8);
        let p = eq(x, x);
        assert_eq!(prove(p), Verdict::Valid);
        let other = std::thread::spawn(move || {
            with_fresh(|| {
                let y = var(8);
                assert_eq!(prove(ult(y, word(0, 8))), Verdict::Unsat);
                (prove(p), prove(eq(x, y)))
            })
        });
        assert_eq!(other.join().unwrap(), (Verdict::Unknown, Verdict::Unknown));
    });
}

#[test]
fn a_full_arena_answers_nothing_it_was_not_asked() {
    with_fresh(|| {
        let first = var(8);
        for _ in 0..MAX_VARS {
            let _ = var(8);
        }
        let none = var(8);
        assert_eq!(prove(eq(none, none)), Verdict::Unknown);
        assert_eq!(why_unknown(), Some(Why::ArenaFull));
        assert_eq!(prove(eq(first, first)), Verdict::Valid);
    });
}

#[test]
fn a_condition_and_its_negation_cancel_wherever_they_are() {
    with_fresh(|| {
        let (a, b) = (var(16), var(16));
        let quotient = udiv(all_ones(16), b);
        let zero = eq(b, word(0, 16));
        let over = and(not(zero), ult(quotient, a));
        let path = and(zero, not(ult(quotient, a)));
        // No diagram and no search: it is false as it is built.
        assert_eq!(and(path, over), truth(false));
        let p = ult(a, word(5, 16));
        assert_eq!(or(p, not(p)), truth(true));
        assert_eq!(not(not(p)), p);
        assert_eq!(iff(p, p), truth(true));
    });
}

#[test]
fn only_a_variable_can_be_replaced() {
    for target in [|| word(7, 8), || truncate(var_named(7, 8), 4), || add(var(8), var(8))] {
        let r = with_fresh(|| {
            let p = eq_const(var_named(7, 8), 0);
            let (target, with) = (target(), word(0, 8));
            std::panic::catch_unwind(move || substitute(p, &[(target, with)]))
        });
        assert!(r.is_err());
    }
}

#[test]
fn variables_are_replaced_all_at_once() {
    with_fresh(|| {
        let (x, y) = (var(8), var(8));
        assert_eq!(substitute(ult(x, y), &[(x, y), (y, x)]), ult(y, x));
        assert_eq!(substitute_word(x, &[(x, add(x, y))]), add(x, y));
        // One not in the formula still counts for what the list means.
        for twice in [ult(x, y), eq_const(y, 3), truth(true)] {
            let q = substitute(twice, &[(x, word(1, 8)), (x, word(2, 8))]);
            assert_eq!(prove(q), Verdict::Unknown);
        }
        assert_eq!(prove(substitute(eq_const(x, 1), &[(x, word(257, 16))])), Verdict::Unknown);
    });
}

/// The time it takes is in the size of the graph. Written out this formula has 2^200 parts.
#[test]
fn a_shared_term_is_visited_once() {
    with_fresh(|| {
        let (x, y) = (var(32), var(32));
        let grow = |x: Var| (0..200).fold(x, |t, i| add(mul(t, t), word(i, 32)));
        let t = grow(x);
        assert_eq!(substitute_word(t, &[(x, y)]), grow(y));
        let want = (0..200u32).fold(7u32, |t, i| t.wrapping_mul(t).wrapping_add(i));
        assert_eq!(evaluate(t, |_| Some(7)), Some(u128::from(want)));
        assert!(depends_on(eq(t, y), x) && !depends_on(eq(t, x), y));
    });
}

#[test]
fn a_long_chain_needs_no_stack() {
    with_fresh(|| {
        let x = var(8);
        let t = (0..CAP as u128 / 5).fold(x, |t, i| bxor(add(t, x), word(i % 251 + 1, 8)));
        assert!(term_count() > CAP / 5);
        assert!(evaluate(t, |_| Some(1)).is_some());
        assert_ne!(substitute_word(t, &[(x, var(8))]), t);
        // Too much for the engine is no answer, and not a crash.
        let _ = prove(eq(t, x));
    });
}

#[test]
fn an_input_may_be_computed_with_the_engine() {
    with_fresh(|| {
        let (x, y) = (var(8), var(8));
        let sum = add(x, y);
        let ask = |i| if i == 0 { Some(4) } else { evaluate(word(5, 8), |_| None) };
        assert_eq!(evaluate(sum, ask), Some(9));
        assert_eq!(evaluate(sum, |i| (i == 0).then_some(4)), None, "y is not given");
        // What decides the result is enough.
        let p = and(ult(x, word(3, 8)), ult(y, word(3, 8)));
        assert_eq!(evaluate_pred(p, |i| (i == 0).then_some(9)), Some(false));
    });
}

#[test]
#[cfg(feature = "std")]
fn a_pin_is_the_one_value_a_condition_leaves() {
    let pins = |p| {
        let mut v = crate::smt::pinned_vars(p);
        v.sort_unstable();
        v
    };
    with_fresh(|| {
        let (a, b, c) = (var_named(1, 8), var_named(2, 8), var_named(3, 8));
        let k = |v| word(v, 8);
        assert_eq!(pins(eq_const(a, 200)), [(1, 200)]);
        assert_eq!(pins(eq(k(200), a)), [(1, 200)]);
        assert_eq!(pins(eq(a, sub(k(0), k(7)))), [(1, 249)]);
        assert_eq!(pins(eq(a, b)), [], "a relation leaves many");
        assert_eq!(pins(ult(a, k(200))), []);
        assert_eq!(pins(or(eq_const(a, 1), eq_const(a, 2))), []);
        assert_eq!(pins(and(eq_const(a, 1), and(eq_const(b, 2), ult(c, k(9))))), [(1, 1), (2, 2)]);
        // One that follows from another, in either order.
        let chain = [eq(c, mul(b, k(2))), eq(b, add(a, k(1))), eq_const(a, 5)];
        assert_eq!(pins(all(&chain)), [(1, 5), (2, 6), (3, 12)]);
        assert_eq!(pins(all(&chain[..2])), []);
        assert_eq!(pins(truth(false)), []);
    });
}

/// Without `std` there is one arena for the whole program. A thread that starts over in it
/// takes the terms of another away, which leaves that one without an answer and not with a
/// wrong one.
#[cfg(not(feature = "std"))]
#[test]
fn threads_that_share_an_arena_get_no_wrong_answer() {
    std::thread::scope(|s| {
        for k in 0..4 {
            s.spawn(move || {
                for _ in 0..200 {
                    with_fresh(|| {
                        let x = var(8);
                        let some = ult_const(x, 100 + k);
                        assert!(!prove(some).is_proved());
                        let all = ult_const(band(x, word(1, 8)), 2);
                        assert!(matches!(prove(all), Verdict::Valid | Verdict::Unknown));
                    });
                }
            });
        }
    });
}

/// Two paths that part where two numbers are compared, and what is known where they meet.
#[test]
fn two_comparisons_of_the_same_numbers_are_one() {
    with_fresh(|| {
        let (a, b) = (var(8), var(8));
        for (less, most) in [(ult as fn(Var, Var) -> Pred, ule as fn(Var, Var) -> Pred), (slt, sle)]
        {
            for same in [eq(a, b), eq(b, a)] {
                assert_eq!(or(less(a, b), same), most(a, b));
                assert_eq!(or(same, less(a, b)), most(a, b));
                assert_eq!(and(most(a, b), not(same)), less(a, b));
                assert_eq!(and(not(same), most(b, a)), less(b, a));
            }
            assert_ne!(and(most(a, b), eq(a, b)), less(a, b));
        }
    });
}
