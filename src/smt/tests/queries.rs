//! What a query answers.

use crate::smt::*;

#[test]
fn an_answer_is_about_every_input() {
    with_fresh(|| {
        let (x, y) = (var(8), var(8));
        assert_eq!(prove(ule(band(x, y), x)), Verdict::Valid);
        assert_eq!(find_model(ult(bor(x, y), x)), Verdict::Unsat);
        let Verdict::Counterexample(c) = prove(ule(x, add(x, y))) else { panic!() };
        let sum = c.value_of(0).unwrap() + c.value_of(1).unwrap();
        assert!(sum > 255 && c.is_complete() && c.len() == 2, "{c}");
        let Verdict::Counterexample(c) = find_model(eq(mul(x, x), word(49, 8))) else { panic!() };
        assert_eq!(c.value_of(0).unwrap().pow(2) % 256, 49);
        assert_eq!(c.value_of(1), None, "y has nothing to do with it");
        assert_eq!(why_unknown(), None);
    });
}

#[test]
fn a_constant_is_an_answer() {
    with_fresh(|| {
        for (p, proved, found) in [
            (truth(true), Verdict::Valid, Verdict::Valid),
            (truth(false), Verdict::Unsat, Verdict::Unsat),
        ] {
            assert_eq!((prove(p), find_model(p)), (proved, found));
        }
        assert_eq!(prove_implies(truth(false), truth(false)), Verdict::Valid);
    });
}

/// Associativity of a product is beyond the diagrams, and the two sides are not one term.
#[test]
fn what_is_too_much_for_a_diagram_is_searched() {
    with_fresh(|| {
        let w = if cfg!(feature = "std") { 6 } else { 4 };
        let (a, b) = (var(w), var(w));
        // (a + b)^2 = a^2 + 2ab + b^2
        let square = |x| mul(x, x);
        let right = add(add(square(a), shl(mul(a, b), 1)), square(b));
        assert_eq!(prove(eq(square(add(a, b)), right)), Verdict::Valid);
    });
    with_fresh(|| {
        // The factors of a product of two primes.
        let w = if cfg!(feature = "std") { 16 } else { 8 };
        let (a, b) = (var(w), var(w));
        let wide = |x| truncate(x, 2 * w);
        let product = eq(mul(wide(a), wide(b)), word(251 * 241, 2 * w));
        let proper = and(ugt_const(a, 1), ugt_const(b, 1));
        let Verdict::Counterexample(c) = find_model(and(product, proper)) else { panic!() };
        assert_eq!(c.value_of(0).unwrap() * c.value_of(1).unwrap(), 251 * 241);
    });
}

#[test]
fn a_counterexample_says_when_it_is_not_all() {
    with_fresh(|| {
        let vars: Vec<Var> = (0..MAX_CEX as u32 + 4).map(|_| var(8)).collect();
        let sum = vars.iter().fold(word(0, 8), |s, v| add(s, *v));
        let Verdict::Counterexample(c) = find_model(eq_const(sum, 9)) else { panic!() };
        assert_eq!((c.len(), c.total() as usize, c.is_complete()), (MAX_CEX, vars.len(), false));
        let shown: Vec<u32> = c.iter().map(|(v, _, _)| v).collect();
        assert_eq!(shown, (0..MAX_CEX as u32).collect::<Vec<_>>());
        assert!(format!("{c}").contains("16/20 shown"), "{c}");
    });
}

/// The time a query may take ends it, whatever it is doing.
#[test]
#[cfg(feature = "std")]
fn a_query_ends_when_its_time_does() {
    with_fresh(|| {
        // The factors of a product of two primes.
        let factor = || truncate(var(32), 64);
        let hard = not(eq(mul(factor(), factor()), word(3518319173 * 2654435789, 64)));
        let start = std::time::Instant::now();
        let soon = start + std::time::Duration::from_millis(50);
        let v = crate::smt::until::prove_implies(truth(true), hard, Some(soon));
        assert_eq!((v, why_unknown()), (Verdict::Unknown, Some(Why::OutOfTime)));
        assert!(start.elapsed() < std::time::Duration::from_secs(2), "{:?}", start.elapsed());
    });
}

/// Less effort than the first turn takes is less, whether there are products in the query or not.
#[test]
#[cfg(feature = "std")]
fn a_little_effort_is_little() {
    use crate::smt::until::{Effort, is_soon_possible};
    with_fresh(|| {
        let factor = || truncate(var(32), 64);
        let product = mul(factor(), factor());
        // Numbers that are mixed until nothing is left of what they were.
        let (mut a, mut b) = (var(64), var(64));
        for n in 1..=24 {
            a = add(a, bxor(b, lshr(a, n % 13 + 1)));
            b = bxor(b, add(a, shl(b, n % 7 + 1)));
        }
        let start = std::time::Instant::now();
        for hard in [eq(product, word(3518319173 * 2654435789, 64)), eq_const(bxor(a, b), 77)] {
            assert_eq!(is_soon_possible(hard, Effort::Little, None), None);
        }
        assert!(start.elapsed() < std::time::Duration::from_secs(10), "{:?}", start.elapsed());
        assert_eq!(is_soon_possible(eq_const(a, 0), Effort::Little, None), Some(true));
    });
}

/// The next multiple of a number is one, and is within the divisor of it. That is proved of
/// 64-bit numbers without a circuit for the remainder.
#[cfg(feature = "std")]
#[test]
fn the_next_multiple_is_near() {
    with_fresh(|| {
        let (a, b) = (var(64), var(64));
        let small = and(not(eq_const(b, 0)), and(ult_const(a, 100_000), ult_const(b, 1000)));
        let r = urem(a, b);
        let up = ite(eq_const(r, 0), a, add(a, sub(b, r)));
        let multiple = eq_const(urem(up, b), 0);
        let all = and(multiple, and(ule(a, up), ult(up, add(a, b))));
        assert_eq!(prove_implies(small, all), Verdict::Valid);
        let v = prove_implies(small, and(multiple, ult(a, up)));
        let Verdict::Counterexample(c) = v else { panic!("{v}") };
        let (x, y) = (c.value_of(0).unwrap(), c.value_of(1).unwrap());
        assert!(x % y == 0 && x < 100_000 && (1..1000).contains(&y), "{c}");
    });
}

/// The input that was found is the last query's, whatever is asked about terms after it. A
/// variable that the formula does not have is not in it, with a number from an earlier one.
#[cfg(feature = "std")]
#[test]
fn an_input_has_the_variables_of_its_query() {
    with_fresh(|| {
        let (x, y) = (var(8), var(8));
        assert!(matches!(
            find_model(and(eq_const(x, 1), eq_const(y, 3))),
            Verdict::Counterexample(_)
        ));
        assert_eq!((found(0), found(1)), (Some(1), Some(3)));
        assert!(matches!(find_model(eq_const(x, 2)), Verdict::Counterexample(_)));
        assert_eq!(variables(&[x.0, y.0]), [0, 1]);
        assert_eq!((found(0), found(1)), (Some(2), None));
        assert_eq!(prove(eq(x, x)), Verdict::Valid);
        assert_eq!(found(0), Some(2));
    });
}
