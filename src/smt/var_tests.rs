//! One index is one variable, at one width.

use crate::smt::ops::{eq, eq_const, implies, truncate};
use crate::smt::query::prove;
use crate::smt::term::var_named;
use crate::smt::verdict::Verdict;
use crate::smt::with_fresh;

#[test]
fn one_index_at_two_widths_is_refused() {
    // The low bits of the two declarations are the same BDD variables, so without the
    // refusal `b`'s low byte is `a` and this comes out `Valid`.
    with_fresh(|| {
        let a = var_named(0, 8);
        let b = var_named(0, 16);
        let forced = implies(eq_const(a, 3), eq_const(truncate(b, 8), 3));
        assert_eq!(
            prove(forced),
            Verdict::Unknown,
            "a re-declared index at a different width must not alias"
        );
    });
}

#[test]
fn one_index_at_one_width_is_the_same_variable() {
    // The intended use: naming a variable for a readable model. Fetching it twice
    // gives the same variable, which is what makes an explicit index useful.
    with_fresh(|| {
        let a = var_named(0, 8);
        let b = var_named(0, 8);
        assert_eq!(prove(eq(a, b)), Verdict::Valid);
    });
}
