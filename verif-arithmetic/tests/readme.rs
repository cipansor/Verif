//! The example in `README.md`.

#[test]
fn readme_example_holds() {
    use verif_arithmetic::{Bounded, Fixed, checked_add, mul_div};

    assert_eq!(checked_add(u32::MAX, 1), None);
    // The product is too large for a `u32` and the result is not.
    assert_eq!(mul_div(100_000, 100_000, 100_000), Some(100_000));

    type Duty = Bounded<0, 1000>;
    assert_eq!(Duty::clamp(5000).unwrap().get(), 1000);
    assert_eq!(Fixed::from_bits(-1).to_int(), 0);
}

#[test]
fn the_readme_has_the_example() {
    let here = include_str!("readme.rs");
    let from = here.find("use verif_arithmetic").unwrap();
    let to = here.find("\n}\n").unwrap();
    let example = here[from..to].replace("\n    ", "\n");
    assert!(include_str!("../README.md").contains(&example), "{example}");
}
