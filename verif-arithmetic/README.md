# verif-arithmetic

[![crates.io](https://img.shields.io/crates/v/verif-arithmetic.svg)](https://crates.io/crates/verif-arithmetic)
[![docs.rs](https://docs.rs/verif-arithmetic/badge.svg)](https://docs.rs/verif-arithmetic)
[![license](https://img.shields.io/crates/l/verif-arithmetic.svg)](#license)

Integer and fixed-point arithmetic for programs that must not panic, with its proofs.
`no_std`, no dependencies, no `unsafe`.

```rust
use verif_arithmetic::{Bounded, Fixed, checked_add, mul_div};

assert_eq!(checked_add(u32::MAX, 1), None);
// The product is too large for a `u32` and the result is not.
assert_eq!(mul_div(100_000, 100_000, 100_000), Some(100_000));

type Duty = Bounded<0, 1000>;
assert_eq!(Duty::clamp(5000).unwrap().get(), 1000);
assert_eq!(Fixed::from_bits(-1).to_int(), 0);
```

| | |
|---|---|
| `checked_add`, `checked_sub`, `checked_mul`, `checked_div`, `checked_rem` | an `Option`, which is `None` when the result does not fit |
| `saturating_add`, `saturating_sub` | stop at the largest `u32`, and at 0 |
| `mul_div` | `a * b / d` where `a * b` may be too large for a `u32` |
| `Bounded<MIN, MAX>` | a number that is in its range by how it is made |
| `Fixed` | 16 bits before the binary point and 16 after |
| `prove` | what these rely on, shown by trying every input; a program can do it where it runs |

## What is proved

[`verif`](https://crates.io/crates/verif) proves from the source of these functions that
they do what their documentation says, for every input. That runs with its tests
(`tests/arithmetic.rs` in the same repository) and is no dependency of this crate.

`prove` needs nothing but this crate. It shows facts about words of a given width by trying
all of them, and answers `Unknown` for more than 2^32 inputs.

## License

Apache-2.0. The full text is in [`LICENSE`](LICENSE).

Copyright 2026 Yayasan Pesantren Cipansor and contributors.
