# verif

[![crates.io](https://img.shields.io/crates/v/verif.svg)](https://crates.io/crates/verif)
[![docs.rs](https://docs.rs/verif/badge.svg)](https://docs.rs/verif)
[![CI](https://github.com/cipansor/verif/actions/workflows/ci.yml/badge.svg)](https://github.com/cipansor/verif/actions/workflows/ci.yml)
[![license](https://img.shields.io/crates/l/verif.svg)](#license)

Write what a Rust function promises above it, and `cargo verif` proves it for every input, or
shows an input that breaks it. It needs the Rust compiler that you have and nothing else: no
solver, no second toolchain, no dependency.

```rust
/// requires: lo <= hi
/// ensures: lo <= ret && ret <= hi && (ret == x || x < lo || hi < x)
pub fn clamp(x: i32, lo: i32, hi: i32) -> i32 {
    if x < lo { lo } else if x > hi { hi } else { x }
}

/// ensures: ret == (a + b) / 2
pub fn middle(a: u32, b: u32) -> u32 {
    a + (b - a) / 2
}

/// ensures: match ret { Some(i) => xs[i] == x, None => (0..xs.len()).all(|k| xs[k] != x) }
/// invariant: i <= xs.len() && (0..i).all(|k| xs[k] != x)
/// variant: xs.len() - i
pub fn find(xs: &[u16], x: u16) -> Option<usize> {
    let mut i = 0;
    while i < xs.len() {
        if xs[i] == x {
            return Some(i);
        }
        i += 1;
    }
    None
}
```

```console
$ cargo verif
demo (lib), edition 2024
  clamp                        verified (3 obligation(s), 0 panic(s) ruled out)
  middle                       FAILED: panic: attempt to subtract with overflow — a = 2147483648, b = 0
      at src/lib.rs:9:9
  find                         verified (7 obligation(s), 2 panic(s) ruled out)

2 verified, 1 failed, 0 incomplete, 0 skipped, 0 not checked
verification did not pass
```

`middle` needs `requires: a <= b`, and its postcondition has to be written so that it does not
overflow itself: `ensures: ret as u64 == (a as u64 + b as u64) / 2`. Then all three are proved.
For `find` that is a proof for slices of every length, and that the loop ends.

## Installation

The command, and the crate if you want the [`spec!` form](docs/mir.md#writing-a-contract) of a
contract or the engine itself:

```console
$ cargo install verif --features std
```

```toml
[dependencies]
verif = "0.3"
```

Rust 1.85 or newer. A contract is a comment or a macro that expands to nothing, so nothing of
it is in what you ship.

## What you can do with it

- **Look for panics in a crate without a contract.** `cargo verif --all-functions` shows for
  each function that no input makes it overflow, index out of bounds, divide by zero or unwrap
  a `None`, or an input that does.
- **Show that nothing takes more than linear time.** `cargo verif --all-functions --linear` finds
  and proves a bound for each function, or names an input that takes longer. `steps: 3 * s.len()`
  in a contract is [a bound of your own](docs/mir.md#running-time). A generic one is told how often
  it calls what it is given.
- **Turn a counterexample into a test.** `cargo verif --emit-test middle` writes a `#[test]`
  that fails until the bug is fixed.
- **Fail the build when a contract does not hold**, with
  `RUSTC_WORKSPACE_WRAPPER=verif-wrap cargo build` or from a
  [`build.rs`](docs/build-time.md#buildrs).
- **Show the result on a pull request.** The action needs `security-events: write` for that:

  ```yaml
  - uses: cipansor/verif/.github/actions/verif@<commit>
    with:
      args: --workspace
  ```

- **Prove something without the frontend.** The engine is a library of its own, without `std`
  and without an allocator, and [runs in firmware](docs/build-time.md#on-the-target):

  ```rust
  use verif::prelude::*;

  verif::smt::with_fresh(|| {
      let x = var(32);
      // Clearing the lowest bit that is set, and whether a number is a power of two.
      let cleared = x & (x - 1u32);
      let power = x.gt_val(0) & cleared.eq_val(0);
      assert!(power.implies((x & (word(0, 32) - x)).eq(x)).prove().is_proved());
      let Verdict::Counterexample(c) = cleared.eq_val(0).prove() else { panic!() };
      assert!(c.value_of(0).unwrap().count_ones() > 1);
  });
  ```

## What it can read

Integers up to 128 bits, `f32` and `f64` with every rounding, `bool`, `char`, structs, enums,
tuples, arrays, slices, `&str`, `Vec`, `String`, `Box`, `Option` and `Result`; references to any of
them; generics, traits, closures, iterators, `?`, loops and recursion; raw pointers, with
`MaybeUninit` and `NonNull`; `Cell`, `RefCell`, `Rc`, `Arc` and `Weak`; a `static`, and atomics; and
the functions of the standard library that are used most with them. [The guide](docs/mir.md) has the
contract language and the whole list.

An `invariant` over a struct is [true of each value of
it](docs/mir.md#what-is-always-true-of-a-struct), and every function that could break it is checked
to keep it. Where nobody wrote one, `verif` [looks for it](docs/mir.md#where-none-is-written).

It does not read locks or maps. A function that needs one of them is reported as `incomplete`, with
the line and the reason, and that is never counted as proved.

## Next to other tools

Forty small functions with a contract for each, and the same with a bug in it, given to three
tools on one machine:

<!-- compare:begin -->
| | proved | of those, only up to a bound | bugs found | wrong answers | time |
|---|---|---|---|---|---|
| `verif` | 40 of 40 | 0 | 40 | 0 | 7 s |
| Kani | 38 of 40 | 12 | 38 | 0 | 511 s |
| Verus | 36 of 40 | 0 | 36 | 0 | 54 s |
<!-- compare:end -->

*Up to a bound* is a proof for slices of a few elements, where the others prove it for every
length. The time is for proving all of them.

[The comparison](docs/comparison.md) has the functions, how it was measured, and what Kani and
Verus do that this does not, which is a lot.

## How far to trust it

`verified` means that every input was covered, by a program that can have bugs like any other.
Every one that made it say something false is in [`SOUNDNESS.md`](SOUNDNESS.md), with the test
that keeps it from coming back. There were many. Random programs that are run and proved side
by side, z3, and the compiler's own data are used to find the next one
([how it is tested](docs/testing.md), [what a proof rests on](docs/tcb.md)).

It has no qualification for any safety standard, and nobody outside the project reviewed it.

## Documentation

| | |
| --- | --- |
| [Guide](docs/mir.md) | contracts, loops, what is modelled, how to read a report |
| [When it runs](docs/build-time.md) | `cargo verif`, `verif-wrap`, `build.rs`, on the target |
| [Comparison](docs/comparison.md) | with Kani, Verus, SPARK and others |
| [How it works](docs/internals.md) | the engine, the executor, and programs as data |
| [What a proof rests on](docs/tcb.md) | what is trusted, and what is refused |
| [How it is tested](docs/testing.md) | the checks, and what the right answer is taken from |
| [Qualification](docs/qualification.md) | a plan, and what is missing |
| [Layout](docs/layout.md) | which file has what |
| [Roadmap](ROADMAP.md) | what comes next |
| [docs.rs/verif](https://docs.rs/verif) | the library |
| [docs.rs/verif-arithmetic](https://docs.rs/verif-arithmetic) | checked arithmetic, bounded integers and fixed point; `verif::arith` here |

To work on it, see [`CONTRIBUTING.md`](CONTRIBUTING.md). A false proof is a security problem:
[`SECURITY.md`](SECURITY.md) says how to report one.

## License

Apache-2.0, see [`LICENSE`](LICENSE). Copyright 2026 Yayasan Pesantren Cipansor and
contributors, with contributions from OpenHands agents. A version that was offered under
`MIT OR Apache-2.0` keeps those terms for those who received it.

The idea is from SPARK, whose contracts are part of the source and whose prover is part of the
toolchain. "SPARK" and "gnatprove" are AdaCore's, and this project is not connected with
AdaCore.
