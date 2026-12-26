# Comparison with other tools

Part of the [`verif` README](../README.md).

## The same functions, given to three tools

`tools/compare/` has 40 small functions of the kinds that a verifier is given: arithmetic at
the edge of its type, bit tricks, tables, loops, structs and enums, slices, closures and
generics, a `Vec`, products and quotients of wide words, floating point, and raw pointers. Each
has a contract that says all of what it computes, or close to it,
and a second version with one bug in it. Each tool gets both versions with the same contract,
in the form that it takes. The first has to be proved and the second refused.

<!-- compare:begin -->
| | proved | of those, only up to a bound | bugs found | wrong answers | time |
|---|---|---|---|---|---|
| `verif` | 40 of 40 | 0 | 40 | 0 | 7 s |
| Kani | 38 of 40 | 12 | 38 | 0 | 511 s |
| Verus | 36 of 40 | 0 | 36 | 0 | 54 s |

Measured on 2026-12-24 with `verif` 0.3.0, Kani 0.68.0, Verus 0.2026.12.21.462108d, on 4 processors.
No run may take longer than 120 s.

Beside the functions and their contracts there are 42 lines for `verif`, which are the invariants of
loops, and 222 for Verus: invariants, lemmas and assertions. The harnesses for Kani have 319 lines,
and what the contract says is in them.

Seconds until a function was proved. A `*` is a proof up to a bound.

| | `verif` | Kani | Verus |
|---|---|---|---|
| `sat_add` | 0.05 s | 0.66 s | 1.30 s |
| `midpoint` | 0.05 s | 0.21 s | 0.77 s |
| `round_up` | 0.06 s | 0.21 s | 0.84 s |
| `abs_diff` | 0.05 s | 0.23 s | 0.83 s |
| `is_power` | 0.05 s | 0.61 s | 0.96 s |
| `swap_bytes` | 0.05 s | 0.23 s | 0.80 s |
| `days_in_month` | 0.05 s | 0.37 s | 0.82 s |
| `isqrt` | 0.05 s | 0.71 s | 0.93 s |
| `sum_to` | 0.06 s | 18.08 s | 0.88 s |
| `divide` | 0.05 s | 42.00 s | 0.90 s |
| `log2` | 0.05 s | 0.27 s | 1.19 s |
| `next_light` | 0.05 s | 0.20 s | 0.93 s |
| `intersect` | 0.10 s | 0.54 s | 0.80 s |
| `transfer` | 0.05 s | 0.26 s | 0.77 s |
| `ring_push` | 0.07 s | 0.70 s | 0.90 s |
| `hex_digit` | 0.05 s | 0.24 s | 0.82 s |
| `read_u32` | 0.06 s | 0.25 s | 1.01 s |
| `max` | 0.07 s | 4.94 s * | 0.89 s |
| `find` | 0.07 s | 2.80 s * | 0.96 s |
| `binary_search` | 0.24 s | 15.35 s * | 0.91 s |
| `is_sorted` | 0.06 s | 4.34 s * | 0.94 s |
| `fill` | 0.06 s | 4.07 s * | 0.88 s |
| `reverse` | 0.82 s | 16.73 s * | 0.95 s |
| `sum` | 0.07 s | 1.93 s * | 0.87 s |
| `insertion_sort` | 0.40 s | 115.87 s * | 0.87 s |
| `count_above` | 0.08 s | 4.59 s | 1.19 s |
| `smallest` | 0.18 s | 2.38 s | not read |
| `larger` | 0.05 s | 10.71 s | 0.88 s |
| `twice` | 0.05 s | 0.19 s | 0.89 s |
| `push_pop` | 0.05 s | 4.29 s * | 0.85 s |
| `add_mod` | 0.12 s | 4.10 s | 0.86 s |
| `clock` | 0.05 s | no answer in time | 0.85 s |
| `mul_high` | 0.05 s | no answer in time | 0.88 s |
| `unit` | 0.04 s | 0.17 s | 0.78 s |
| `to_byte` | 0.10 s | 1.12 s | 1.05 s |
| `middle` | 3.38 s | 4.92 s | 19.58 s |
| `magnitude` | 0.05 s | 0.19 s | 0.81 s |
| `copy` | 0.06 s | 2.41 s * | not read |
| `swap_at` | 0.05 s | 1.99 s * | not read |
| `first_word` | 0.05 s | 1.53 s * | not read |
<!-- compare:end -->

*Up to a bound* is a proof for slices of a few elements, chosen in the harness, where the others
prove it for every length. *Wrong answers* are proofs of a function with a bug in it. The time
is for the functions without the bug.

Verus did not read four. One calls `min` on an iterator, which its library has no specification
for in this version; one could be written and assumed. The other three go through a raw pointer.
In Verus a permission is passed along with each pointer, so what it would prove is another
function than the one that is here. For floating point it was told to assume that each operation
is calculated as IEEE 754 says, which it does not take for granted.

Read the table with this in mind. The functions and the contracts were chosen by the authors of
one of the three tools, and only code that `verif` can read is among them: what it cannot is
[below](#what-the-others-do-that-verif-does-not). The harnesses for Kani and the proofs for
Verus are ours too, and somebody who knows those tools better may get more out of them; a
correction is welcome. The times are of one machine, and include the start of the tool and the
compiler that it runs.

To run it again, install the tools and call `python3 tools/compare/run.py`.

## Functions that get longer

A small function says little about a large one. Here the same line is there 16 times and up to
512 times: `s += a[0] as u32;` and so on for the *sums*, and `if a[0] > 100 { s += 1; }` for the
*branches*. What has to be proved is that nothing overflows, no index is out of bounds, and the
result is at most what all lines together can make it. That it can be one less is refuted each
time. Once a tool has no answer in time it is not asked for more lines.

<!-- long:begin -->
| | lines | `verif` | Kani | Verus |
|---|---|---|---|---|
| sums | 16 | 0.05 s | 0.45 s | 0.82 s |
| sums | 32 | 0.05 s | 1.19 s | 0.88 s |
| sums | 64 | 0.05 s | 4.06 s | 1.56 s |
| sums | 128 | 0.06 s | 8.84 s | 10.52 s |
| sums | 256 | 0.07 s | 37.75 s | 71.49 s |
| sums | 512 | 0.11 s | no answer in time | no answer in time |
| branches | 16 | 0.07 s | 0.47 s | 0.96 s |
| branches | 32 | 0.09 s | 1.25 s | 1.04 s |
| branches | 64 | 0.07 s | 4.09 s | 1.41 s |
| branches | 128 | 0.09 s | 8.84 s | 9.47 s |
| branches | 256 | 0.16 s | 39.49 s | no answer in time |
| branches | 512 | 0.40 s | no answer in time | — |

Measured on 2026-12-24 with `verif` 0.3.0, Kani 0.68.0, Verus 0.2026.12.21.462108d, on 4 processors.
No run may take longer than 120 s. <!-- long:end -->

## What each of them is

| | `verif` | Kani | Verus |
| --- | --- | --- | --- |
| what you write | contracts beside the function, in the source or in comments | a harness for each property, and optionally contracts | the program in a dialect of Rust, with specifications and proofs |
| what is checked | the MIR that `rustc` makes of the function | the MIR, translated for CBMC | the program, translated for Z3 |
| how | symbolic execution, decision diagrams and a SAT solver | bounded model checking with a SAT solver | an SMT solver with quantifiers, helped by your proofs |
| a loop | for any count, with an `invariant` or one that is guessed; else up to a bound | runs up to a bound, or with a loop contract | needs an `invariant` |
| what is always true of a type | `invariant` over a struct, there wherever a value is, or [what is found](mir.md#where-none-is-written) of its private fields | an `Invariant`, for the values that a harness makes up | a `type_invariant`, there where the proof asks for it |
| running time | `steps`, or `--linear` | no | no |
| compiler | your own, from 1.85 on | its own nightly, installed with it | one fixed version |
| other programs | none | CBMC | Z3 |
| without `std`, on the target | the engine | no | no |

## What the others do that `verif` does not

**Kani** has most of the standard library, since it runs its code. `verif` has only what is
[modelled](mir.md#the-standard-library), for floating point too. In `unsafe` code Kani follows
any pointer through the bytes of memory. `verif` follows [those that a function makes of what it
can see](mir.md#unsafe-code), and those of which a clause says
[where they lead](mir.md#a-pointer-that-a-function-is-given). It says `incomplete` for one that was
a number, that is found behind another one, or that goes through a `union`.

**Verus** proves what no search finds: with lemmas, induction over data, ghost state and
permissions it reaches whole data structures and concurrent programs. A contract of `verif` is
about words, and its quantifiers are over a range of indices. When its engine does not decide
a question there is no way to help it but to change the contract or the code.

**Creusot** and **Prusti** are in the same family as Verus, and check deductively the Rust that
you wrote, through Why3 and Viper. They were not measured here.

Both Kani and Verus are used on large code bases and have many users and years of work behind
them. `verif` has neither, and [`SOUNDNESS.md`](../SOUNDNESS.md) lists what was wrong in it.

## What `verif` does that the others do not

- It needs nothing but the Rust compiler that is there: no second toolchain, no solver, no
  dependency. `cargo install verif --features std`, and `cargo verif` in a crate.
- The functions are not rewritten and there is nothing to write beside them. `cargo verif
  --all-functions` looks for panics in a crate that has no contract at all.
- A refuted contract comes with an input, and `--emit-test` writes it as a `#[test]`.
- It proves how long a function runs. `steps: 3 * s.len()` is a clause like another, and
  `--linear` [finds a bound](mir.md#running-time) for functions that nothing is written about. The
  guides of Kani and Verus, as they were in December 2026, have no clause for it. In either one
  can count the steps in a variable of one's own, and in Verus prove something about it.
- It guesses invariants, and proves them: how numbers compare and go together, and what the contract
  says of all elements, or of what is returned, as far as the loop came. A binary search with [its
  full contract](mir.md#loops), a partition, a reversal with an index from each end, the rows of a
  matrix and `1 + 2 + … + n` need nothing written in them. Kani [unwinds a loop that has
  none](https://model-checking.github.io/kani/reference/experimental/loop-contracts.html), and Verus
  [asks for one](https://verus-lang.github.io/verus/guide/while.html).
- It finds out what is true of every value of a struct from the functions that make and change one:
  that the `len` of a stack is never more than it has room for, so that `&self.items[..self.len]`
  does not panic. With Kani one writes an `Invariant` and a harness that assumes it, and with Verus
  a `type_invariant`.
- The engine runs where there is no operating system, for a question that only the running
  program can ask ([on the target](build-time.md#on-the-target)).

## SPARK

SPARK is where the idea is from: the contracts are part of the source, and the prover part of
the toolchain. `gnatprove` has a proof system for a whole language, twenty years of use in
aircraft and trains, and evidence for certification. `verif` has none of those. What it takes
over is the way of working.

| | SPARK and `gnatprove` | `verif` |
| --- | --- | --- |
| contracts | `Pre`, `Post`, `Type_Invariant`, `Loop_Invariant` | `requires`, `ensures`, `invariant` of a loop or a struct, `variant`, `decreases` |
| absence of run-time errors | for a whole program | for each function, with `--all-functions` |
| logic | first order, with integers, reals, arrays and pointers | words, sequences of them, ranges of indices |
| provers | Alt-Ergo, cvc5, Z3, and Coq by hand | its own |
| qualification | evidence for several standards | [a plan](qualification.md) |

The compiler is the other half of such a toolchain. [Ferrocene](https://ferrocene.dev/) is a
Rust compiler that is qualified to ISO 26262 ASIL D, IEC 61508 SIL 3 and IEC 62304, and
`tools/ferrocene/` builds this crate with it, for a target that it is qualified for. That
shows that the qualified compiler takes these sources. It says nothing about whether `verif`
is right.

"SPARK" and "gnatprove" are AdaCore's. This project is not connected with AdaCore.

## Contracts in Rust itself

Rust has experimental attributes of its own, `#[core::contracts::requires(…)]` and
`#[core::contracts::ensures(…)]`
([rust-lang/rust#128044](https://github.com/rust-lang/rust/issues/128044)), which check a contract
while the program runs. They need a nightly compiler. When their form is settled it is the one that
`verif` should read.
