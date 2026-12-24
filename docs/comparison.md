# Comparison with other tools

Part of the [`verif` README](../README.md).

## The same functions, given to three tools

`tools/compare/` has 30 small functions of the kinds that a verifier is given: arithmetic at
the edge of its type, bit tricks, tables, loops, structs and enums, slices, closures and
generics, and a `Vec`. Each has a contract that says all of what it computes, or close to it,
and a second version with one bug in it. Each tool gets both versions with the same contract,
in the form that it takes. The first has to be proved and the second refused.

<!-- compare:begin -->
| | proved | of those, only up to a bound | bugs found | wrong answers | time |
|---|---|---|---|---|---|
| `verif` | 30 of 30 | 0 | 30 | 0 | 6 s |
| Kani | 30 of 30 | 9 | 30 | 0 | 279 s |
| Verus | 29 of 30 | 0 | 29 | 0 | 32 s |

Measured on 2026-12-23 with `verif` 0.3.0, Kani 0.68.0, Verus 0.2026.12.21.462108d, on 4 processors. No run may take longer than 120 s.

Beside the functions and their contracts there are 41 lines for `verif`, which are the invariants of loops, and 155 for Verus: invariants, lemmas and assertions. The harnesses for Kani have 248 lines, and what the contract says is in them.

Seconds until a function was proved. A `*` is a proof up to a bound.

| | `verif` | Kani | Verus |
|---|---|---|---|
| `sat_add` | 0.06 s | 0.26 s | 0.97 s |
| `midpoint` | 0.09 s | 0.30 s | 1.00 s |
| `round_up` | 0.08 s | 0.29 s | 1.11 s |
| `abs_diff` | 0.06 s | 0.35 s | 1.03 s |
| `is_power` | 0.09 s | 0.65 s | 1.03 s |
| `swap_bytes` | 0.08 s | 0.27 s | 1.06 s |
| `days_in_month` | 0.10 s | 0.52 s | 1.01 s |
| `isqrt` | 0.15 s | 0.94 s | 1.13 s |
| `sum_to` | 0.21 s | 23.81 s | 1.02 s |
| `divide` | 0.26 s | 52.06 s | 0.97 s |
| `log2` | 0.07 s | 0.33 s | 1.48 s |
| `next_light` | 0.06 s | 0.29 s | 0.90 s |
| `intersect` | 0.83 s | 0.38 s | 1.08 s |
| `transfer` | 0.11 s | 0.31 s | 0.89 s |
| `ring_push` | 0.09 s | 0.83 s | 1.01 s |
| `hex_digit` | 0.06 s | 0.28 s | 0.93 s |
| `read_u32` | 0.05 s | 0.27 s | 0.98 s |
| `max` | 0.15 s | 5.17 s * | 1.12 s |
| `find` | 0.10 s | 3.30 s * | 1.02 s |
| `binary_search` | 0.45 s | 17.91 s * | 0.99 s |
| `is_sorted` | 0.13 s | 5.03 s * | 1.10 s |
| `fill` | 0.13 s | 4.69 s * | 1.18 s |
| `reverse` | 1.29 s | 17.19 s * | 1.07 s |
| `sum` | 0.10 s | 1.98 s * | 1.00 s |
| `insertion_sort` | 0.84 s | 113.92 s * | 1.08 s |
| `count_above` | 0.10 s | 6.17 s | 1.60 s |
| `smallest` | 0.22 s | 3.02 s | not read |
| `larger` | 0.12 s | 13.83 s | 1.02 s |
| `twice` | 0.06 s | 0.27 s | 0.94 s |
| `push_pop` | 0.07 s | 4.54 s * | 1.05 s |
<!-- compare:end -->

*Up to a bound* is a proof for slices of a few elements, chosen in the harness, where the others
prove it for every length. *Wrong answers* are proofs of a function with a bug in it. The time
is for the functions without the bug.

The one function that Verus did not read calls `min` on an iterator, which its library has no
specification for in this version. One could be written and assumed.

Read the table with this in mind. The functions and the contracts were chosen by the authors of
one of the three tools, and only code that `verif` can read is among them: what it cannot is
[below](#what-the-others-do-that-verif-does-not). The harnesses for Kani and the proofs for
Verus are ours too, and somebody who knows those tools better may get more out of them; a
correction is welcome. The times are of one machine, and include the start of the tool and the
compiler that it runs.

To run it again, install the tools and call `python3 tools/compare/run.py`.

## What each of them is

| | `verif` | Kani | Verus |
| --- | --- | --- | --- |
| what you write | contracts beside the function, in the source or in comments | a harness for each property, and optionally contracts | the program in a dialect of Rust, with specifications and proofs |
| what is checked | the MIR that `rustc` makes of the function | the MIR, translated for CBMC | the program, translated for Z3 |
| how | symbolic execution, decision diagrams and a SAT solver | bounded model checking with a SAT solver | an SMT solver with quantifiers, helped by your proofs |
| a loop | for any count, with an `invariant` or one that is guessed; else up to a bound | runs up to a bound, or with a loop contract | needs an `invariant` |
| running time | `steps`, or `--linear` | no | no |
| compiler | your own, from 1.85 on | its own nightly, installed with it | one fixed version |
| other programs | none | CBMC | Z3 |
| without `std`, on the target | the engine | no | no |

## What the others do that `verif` does not

**Kani** has most of the standard library, since it runs its code. `verif` has only what is
[modelled](mir.md#the-standard-library), for floating point too. In `unsafe` code Kani follows
any pointer through the bytes of memory. `verif` follows [those that a function makes of what it
can see](mir.md#unsafe-code), and says `incomplete` for one that was a number, that came as an
argument, or that goes through a `union`.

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
- It guesses simple invariants, and proves them. Kani [unwinds a loop that has
  none](https://model-checking.github.io/kani/reference/experimental/loop-contracts.html), and Verus
  [asks for one](https://verus-lang.github.io/verus/guide/while.html).
- The engine runs where there is no operating system, for a question that only the running
  program can ask ([on the target](build-time.md#on-the-target)).

## SPARK

SPARK is where the idea is from: the contracts are part of the source, and the prover part of
the toolchain. `gnatprove` has a proof system for a whole language, twenty years of use in
aircraft and trains, and evidence for certification. `verif` has none of those. What it takes
over is the way of working.

| | SPARK and `gnatprove` | `verif` |
| --- | --- | --- |
| contracts | `Pre`, `Post`, `Type_Invariant`, `Loop_Invariant` | `requires`, `ensures`, `invariant`, `variant`, `decreases` |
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
`#[core::contracts::ensures(…)]` ([rust-lang/rust#128044](https://github.com/rust-lang/rust/issues/128044)),
which check a contract while the program runs. They need a nightly compiler. When their form
is settled it is the one that `verif` should read.
