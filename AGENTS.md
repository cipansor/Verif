# Working on `verif`

Notes for whoever changes this repository, and for coding agents in particular. The rules are in
[`CONTRIBUTING.md`](CONTRIBUTING.md), and they hold for everybody. This is what is good to know
besides.

| read | for |
| --- | --- |
| [`docs/layout.md`](docs/layout.md) | where things are |
| [`docs/internals.md`](docs/internals.md) | how it works, and why |
| [`docs/mir.md`](docs/mir.md) | what a contract can say, and what is modelled |
| [`docs/testing.md`](docs/testing.md) | what checks what |
| [`docs/notes.md`](docs/notes.md) | what was learnt the hard way |
| [`ROADMAP.md`](ROADMAP.md) | what is open. Put new gaps there, and not here |
| [`SOUNDNESS.md`](SOUNDNESS.md) | every false proof so far |

## The one rule

A false proof is the worst thing this repository can produce. Where something is not certain, the
answer is `Unknown`, `incomplete` or a refusal that says why. Never make an answer up to get a
function decided, never weaken a check to get a test to pass, and never leave a test out.

Read a surprising `verified` with suspicion. Change the contract into something false, and see
whether it is refuted. Read a surprising counterexample by running it.

## Commands

```sh
sh scripts/gate.sh lint test                       # what every change needs
cargo test --features std --lib                    # the engine and the units, in seconds
cargo test --features std --test mir -- places::   # one group of the tests of functions
cargo run --release --features std --bin cargo-verif -- verif probe.rs --edition 2024
```

- The compiler that `tests/mir/` reads the MIR of is `VERIF_RUSTC`, or the `rustc` on the path. It
  is a path and not the name of a toolchain: `VERIF_RUSTC=$(rustup which --toolchain nightly
  rustc)`.
- What the MIR looks like depends on the compiler, so a change to `src/mir/` needs the tests on
  1.85, on stable and on nightly.
- `VERIF_RANDOM_SEED=7 VERIF_RANDOM_CASES=500` sweeps the random programs (`random::`), numbers
  (`numbers::`), floating point (`floats::`), chains of iterators (`chains::`), loops over them
  (`laps::`), loops that do something to all elements (`sofar::`), moves of elements (`arrays::`,
  `vecs::`), heaps (`heaps::`), who frees a box (`owners::`), cells (`borrowers::`), what is shared
  (`sharers::`), raw pointers (`cursors::`), running time (`rounds::`, `askers::`, `throwers::`,
  `printers::`), structs with an invariant (`keepers::`) and those that one has to be found for
  (`secrets::`), generic functions (`kinds::`), comparisons (`orders::`), texts (`words::`), slices
  that a loop shortens (`spans::`), sorts (`sorting::`), iterators that others made (`adapted::`),
  times (`limits::`), the vectors of x86-64 (`vectors::`) and what a macro expands to (`macros::`)
  further than the suite does. Do that after a change to `src/mir/exec/`, `src/mir/contract/` or
  `src/mir/spec/`; it has found more than any review.
- `VERIF_TIME_BUDGET_MS=0` takes the time limit away.

## Where a change goes

- **A function of the standard library**: a name in `src/mir/exec/models/`, or in
  `src/mir/intrinsics/` when it is about numbers. Describe what is documented, panics included,
  and refuse the rest. A function of the crate with the same name has to win.
- **Something a contract cannot say**: `src/mir/contract/`. It has to mean what Rust means, down
  to the type of a literal, and refuse what `rustc` would.
- **A statement of the MIR**: `src/mir/parse/`, then `src/mir/exec/`. Run `tools/mir-oracle`.
- **An operation on words**: `src/smt/`. It needs the circuit, the evaluator, the simplifier and
  the export, and `tests/formulas.rs` compares all four with Rust.

Each comes with a function that is proved and a twin, `…_cannot_prove_this`, that is not.

## Habits that paid

- Write the probe first: ten small functions in a file, half of them with a false contract.
- When a test and the engine disagree, find out which is wrong before changing either. It was the
  test about as often.
- Take the fix out and see the new test fail. Several tests here passed for another reason.
- After a fix, try the same mistake one construct further: `if`, then `while`, then a call.
- Say numbers that were just measured, with the command, or none.
