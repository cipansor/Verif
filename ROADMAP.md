# Roadmap

What is open, in the order that seems right. What was done is in the history, and what went
wrong in [`SOUNDNESS.md`](SOUNDNESS.md).

Each item says how to see that it is done.

## Where it stands

`cargo verif --all-functions` on 22 published crates that everybody knows, among them `base64`,
`heapless`, `httparse`, `memchr`, `semver` and `smallvec`, without a contract added to any:

| | functions |
| --- | --- |
| proved to be free of panics | 458 |
| an input that panics, for a function that says nothing of it | 215 |
| not decided | 1688 |
| not looked at | 37 |

So a fifth of what such crates have is proved, and most of the rest is about memory that `verif`
does not model. The reasons in the reports decide the order below.

On the 30 functions of [the comparison](docs/comparison.md), which have only what is modelled,
everything is decided. The gap is in what can be read and not in what can be proved.

## Reach

1. **Raw pointers into a slice, a `Vec` or an array.** `as_ptr`, `add`, `offset`, reads and
   writes within one allocation, with "it is inside" as something to prove. More than a third of
   the functions that are not decided need this, since containers and parsers are built on it.
   *Done when* `memchr`'s fallback and `httparse`'s cursor are decided.
2. **`MaybeUninit` and `NonNull`.** The other half of the same crates. An element that was not
   written may not be read. *Done when* the `push`, `pop` and `insert` of `arrayvec` are decided.
3. **Methods of a type parameter without a contract.** `S::borrow()` of a private trait with one
   or two implementations: run each of them. *Done when* `heapless::Vec::push` is decided.
4. **Integers of 128 bits.** The engine has words of 64. Two of them with a carry are enough for
   sums and comparisons. *Done when* the `u128` rows of `byteorder` are decided.
5. **`str::chars` and formatting.** A text as its characters, and `write!` into something that is
   only counted.
6. **The value of a `static`** that cannot change, as that of a `const`.
7. **Sorting any number of elements**, and `binary_search`: the result is in order and has the
   same elements. Today `sort` is followed for up to eight.
8. **Two functions that call each other**, by induction with one `decreases` for both.
9. **Atomics and interrupt handlers**, for firmware: a handler that can run between any two
   steps, for a `static` behind a critical section.
10. **Floating point.** IEEE 754 in bits, first as "is never NaN and is in this range". The
   largest of these, and the one that control software needs most.

## Trust

1. **A proof that something else can check.** The SAT solver writes down what it learnt, in the
   LRAT format, and a small program that knows nothing of `verif` follows it. *Done when* a
   `verified` can be asked for with such a file.
2. **Kani as a second opinion** on whole functions, on every push: where both decide, they have to
   agree. *Done when* CI runs `tools/compare/` and fails on a difference.
3. **Four weeks without a new false proof** while somebody looks for one. The clock starts again
   with each row of the ledger.
4. **A review by somebody who did not write it.** Nothing in a commit can replace that.

## Use

1. **Release 0.3.0**: `verif-arithmetic` first, then `verif`.
2. **Contracts from Rust itself**, `#[core::contracts::requires(…)]`, as soon as their form is
   settled.
3. **Why something was not decided**, in words of the source: which variables a question was
   about, and which precondition would help.
4. **An answer in the editor**, from the SARIF that is there.

## Not planned

- **Proofs with lemmas and ghost code.** Verus, Creusot, Coq and Lean do that. What can be stated
  here is decided without help or not at all.
- **Threads in general**, and a logic for the ownership of memory. Item 8 has the part that
  firmware needs.
- **Qualification.** [What is there](docs/qualification.md) helps whoever wants to begin, and the
  rest is not something that a project can do for itself.
