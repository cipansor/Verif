# What a proof rests on

Part of the [`verif` README](../README.md).

`verified` says that every input which the precondition allows was covered. This is what has to
be right for that to be true, and how each part is checked. Everything else, such as the
reports and the commands, can be wrong without making something false look proved.

| what | what it could get wrong | how it is checked |
| --- | --- | --- |
| `rustc` | what the function does | Not here. The MIR that is read is the one the compiler goes on from, so a wrong step after it is not seen. |
| `src/mir/parse/` | reading the MIR, which is text | `tools/mir-oracle/` compares each local, place, operand, number and jump with the compiler's own data |
| `src/mir/spec/` | reading the contracts, the layouts and the `cfg`s of the source | the types that the MIR prints beside the fields are compared with the layouts on every run |
| `src/mir/link/` | which body and which contract is which | what is not certain is refused, and `tests/mir/` has crates with equal names in all places |
| `src/mir/contract/` | the meaning of a clause | clauses are evaluated and compared with what Rust computes for them, in `tests/mir/` |
| `src/mir/exec/` | the meaning of the MIR and of the modelled functions | random programs and random chains of iterators are compiled and run, and what they returned must not be refuted, nor anything else proved; counterexamples are run as tests against the compiled function; and contracts that hold have a false twin, in the corpora of `examples/mir_targets/` and in the tests |
| `src/smt/` | a simplification, a circuit, or what is said of a word as a number | `tests/formulas.rs` tries random formulas on every input, and larger ones with z3 |
| `src/sat/` | "there is no solution" | `src/sat/tests.rs` compares it with trying every assignment |
| `src/mir/verify/` | what is compiled, and with which options | `cargo verif` takes them from Cargo, and `tests/cargo/` has crates that depend on them |

An input that the engine reports is evaluated on the formula before it is shown, so a wrong
circuit can lose a counterexample but not invent one.

## What is modelled

**Values.** A value has the shape of its type. An integer, a `bool` or a `char` is a word of its
width with its type, and arithmetic on it is Rust's. A struct, tuple or array has its parts, an
enum its tag and the payload of each variant, and a slice or `Vec` its length and its elements.
A reference is the place that it points to. A place that is written through it is written, and
one that is not known makes what might be there unknown.

**Paths.** Each path from the start of the function is run with the conditions it took. A panic
must be unreachable, and at a `return` the postcondition must follow. Overflow, a division by
zero and an index out of bounds are the checks that `rustc` puts in the MIR, and they are
checked with overflow checks on unless the profile that is built turns them off.

**Quantifiers, sums and counts.** `all`, `contains` or `sum` over a sequence of any length is a
variable, and a query that mentions it is given facts about it: what holds of the whole holds
of each element that the query is about, and a sum with one term more is larger by that term. A
proof rests on these facts alone. An input that seems to go against the claim is believed only
after everything was written out for the lengths it has.

**Loops.** A loop without an invariant is run up to a number of times, and one that goes on is
reported. With an invariant, everything that an iteration can change is made arbitrary, the
invariant is assumed, and it is shown to hold on entry and after the iteration. With a
`variant` the loop is also shown to end.

**Calls.** A function with a body in the crate is run. One without is replaced by its contract,
whose precondition is checked at the call. A recursive call is replaced by the contract too, and
only when a `decreases` clause gets smaller with each call. Some functions of the standard
library have a model of what is documented for them.

**Code that the caller brings.** The methods of a type parameter that can be any type, what is
behind a `dyn`, and a function that is an argument, are taken to give anything and to change what
they are given a `&mut` of. That they do not panic is believed, and the report names each. A method
that a trait's contract is over is taken to keep the contract, whoever wrote the type. And what is
lent to such code it is taken to be done with when the borrow ends, as a safe signature says.

**`unsafe` blocks.** What a raw pointer is used for is checked: that it stays in what it was made
from, that something was written there which was not freed or moved, that it is aligned, that
nothing is freed twice, that nothing is written where a `&` leads, and that the bytes a `str` is
made of are UTF-8. References are taken to be valid and apart from each other. Other undefined
behaviour is not looked for, such as a `&mut` that overlaps another one, a `bool` that is neither
0 nor 1, or what a function of the C library does.

**Memory.** There is enough of it, so that a `Box::new`, a `push` or a `collect` finds what it
needs. A number that is too large for any memory is something else: `Vec::with_capacity(n)`,
`reserve(n)`, `vec![0; n]` and `(0..n).collect()` panic for one, and that is checked. No single
value takes more than 4 GiB.

**Cells.** A write in a `Cell` or a `RefCell` is one in each other cell that can be the same, as far
as `src/mir/exec/cells.rs` knows: two that the function was given, of the same type, or of types of
which safe code gives out the one as a part of the other. Those of other types are taken to be
apart, as references are, and a `RefCell` to be borrowed fewer than 2<sup>62</sup> times.

**Raw pointers that are given.** `valid(p, n)` is believed, as every `requires` is, and with it that
nothing else leads there, as `slice::from_raw_parts` asks for.

**What is always true of a struct.** An `invariant` over a struct is assumed of every value that a
function is given, and shown of every one that it leaves behind. That is an induction over the calls
of the program, and it rests on three things: every body of the crate that can break it is checked,
which `src/mir/verify/touches.rs` decides by what the body does with the fields; code outside the
crate changes a private field only by `unsafe` means that Rust calls undefined; and no call was left
in the middle by a panic that somebody caught. One that was [found and not
written](mir.md#where-none-is-written) rests on the first two of these alone, and on what the report
says of `unsafe` functions that others can call.

**Contracts.** `requires` is assumed and `ensures` is checked for the final state. Both are Rust
expressions with Rust's types, and what `rustc` would reject in one is refused.

## What is refused

A raw pointer that is made of a number, or that a function is given without a `valid(p, n)`, when
something is read there, locks and threads, a call without a body, contract or model, and
targets whose pointers do not have 64 bits. A function that needs one of these on some path is
reported as incomplete with the reason. That is no proof, and `cargo verif` fails on it.

## What nobody checked

The project has no qualification and had no review by an outside party. `SOUNDNESS.md` has the
false proofs that were found so far. There were many, most of them in the frontend, and there
is no reason to think that the last one is found. For software where a wrong proof can hurt
somebody, use this in addition to what the standard asks for and not in its place.
