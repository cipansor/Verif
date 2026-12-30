# How `verif` is tested

Part of the [`verif` README](../README.md).

```console
sh scripts/gate.sh             # every check
sh scripts/gate.sh lint test   # some of them
```

| check | what it does |
| --- | --- |
| `lint` | formatting, Clippy with and without `std`, and the documentation, without a warning |
| `package` | links, licences, pinned actions, no dependency, nothing tracked that was built |
| `test` | every test, with `std` |
| `small` | the unit tests without `std`, and the build for `thumbv7em-none-eabihf` |
| `msrv` | every test again, with the oldest compiler that is supported |
| `z3` | 3000 random formulas of 8 to 128 bits, answered by the engine and by z3 |
| `oracle` | the reader of the MIR against the compiler's own data |
| `ferrocene` | the build for a target with the qualified compiler |

A check whose tools are not installed is left out, and the last line names it. One that is
asked for by name fails instead, and CI asks for all of them by name. The exception is
`ferrocene`, which needs a subscription.

A verifier is wrong in one of three ways. A **false proof** says that something holds which
does not, and is the worst. A **false refutation** is a counterexample that is none. A **lost
proof** is no answer where there was one before. The tests are arranged by who else can say
what the right answer is.

**Rust says what a formula means.** `tests/formulas.rs` makes random formulas over every
operation and evaluates each on every input with Rust's own arithmetic. The engine tries every
input itself where there are few, so half of the formulas have the same inputs as a part of
larger ones, which is for the diagrams and the solver. The proofs, the models, the evaluator and
the exported SMT-LIB text all have to agree with it. Formulas of up to 128 bits, where not every
input can be tried, are compared with z3. `tests/float.rs` compares floating point with that of
the processor, and a format of 8 bits for every two numbers.

**Running a program says what it does.** `tests/programs.rs` does the same with programs, for the
weakest preconditions. For Rust functions, twenty-two files in `tests/mir/` write programs at
random, compile and run them, and make a contract of what they did: `random.rs` those with bytes and
what is made of them, `numbers.rs` those with integers of every width, `floats.rs` those with
floating point, `chains.rs` those with iterators, `laps.rs` those with a loop over one, on every
short input and some longer ones, `sofar.rs` those with a loop whose contract says something of all
elements and that has no invariant, `arrays.rs` and `vecs.rs` those that move elements about,
`heaps.rs` those that move and free boxes, `owners.rs` those that give boxes to the library, in
closures and iterators too, `borrowers.rs` those that write in a cell and read it in another way,
with cells that are the same and such that are not, and with other code in between that does
nothing, or a lot, `sharers.rs` those that make, keep and drop `Rc`s, `Arc`s and `Weak`s, and ask
how many there are, `cursors.rs` those that walk through memory with raw pointers, `rounds.rs` those
with loops, whose steps are counted as they run, `askers.rs` those that ask an iterator for items,
from either end, whose closures count how often they are called, `throwers.rs` those that give a
`Vec` to the library, which has to drop what nobody asks for, `printers.rs` those that print types
of their own to a text or a `Formatter`, of which it is seen how much was written, `keepers.rs`
those that change a struct with an `invariant`, on every value that it can have, `secrets.rs` those
with a struct that nobody wrote anything about, in every state that its methods can bring it to,
those after a panic included, `kinds.rs` generic ones, with every type that has the trait they ask
for, `orders.rs` those that compare, with types within types that derive their order or write it,
`words.rs` those that look for things in a text and cut it up, `sorting.rs` those that sort and
change what they sorted, `spans.rs` those with a loop that makes a slice shorter, on every short
input, `adapted.rs` those that are given an iterator which was made and asked for items by others,
`limits.rs` those that compute with a `Duration`, and `vectors.rs` those with each function that is
modelled for the vectors of SSE2 up to AVX2, as far as the processor it runs on has them. The true
contract must not be refuted, and that it returns something else must not be proved. Neither may a
program of `cursors.rs` that ends with something undefined, nor one of `owners.rs` that reads a box
which the allocator got back. Most of what was
wrong lately was found this way.

**The compiler says what a macro expands to.** `tests/mir/macros.rs` makes macros at random and
compares, token for token, what is read of them with what `rustc` prints. It also hands rules for an
expression, a type, a path and so on tokens that may hold one and then something else, and compares
which rule is taken: that is where a contract that is another function's would come from.

The rest of `tests/mir/` has sources with contracts that are known to hold or not, and a
counterexample is written as a `#[test]` and has to fail when it is run.

**Long functions say what a proof costs.** `tests/mir/long.rs` writes functions with a hundred
branches, loops, calls or elements in a row, each with a contract that holds and one that just
does not. They have the ten seconds of any other function, so a step of the verifier whose time
runs away from the size of the program is seen as a lost proof. One test there times a crate of
100 modules and one of 800, for three shapes of module, and fails where the second takes more than
24 times as long as the first.

**The compiler says what a function is.** `verif` reads the MIR as text, and the text is not a
stable format. `tools/mir-oracle` links a nightly compiler, takes the same functions out of it
as data, and compares every local, place, operand, number, operation and jump. The suite also
runs with the oldest supported compiler, the current one and the nightly.

**The corpora have both directions.** In `examples/mir_targets/` a function whose contract
holds has a twin with a contract that does not. Its name ends in `_cannot_prove_this`, and a
test fails if any of those is ever proved. A test also has the number of functions that are
proved in each corpus, so a lost proof is seen.

**What went wrong once is kept.** [`SOUNDNESS.md`](../SOUNDNESS.md) has every false proof that
was found, each with the test that fails without its fix, and a test checks that those tests
exist.
